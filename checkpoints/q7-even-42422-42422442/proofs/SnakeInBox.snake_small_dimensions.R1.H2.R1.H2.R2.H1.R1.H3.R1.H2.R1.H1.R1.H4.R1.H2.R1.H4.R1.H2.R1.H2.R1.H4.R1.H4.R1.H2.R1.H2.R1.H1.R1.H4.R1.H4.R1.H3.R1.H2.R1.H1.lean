import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s35107 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105599) (lf 7305658340891777351716) (lf 57349)) (node (lf 88859811120685952352403462) (lf 138546787147800) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325175) (lf 7895918118056491204636) (lf 17114325175) (lf 17114325175)) (node (lf 15101321425) (lf 1044936279022436408) (lf 15101321425) (lf 15101321425))) (node (node (lf 7305658333200028598407) (lf 3440941) (lf 8560226100085774745656) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 1008911876090257472) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012103) (lf 9298113868637915480104) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 8559919828922833928200) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161191059) (lf 3408215) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 112160789856286) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223437) (lf 1130533257969762312) (lf 6510223437) (lf 6510223437)) (node (lf 17248936169) (lf 9002902895471056437256) (lf 17248936169) (lf 17248936169))) (node (node (lf 1302683) (lf 1335320) (lf 1302683) (lf 1302683)) (node (lf 12416639145) (lf 116561655005256) (lf 12416639145) (lf 12416639145)) (node (lf 1843413) (lf 1130537656821645332) (lf 1843413) (lf 1843413)) (node (lf 140204310192311) (lf 9002686729286012026900) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1335435) (lf 3162371) (lf 8560172045895129923620) (lf 1335435)) (node (lf 57727112241189) (lf 1134992876326379548) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 6715371534432717832222) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1130533261996294212) (lf 1990885) (lf 1990885))) (node (node (lf 109962438189190) (lf 3506487) (lf 9445669822222513602628) (lf 109962438189190)) (node (lf 11142328842320922066958) (lf 1135019264605519939) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13758980235) (lf 9371864822732938641460) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 8781316786604770230280) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108525670533) (lf 3514795) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 138549740404776) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1130531059214909452) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 9445795890026731372552) (lf 7986913395) (lf 7986913395))) (node (node (lf 105014031999119) (lf 11677491246) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548467) (lf 138553498501216) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 1130533258909286422) (lf 2056415) (lf 2056415)) (node (lf 2105577) (lf 7305793440084505690132) (lf 2105577) (lf 2105577)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 9003056033251550101540) (lf 9463472261)) (node (lf 12416524453) (lf 900827139132686376) (lf 12416524453) (lf 12416524453)) (node (lf 8412670170696942895236) (lf 7896125284738862252062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1044949473161969744) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 3195205) (lf 9445777915210640457808) (lf 95118293049483)) (node (lf 1581231) (lf 11677319192) (lf 1581231) (lf 1581231)) (node (lf 114912724082885) (lf 9372081008709192351820) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 7305649318299359805448) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 3482023) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 109962840309806) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803989) (lf 1130504671069667342) (lf 14832803989) (lf 14832803989)) (node (lf 13724936101522781667380) (lf 9445615748240659480588) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 6510092317) (lf 14228414548) (lf 6510092317) (lf 6510092317)) (node (lf 4362575917) (lf 918826688060915736) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 1130517866685792292) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658419804) (lf 6125057705276382412822) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1543626759) (lf 3522845) (lf 9445669805729839185958) (lf 1543626759)) (node (lf 15772016811) (lf 954858784151855150) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 7379562412976084877352) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 1130534364192292972) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448981879698046982) (lf 3490125) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339638579237) (lf 100066027552796) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449747531) (lf 738675560167014408) (lf 7449747531) (lf 7449747531)) (node (lf 16980484269) (lf 7305739390291907379208) (lf 16980484269) (lf 16980484269))) (node (node (lf 1677910037) (lf 3219847) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 105565330604086) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430134471) (lf 1130485979774369812) (lf 14430134471) (lf 14430134471)) (node (lf 65428660084791) (lf 8560027918612425900046) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 99517145063557) (lf 86865915133976) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091053) (lf 1135012667535654936) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 936839992360697894) (lf 8523620447) (lf 8523620447)) (node (lf 115457138711704186097745982) (lf 9445561710542689075222) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 548875) (lf 17249067201) (lf 8781397866791225835556) (lf 548875)) (node (lf 127004935774343) (lf 774704902311346204) (lf 127004935774343) (lf 127004935774343)) (node (lf 9371810785588483047582) (lf 7084306414808068325404) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 843877) (lf 1071957876786708536) (lf 843877) (lf 843877))) (node (node (lf 9740061028098481635332) (lf 3359023) (lf 9445777902016500924472) (lf 9740061028098481635332)) (node (lf 15906218149) (lf 918844288233209928) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035269) (lf 9372080988917983051816) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 6124958618387998687240) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 3539287) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 138549069316126) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 1130538755527983112) (lf 15101206733) (lf 15101206733)) (node (lf 2105583) (lf 8707800026287440527368) (lf 2105583) (lf 2105583))) (node (node (lf 1946329101) (lf 10469531676) (lf 1946329101) (lf 1946329101)) (node (lf 12953526441) (lf 116561923440716) (lf 12953526441) (lf 12953526441)) (node (lf 778333) (lf 1130493676490096662) (lf 778333) (lf 778333)) (node (lf 16577896681) (lf 6789140490831622602772) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 8560181053094384680996) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 864777994370547742) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 7895963155152276619294) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1153029265336860699) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3277113) (lf 9076861041537218084932) (lf 9597722763)) (node (lf 11745452175) (lf 1135023662652096579) (lf 11745452175) (lf 11745452175)) (node (lf 44535388921925) (lf 7896107283534492270646) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638241449) (lf 6124994647185017716744) (lf 15638241449) (lf 15638241449))) (node (node (lf 954848892909928580) (lf 3342691) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65424767508519) (lf 100067101294636) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672045637) (lf 1130534357749841932) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662547) (lf 6789068428839538032652) (lf 16443662547) (lf 16443662547))) (node (node (lf 999886538786652302) (lf 13087703092) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564851) (lf 756690501989793816) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 1130538756467507222) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 7674737328758622568468) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000375941) (lf 3195157) (lf 8560118003799113007142) (lf 10000375941)) (node (lf 128105521160357) (lf 954870334661230632) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 8265105202209998159902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 1130534362313244752) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552966797) (lf 3342661) (lf 9076861061328427384936) (lf 112711552966797)) (node (lf 1581225) (lf 13422362648) (lf 1581225) (lf 1581225)) (node (lf 121510062301381) (lf 138002668584987) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429788191944845590604) (lf 9002749773083725561864) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 84023517546408279848181766) (lf 3228021) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968418983) (lf 123156980039726) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 936833944174329870) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 8707908114877520871436) (lf 16443662549) (lf 16443662549))) (node (node (lf 352291) (lf 14362894422) (lf 352291) (lf 352291)) (node (lf 8389107765) (lf 1144009971319816216) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 1071946881670430756) (lf 15101305037) (lf 15101305037)) (node (lf 114852565098911132447113276) (lf 7674584207470803320854) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764917767) (lf 3178789) (lf 9076861025044543668262) (lf 4764917767)) (node (lf 24741897609229) (lf 954862082686738484) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 9371810772940340330536) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1108015261108060268) (lf 7449944167) (lf 7449944167))) (node (node (lf 86871016292486) (lf 3457359) (lf 86871016292486) (lf 86871016292486)) (node (lf 64324987412517) (lf 116558702215196) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449698375) (lf 828747552714588168) (lf 7449698375) (lf 7449698375)) (node (lf 7449960495) (lf 9445561702846107680776) (lf 7449960495) (lf 7449960495))) (node (node (lf 3825410071) (lf 3441021) (lf 3825410071) (lf 3825410071)) (node (lf 35737953542185) (lf 117659958689846) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577650887) (lf 1130494775867523092) (lf 16577650887) (lf 16577650887)) (node (lf 13798732086116386390070) (lf 9445471634152094990350) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 6641602578041397330052) (lf 98960543219736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 963880277192015896) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 1062940781927301158) (lf 1040479) (lf 1040479)) (node (lf 9445881521099733975230) (lf 8707745990788493377558) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204357) (lf 17249050817) (lf 7305739405685070168100) (lf 1204357)) (node (lf 6715398561535624495238) (lf 900827138327379996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575609) (lf 7379508363183486566428) (lf 12953575609) (lf 12953575609)) (node (lf 843843) (lf 1153059505665212472) (lf 843843) (lf 843843))) (node (node (lf 9740205152083657170950) (lf 3522863) (lf 8707755023276515573828) (lf 9740205152083657170950)) (node (lf 130303739076749) (lf 1135017065582231619) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077641) (lf 7379508373079091216430) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 5534689829625983565832) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 3473755) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 98967321215016) (lf 134702859460773) (lf 134702859460773)) (node (lf 7718232147) (lf 1130485979237498892) (lf 7718232147) (lf 7718232147)) (node (lf 1941737) (lf 9445669789237164769288) (lf 1941737) (lf 1941737))) (node (node (lf 846763051944411276) (lf 13087522846) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516147) (lf 139651667968076) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 1130504671606538262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023657) (lf 9445471637450629873684) (lf 2023657) (lf 2023657)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 8560226089090658467876) (lf 2483101701)) (node (lf 11342766245) (lf 963857187447791646) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115943860034904130) (lf 7084369466302363254814) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 1130531063107223622) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3473723) (lf 9076734941847163109446) (lf 13624270987)) (node (lf 16040452239) (lf 1144031961552699459) (lf 16040452239) (lf 16040452239)) (node (lf 59928820162629) (lf 9371864829330008408128) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 7674521149379438624776) (lf 1925227) (lf 1925227))) (node (node (lf 954862087519248516) (lf 3260777) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93694038668630720082395158) (lf 116559775957036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544200348022960848916) (lf 698139315632504846) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9224480056519836713138) (lf 8707601870102859120652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080612377) (lf 12886237248) (lf 2080612377) (lf 2080612377)) (node (lf 1466539) (lf 756691601501437976) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 828752501791981604) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 9076689878363098628116) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221666949) (lf 3326231) (lf 8707745999584586399782) (lf 13221666949)) (node (lf 15637749897) (lf 1144006672784883747) (lf 15637749897) (lf 15637749897)) (node (lf 1035937878814244998) (lf 7379508369780556333096) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 1062977065811017832) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828892453707914) (lf 3342663) (lf 9445840980998586548332) (lf 918828892453707914)) (node (lf 12282405043) (lf 15033171992) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 140754333728795) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788191944442740780) (lf 7231871349203642138632) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 118208171532423) (lf 3162487) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 105565196386356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 1062934733740933134) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549813) (lf 6051198666989325418510) (lf 16980549813) (lf 16980549813))) (node (node (lf 1400995) (lf 16912769148) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 963869282075574296) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 1130538757407031332) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513899808129212) (lf 6789149499130388987926) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 8560172056890246201400) (lf 11208302727)) (node (lf 11068532865973856059428) (lf 954863182198366262) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12101532530700077006856) (lf 8265042157312772997160) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449927751) (lf 1130537662861443182) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206178758790) (lf 3162451) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 139648446742556) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407054918) (lf 891787497707888648) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17114718443) (lf 8707745983091911983112) (lf 17114718443) (lf 17114718443))) (node (node (lf 31337759285257) (lf 3359103) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511025036863824265240) (lf 109964048269376) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804116066455) (lf 1130512368053829652) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 9076861011850404134926) (lf 16577880247) (lf 16577880247))) (node (node (lf 8412526040113556504708) (lf 112161125400600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 1008923970718318616) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 1130538757541249062) (lf 17114603743) (lf 17114603743)) (node (lf 70927023841377) (lf 9076689879462610255894) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1204359) (lf 2105569) (lf 9076626836764408348708) (lf 1204359)) (node (lf 8486322024707295297670) (lf 954848888547205148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 7896071240443822080028) (lf 565315) (lf 565315)) (node (lf 942147) (lf 1130517868833275972) (lf 942147) (lf 942147))) (node (node (lf 92368171745412) (lf 3522869) (lf 8560226106682844512324) (lf 92368171745412)) (node (lf 34637770711055) (lf 954875276826345539) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560226109437932765320) (lf 7822284277342989189172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282128667113555558440) (lf 7305577260705321746440) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 83418980840616371656237060) (lf 3375457) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 112161460944936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 882782497342185484) (lf 16309215443) (lf 16309215443)) (node (lf 2105577) (lf 9076842994153359736840) (lf 2105577) (lf 2105577))) (node (node (lf 8117414155484147122316) (lf 11543273516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 417819) (lf 139652204838996) (lf 417819) (lf 417819)) (node (lf 2056413) (lf 1130517865746268182) (lf 2056413) (lf 2056413)) (node (lf 2105589) (lf 7231952420594004721684) (lf 2105589) (lf 2105589)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 9076734923155465437220) (lf 4630618117)) (node (lf 15637749927) (lf 1144001175226966046) (lf 15637749927) (lf 15637749927)) (node (lf 125907840344261) (lf 7896071241543333707806) (lf 125907840344261) (lf 125907840344261)) (node (lf 1597603) (lf 1130534361642156102) (lf 1597603) (lf 1597603))) (node (node (lf 42334217805837) (lf 3408193) (lf 9445777909713082318918) (lf 42334217805837)) (node (lf 12953444525) (lf 10469212184) (lf 12953444525) (lf 12953444525)) (node (lf 59928551661581) (lf 9371864833728054919240) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 9445408580458776805384) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830836387863) (lf 3244397) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 139649520484396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916741) (lf 738668412469018638) (lf 14295916741) (lf 14295916741)) (node (lf 64329148440629) (lf 7674593209172499939340) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 6509813785) (lf 13423370312) (lf 6509813785) (lf 6509813785)) (node (lf 2056363) (lf 810740295393411096) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 1130512369127571492) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 8707908119275567382548) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3375389) (lf 9076689888258703278118) (lf 1006706695)) (node (lf 11745468587) (lf 954857684640227372) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 7379517376979811090472) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 1130537662458789992) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750411) (lf 3375437) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308953267) (lf 92369446043676) (lf 16308953267) (lf 16308953267)) (node (lf 8707800064226900869260) (lf 698139315229851656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 8707610875103090622472) (lf 16980484325) (lf 16980484325))) (node (node (lf 963870386419851410) (lf 3309943) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653868811560468630) (lf 117659824472116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672326) (lf 1130537656418992142) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9298262528114529304756) (lf 6789140487533087719438) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 55528357437477) (lf 17046683715) (lf 55528357437477) (lf 55528357437477)) (node (lf 12685058221) (lf 1144014369366392856) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 1130504672680280102) (lf 16980353181) (lf 16980353181)) (node (lf 69826975227999) (lf 7305739397988488773654) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 9445615772429915291704) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 954868679756505152) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 110514274869385) (lf 7896125290236420390952) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 1130538762775740532) (lf 6912794663) (lf 6912794663))) (node (node (lf 5570224147) (lf 3424597) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025198314593222676) (lf 98966650126366) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12322920488879407022094) (lf 1130517864806744072) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 17114718383) (lf 9445615746041636225032) (lf 17114718383) (lf 17114718383))) (node (node (lf 237595) (lf 3473791) (lf 237595) (lf 237595)) (node (lf 101717107974313) (lf 123158187999296) (lf 101717107974313) (lf 101717107974313)) (node (lf 1761493) (lf 1062934734143586324) (lf 1761493) (lf 1761493)) (node (lf 16577781975) (lf 7674521155976508391444) (lf 16577781975) (lf 16577781975))) (node (node (lf 88858040197222780681601030) (lf 116553870237720) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575583) (lf 6198817663272125448220) (lf 12953575583) (lf 12953575583)) (node (lf 17114587295) (lf 891813891691561016) (lf 17114587295) (lf 17114587295)) (node (lf 1729453183866765376) (lf 8707908120375079010326) (lf 1729453183866765376) (lf 1729453183866765376)))))) (node (node (node (node (node (lf 155653) (lf 17249067233) (lf 7674593222366639472676) (lf 155653)) (node (lf 100617059377319) (lf 138551552344088) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819226783) (lf 9297870667660967264284) (lf 12819226783) (lf 12819226783)) (node (lf 15101305041) (lf 1130531062167699512) (lf 15101305041) (lf 15101305041))) (node (node (lf 1122313) (lf 3457325) (lf 9076734934150581715000) (lf 1122313)) (node (lf 130303739125901) (lf 1135012667535679552) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490512009) (lf 9298122875837170237480) (lf 13490512009) (lf 13490512009)) (node (lf 16577847527) (lf 9076428662987640897544) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 3424599) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 116558836432926) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 1071941932593037320) (lf 6510223433) (lf 6510223433)) (node (lf 16040927441) (lf 9076689871766028861448) (lf 16040927441) (lf 16040927441))) (node (node (lf 1269907) (lf 548888) (lf 1269907) (lf 1269907)) (node (lf 106115288703145) (lf 123158724870216) (lf 106115288703145) (lf 106115288703145)) (node (lf 1745097) (lf 1130538756333289492) (lf 1745097) (lf 1745097)) (node (lf 135805189939383) (lf 9076473705580984451092) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1597579) (lf 3187075) (lf 8707745998485074772004) (lf 1597579)) (node (lf 31338833174537) (lf 1144000075715338268) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 7084306415907579953182) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1130534361507938372) (lf 1876163) (lf 1876163))) (node (node (lf 109962438189188) (lf 3522871) (lf 8707908145663846449220) (lf 109962438189188)) (node (lf 11142328850567594852366) (lf 1144026463994478659) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772246155) (lf 7379562420672666271798) (lf 15772246155) (lf 15772246155)) (node (lf 15638257865) (lf 9002677715489687502856) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136348821) (lf 3162467) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772796967) (lf 139649252048936) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 1062934733606715404) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 6051171644292049518604) (lf 7852679251) (lf 7852679251))) (node (node (lf 122606218043535) (lf 13087653934) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548459) (lf 139653010145376) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 1071941933532561430) (lf 1826971) (lf 1826971)) (node (lf 2105529) (lf 7674728321559367811092) (lf 2105529) (lf 2105529)))) (node (node (node (lf 10000343173) (lf 3260685) (lf 9445777891021384646692) (lf 10000343173)) (node (lf 11342749833) (lf 918826688060915747) (lf 11342749833) (lf 11342749833)) (node (lf 8412670172895966150788) (lf 9298077834343338311710) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 1130531063778312272) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 3227973) (lf 9076861048134287851600) (lf 112710479093899)) (node (lf 12953428137) (lf 12080021528) (lf 12953428137) (lf 12953428137)) (node (lf 114912724082829) (lf 137997836312584) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478797) (lf 7674584199774221926408) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 84022336846697872777953286) (lf 3424627) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 112161863598126) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416773) (lf 1130511268139532302) (lf 16443416773) (lf 16443416773)) (node (lf 13724904574675183108148) (lf 7674737324360576057356) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6510092313) (lf 14227767363) (lf 6510092313) (lf 6510092313)) (node (lf 8389140541) (lf 963862685005709336) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 1044925283906158628) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419772) (lf 6789140491931134230550) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 8707908129171172032550) (lf 2617368583)) (node (lf 15771984011) (lf 963865983540813870) (lf 15771984011) (lf 15771984011)) (node (lf 57729259986953) (lf 7527136365566029725736) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 1099008061853302892) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 3539277) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638579221) (lf 105563585773596) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449747527) (lf 1130493675550572552) (lf 7449747527) (lf 7449747527)) (node (lf 9298226494919463764140) (lf 7674674271766769500168) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13745439023113) (lf 3375485) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558569) (lf 109963377180726) (lf 35737953558569) (lf 35737953558569)) (node (lf 16577650899) (lf 738671705165357076) (lf 16577650899) (lf 16577650899)) (node (lf 69826975162423) (lf 8781388847497343172622) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 125906229469349) (lf 92369915805720) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091037) (lf 1144019866924613656) (lf 16980091037) (lf 16980091037)) (node (lf 778327) (lf 1130517866820010022) (lf 778327) (lf 778327)) (node (lf 115457101795695841518534718) (lf 7305793441184017317910) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358772929) (lf 9002758795676143108132) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 819740898585133084) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 7527028272577902870556) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 1130534360702631992) (lf 876645) (lf 876645))) (node (node (lf 9740205143286557491204) (lf 3408175) (lf 9076861034940148318264) (lf 9740205143286557491204)) (node (lf 12684992653) (lf 954873083104755784) (lf 12684992653) (lf 12684992653)) (node (lf 114912455598217) (lf 7527082324569524437036) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 6789041405042750504968) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004497941) (lf 3359067) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 139648580960286) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 1153059502443986952) (lf 15101206729) (lf 15101206729)) (node (lf 1958097) (lf 8781587002582412951560) (lf 1958097) (lf 1958097))) (node (node (lf 85837127663780156267462668) (lf 13087506460) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864792845495992488) (lf 117661435084876) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761939) (lf 747680004065943574) (lf 761939) (lf 761939)) (node (lf 2023669) (lf 7305649324896429572116) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1089541) (lf 3318163) (lf 8707755005684329529380) (lf 1089541)) (node (lf 57728185999397) (lf 878307491057238046) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412161093) (lf 7084324430306089467934) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 1153059506470518852) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3359035) (lf 8560226107782356140102) (lf 11476770955)) (node (lf 12819226791) (lf 1144030862041055299) (lf 12819226791) (lf 12819226791)) (node (lf 44535388921869) (lf 7896125297933001785398) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908937) (lf 6789077433839769534472) (lf 1908937) (lf 1908937))) (node (node (lf 954862087519248530) (lf 3178857) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65424767508503) (lf 105564659515436) (lf 65424767508503) (lf 65424767508503)) (node (lf 51132995510293) (lf 1130537656284774412) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662515) (lf 7231799293808627335180) (lf 16443662515) (lf 16443662515))) (node (node (lf 999903581552459926) (lf 12215148598) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564843) (lf 810733698323546136) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 1153059503383511062) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 8560181044298291658772) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074117765) (lf 3277077) (lf 8707691956389057855526) (lf 11074117765)) (node (lf 128104447385737) (lf 1008898681950502947) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023044231) (lf 7379472340983537303592) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 1130537660848177232) (lf 7315693605) (lf 7315693605))) (node (node (lf 774704907278172292) (lf 3162439) (lf 9445795942803289505896) (lf 774704907278172292)) (node (lf 105564794618024) (lf 13690830872) (lf 105564794618024) (lf 105564794618024)) (node (lf 130306155323589) (lf 129752774959212) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845590572) (lf 9076536749378697986056) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 100615985488019) (lf 3277173) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 138550143057966) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 1130517865209397262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662517) (lf 9076861010750892507148) (lf 16443662517) (lf 16443662517))) (node (node (lf 417827) (lf 15033720928) (lf 417827) (lf 417827)) (node (lf 4094009373) (lf 819754091852234776) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 1130534359360454692) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 8560027923010472411158) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 9445795906519405789222) (lf 4765048839)) (node (lf 33538124849165) (lf 963869282075697204) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874249) (lf 7527172394363048755240) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 1108015258960576620) (lf 7986815079) (lf 7986815079))) (node (node (lf 95667109314694) (lf 3490127) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339638464533) (lf 117658213859356) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449698319) (lf 1130504670667014152) (lf 7449698319) (lf 7449698319)) (node (lf 8523735143) (lf 7305793433487435923464) (lf 8523735143) (lf 8523735143))) (node (node (lf 31337759301641) (lf 3473789) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 123157516910646) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430036119) (lf 1130504671472320532) (lf 14430036119) (lf 14430036119)) (node (lf 13798700558169410289718) (lf 8560036925811680657422) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 8412526040113757855906) (lf 100060054863896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309039) (lf 1135017065582231576) (lf 4228309039) (lf 4228309039)) (node (lf 778271) (lf 1130533259983028262) (lf 778271) (lf 778271)) (node (lf 9445881521099197104318) (lf 9076680872263355498518) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335429) (lf 17249050849) (lf 7674674287159932289060) (lf 1335429)) (node (lf 8486322024707362447522) (lf 918820090991370268) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953559225) (lf 7527082315773431414812) (lf 12953559225) (lf 12953559225)) (node (lf 843811) (lf 891820483057057819) (lf 843811) (lf 843811))) (node (node (lf 9740205152083657170948) (lf 3375413) (lf 9002902928456405270596) (lf 9740205152083657170948)) (node (lf 8707709974640019669132) (lf 1135017070347386952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399305) (lf 7896026214343152943150) (lf 14027399305) (lf 14027399305)) (node (lf 1621353597059760200) (lf 6051198663690790535176) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83417800140907063963435012) (lf 3490139) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322458773) (lf 100066832859176) (lf 134702322458773) (lf 134702322458773)) (node (lf 102158438002440724053245970) (lf 738675560435449868) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248919761) (lf 8707908112678497615880) (lf 17248919761) (lf 17248919761))) (node (node (lf 990878240020267148) (lf 11275624488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516139) (lf 117661971955796) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 1130511268676403222) (lf 1827037) (lf 1827037)) (node (lf 16577798329) (lf 7305658332095684329492) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 8707800041680603316260) (lf 4630585349)) (node (lf 92919941079177) (lf 963877533244899358) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681079912863791333380) (lf 7379517371482252951582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 1062958374113345606) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3506491) (lf 9445669823322025230406) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 1144037459110920259) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 9298113881832055013440) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 8559964864919107715080) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3309929) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 117659287601196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879316) (lf 698140415144149006) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 8781388846397831544844) (lf 2007157) (lf 2007157))) (node (node (lf 4362330141) (lf 12885450816) (lf 4362330141) (lf 4362330141)) (node (lf 1466523) (lf 810734797835190296) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 1130504672546062372) (lf 6510321749) (lf 6510321749)) (node (lf 2089211) (lf 8560226080294565445652) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221798021) (lf 3375385) (lf 9002893904764476096550) (lf 13221798021)) (node (lf 8560118005452542083208) (lf 1144006672785104936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486466154191170060422) (lf 7527082322370501181480) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 1130533264412213352) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 3408201) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 16912449560) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 1130480481410842632) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484331) (lf 7305658325498614562824) (lf 16980484331) (lf 16980484331))) (node (node (lf 118209782210711) (lf 3211639) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 109963242962996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65427317907527) (lf 1130533258372415502) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443547861) (lf 6051207674188580175886) (lf 16443547861) (lf 16443547861))) (node (node (lf 1466531) (lf 16912449603) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 864791188308672536) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 1153011674963247140) (lf 14832803997) (lf 14832803997)) (node (lf 9335178535360133824700) (lf 7305658333195195957270) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355786375) (lf 3162407) (lf 8707746009480191049784) (lf 13355786375)) (node (lf 11068532857727317475340) (lf 1135007169977540662) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455614661) (lf 9298059825442386935848) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 1130538762373087342) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 3293523) (lf 1204243) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 92369580261406) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322848423588385046542) (lf 891797947497889800) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040943791) (lf 8781532959386884407304) (lf 16040943791) (lf 16040943791))) (node (node (lf 3825410057) (lf 3383707) (lf 3825410057) (lf 3825410057)) (node (lf 11511056563710617518104) (lf 112163071557696) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9076798001593970114710) (lf 936833944576983060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 6789077440436839301140) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368103) (lf 112155286855704) (lf 1368103) (lf 1368103)) (node (lf 8523341855) (lf 1135024762163740696) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 1153059504457252902) (lf 15101321375) (lf 15101321375)) (node (lf 70927023841345) (lf 8560226081394077073430) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1335431) (lf 2105537) (lf 9445561718239270469668) (lf 1335431)) (node (lf 1384489) (lf 954870333855924252) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 7822320292945868685340) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1044942876092203076) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 109960357789828) (lf 3359031) (lf 8707800059272789360708) (lf 109960357789828)) (node (lf 61026049777679) (lf 954875284275494988) (lf 61026049777679) (lf 61026049777679)) (node (lf 630859) (lf 7822320306140008218676) (lf 630859) (lf 630859)) (node (lf 1621353597059530792) (lf 7674512142180183867400) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 99516339626131) (lf 3408225) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 116559507521576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 1130511268005314572) (lf 14430134419) (lf 14430134419)) (node (lf 1908945) (lf 9445777875628221857800) (lf 1908945) (lf 1908945))) (node (node (lf 1302559) (lf 13087637548) (lf 1302559) (lf 1302559)) (node (lf 352283) (lf 123159664394326) (lf 352283) (lf 352283)) (node (lf 1810587) (lf 1044920335768289302) (lf 1810587) (lf 1810587)) (node (lf 2007273) (lf 7305739396888977145876) (lf 2007273) (lf 2007273)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 9445669804630327558180) (lf 2483200005)) (node (lf 101716168335497) (lf 774711497837576227) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670172896167502018) (lf 9298023791147809767454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 1130537660177088582) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797112474035109892) (lf 3522881) (lf 9076861042636729712710) (lf 9887797112474035109892)) (node (lf 1433773) (lf 10603446296) (lf 1433773) (lf 1433773)) (node (lf 100344827939109294114947140) (lf 9372081006510169096264) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 6125057697579801018376) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447000599) (lf 3260781) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957927) (lf 98967723868206) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916693) (lf 747682759824424974) (lf 14295916693) (lf 14295916693)) (node (lf 68727329169461) (lf 8707610877302113878028) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6510092319) (lf 13691543628) (lf 6510092319) (lf 6510092319)) (node (lf 2056347) (lf 819747494782369816) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 936838887815544859) (lf 6241820749) (lf 6241820749)) (node (lf 70926889558125) (lf 9076843000750429503508) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 9445624769733565399078) (lf 1543577607)) (node (lf 11611234443) (lf 1144008871808360492) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 7527091329569755938856) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 1130538761970434152) (lf 16443613413) (lf 16443613413))) (node (node (lf 2080497675) (lf 3391821) (lf 2080497675) (lf 2080497675)) (node (lf 16308920467) (lf 94568469331996) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132620) (lf 1130484879457419272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 9002758780282980319240) (lf 15906676941) (lf 15906676941))) (node (node (lf 963870385950048390) (lf 3342711) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 123157382692916) (lf 1515577) (lf 1515577)) (node (lf 12617996332616565440534) (lf 1130538755930636302) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023543) (lf 7231862345302922264590) (lf 2023543) (lf 2023543))) (node (node (lf 88255274378863047984037892) (lf 17047249022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058205) (lf 900825483422728216) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 1130511269750145062) (lf 1826911) (lf 1826911)) (node (lf 69826975227967) (lf 8560117995003019984918) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 7674737348549831868472) (lf 11208417415)) (node (lf 11611234469) (lf 954870336271843392) (lf 11611234469) (lf 11611234469)) (node (lf 14027399367) (lf 8265060171711282511912) (lf 14027399367) (lf 14027399367)) (node (lf 16040927463) (lf 1153059509691744372) (lf 16040927463) (lf 16040927463))) (node (node (lf 82814444134824463330082835) (lf 3473749) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973740197) (lf 100066161770526) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920488879004368910) (lf 1044920334828765192) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1144045712696983726) (lf 7674737322161552801800) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 253979) (lf 3506559) (lf 253979) (lf 253979)) (node (lf 12416639157) (lf 138551351017536) (lf 12416639157) (lf 12416639157)) (node (lf 15101255881) (lf 1130533258775068692) (lf 15101255881) (lf 15101255881)) (node (lf 16577781943) (lf 8559964871516177481748) (lf 16577781943) (lf 16577781943))) (node (node (lf 88859811120685952419553314) (lf 117653516083224) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114341567) (lf 6715326497336932417564) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 1130512370469748792) (lf 1843297) (lf 1843297)) (node (lf 17249067261) (lf 9076843001849941131286) (lf 17249067261) (lf 17249067261)))))) (node (node (node (node (node (lf 286725) (lf 17249067201) (lf 8560036937906308562980) (lf 286725)) (node (lf 100616656707719) (lf 139646432993304) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325167) (lf 9371657643955939688476) (lf 17114325167) (lf 17114325167)) (node (lf 17248821457) (lf 1062950677531951160) (lf 17248821457) (lf 17248821457))) (node (node (lf 40134925950981) (lf 3506477) (lf 8707908139066776682552) (lf 40134925950981)) (node (lf 12684992677) (lf 1135014321366990912) (lf 12684992677) (lf 12684992677)) (node (lf 128106595147913) (lf 9298167911833444024360) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 5534662808028219293704) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 3473751) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 117658348077086) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513262256791060552) (lf 1130534357481406472) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1958121) (lf 9445624753240890982408) (lf 1958121) (lf 1958121))) (node (node (lf 1269899) (lf 1597464) (lf 1269899) (lf 1269899)) (node (lf 12953526453) (lf 138551887888456) (lf 12953526453) (lf 12953526453)) (node (lf 1843401) (lf 1153059503249293332) (lf 1843401) (lf 1843401)) (node (lf 9372058511608756486326) (lf 9445408587055846572052) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1335443) (lf 3195139) (lf 9002893903664964468772) (lf 1335443)) (node (lf 57728185999399) (lf 810734798842003486) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 7379454321087469649950) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1130537660042870852) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3178809) (lf 9076843027138708570180) (lf 1138699)) (node (lf 11142328850567594819598) (lf 963886874261880899) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1053954476615417994) (lf 7527136373262611120182) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257833) (lf 9076464691784659927048) (lf 15638257833) (lf 15638257833))) (node (node (lf 117110136283269) (lf 3195235) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638441930791) (lf 95669054717996) (lf 34638441930791) (lf 34638441930791)) (node (lf 46734814781461) (lf 1130533258238197772) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395719213236274) (lf 6124958620587021942796) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 122608365592727) (lf 12080930868) (lf 122608365592727) (lf 122608365592727)) (node (lf 1548443) (lf 139654889193596) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1130534358420930582) (lf 1728715) (lf 1728715)) (node (lf 1908921) (lf 8560172037099036901396) (lf 1908921) (lf 1908921)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 9076861023945032040484) (lf 11074084997)) (node (lf 15637749925) (lf 918841537642201128) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 9371864810638310735902) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1062963871671484496) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049477) (lf 3260741) (lf 9445795929609149972560) (lf 95118293049477)) (node (lf 1417385) (lf 12214255640) (lf 1417385) (lf 1417385)) (node (lf 112713566560397) (lf 137998641618964) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478765) (lf 8560027915313891016712) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 84023517438318590189256710) (lf 3178869) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669463) (lf 116559910174766) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295802005) (lf 891797947900542990) (lf 14295802005) (lf 14295802005)) (node (lf 13724936101521842143284) (lf 8560226075896518934540) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 303139) (lf 14228676692) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 1134999473395925016) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 1130531060825522212) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 7231862349700968775702) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764852231) (lf 3490079) (lf 9003056034351061729318) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 900818886352986164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 8265006128515753967656) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 1130537662727225452) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911367) (lf 3359055) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864371) (lf 109961632350236) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436399631) (lf 747682759421771784) (lf 5436399631) (lf 5436399631)) (node (lf 1957999) (lf 8560117987306438590472) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301653) (lf 3391869) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 112162400469046) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430134423) (lf 738675560972320788) (lf 14430134423) (lf 14430134423)) (node (lf 69826975031351) (lf 9002749776382260445198) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125905424130181) (lf 94562496643096) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592311) (lf 918844280247222296) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 1044926383417786406) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106334) (lf 7674728322658879438870) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1106053) (lf 2105597) (lf 9445480653445977653284) (lf 1106053)) (node (lf 127005875364007) (lf 864776894858919964) (lf 127005875364007) (lf 127005875364007)) (node (lf 8657575993) (lf 7822176177757792567324) (lf 8657575993) (lf 8657575993)) (node (lf 942181) (lf 1130537659237564472) (lf 942181) (lf 942181))) (node (node (lf 9740205152082650513412) (lf 3457327) (lf 7674737355146901635140) (lf 9740205152082650513412)) (node (lf 15906218125) (lf 963880277192015939) (lf 15906218125) (lf 15906218125)) (node (lf 15638012101) (lf 7527172396562072010796) (lf 15638012101) (lf 15638012101)) (node (lf 15503777959) (lf 7305550239107557474312) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190542357) (lf 3391835) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 94569274638376) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 1130481581190922252) (lf 123159329734856) (lf 123159329734856)) (node (lf 17248919785) (lf 9002947931467330224136) (lf 17248919785) (lf 17248919785))) (node (node (lf 103914386137229) (lf 10940039198) (lf 103914386137229) (lf 103914386137229)) (node (lf 499755) (lf 123158993305676) (lf 499755) (lf 499755)) (node (lf 778315) (lf 747682760361295894) (lf 778315) (lf 778315)) (node (lf 16577896633) (lf 7674584206371291693076) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 872488965) (lf 3449251) (lf 8781541981979301953572) (lf 872488965)) (node (lf 57727112224777) (lf 918821190502998046) (lf 57727112224777) (lf 57727112224777)) (node (lf 55531042086981) (lf 6715425577628246376478) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892515) (lf 1130517868967493702) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3391803) (lf 8707800060372300988486) (lf 13624254603)) (node (lf 11745419407) (lf 1008923970718318659) (lf 11745419407) (lf 11745419407)) (node (lf 59928551710789) (lf 9298122883533751631926) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908905) (lf 7231799291609604079624) (lf 1908905) (lf 1908905))) (node (node (lf 954862087049461892) (lf 3211625) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424633258007) (lf 109962706092076) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135043605) (lf 1130538755796418572) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 7305649320498383061004) (lf 16577880275) (lf 16577880275))) (node (node (lf 999903581552459918) (lf 12214362166) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564827) (lf 864776894657298456) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 747687708499165220) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 8707754996888236507156) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221601413) (lf 3162391) (lf 9445561719338782097446) (lf 13221601413)) (node (lf 12416524425) (lf 1134999473395925027) (lf 12416524425) (lf 12416524425)) (node (lf 1035945575462789314) (lf 7527046293573482151976) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 1130538760359821392) (lf 7852564549) (lf 7852564549))) (node (node (lf 918820095354028164) (lf 3260743) (lf 9076870070726705397868) (lf 918820095354028164)) (node (lf 1466419) (lf 14227767320) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 138005084799003) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429720636300764741676) (lf 9445471630853560107016) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118208171532435) (lf 3309941) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968320663) (lf 139649654702126) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 1044920335231418382) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 9445795892225754628108) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351843) (lf 15033172035) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 864790088797028376) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 1098968479434702884) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345131196) (lf 9076536757075279380502) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 7305793459875714990136) (lf 9597689991)) (node (lf 59926403915789) (lf 1135006070465912884) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101424440460528091144) (lf 7822320299542938452008) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7047274567) (lf 1130538762238869612) (lf 7047274567) (lf 7047274567))) (node (node (lf 95668115988618) (lf 3539279) (lf 95668115988618) (lf 95668115988618)) (node (lf 64325255864357) (lf 123155772080156) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449862215) (lf 882780298318929928) (lf 7449862215) (lf 7449862215)) (node (lf 8523735087) (lf 7674728314962298044424) (lf 8523735087) (lf 8523735087))) (node (node (lf 1677893641) (lf 3506557) (lf 1677893641) (lf 1677893641)) (node (lf 31339638497305) (lf 138550679928886) (lf 31339638497305) (lf 31339638497305)) (node (lf 16577650839) (lf 1130511268542185492) (lf 16577650839) (lf 16577650839)) (node (lf 17114783987) (lf 8560117990604973473806) (lf 17114783987) (lf 17114783987))) (node (node (lf 8412490009117514285188) (lf 107215269134360) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341879) (lf 1144024264971190296) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 1130534359494672422) (lf 8523603999) (lf 8523603999)) (node (lf 9408965512754617893054) (lf 7674737329858134196246) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597573) (lf 17249050817) (lf 8560118002699601379364) (lf 1597573)) (node (lf 8486285992611741450374) (lf 918841536836894748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559289) (lf 7822239228152575868956) (lf 17248559289) (lf 17248559289)) (node (lf 942187) (lf 891820488761327684) (lf 942187) (lf 942187))) (node (node (lf 110512261111943) (lf 3391797) (lf 9076689904751377694788) (lf 110512261111943)) (node (lf 1433647) (lf 1144024264971190339) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 9371765740242601426990) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621353597059760168) (lf 6789068426640514777096) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 83418980840616371656237074) (lf 3539291) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 6936804533563976614036) (lf 105564391079976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 1130494775330652172) (lf 14430150867) (lf 14430150867)) (node (lf 2105581) (lf 8781695088973470040072) (lf 2105581) (lf 2105581))) (node (node (lf 990895282651873428) (lf 13087604776) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516123) (lf 123159530176596) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 891797948437413910) (lf 1810643) (lf 1810643)) (node (lf 2023609) (lf 9002758786880050085908) (lf 2023609) (lf 2023609)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 8781587017975575740452) (lf 1409392645)) (node (lf 12416524455) (lf 1134993975838007326) (lf 12416524455) (lf 12416524455)) (node (lf 97926681115941660810297348) (lf 7527091324072197799966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1130533262130511942) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3350935) (lf 8707908146763358076998) (lf 1155085)) (node (lf 131403384938639) (lf 1144052852273938499) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 9371909865326282195008) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 8707538817509052563464) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830433718291) (lf 3342697) (lf 47830433718291) (lf 47830433718291)) (node (lf 93696104730989123407855638) (lf 123156845821996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308434414017740820) (lf 738668406630473742) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 68727329415253) (lf 9445471633052583362572) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 6509813789) (lf 13087801408) (lf 6509813789) (lf 6509813789)) (node (lf 2056371) (lf 900806791724777496) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 1130511269615927332) (lf 6510321741) (lf 6510321741)) (node (lf 2056435) (lf 8707800032884510294036) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7231862348606289805445) (lf 3408153) (lf 9445615762534310641702) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 1144021519011135528) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 7822230227550390878248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 1071984265065775208) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828892453707908) (lf 3424585) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308936883) (lf 17046683672) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132676) (lf 698136016694919176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 7674593206973476683784) (lf 15906726093) (lf 15906726093))) (node (node (lf 819742003734659206) (lf 3252619) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 112162266251316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641372183) (lf 1071941932995690510) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 9445408583757311688718) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351717) (lf 16913031292) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 900819985864507416) (lf 12953559197) (lf 12953559197)) (node (lf 16980353229) (lf 1153059504323035172) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 7674593214670058078230) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134610055) (lf 3211559) (lf 9002893914660080746552) (lf 10134610055)) (node (lf 11068532865973856059404) (lf 900827140743299136) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13490512069) (lf 9371846801737359360040) (lf 13490512069) (lf 13490512069)) (node (lf 7986798663) (lf 1153052356893474926) (lf 7986798663) (lf 7986798663))) (node (node (lf 1543675923) (lf 3375445) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 94568603549726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920481182422974478) (lf 1130512367248523272) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 17114718439) (lf 9002893888271801679880) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330428896601853558792) (lf 3408255) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11511056563710483300376) (lf 116561118134336) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 15101255893) (lf 1130517865612050452) (lf 15101255893) (lf 15101255893)) (node (lf 17114783959) (lf 7231799298206673846292) (lf 17114783959) (lf 17114783959))) (node (node (lf 30239724216359) (lf 112163272884248) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 1135030259721961496) (lf 12953575607) (lf 12953575607)) (node (lf 17114587351) (lf 882806692436803640) (lf 17114587351) (lf 17114587351)) (node (lf 70927023611969) (lf 8707800033984021921814) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1597575) (lf 17248821441) (lf 7305793448880598712356) (lf 1597575)) (node (lf 31338833174565) (lf 963856087936163868) (lf 31338833174565) (lf 31338833174565)) (node (lf 614467) (lf 7896161312436369653788) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1130531062973005892) (lf 1892581) (lf 1892581))) (node (node (lf 900812293645844612) (lf 3408183) (lf 9002947964452679057476) (lf 900812293645844612)) (node (lf 11142112669538808283150) (lf 963882476215304259) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 614411) (lf 9371846808334429126708) (lf 614411) (lf 614411)) (node (lf 1621353596925313064) (lf 8559955857719852957704) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 117108525670547) (lf 3473761) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 117659019165736) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 1130512367516958732) (lf 16309182611) (lf 16309182611)) (node (lf 2105553) (lf 8781713103371979554824) (lf 2105553) (lf 2105553))) (node (node (lf 2080563215) (lf 11677319203) (lf 2080563215) (lf 2080563215)) (node (lf 94905178124558540946620442) (lf 138552827412566) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 1130531059885998102) (lf 1827027) (lf 1827027)) (node (lf 16443580601) (lf 7674674278363839266836) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 8707908128071660404772) (lf 4630683653)) (node (lf 128105521160359) (lf 900812295390167080) (lf 128105521160359) (lf 128105521160359)) (node (lf 7822338331541218279556) (lf 9371810767442782191646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1130538759688732742) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 3547567) (lf 8707908152260916215888) (lf 9887797121270128132100)) (node (lf 12953444521) (lf 11274616856) (lf 12953444521) (lf 12953444521)) (node (lf 100344237589254090412032012) (lf 9371900864724097204300) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 6789140484234552836104) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650327059) (lf 3162479) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107957911) (lf 100067235512366) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 1130494775464869902) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101522781798484) (lf 8781397853597086302220) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 4362313753) (lf 13690830915) (lf 4362313753) (lf 4362313753)) (node (lf 9224227824150015983770) (lf 864783491727163416) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 936838892849070116) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366109) (lf 9076861015148939018260) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 8560226090190170095654) (lf 2617319431)) (node (lf 15772000427) (lf 864786790463569966) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 7896026211044618059816) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1153059508886437992) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154239499) (lf 3440973) (lf 3154239499) (lf 3154239499)) (node (lf 8929043885775664726162) (lf 95667980976156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854107422429315212) (lf 698140414741495816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 9445480638052814864392) (lf 15906676909) (lf 15906676909))) (node (node (lf 963870386419851398) (lf 3449251) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35737953558581) (lf 138550545711156) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672278) (lf 1153059502846640142) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975260759) (lf 7305649321597894688782) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274414891845003001860) (lf 89620666875928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091061) (lf 918839882200645656) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 891803996086911014) (lf 6510338135) (lf 6510338135)) (node (lf 115457138711704186634747998) (lf 8781478923887937257494) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13355901063) (lf 3375405) (lf 8560181064089500958776) (lf 13355901063)) (node (lf 11611234445) (lf 963875879145463872) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035271) (lf 9298077839840896450600) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 1153059509825962102) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 105563719991326) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712209) (lf 1130531058946473992) (lf 1712209) (lf 1712209)) (node (lf 16040960233) (lf 8560181037701221892104) (lf 16040960233) (lf 16040960233))) (node (node (lf 221203) (lf 3539327) (lf 221203) (lf 221203)) (node (lf 106115288719529) (lf 139650862661696) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843415) (lf 1071941933398343700) (lf 1843415) (lf 1843415)) (node (lf 16577650871) (lf 8707538824106122330132) (lf 16577650871) (lf 16577650871))) (node (node (lf 88859811084653856798556166) (lf 117660831105048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 7084261378811794538524) (lf 12819292335) (lf 12819292335)) (node (lf 8657838161) (lf 936849887965347896) (lf 8657838161) (lf 8657838161)) (node (lf 17249067261) (lf 9076861016248450646038) (lf 17249067261) (lf 17249067261)))))) (node (node (node (node (node (lf 548871) (lf 17249067233) (lf 8707610890496253411364) (lf 548871)) (node (lf 127005875314855) (lf 711654507528044572) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325151) (lf 6641584557038233780252) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942032) (lf 1130533261190987832) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 40134926082057) (lf 3522861) (lf 9076843020541638803512) (lf 40134926082057)) (node (lf 11611185293) (lf 1144021520621748288) (lf 11611185293) (lf 11611185293)) (node (lf 14027399365) (lf 9371954888128416448552) (lf 14027399365) (lf 14027399365)) (node (lf 16040911015) (lf 6051171642093026263048) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 123155906297886) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027432137) (lf 1130537656016338952) (lf 14027432137) (lf 14027432137)) (node (lf 17248936145) (lf 8560226073697495678984) (lf 17248936145) (lf 17248936145))) (node (node (lf 1286173) (lf 10940022812) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 139651399532616) (lf 12416622761) (lf 12416622761)) (node (lf 123159665344712) (lf 738675561106538518) (lf 123159665344712) (lf 123159665344712)) (node (lf 17249001717) (lf 6125057704176870785044) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1597587) (lf 3219847) (lf 7674737337554715590692) (lf 1597587)) (node (lf 57727112241161) (lf 819741998096760862) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 7527028273677414498334) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1130538759554515012) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3211577) (lf 9445777908613570691140) (lf 1006739467)) (node (lf 11745452199) (lf 1008922871206674499) (lf 11745452199) (lf 11745452199)) (node (lf 1679437) (lf 7822284278442500816950) (lf 1679437) (lf 1679437)) (node (lf 1908965) (lf 9445399573259522048008) (lf 1908965) (lf 1908965))) (node (node (lf 810733704834072708) (lf 3309923) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772698647) (lf 98967589650476) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158293) (lf 1071941932861472780) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 5534689831825006821388) (lf 16577896691) (lf 16577896691))) (node (node (lf 855771350710796430) (lf 12080144436) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056381) (lf 711654505045000216) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 1130537656955863062) (lf 2056403) (lf 2056403)) (node (lf 1153056760913526968) (lf 9076680871163843870740) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 13221568645) (lf 3522835) (lf 9445795905419894161444) (lf 13221568645)) (node (lf 101716168319113) (lf 954855490918711336) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839069255) (lf 9298113863140357341214) (lf 5839069255) (lf 5839069255)) (node (lf 7852630117) (lf 1130533262801600592) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479093893) (lf 3293509) (lf 8781713156148537688168) (lf 112710479093893)) (node (lf 1581229) (lf 12885426200) (lf 1581229) (lf 1581229)) (node (lf 130305886871693) (lf 137998775836694) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 8707601867903835865096) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84023517546404981246148614) (lf 3195253) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 117659421818926) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443416725) (lf 1130512367651176462) (lf 16443416725) (lf 16443416725)) (node (lf 16980549875) (lf 8707800028486463782924) (lf 16980549875) (lf 16980549875))) (node (node (lf 319523) (lf 14362001475) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 1144006672784883736) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 1062939682415673380) (lf 15101305045) (lf 15101305045)) (node (lf 114852675792889672121417788) (lf 7305649325995941199894) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2617434119) (lf 3522847) (lf 9445777892120896274470) (lf 2617434119)) (node (lf 1417261) (lf 954862087988478004) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 9298023796645367906344) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1108015258624950299) (lf 1892455) (lf 1892455))) (node (node (lf 783713206178758790) (lf 3408207) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 29140480991253) (lf 112160655638556) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449747471) (lf 1130494775062216712) (lf 7449747471) (lf 7449747471)) (node (lf 8523735147) (lf 8707691939896383438856) (lf 8523735147) (lf 8523735147))) (node (node (lf 1677910025) (lf 3416479) (lf 1677910025) (lf 1677910025)) (node (lf 31339772715033) (lf 116560447045686) (lf 31339772715033) (lf 31339772715033)) (node (lf 14967038151) (lf 1130493676355878932) (lf 14967038151) (lf 14967038151)) (node (lf 13798732086116386390102) (lf 9076536752677232869390) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 125906229502117) (lf 98966985670680) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 954873077803057176) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 1130531060959739942) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099734106302) (lf 8560172038198548529174) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1138821) (lf 17249050849) (lf 7231952429390097743908) (lf 1138821)) (node (lf 127005875298439) (lf 900805692213452828) (lf 127005875298439) (lf 127005875298439)) (node (lf 11806492703664705601592) (lf 7084360458003596869660) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942183) (lf 1130538758749208632) (lf 942183) (lf 942183))) (node (node (lf 79791760605869319544422404) (lf 3506479) (lf 8560181070686570725444) (lf 79791760605869319544422404)) (node (lf 103915460010125) (lf 1135017068199903304) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490495625) (lf 9371864818334892130348) (lf 13490495625) (lf 13490495625)) (node (lf 9076870068535266164902) (lf 8559928836122088685576) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801155093) (lf 3440987) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 95668786282536) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 1130484879725854732) (lf 5839167571) (lf 5839167571)) (node (lf 15906709713) (lf 9076734907762302648328) (lf 15906709713) (lf 15906709713))) (node (node (lf 121506572181645) (lf 10603749406) (lf 121506572181645) (lf 121506572181645)) (node (lf 499739) (lf 138552156323916) (lf 499739) (lf 499739)) (node (lf 680011) (lf 1130494776001740822) (lf 680011) (lf 680011)) (node (lf 2105591) (lf 9002749779680795328532) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 9445624768634053771300) (lf 1409359877)) (node (lf 57728185999369) (lf 954849988058832926) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734412128261) (lf 7527082316872943042590) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 1044943975603830854) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3440955) (lf 9002947965552190685254) (lf 11476787339)) (node (lf 16040452263) (lf 1135024762163740739) (lf 16040452263) (lf 16040452263)) (node (lf 51132727140421) (lf 9298059838636526469184) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638012073) (lf 7305586267904576503816) (lf 15638012073) (lf 15638012073))) (node (node (lf 7822230220957683957892) (lf 3228009) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 112161729380396) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 1153059502712422412) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880243) (lf 7674584201973245181964) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140077751713934) (lf 13087719478) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056383) (lf 900805692213133336) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 1130494776941264932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1007731) (lf 9002902902068126203924) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11074183301) (lf 3277079) (lf 7305793449980110340134) (lf 11074183301)) (node (lf 15637881001) (lf 1135014319756378152) (lf 15637881001) (lf 15637881001)) (node (lf 963880284776317062) (lf 6715425583125804515368) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 1153059507275825232) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891447050372) (lf 3293511) (lf 9076897092324469669996) (lf 918828891447050372)) (node (lf 3691421747) (lf 14362001432) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 138005219033115) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845393964) (lf 6789149491433807593480) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 100615985488007) (lf 3342709) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 100067638165556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 1130531059349127182) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549845) (lf 5534689832924518449166) (lf 16980549845) (lf 16980549845))) (node (node (lf 1368227) (lf 15033983072) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 900818886352863256) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 1130537657895387172) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513900345000124) (lf 9445471638550141501462) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 7674728341350577111096) (lf 10134560903)) (node (lf 11068316684945203691532) (lf 1144013269854871604) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12101532526851584983048) (lf 7896107275837910876200) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7047274535) (lf 1153059509154873452) (lf 7047274535) (lf 7047274535))) (node (node (lf 95668115988614) (lf 3244369) (lf 95668115988614) (lf 95668115988614)) (node (lf 64325255864341) (lf 138548935098396) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449665551) (lf 1130511267736879112) (lf 7449665551) (lf 7449665551)) (node (lf 13503584176538450182190) (lf 8560172030501967134728) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3825410069) (lf 3539325) (lf 3825410069) (lf 3825410069)) (node (lf 35737953443865) (lf 139650191573046) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116164759) (lf 891797948303196180) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880279) (lf 8707908115977032499214) (lf 16577880279) (lf 16577880279))) (node (node (lf 8412526037914533249156) (lf 109962102112280) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 1144026463994478616) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 1130537658029604902) (lf 15101321431) (lf 15101321431)) (node (lf 2105473) (lf 8560181045397803286550) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138823) (lf 141304224555201) (lf 8781478931584518651940) (lf 1138823)) (node (lf 8486322021408760414342) (lf 954852741669879836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620231151800) (lf 7822284264148849655836) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876611) (lf 1130512371275055172) (lf 876611) (lf 876611))) (node (node (lf 110512261111941) (lf 3424565) (lf 9445624786226239815748) (lf 110512261111941)) (node (lf 25841409253391) (lf 1144024269602144328) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012041) (lf 7896026217641687826484) (lf 15638012041) (lf 15638012041)) (node (lf 13282128667113555558440) (lf 7231790284410349322248) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 83418980840614172431630340) (lf 3318163) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 109962437656616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 1130504670935449612) (lf 16309199059) (lf 16309199059)) (node (lf 1941713) (lf 9003056017858387312648) (lf 1941713) (lf 1941713))) (node (node (lf 990895282651873420) (lf 11544059948) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 417835) (lf 138552693194836) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 1130512368188047382) (lf 1810635) (lf 1810635)) (node (lf 17248985321) (lf 9445480644649884631060) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2483134469) (lf 3211529) (lf 9002947946860493013028) (lf 2483134469)) (node (lf 11342766217) (lf 1135014319085289502) (lf 11342766217) (lf 11342766217)) (node (lf 117111747322053) (lf 7527136360068471586846) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 1071965573368102982) (lf 1990819) (lf 1990819))) (node (node (lf 42333143932939) (lf 3375425) (lf 9076843028238220197958) (lf 42333143932939)) (node (lf 8781505959233624260750) (lf 1144052856904466556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59929625468997) (lf 9298077857433082495048) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726091) (lf 9076473698983914684424) (lf 15906726091) (lf 15906726091))) (node (node (lf 30238650343447) (lf 3195245) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104703966975552176150) (lf 138550008840236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544308438262509764628) (lf 738675560569667598) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329415221) (lf 7305658327697637818380) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 4362330137) (lf 13423108168) (lf 4362330137) (lf 4362330137)) (node (lf 1400987) (lf 1008893184392282136) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 891802896575283236) (lf 8389402717) (lf 8389402717)) (node (lf 2056427) (lf 9076734914359372414996) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3490073) (lf 8560181054193896308774) (lf 1105927)) (node (lf 7181017131) (lf 900827139401121836) (lf 7181017131) (lf 7181017131)) (node (lf 1646665) (lf 9371756729744811786280) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1130534363923857512) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3457353) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 86871887822876) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 1130481580922486792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726061) (lf 8560036922513145774088) (lf 15906726061) (lf 15906726061))) (node (node (lf 963857191810515078) (lf 3277175) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653869361651826838) (lf 116560312827956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 1130534357884059662) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443416757) (lf 6125057700878335901710) (lf 16443416757) (lf 16443416757))) (node (node (lf 29140078370853) (lf 17046986878) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980123837) (lf 1135007169977434136) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 828753601303609382) (lf 14832738461) (lf 14832738461)) (node (lf 70927023792239) (lf 7231952421693516349462) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 11208351879) (lf 3260711) (lf 9076680890955053170744) (lf 11208351879)) (node (lf 90673421238057828838834188) (lf 918841539252813888) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147973) (lf 7822338313941447966760) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 1153059509289091182) (lf 7986798631) (lf 7986798631))) (node (node (lf 5570207763) (lf 3391829) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 95668115193886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879407054862) (lf 936833943771676680) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16040911023) (lf 9076680864566774104072) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 3441023) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 117660629778496) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430150857) (lf 1130531059751780372) (lf 14430150857) (lf 14430150857)) (node (lf 17114783927) (lf 7305586274501646270484) (lf 17114783927) (lf 17114783927))) (node (node (lf 56628540203047) (lf 116559171977240) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575599) (lf 1144052852273938456) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 1130511270958104632) (lf 14967038111) (lf 14967038111)) (node (lf 70926889394241) (lf 9076734915458884042774) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1204363) (lf 17248821441) (lf 7674728330355460833316) (lf 1204363)) (node (lf 22542605918217) (lf 963877533110681628) (lf 22542605918217) (lf 22542605918217)) (node (lf 680003) (lf 9371900838335818137628) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1062957274601717828) (lf 1925349) (lf 1925349))) (node (node (lf 900812293645844612) (lf 3424567) (lf 9076734940747651481668) (lf 900812293645844612)) (node (lf 11142328850567594852390) (lf 1008918473160097859) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15772262603) (lf 7822338320538517733428) (lf 15772262603) (lf 15772262603)) (node (lf 1908967) (lf 8707529810309797806088) (lf 1908967) (lf 1908967))) (node (node (lf 99516339626117) (lf 3490145) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 123156577386536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8929188018558074372242) (lf 1130517865075179532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153052362330144976) (lf 9076861008551869251592) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 86441664369572064459407374) (lf 11678277678) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564861) (lf 139652339056726) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 1062934734277804054) (lf 1827019) (lf 1827019)) (node (lf 2007225) (lf 8560117993903508357140) (lf 2007225) (lf 2007225)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 8781695104366632828964) (lf 4630814725)) (node (lf 128104447402121) (lf 900812289283219496) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 7896107270340352737310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1153059506604736582) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797121271134789636) (lf 3178821) (lf 9076843033735778336848) (lf 9887797121271134789636)) (node (lf 1433769) (lf 11543085080) (lf 1433769) (lf 1433769)) (node (lf 100344827939109294114947084) (lf 9371909871923351961676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 7231862342004387381256) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832446984211) (lf 3285391) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091751) (lf 105564793733166) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804037) (lf 828747553117241358) (lf 14832804037) (lf 14832804037)) (node (lf 13724936101522781798452) (lf 9445480640251838119948) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6509797401) (lf 13691805772) (lf 6509797401) (lf 6509797401)) (node (lf 4362575925) (lf 900812289282998296) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 936838890701586468) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366077) (lf 9445831925420820168724) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 8707800042780114944038) (lf 4764803079)) (node (lf 11745452171) (lf 918829986596020270) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 9371765736944066543656) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1071986464089030764) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154370575) (lf 3457357) (lf 3154370575) (lf 3154370575)) (node (lf 1482805) (lf 98966515908636) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 1130485978969063432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 7231952413996934955016) (lf 16980484301) (lf 16980484301))) (node (node (lf 7896026205551422750854) (lf 3187075) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813353) (lf 139650057355316) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038389123694614) (lf 698140415546802196) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975260727) (lf 7674584203072756809742) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99517413531813) (lf 85766403489816) (lf 99517413531813) (lf 99517413531813)) (node (lf 12684992669) (lf 954868679756480536) (lf 12684992669) (lf 12684992669)) (node (lf 794719) (lf 1130512369261789222) (lf 794719) (lf 794719)) (node (lf 115457138711704186634616894) (lf 9076626829067826954262) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13356032135) (lf 3391789) (lf 9076689898154307928120) (lf 13356032135)) (node (lf 15906218155) (lf 963877535526600768) (lf 15906218155) (lf 15906218155)) (node (lf 114912455614601) (lf 9371864816135868874792) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 7305541231908302716936) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 3359063) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 109961766567966) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 1062934733338279944) (lf 5436448841) (lf 5436448841)) (node (lf 1958125) (lf 8707754990291166740488) (lf 1958125) (lf 1958125))) (node (node (lf 1286299) (lf 3244417) (lf 1286299) (lf 1286299)) (node (lf 12953526455) (lf 112163608428616) (lf 12953526455) (lf 12953526455)) (node (lf 1761481) (lf 1130534358286712852) (lf 1761481) (lf 1761481)) (node (lf 135805995245751) (lf 8781325800401094754324) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88859811120682653817520134) (lf 138549404860440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 7526983236581629083676) (lf 12819292319) (lf 12819292319)) (node (lf 12987084341976450695248) (lf 1130517868027969592) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304359002305) (lf 6789149506826970382372) (lf 141304359002305) (lf 141304359002305)))))))
set_option maxRecDepth 524288 in
private def p35107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187c2b291bea46f461c4955235870e0b2a919c4ef206906b66e08dbd077a06b413e85f30bf2033c26987a3070e0e143e5903b2463321c58a522f851606348ed50e580fe4392916c41900d2116c2ab921fa43a487c0a3522b8cc2150c8c7497d884225f2914c05b028e000c0475227865e4802912c8b5126a1a52911c45708ea1a64321901ea44300c40168f2ea43f47e4466521d8cea155c224521ba3c2017c90cc933011e485e48b883aa42b01bc04f43578d1201cc229435586aa0ea41ab521380824732908c061033a05128bec1c522f948060e39200a41f071c194822503fe48368cd869aa4171bec40087e8a41315ac2295207802200340aa5205801a055a901c1c7044607f48ce808ea40319bc03381fea3ff108c22651fd838e03d40b2832703fe051c8fdc87723f324fc427431f80f21142092c1e1024a0c6e18f83a10635447e03f911ea3ef15a422651f58c361d9c492896112a5321e64387f70fea3222643cc850fe6321a8f9c5990b2610043f4415d8082026400b80ce82b3057400c8158a2b71ddc8ad51f18cd6190439086931256257c4a88768a3df073402581e8a3db0db41af836917a547ae07e8126a3d3007c06190e6a3cf204c30351e592d6220e4a08882a3c7064c07e90e6910f22f444351e18cda1a628efc2550545477633281f0a3b702a4065421987fe100c10c51d987fa0d3a8ebc0fd02ad438615187ad21c1475645a893483b7071401b826d03b5474e07e812ca3a302a407551cf8152039a8e6c0a9019d43f60c090fd0b5d46f60c085932379472e0e791c98d1608628e3c0eb04b602a414951c5866a470e4bb889f92ba227a8e0c4210cc2110c2e98549032946fe25285aea37b03ac0d6419782fe065a8ddc0a9019946e60c2817f0199145e28b8730a36f24b48dac961128d03a605480e8a367074412d8028a3632aec55c81b515a146be0c48aeca35b0ca40ff51ab803618ea8d4c421087e003c25251a7883601ac224494b927e252a8d2c2d10779468e0288128a343073c343863aa0af415c77e806b1dad415e02e805f20ad467e0ff919d81de20d22b2c1050aca147a435c08d10d6258441b519b81de24aa8cccad9036a2bca8cbc46b08be33d28cace0d05d636028c9c52f232325a447cc95d11f1463e210848f008e11028c6c63b0f6a1cb42d7518b87ce103a3e0c5b70f81462620c8432a30f257c4655185865231628c1c1c503b51f0e3d587c2a30301bc04d4f7382da059c0b98f729abf2aec0d98ac68f831eac3e04cdd959e2b140a08aba99b3357c66e816119b1357e0b681671abd1ca63da8728a2ff1064321846508651ca639485aea2fb0bac322803b03b945ee1b8887312be22928bcc0fd025103562fc84070fd50346068800f01a91e063d985f50f021fa28bbc3cd0d8e1f1a0d5c1810355218e2f88862a2eb16cc2ff51738f6217443a787d290c71ecc40587d187f61faa393c82d10c5091e2ea87d082631ec43e787d10e4e196c31d412b8256004409840a3839a0114331830b048e07ba050c0a3001a02828b8c06f014145be028843c904f002c4138824a2db1aec252516b815a130c067516580fa45928b4c7b30eda1fa42ce8730a2cf25c448c5165884615c43448454a2c710143f651618cae10ea11ec1cf068208f410b515f8c8a076a8aec1cf22b944de2119136a2bb08d41a08216a2b7100488951598ad2114a8abc1cf0d0208e410a51558cd21a6a8a9c76b0c1a1a628a8c2d106a1453e028812c914f4504453514d92be24aa8a5c0fd02b51fb63d987ec915324fc454513d884644f28a4c421039a014c01451478a2a16ba4a6c30106220ef2267c65d099e10ea424c961109124f64af893c905720ac4a64d559aae35542d75145a28224b28a1c66500a610fa8a0c96110d544fe1ae8bb8a27b15ac23d844ea27711f489cc67f225d44de2b5847b08a544d607f83bc81670614059513385560a9c1de51318846113a897c42308a14396211912e91d34394474512f8d1a1142896c1cf0431217e2e6885ea257048408e8028a2531a24893c42308a94496211868d08a9445e0bf911690832554420511582fe4452472c97311c9212e49f884a9273255449c48998b92135a419c833113125fe4aa897ea2471ec43e8512192c2230288fc68d042d447649c8955118523fe4b988fe905f20bc474487f92ce21fa88dc9651235241e4908906905b20b44815119920e2484450510b82fe442a88bc5d7222b0f540cb50d78bae435a885c5d92215444e3d987e6a2231a64887c8c112c224b2886c181030a03a2885c3e3032d442644b895d12d1441e1ac83b1056d44160638196a20707440e983bca20343b420750ff81ca06b287ec105035522564b38894a1f7109421385aea1f326e44db8028a1ef143c29950f58a1e1572879c07d08a143c616890ef84b20f641de50ed92ca22e2875c0df15fd43a656481bd15c9439e0cb819307b604b24bec6610881248e43480ef92be21ca076c0ed002e03ba45dc97d081e20cc45d489190662242411c8231246186a870d0e10fc143964a08978a1c70a8c870c979111b2504446488992e6222286fc0fd005143760c081ac92cb259c4b250db92f62196490886492e325cc4b850d987420d4286bc17f0192217e1ef8196906320c442f419582fe065286ac49f09a9434e35f83b70b5d) (ReplayFast.packedGroup 6 0x49be8098ec324de22d441e927582e60242910d221011949be155866d24dd472603d81cf069a4722925c2ad055e492a0d6c421055619b48f081ad0c7a49d4819529d8f1640da8a9c93512b6454a94dc83d10a248a2948c1cf25211156344842308a94a6603e844ea52f0aac03f923d200648fc81b529380ba4a4c0e7900288ab01fc22a52958b22240e481895d121d4a4e02e805b20063f24948c341223d4a2605685aea50f20f445a926f926a1a6a92cc64123c1495e3459256a3fb3e34017816d011d47563359222a06320f48ea869685570aac3d29030a1e721ec30d88b51251254622b912e890301f4240453b8a7616ba452d0f31f91184e211807d0ae2114a228c06723f90dce211845085570aac818867f0c26115c211837308a301cc228437392a2400c80982ab20623b0c937807d1f920c9c0b592872072088c02e809310e6257c45283730f424962943c791206149c6111805d0cee4a22937c2ab0c26115c89c903092a340c4155867f0846184c22b8950a4a3108c4a8c07f08a10aae15592511d86409c0368f5f12a240c2928c2ab00ae003400e90270c26115c818845d203e1e943c8879b0cae22ac2209013207240dc7c6831b0af205c4177923317a2400c2ab807b1f9148ce0b882ef0fcd24de4b08936855740c43d282aa92a31c1491942aba026409c309845720621e443d0879b05563b0c12892611f1a4a1c80f879b206e0bbc8138791207219d4928900306521e4481c879b206e1c84931894512be2544938926ea50f011c04f52638c9a14b43a142aba06e40e480986132062017c22e901f11563e3418d817105de1f9c15590028fcf088c194917b01250aae81d9039206237049229157206a0aac3eb87e716bd21164af8844a4c3010c04f48ab8cae22aa4a7c87b0e8622d44a7524980d6498a8cfc80712b317c430348ab8a8a4922358c97311560e72309d0310d62184c3d2807d00e601fc8018ec32026015c7e4884d0ce649ba426c223233d209619789588e0349848c7901e8c2740c435887a50c25036e01780f501b6022a309c61300de01c480190131f920c9c24b8791250d184e8138ec320261c04809841b00ae3f243c8879b207240dc33a855706564874390895881b720d44af884d107a22d4468883712c2209420d8449028a184c06d800a8e0301ec80182230e01487e2ab832b243d4a3e1939246a507010c04d46b18d623b0c8189283251b108c33f848508a14a2e0e7911ea513024c390876b24be21ea943c355250b05a45ea52838d623b0c81887a50d56409c809841b0f221e6c81c90370e424a0c356809ea50700ac0238043203e3e3432682ef0a5a10d44158742a5033e34809903706360bbc5e7527f8842110293ec16f1f19498e92380930642498c81c527b8ba6064a93cc95f109949de19381fea4eb134c22144d1884201342684959919e25643b552618a8a151c930901e85530aa41de5273860e0bf41de52718f421e443cd903b207240dc3eb87210ed149be38290348127071c049526d8d661b32935c0f5028d120633f842309024822934c2ad22ad499e315862d0051499614a80eaa37f106c197921d248e46fc46744d189a610fa262c4d1098a16ba931c56d02b545660b9808e97d7108c33e848122b11ac68188beb0d6109fe154827f015e0992930c64d206d2fae5f5871120651db63b6863a97d7191c3cd90368d6340c4358871117d5497e45a895a924b2584492861a92b3245c4ac525d839e085a5f5cbeb24b920ae41588c6a49b257c4a84beba49a497c33f821b039e085c10a83fd0cfe108c8198dc109021e843cd87a508a640ec81b90130ad61eec7e4835302d60e843e68beaa4bf19fc211821b0f26404c1119003039e085c3be8454a49b409c926868124bb400c11187a52025493610d87a52026088c80181cf249a08524a3c9470e7d496e0b68f8ca4b3103481d51ad838e0174049c6772359024604880010125495e1a18216a4ab106401984348d631ac438890308e03017c38087910f4a023481c901310760ca448b8879248d4946813924d22ad492621092488d6340c492886b084c309841de5253838e19dc19781fea4a319fc927c42309021142358d03320621ac4813524da48a0ab4925d03509de3d7a924c0512491491e0e3867903fd08f6340823c8d63017c380808d107a22d44ad86b120061e4481c8675248e0c843d0879b207640dc39087690fae491481a52478d62400c34081cf248d1ac602f8701011a20ec48b8879107a22d4468841b038e19e43c89039243a07fc7e483210d611c060158033005e492a358d0390cf2071c20d8dc1106e20f441d8961116a245c49288d110f211240ff81fd0a9a1d8414a81590c361ac435990350cf61bec38084070bf21fa2925cf8d203e1514210865724931234220519f838e05ac193919f0121491e3568216a48b0abc8ab5243849a0282920c4070bf206aa912d22510f548fe19382ef22f6480291ec00d003a198491dc54308810a2e2a2812884fb0a2c13e83bca473003400c92358a8e0c3409651fb838e05a41938225028647ec0ff51bf922e21e28bcd039243a233c0c7c18f0d2518be2cf84d4835b18fc34c41a58d061e1431786fa831f245c49940c981fa1514096830d05fa45e40c6818f00ea005c2108dc11b7a06b420881a5080648d406484430c42)) (q (ReplayFast.packedGroup 6 0x1bc813844d206a213c7af5035819201bc761c2ad1b830264452c00f01d5213e0e7924b09de08543439034889b08dc0644307819248ac247928081b7404c7c69027019203d4427903901b6400c03883070899036e155822501b51136813868b0899213e20d921e889b073c94f4307a04e03247c690130436036c17ec2372005036e15591bf247e4a7481c40c985563b0c064821b045e404c06d805f2526409a06dcec30556032411790130436089c80180db25223f240b382ab1d86032411390030436073c06d807f0d1a08541579035045e404c2209039223e1e8c8ad903b0fae2b5206dc2ab204e3b0c06482272006073c11790130436036c9548fc881b73b0c0b382ab204e19b420d8ec308c6036c2a68449119a24fc42788cb12be20d4064822720060bf403b8f5f0116000c90842fd8556409c336841b1d86118c06d854d0892233449f884f0192089c80181cf04360bf4001844c85fb3b0c15590270cda106c23180db0a9a1124465895f106a022a06dc2ab1d86409c06482272006073c117901304364aa47618fc902ce0aac7e480db1f1a3b0c064822f2026229491c90370c82006481384630cda106c1139003043637046de91fb0a8a453c17e8307226645e48fec1cf06861a2c10951fb9d860aac7e4902708c61a4424c8be923f6155c81c48a59f923b0c0b388a4842f073c10b8215067644ca452cec305560324117901301b63e34813841b08c6086c1139003088240e490e88cd127e213c2ab81cf0d2236f44fe8be90932151402888a5042a084430e83210886051c0798029025247a62eb91e8914b409c1558ec30192089c925900281b7409c45280db23f640e206dc2ab1d860324113900300ee3d7c0b184630aae036a8fdc2ab1d8603241139003039e08bc809821b06861a2c9258212914b3b0c0b180f50556409c231841b0192089c80181cf045e404c10d8441207248742ab88cd127e213c226c14706424a9a220c1cf24ad032676182ab0192115c2348463203e409c210844100ae017402d90031f921a3490444419d860aac0648469203e1084231902708ae22948fd854500a2110431e861d0cc240dc226854d0ad215ac81c8fc90cd647f4907c7210ed6255c49f89310d2947ee76182ab019211a480f8463204e115c8fd856b08424a628fdcec31f1a00bc45282ab0192118c81384571f9203d40b191fb0a9a15a481c91fd028e213c49f88772402439480151fb85563b0c0648463204e11a480f8457241e40e4911807f200647ec913522385563b0c0648463204e115c234901f0842113a907c42123ef1a248fb51fb90e6257c41a8088914b3b0c15580c908d2407c2108463204e115c907854500a2110430e88a51d860aac0648469203e1084907854508ae01442208661206e18742319027202647ec2a6856920720cac9389251200547ee761901302d60aac0648469203e1084907854508ae0144220861d08c6409c229807900fe3d7c801866f08aa21cc4af8835033a022400191faa41f032422b8ec3055611a480f8463204e1084907856b2531483e8098ec31f1a05c406482ab08c6409c7e480f5241e15342b490390cd60cac0a3884f10a224fc45a893112b61dac3068694a41f032422b82ab1d86118c81390131f1a05c4234901f1f924a5c210869108a61a24346903906aa094c1958bba91ef259c47b520d8cde483a41dc917107602428a9c07d22491ca639485af020a147a5e1c66f241a115249ac2ad23a106b603f912481933b0c15580c9035a15342b4856b20723f245e1901323fa24d445a883d10a2454a8fec321065e400c11a928aa2a7059c9144bc3865605ac49a88b5253524d63359152835b032476181ad126a01749498235200524d60d680c91d860aac9378fc9126a2f0c81c866b23fa01f4155914b06420d0480181c724ee07fa5e1c935019249bc7e4807d035a3b0c1a2925b254124d6064926f1f9201f421182ab107a20ec5e188b5122e400c49a8879038e19bc0ff832102b6004434c92230c7a190432190372476407a952c52d2547106421a527790f622d449a86990c824ab2937cec324de059c950526f835a0aac41d891710f22f0c801922724431e5481c4bc3907a22d449a81ad0192108c15581cf00fe1a3411a8453223e0d0c5e141ada0264a8c06484231d860aac41e81ad116a015c02e805b00b224d48018fc91ebe1a34156845323922f0a0d6c0c908460aac41e883b116a245c49a8879035a01f491090390cd6024c91190030d1a114a910c2ab0d12184c91186690cde40d49529002a3ab071c0ff41ad9076245c43c883d116a24d4064842305563f2422a900300fe1a340d684531787475481c4455838e19bc93b41ad88aa032676182ab204e106c336805f0192153422488cf1196245c4af8933106a47843208643206e407c2a181ad244109fe35c827e8193409c9378ec300be0aac5e18fc92556400c95780c90642491c3cf887b206e22d449a9258819349bc0ac8ec300be4884046802b006600bc80f8f8d0192452a0d6c04d03594abe813926f055620f445a893524b24ab63cf9036a557409c9378bc31f92073c11a92a9868201ec953d24b04212f0e9539039204e49bc761805f237e155c801823502ce2f0a953d0270f2a49ba952c2af2391496e8a5925aa5473b0c0b992a181223b0a94fd24b0429) (ReplayFast.packedGroup 6 0x71c0fe41fb838e07ea45ec40321fd1f8e3d687e28fbf1eb43ef47dd8f5a1f723e2c7ab0f891f1e3d587c68fc31eb43f040fb917a03ea451c8bd1145219e45e886690c322f443048b1924222c2475c921123d238649088ea916b248447048579242215a41ec8b5107922b648b88ac9053245c41448cf922e233a46fc94111bd235e4a088d68e4b257439248d592ba235244bc95d112d22be4b388ae9043259c41048db92ce236a478c97311e1226e4b9889a921f24fc4ab48ef92aa23ba41fc961107d144e4af85128017257c005472592861c9230dc9290c352436493861a8b2324542c8490b921e1642479c9110b2123c648585909163244c2c848af921a1642289c8f10a2522b64798512873b22bc1ce484791620e72410c8ad073903ee42380fa8017208400548299052002a8a1c17f24f544f634291fea26f01ac923435788460d5a18fc423063d08660e782188c9707348ee45178f6a145a0edc64b03b515962138564a04f10948b642478f62091a809c22b22f9400e210916e8fa31ecc3e84f8d80fa44f2267c421099d3d7e21091609e5f01ec8ae4dbd80fa44da42fc17f10bd041e0c181068e631ed4398426583a209923f2c7b30fc91fa63d987e88fd71ecc3f54215839e0852109c1cf0425129621284a4832305fc0c8419382fe064a0ccc17f033107c60e681f083df07340f741eb839a07aa0f6c1cd03d908460e78210887b108421e44438842110a35fc7b70d7d1f3e3d887ce8f9b1ec43e647cb8f621f2a229c42308a50b760e982dc8a3f109c28f41e9839a07a20d4c181035106be0c081ae834f06040d347d38f621f4a21fc421087d10ee210843a8c271a24309423d80f608f213fc1d104fd1e0603b9268889f10043c040d58f66035217ec42122850196032806b1ead0aae266843e81b70ec41d583508193036c06482ab05fa086c2bf917081b7113c81380db00d6400c06482ab00de0bf410d80651ebe36f404c800f0022010c020815b02ae3e3479783410696404c0b78189055a46f40c98ab8a29b00a4315821485fb46fc17e857f229946fe17e80c922e20aaa17ec0c9089e409c06d806b05f94536227902701b601ac80180c9055601bc04c80110086056c7c68341202605bc55e444fa29a108c06482ab00de15ac227514d890603220ffc66f038e213c0ff4fc980e2073c11b82ad04290aae8a680c9055601c47e48069223e409a8a6c0c9055601c406d911f8d1a232e241912e85573f2480188cb055543c61268098916716441ce88b3122540ee211854d089d232e03380c901b6120c92142ab9f92400c80983270556089433788cb20734894900503780e6407e342912e918f19ac427922690a3120c412c4230ad20d5a11dc66d10a245348f040db8192036c11d84572485134632e84d08477036c1559027019220947c6823b1f920934904901f0f3e231c81b482581b60324021824d04763f2403780fd247508ee06d823b104a409a4a3c3fd21e1036e06d90132072115c93e80c92026492c4a350398476404c06d9027244649f211dc2ab204e032480180710476115c22d901f0192011c04d48b3924222ca11dd0030476032490f8f8ca06701c48fd494782d23f2211dd0030556409c33689470476233c48b89330556232c349423b819221ec81c823b00e20aac813866d0836112490e854d1f920d0488f494781b605bc80948cb81920aac3208643206e48ac80f487b80e208ec2204873916a21ea22ac22508a921460e3841b10e6232c0ff844906421c062a6815a81b7036c81380c9237e115c155845b203e15148c7865d24963f24819922b206e1c0433692492006495c80987a30f2a40ec81c87bb0aae0cbc39088510ed603cc4a9914f12c20b7c4a35257855619b48df845701924924801924b1f921c04112922508a9492e0219180a493032491fc0430899488625084daa37f032402192212006488c80988251f9201bc07e91bf247748542bf858322960dec09652238e020324155866d044a1a64495895f10e611547e4806f01fa4922910c0c9243f01c402191fb846e0262380c0c9055618f43218700a2c71c5414940db81920aac81391fb08b6407c915903701b6458c8018f8d0cda487c9048fc901ea4884428c7210aae0cbc428521fa37e036a8fdc0db22c6400c81391fb1f922096155866d08361e543cf9039206e1c842ab8825243947ee8138f8d01b646fc8fd90370192482480f88c705554826023848f2429231e320866d086b106c01e852d086a063e0c788c6a3f71e7c06d51bf849a03228bcc15b003e03aa8b1c0c901b608ec03890270556458c22b845b013e011c80f516381b6409c064823b00e2110481c82ab0cda106c8bc8fc922c648728bcc0c9047601c4155866d08360d0488f854d0892458e467891712661e7c81b86410d25447e064815b002202626dfc5f522c5240e05880ea81b7240c06d4dbb844a48fa428c1470ed6497c42849039f1a404c06482ab204e116c80f922b206e011c22b89032006089491f91811f91240e15580c9204e116c80f804708ae11360388307846e027a06dd0131f1a0aac813866d1b7e36ec06d8307203e190c2269003044a40d4460d1e1086700f420d892d125625844af88c1119610cc21a84490a5614942f1849b0b22240c2ae5035844a024c427d19b0d31113606480db1f92))) (q (q (ReplayFast.packedGroup 6 0x19e403580ef24ca07f215ac2b521a52f9690f869c8a830ffc1a9453b8a8214ea0a1c0f502ca050a35cc6431a69027e2c1812c80c3027c6198f5d00c203247e58f6285070a0c055c6b9015523be441884688ab03f48a743798d160852083c107005104d635e80ab8156099204fc0c900c208dc03890e7186640b2032c4b122fd01860308497013d0186030809f019230cc09a8f571ec23d749498065091e3d6c22b8643031e1a747918693125603bc8c38449118e01bc7a984550aae2f947ac41359866018404f80c9091e4004272929308ae40a480e8d3920223f1422b8fc7033a190c7b292231f9a04d41bc8f2d0d2624bc4778505094e12c40ae828d20550de620c8063038e0de27e6c58517353d969118f649f8b40748148643252601bc4638d351e5934e632182250d3224b449591211a721a7403788c71f993d9e2e587ca9ecb2b449348aba9ea318fc3494d3980c603bc22a8fc49a6b063c34e433d867a056a612c06708a92f0e4968692918f010404c48c187ee105a06ec643118d018604f86af00c102561c0815880c3027c06480611ec213948148f61012a3092030c0dd049a086c04f845700c23d5c7ac8067064e07fc32086431eca48ac7ad406181ba027c0648061200202547b3406191820184126900f0c86025410d8457118e4064272912920210186030821b08ae2f0a460c24d0436115c23c920300c22f0a06ec24d013e025410d845701ba34e469a8f531eae3d847ac866f09063d74032848f1eb6190c4a181ff0642056c07e88c11ea13f06890892d0c11037604f80c901ba3f14126809508ae11e48948fc081bb027c04a8457019230cc81c92470192400494980630436032406e815b064240fc8ea40dd80c6086c06480f301fa40fc06e81fca2c3101c7c5c5f921b9037603181c70192139410d901d1f161064321803d0d3224b406e8826a07f03bc49584e523f6407281cc48f013d408619081fea013172426a4f6789ce449c342900898df24ac8f04c3f92661822619c483013d309627391270d0a40fa5f4c64303fd2f46190815a86f3029c01c8378813f028411b809e927f190434c469d807245da04fcbd122c2027a183c64d254504960928c3f026e32a2092c13b027230ca04fcbd11eae3d8433781251ea6019c18380c9013e3d7449f869d044a3d645f481611ea2498491c8f650c821e543498f671256461c48f4be997d2155c5f2c7951ecd24fe7a98f57013e3d741268f5902d219bc033824d1eb2115410d80ef12564a3c7a8804323f61a5c7ad863d06af151493f409f80ce01cc1ab8f67241a3d64126893f24c2027c7918f51008e3d6c0b0818909662ebc9378be497a33094050469d8d3a49dc5e84c25a4ae0c1c09280c9049a4a025e8cbbf18de04e4612469d977e31bc09d8c58860f0324183869d1eae01c44b3921d237e011c11f469d824a0c1c7a980c90d3a1e9418380c9024a3d4c34e9249243a22ac7a8922b1eca3d747ac831b02ca0bbc2238bd08d3b46fc7b0917d00e60d5c337804724563d9c04f8f65065e086c3209038860f1a740388967060e0324038924520590c1e34e807112ce03248108047060d47761cf83588d3b1a748ee500189ca40028eed1dd01414a5e2cf8606a44717f481751dda4ae0324911824d23b94a4e33786792051488e800845f20094776064925723ba0494911832723ba488c0b4819d158a49dc55d528f8cf201a411284551b7603bc7b2892b245647ec7ad528189ca3f1c8089001033a0c9c57f927716c549f61ea8194a4f70fe40d3527787fe069a938c2d3020d49be2eb81929f9b1394796437986f245da7e5c23700e2439a7e2c4e51f8d3f0e47788c29f833f2c7e18fc51f9a3f043218063128545869248f5d22c2032234ec0c924921c1481646098d3a182434d52698be606a292fc92b0d2540b627384e52059496e2a4897ca4af01cc898524980e6258211fc23f0139491e2729028a477128405952339b6e36e42d752239f96117c7e3510787fa441a878c4b32311049609280c900de2584878521d9eba11647ad4125824a45c21bcc00b117d04968c08041008e00ac03780c90436487491181251ec23d747918f5b0cda487c8bb4125a44603240379181008e0104008815b243a010c272802b20523cb480e8f8b014e12cc8bb8ac91186210405d810b021a2d4c5c083790eae0492911c06f2261487e88791faa43b44c4810d0212052119480e521ba3f6190c01e892d22424a8a901c4e5202140be3d1902ea3f7190c34b51e38d0a114a8eed01508be40428dfcf6108be3d728becf6108ca3d6a8bbc4b322fd408622f8459204145be35487910f3645b6398863aa2c31c147b150f18e0a43c28afc3ff22bb17cc86e510586421e1287fc5cd032543c68788f6389ca138c7b150f19eba139c81650e7855e434e3438214a06b190c8f049738c7e1a524b3c68d08a5258633f845281b303644134729a1f61ca210bc235042d257e02e920292bb118c90d495782fe478a4aac17f21cd250e33790348fcf01743f349418f6e434a155c421055524fe02090f0925301b48784927865249c2490c05d2465247e20d921c922f01ac9474915838a457a489c7ab22ed24462eb91048f931eac3e441dd838a07720c5c179031510c620c8430833f05ec0cf4201838e08020fcc1c703f1112620d844883fb) (ReplayFast.packedGroup 6 0x40fc7b8928f2522023c41a80ef24263ff494dc07523a14a4624a81731e3d4a3e24a8f1f052a05cc4af52478f4a085c9235285864e3162923d08b092a3c7c0b98abca07f19cc02e829b011a46740fe4ec389c6433210bd0cd1d86085c864800d092a3c7c81f928ea48b11f418f503f8f023dc4277903f2175085e015800d001e125478f8227045a41a48228053009e42a47de8217217613bc7b882ad01d5085e32184951e3e11a41169045045e422c1139069043639b4734928525221a347b88ffd042e01640b18285060a022c0f588370cc644847a9d2a5219d3b0e10d90cd092a3c7c7368e691ea63d2c9229247208a3b0c8648227045e118c834908b253e42ea761d247208a086c24a8f1f1cda39a43d2908b044641a4761807f0e3642ec23090c2a48f125478f822d04524a348645245892a3c7c923924521924a6c822821f045241a4845823d02ce3ff294dc21b092a3c7c7368e690cb207bc9498ffd251e01ec7615293892a3c7c0b5816321160c247de5245892a3c7c10d8e6d1cd2089c117822d20d2422c8229245253a085c30e81ef03da0bec13d9133077a0cfc1085247892a3c7c016821b1cda39a492390bb25263dc402c808b106e20fc94d90c9044e08bc11690692116411494fc07f0d1a085c94ec285060a07a294dc4951e3e029c94d9045043e41a403f903f89ce40fa94dc4951e3e00b410d865903da099c05e84a7253242a42598f62a53311dc21f5293892a3c7c94290c90f024a3e8348223251b1e94845528580f2086c24a8f1f044e41a415692818d1a0852923c21b092a3c7c7368e6909c6430c2778f710e364324113822f045a41a4845904500ee0ab4108821506760cfc30e81ef03da0c1413d83bc9ea7125478f9247208a087c834822d219208a47a9908aa4ef139c8614f539ea60e7c24a8f1f0f023dc411e8ffd034e059c0ce8aba9ea71e0434090cd1cda39a47a98216a4cb12540b38f1e9ea73dc403f8f52a48f086c24a8f1f24ee422c9239069044e499293bc21b092a3c7c1179265a1920a1c8945247843639b4734828ea48b01fc03b90bb247313bc7b8428f851e0a1c0f691ef0c3a187c17d82172266005c1098265067e0ef2147c305051d488e22f8696a43f44448c4521d807a0bac0ee521380ce0c9c8ea52038ad6495a8dfc8f9121545f633181eea1a700fc22d90d303b945de16883fd06a544ee30e912ea25319640f650d3a28224b48f0503fa276430a147c28f03d140e626690c29d871a0432c925d042a07bc4a381ec98df19940f744959d8641a47e590cd092a3dc46378f528917011c245809ca06719940f64c6f9d8641a411b8c6f08fe0282637c4951ee2430c7618c6ea05b0a1c0f6502b80de0262761c4951ee23b0c24184931a7334e485d501d808a07a27e6c25101413d8e38d90c29ea713bc85d4ec381423b0c7de821b04a2093412190c92116411433786451f993b0e76190bb00e6120c9414ec3808640cc8348ec325060284921806f04360944121908b06aa3ff48649045122e191443a91411ea6117c22d90c32152496c2a290cf087a0bb426681dd006e3d2a7a9c32725093b0e24990c3092a13947b84d3989ca430a69ac073251931be8348fcb09ce433224acc6f043601b404c8d3920d234d4637806d001e011482282212192121424a90bb2186138c07582b1219934e6637821b00da3b0a69acc6f04360282637c06d1ea6094411b824d219241a48458d351ec642a46378d3908ca116c86190bb25063ef48988f8d0a9a3d962288ffc9a733d8c8548f530486411412890c91a723d2c12682371ec931be7b190a91ea6115c04b8c6e9ec73d4c121904504a243243228d35049a422c11b906900da407422b847921763d8c03581ff12560c9c6198ffd003e08ea80ec047201f01b404d4fcda026450449686949ea701b47a990a9008e123c04e4f539f9a028422b8483092e124c85d90c9218619b47a95001909621ba7e6c06d013a115c6374fc784a2125c04e4d358cce19bc7e4906898df01b404c809b04a208dc86490691a7231bc3378f4b003e3d8c496892b224230cc34e90bb08fe430a637cd391e9608dc834866f18de430c34e9121125a3d8a637cd391e9608dc1219045006e1914834806d013611fc85d806b18de34d411d8ffc97d30c9c5f44f65806e1914834866f21162f948fd90c3125a24ac89091412546404c0ee85211f7a0b7c0218f651f8b007c0964f65808601b461990bb08fe026a69cc04101523d948618fc71a7208dc1219069208a19bc7e690a908ca3f127e6c06d1f9a115c04d4fcd8c8a19bc0368697125630cc85d8479013534e6020806d013a34e424790a89a733f34822806d0082027422b8fc71eca430c69c8fc520d2199c7e44fcd80da010404e84571f8e3d9486180a9050e033c0f6861d08723f248548d3920d13f1e020806d1f8d3d96020806d1eca3f1e10d80989ecb01b40208f6501353f1601f86450d2e24b489091412312460c253826724253d96054806d08ae11fc24590bb215231bc619893520d131be3218c6e9ec7090c8228f5d8c8a1a6269cc66f1ea634e4054809d23f624ac619848321753d6e15891d09ea7010469ccbe51e95137e337822703f9136626c859709bd2f460778c33226e007c5e84d358cf201ac0e3841b01de461c61991370892029409f800a9867)) (q (ReplayFast.packedGroup 6 0x5c44ae5031805a40c2928c66500a6110a818d03101190cfe336846300621914219433b8c3e09941de428f81d21a1c24a8f1f1cda39a4157828f043608541098017001a1c14864822f045a422c822833f06764a741de827b24731af4132428f81d20a3c866c70521910a3e07486871ee2125478f90cd051e115c231925121750a3e24a8f1f00b2085c7a5828f208a00c4046428f81d20abc34384951e3e39b47348231050e012c10a81ed051e01ec332908b1ffa42a40b5922f8066023a866c0e9055e1a1c7b890cd208a08c410a807f235342ec27291538e16430a866c0e90d0e19147b190bb00fe2544818d217187d3d8e90b8933092a3c7c23191e08d3740c410bc02d00b202320a2c0fd061204b2074d1530d363ff40a280e91e9643347b190c90cd2085c24a8f1f2352015c02e805f20d242ec91790c317ca42a42b5847512cd48be3468dbca353051424a8f1f01d23d2c016821701191a6e0a284951e3e03a47a5802d042e016c34d9153828a43347b190c90cd2085c94348d184820c2c0f748cf80a649fa34dc167011d159e49984eda42e0232264c02d0cd210ce818808c828b3d8c86485671ffa0514822864509d9051624a8f1f0ace3ff402d80e91e96115c7b190c908d6430c23190bb08d242a401682171cda39a433282fd00a61304264927f028a15147de8163011244c441a80ef0865159e7b190c9092a3c7c23590c308c63e3485d44ed81d23d2c24a8f1f005a085c02d84ed0a7f059c04444ed892a3c7c7b190c908d242a423190bb08d6430c22b80e91e9600b410b8e6d1cd220dc41a914101de077421984ed0a7e0514260912f0c3a189c8d4453f899214fc21d90030cc23ef417890ce88673d8c86490cd092a3c7c03f8079086513b624a8f1f1ec6432423190bb08ae44c2219d06922223dc20a2c5670ac216ba074cf632192085c24a8f1f01d2115c235846308d2430c85d90a9009a133427682fd087a18f430e8661208a14842a28dbd219e00c47de8ffd05e2058c07a8117822e0772074cf63219203a48228645219a19a410b843320620512219c4332176125478f805b00ba3ff4834856b22a5051634d8217092a023478f40e98d36085c24a8f1f01d23dc402c808d01d23dc421990bb219a3d8c8648669042e485c49991fb0d2e42a431e84ed24ed03a64678fbd0096073434d84332176108c7b190c9042e125478f80a900f200a407980e9033646ec917808f106a03bc93c88d10a9a05340a28ffca45f125478f805b00ba3ff4834814d224946ee24a816d1e3d233e21990bb119e0aa47b848d180f2125478f80eb224e0a5434688d08553012c21181cd00f202a401480ff1cda39a407480eb080648bc15448cf892a3c7c02c869b042e023424a8f1f00b2012c7b190c9219a20d490b80ef1266233c83491118536137a34dc4332176125478f8033215200c4822866509da430c0008f63219243342738f71015201e407582950d3624ac07784df055a41a234dd0cd1ec6432433482170d3513b623982aa8867125478f805f219a3d8c8648669042e399c73584ed0056013402490a91f7a190c34b8933242e10cc761c163011d234626f906889db43342769238919f43347b190c90cd2085c143823103da18f434c44ed892a3c7c76190c3256a433424a8f1f00be3d8c8648669119e13b427484491d86430c05a82171cce39ac4688fbd02da023c41b912122824ab485484cd2376473413383df122a065482285d30cca110a468d0cd1ec6432433484951e3e017c467844909da13a476190c3016a085c7338e6b11a24adc854864322224ab295bc48724b54ab632192ac91a3433424a8f1f00be3d8c8648669119e13b427484491d863d8c86490cf0c82430c05a8e671cd623444969121255a42a42668487246b151480148d19ec643248678641219a19a410b8698919f3b0c86184951e3e017c8668f63219219a410b88d1119e20f449992b7011e05cc0b3816d21163ff47de80fd246a24fc86752b7892a3c7c95ac0310066411485492b38cca121c15552b184824a4484544898cae122415552af80a2496a155c04d05554ab695191890b76143c955c4bf254f237c479529fa1e242a2947c2490cb2491e18481ee9ecb0bb49554f63842e433424a8f1f20024a3c7a5802d248e09141278239208a422c83486731ec6115c7b28f71053607f443c9217011213bc0b590bb1ffa491603e91389ecb115c24a8f1f253e42ec03c8961248a15348618467215222ac2408f651f794a7e22b84951e3e00b4800845d2152195c4558fbd05d605c40448837106a450407781dd03fa484c32782951ffa433c03a8543114a49fa7b1d29f1ec5491633f9244a53f4334923823920d2091482284951e3e4a3c7a5802d042e4a9c81f84e3253d4aae32781dca5530bac62852a788ae125478f928f1e9600b48008217219a023441b912121e24a9c85450f18ca243c2953c47709c642ea952c49f0d7d4a861688352a53f42ec7b8867f063d4a3e38d928e914f229c1b85001892a3c7c02e805920d21e047b84117a002045a947c217219a125478f90c3248e09141278239208a422c83480310ce64a3c22b846708c242a485d804d0cae22ac93f84811f7a14847fe817101ea0bac9098117109621da947d0cd248e08e48348673092a3c7c02e8245208a00c4127908b042e) (q (ReplayFast.packedGroup 6 0xa0424a8f1f056a41a402e828f02264114018808d106e4484180847d08ee4a7c86146bd81d20ac40a1454f9042222c151449da42e24cc8f04307a17603a418390cc862317c43f443078286044c82280e9056a41a424a8f1f00ba0a3c19f4281828603a424a8f1f08ae0c0485d846305024322180c079203d0a0607484951e3e1184960411381d2125478f849d0226115c80f90bb08c6118496090c882271274074811321761a1480f815f8afe449a089c113050246a2089c4951e3e057c7de802f0502432432c80e902860ad48348679093a01741478e6d1cd2422c7b88171011e257c41b829510920c0400f801101e6040c07881ef03da068416f83d902250c060748143056a41a433c84951e3e01740af8fbd005e0a3c8458171011e20d48c384490a9a03bc89b83211ee212740ad41a38a5a0c1a0afc28121921964074867b093a125478f8143056a41a402e828f009e4a3c0f7908b1ee20bfc18780fd02be20d49488d39011d057e07e80e902860ad48348679092a3c7c02e828f1cda39a40779187226e07f42248321052a15340af81a103460ef435e920a8503125478f828f0a9e0a041808fbd009e4ad418490cf03de19048a943018502153c0748143056a41a433c84951e3e0174147802f011e20dc41a80ef03fa0a54180830b219e19044ae4301892a3c7c01791211ea612740a188a503dd0a062a780e902860ad48348679093a125478f805d051e39b4734908b1ee245ec7de802f011e257c41b8835242e0a54890884901de461c4998f53226e1124190854d127e433c8dd86432152014c0f781ed05be0c041888281003e25340d0815e8503125478f802f028639b473480f1229206840798113877a044c14081891e9546ee14784951e3e153c7b8917b1f7a00bc4ae494d801e02bc4a681eea2f712741478143092a3c7c95a80fd219e19044ae8d39806600b48548f4b015245222a7c4951e3e153c0b9908a8a9f125478f854f061205b47de454fa4ca3ff42a791bb1f79153e24e84951e3e03a40a182b520d20174147804f01fa07bc31e823a893b125478f814300ea3ff40b3814300ea01e485d84951e3e34e486484631ee203a415a9069093a430c2a784951e3e050c03c90bb1a724324006828f03de18f48a9c66521521556019895c8a9f125478f84630cf20174147830906163ef4867802f0c82023c90b89332445127624a8f1f028601e485d8d392192118c07482b520d219e420d80751ffa017414780d70dca399c73584fd22a621e489b8091106e20d48c384490aaa153c09f849d2152121c58b449da24201740e380330c86209c9519189093a16ec27b88f3905e23ca8a9c28f092a3c7c90b808f006600b485492b31e953dc60748143056a41a433c8ffd092a3c7c02e884d211534e60748143056a41a403c90bb00ea3ff4006828f0cb207bc16f92930f4a422c48b832722f50a3e0a180e904360ad41479068856b01dc15a428f81d2125478f82272199050e24a8f1f051e41a49088143043e454c0279044829319bc34c41438292125478f8f7100b2050c8548033011a485c499925b1a7247ec8644d398f4a34e292dcd39051e41a433791a98f4a432269cd08b092a3c7c147906902e634e48d48ffd064e2b128d4cf7101d246a469c9211207303f403e856b02b534e624a8f1f02923dc402c8143215200cc046883501de0a3c83480e90642475433790cc8a7f15348ff4299864e0674610414981d2125478f8143215211a4864867b08ba42ec22b91ff0a9a12047fe828f20d23dc402c8299106a49e40b3819d02920c9c9464299828642a424a8f1f08ba42ec23490c909023ff40198f7100b214fa0a1d211051e41a424a8f1f1ee201647338e6b00a2050c7a59153115615148648d39208a00c414b808d08ae11ac81c9002852f1914018866f00b220dc41a914101de24540ee84df23aa0b3c1e2829705321ac443e82749a734844028854502863d2c7b8866524a20d5c2668d38a2a748441479069092a3c7c10f8223044e4114845928f2191050e0a190c92422014495f925b219e19041479069092a3c7c1138f71014e00b402c80e90a8a49fc21e8665094e41149618837011a11ac8a952c3892a3c7c016883f228202ec0ee818705be04aa95fc28f20d2125478f8143219219bc7b8822708ae085c41a80ef00b2475490b893325864afc84552c3851e41a433784951e3e089c9088051064e3ff434c80fd0c7a19143209045219e0c4c2a481f124a2435c09752bf851e41a424a8f1f1ee2050c864866f044e085c90b89332585050e455921081b320d493c80ef106e071c909832701ea18440fc80d9028548467de84951e3e48448458171051e41a4111802f1ee2016495f90c30112485c49980e9092a3c7c38290c908d6182295fc70b01d148467de92bf21920a3c834866f092a3c7c113802f1ee20164908808d242e24cc8fd90a925871a6431e86450c824114867805311a1233e33288cea423125478f802f00b203a422b846b08c6430c85d86851b7a47fc7fe854d01ea058c044883524f24842960c70321854afe38280e8a57b013c94752bb8bee437295cc3bd0e571cac16e4f538c7a19943318f5321514ade03d834124b947ae027830f03d20f7c8f552b5809e198c18981eea55b24042ac529d809a10f21abc47506ad4a1e320802f24ef) (ReplayFast.packedGroup 6 0xffc0a781a684f3031c0cc427384f20e34139530195c606d457e5099a1323c1c22e90aa9ffb11642338ee0853b3ff414e8b70a5ff16f439d87c9232243da97ec3e30f9d158e2b185ae8d5f1704357928ca4f3176493c52e58bb24b9297dc3c125e5401e2ec83e3101a1f3a763cec7207a089c80352f98bb20f8c4069122a5ef198c0f84405880a4bd63ba85f50fd1244e2da906912254bce12a8274a5e31b7c26a52ef8a1e23c2976c20306a94bae40392e98df210143f552e792ee1f7a972c3e303294b8e06f86ed05454b3e2e592cea1c71bb487187e2a5c31c4445584d4a5bf206c20b52dd8d16084a96dc0b503214b6640884168f1b202c1eb85cb0f1a1f3a96bc3d72245436e2f683f30eca436a96ac07704214b4e05c82748a6714cc4b442f5912e0bd2968c65f03d92536151894d09ed25be1e5895f0e7621844b7928ca59f205c89152cd82021cb428f52cb87a2105a86dc1410fc6436c0cf49599016256243ec6b110fa09c2964c385082d4b1e03d8210a1d7197c0f54aff8eee1fa214ecaff053a0f5456481b115c9400644f839c853b206c7b882c115fe40041648b2d15922d045b18b1707de095409b81f521d617ac14e819f258b219444752c387aa3dc2960c81b1ee10b9e173818aa57f14242e4919ea5630f5420b529f87ae205473542478dbe091a949c6ed0fc54a4613c888105f14a3e2e883d7102a399a946c6c70b821f2293cc3e3224549962e089129103225c440521190fe2254908525b8e763c7a924c3c104e9488e24d84bea42309d41cb82f6a417203c735453391f214ca36ec20b23b11b5e36e86d70c7546ee1f487dea3530da48c5517b87921cec3e2455d920e15728a9c3d3102242ea409c3e1102544261688318a1bf167c26d50d18cba49fa800cffd2001433e88c8334a19b172c3e750c9922a12ea78fc3c91e3e1f12409c5cb1025430e3438212a11717340ca48139026422a822c5eb20891e361fd85f1082e1e343f450bba21617641469122866707d419950a9893613da845c6e1224541a64b688eb0bfd411606f819ea0030b1c5b84ffd95fe06dc5644fd3a3ca09c2423c8471f7b223414f4f7187ea0dfc20b4f638d1247fa7a9c0df0bd61eb437684f711ce23b441788af10ce25e40cf85510fc523a62f4849b11d13d2e37687e09e3f442417b48e98fc223a427b4ea982460652736c8b512f539ae3a887ce9ccf1d3c3e74d398b9a49f261fc7650fbd257e1e285bb01722546088818a929b22444764907920e25ea48ac8b512d9229e33181ea90df12942d746af92d6237c25f4495809e07a223ec65903d50dd62e69114864b07ac0f4861d001a0852180c5cd032d0aa603e9130851f0a3c154806b00d23aa2154c28f1da6019c757428f80b6017402f8fd284d72b0406f8aba84d3196402281ec8287121492441139eca0bb445340e981d2050c089826b0d5e0c0485d82690cf208e4834426984d23ff4140c0e902861abc18090bb04d6044c1478781049e0a04834908b106a03bc48b426986ea253448a80e902861abc18090bb055209ac089828f01ae1b947338e6b00ea0a0441b8835228203bc8c181dd078a1e041278f5b20d2422c7a5913703fa0b8413483250a9d0dd61ba8fbd129a1abc328864f21524abc8674281850224541358113049e11f48454375929a2454135828f092a3c7c3d087a50f36434484590cf05d605c47b2886f115210341ba494d84d6044c1229044922b09ac24a8f1f006600bc85488ab1f7922ce03a90de914b19e40fe46af84d61abc089447d85520a3c24a8f1f2522023a23bc50f11650aa6800826b8226125478f826b208a0aa402e823120d10aa6135904508ee42ec86480e90d0a050c03c8951092a3c7c1548fbd005e11f490b88a488fb044c147849508fa3c7a154c477217603a4342814300f22544135904502260a3c24a8f1f05523d2c0168915242e11f6047847d0482422a48ad0c908ee42ec0748685028601e44a888a5851e30fa154c26b208a0aa40a144ed81fe0b7223bd0c9092a3c7c336846309da00ac019802f005a42a47de8f4b114a432424a8f1f08c60a3c499921708ee0242452c26b208a1994864828f127e433c189828703e1212690b8933127d20ee41d88788d7b48e41de44eda192125478f846304d6411427692171266125478f8463051e182223bc26b08ee4112276c28f092a3c7c0478477a562044a135d0c9051e050c06b80e90dca125478f8e671cd600c423b90bb00be118c135807720d20c1c276808e860f19140188837106a4504077891503ba137c1e28255060d13b60a1807524ca3ff2135c4951e3e432423b90bb08c619b402f828f028613b47a586bd20d209ac434887101de461c90b9137089202442a6813b17a23ff235ec4951e3e0a3c2318113046a422c93a8645051e3d8a276c1431eb603a223ec14300f203a43429127092a3c7c0b5856b1ff911de07481430d0a01e4893857f060109ae86484951e3e00c4147891504d209ac32281dd01d2050c06b86e51cce39ac02e830709da21e2183c66f00ba137c23e91d482270a3c0a180d701d21b9424a8f1f1cce39ac15a906900ba044c822803105020c1c03c808d106e20d48a080ef0d7a47447a58477219219bc322891509be47540ee826b04d211f616783eb0a9d11de0748143060e1af403c91d11e96))))) (q (q (q (ReplayFast.packedGroup 6 0x22441b8835228203bc7b280931cc602de3c58e68812f010404e400b812e354407082490016348c02680b708f201cc9aa40b78016348c124804d0842025c6a8813f1b8e332c0bb8cff0062016405b84850a9237a41408e0501b2023441b8835052e45040778e511eca024c73187891cd103661408e05049210840058d23009a02dc2a48de919fe121404b8d5100b204fc6e3803108d607e47288d9f0cae0d5c0b58d7901b20222140ccff050211ac3d28e5085030924210800b1a46013405b85491bd233fc24280971aa2016409f8dc70062332c0bb808d207e0a5c1408e5e816f025c05b4549830606140e7807f0051092604b8d5104920382242c13f0a92371a124c4fd0b3616b426a8e1f012e354409f8dc70016348c12491b904ce010467f846700b212142a4c21f045a37a48f18e50890b194401f886b2305025e24280968993248c8c140978302025c246c2b101d9025e04b8e32890b002c69184fd049206140c080790576039a124c5ad02fe166c0c280d10196013426a413f8016348c025813d82fe061414380ca825f1e9418c81ee816f03846a8409789c6397a005c00b1aa2025c05b80f11bd1025e09e809719fe13f42d6859b016a136c22b846705fa387a05bc09719fe01740f9813d005a002c6a880b70436088c9a88e05257a35e4097807900ea38cc6cf8163011620d48c3891f0f2639a2097c13d257a35e432c809719fe00b40c181852292387c259818902da022c41b9121107e068c05f8e6304ce1b6a05bc13d039a025c67f800b1aa213f42d6859b016a136c0c1817f030a121472880b72292091470f84b3148a302c014804f025d02de016805d011a20d48c380ef106e07cc0e385ad0b3602d426d817f030201e403a8e331b3e213420d8679226e11241248141027e309c5fc80b7104d121604b8cff005a01740468837224204f427e85ad0b3602d426d869d1c3e0c1e17e82178b06494209ec09719fe00b40058ccb02ee371c09e8e5108d608b432282171bd2017426483070119085e00581f79aa203c615680f0827b371c0fb8e1f042e195c210809719fe13f42d6859b016a136c2d183b30b52115c230813d087e3d7c7198941001a004c33f8beb0a8645b210bc181091a0a720fbc09719fe00b40058d5108ce43c44648781107a37a402e821f0119025e0058dc91aa1002e27e85ad0b3602d426d8183030a029c0058cff03ee37a427384e51cbe38cc211868500e6085c8978e1f090a00e42598e510d3a230c42080bd04ce025c4dd8028812f05fc0229353012d085e0398047268211e4312843e83ef002c67f8fcb03ed04be0c48d78801707dc7ae8e05001600b405a818302fe04f4422821b046208e410b8dc71ca220dc3229121228207748788f6520260b7c70f8e631af201442a4812ea3c71a0403f924e9ebb002c7ae81f6a33b01ec1a082109ebb08d4422c2af1c6e03862728e328017038400541f789ce397a005c0b509ce397c09e8217233a002a09ec4fd0b5a166c26d845708c211ac2338e331ca2387c32b92991ebe00342bc91e28017029c02c8de909ce397c09e8d9f005a085c41b8835242e4484005893309ca38cc0fb920105031c1472841f789fa16b42cd80b509b60c9c0fb832f1c0a0a043c98e510d3a387c4228f5d1b8d211623a82fc83f311842358e330902394209ec4e71cbe1394719807d0d0a15ac89340e1a6a2139c3828e5e8017071c42280ef03fa07e40708611027a002a9aad267225d4d4e1108dc6a6a337a41138e509f873f0c8c453498c7e089c34b40f1830a060403b80f0a35f1c5c38a91aea503088406451af8b36168c303817f03024d449a44e75960e06c45764dc980da44326bec5c5079e1f1a693cd2702fe139c73a8d7d0bfa46ba6a2cdc91a8938de03f92809a4f139c6934dc989ce139471b4d499b9208b472a4d458b5a168c2cd85a91a9235542718d44a68b35349a28e40a6a34d4456b81bb15d94d460e081b3160d4d260c0817f26910a2e0c1817f051521366f48d9f1c663814722867908c22132329c01b003a19ec329534f8d6224629a6c17f03024d2e4c58991036626d29a4d30116f14d1e22d90349c2b117c2328e14a68b139471753438efa0d4a97fc10f25fd4d060c181850842011c014533f8ff61f3a99ec4e51a6d386e22c8e1aa6772dfc57280b91659025e04b8ad9163202e45864be58cda117c5f24c7b8b0a31ea99cc7470e611e760b882eb179d194e32983b30b521ad431d879d0f261cc2093c18302fe013c1848126a667121c999533786f60c62491c92303f94c3e027930ea66b02e459253338a8610ea19fc05f067d4cc602f8448a65f1ad48d0532d830606042b58156a65719ac34c484990920232994c65d090e132c21f532788ca2f92933c183030a499a65cc7d719714c9631386e2a647060414e532180b6058c044531f897211a48c452078682481a935c05b02c649aa98ec68104294c6e2b483528db70c2c0f546d58daa1b6c31d5319901a0f8c2ec92fd22461d1c98553178ba602c405485af074e065a98ad10b00924b92989c1c103862ae2988c14d02a200a2987c31325ed4c36210842509a9488e2da9222a6171b64369863aa6130ffc2fb8153035532d62ee85e11969470688585d907c60654024844323821b643e9530789e64c164178904a6070fc437690e0871b) (ReplayFast.packedGroup 6 0x49a09ec0610436060c2d1859b0302197c01b8289009e00340f587150c0e46bc1bb815519b202ea093c21b024e03c409e90e7027e35240fb84e7050104f6093807f027a33dc67984e519a904f60fb813d09ca0a06064822d1c8104fe67b8cd509ce340a093c13f024e33ea124c79f0f461f3a109c82b24c507de6a6822d1a6d04f6717822d1b6d0386070813c833b38041168db0811708bc045413f827e379410f8dc2827f089c1168dac827b38041138dd6824f33941108ce081c308bc1118de4816f08ac1178ce0811733ec1148dc280c3086c0c08127027a018414e80b7039e01c49a0871101161a3409f408b8436049c04580b700e201840c0829d0e22073c9a0813d24ba038409fc717027e08ac70a80c8827f067472040e180e20eb41d98212816f04f410d8127011602da030c13d0436049c0458061016f02dc38880e080c3120c09e821b024e3f2c03881cf092603c409f8493092e15ec030822b268904fe0c18185027e00a402180bb02de35146b9413f82fe06044c8898b036a273a09ec08b0436060409f8711027a07dc14e413d80e2073c9a083ad076604f49458213a24a15ac98d41f789063f2c7048df904260ab40fb421380e23f2c70481850302039c0fbc4ef1a7d04fe045821b024e02dc3888e00827b38046fc845b1be904be32f829103d903866e1821d1bc902de05b822b044a36b205bcdb10442375a045c08b0436060c0c08127016e361c037815506fe46ba05bc08b0436168c2cd8185030207dc46387170e2a1bfc38891af0c0e04f4160813f016e026407380e10086349c09741f7811601b4038807300de34cc6c68d950442366c32984ef1b45067670d8e2e827f086c2d185a91b3608846c68441223e15ca09ec21b030606040ab8d9b044236347e58da3224a365409f8211055a04f209fcfcb1b46365409f8fc9027904fe6ca8da3030a060410680e7027b13bc6994127808a00da045c08b0436049c38b85a30b361e8c30341278142003402180bb02c2120c2498d6f221a35cc2728d3081b3357c55c40bb830205fc8d8408b8436026449480bb00e601c406c8711024e038409784e501163772097cd4d044234ea093c5a30b5a166c2d480c9267a48ca070cde10442390206cc21b006d02ee10d84930141022e71782211b6d00de14492d08017002c72280370116049a05bd2072055022e05b8e3300be02ec70f808b1b8e00fc01b8457001639142488e51045a02340458dc7006e002c72284911ca208b405b8e330176387c3288457093902de01b800b08f63912045c0370016391407080d9009e35e40228cff005602ec70f803708ae017c09e81a31cc6022c41a9187025e247c05b412f81b200dc0058e450922394422b804519fe19b40458835230e4cc42a6800d03060604097408b806e002c72284911ca203640228cff00be013c6bc802b08ae0604046808b26a208bc0b18e05240e367a09ec037001639142488e510cda03640228cff00be013c6bc802b001a115c0c18181117e23248c3883d266215340458163025f055c6cf40d98016391401b80d90922394206cc0370016391406c8127892633fa06cc0370016391406c80e188f638ca06cc69101b2086c9a8822f1c0a049c6bc80e11cbe13bc0fb41178cc62342070c0bb1c3e439c34382af00f6084c8fe8d9f064203a407a81632459036633680bb1c3e190c01b845701b21a6c3368d5100be02ec70f8033006e115c07088350119038602f818101de44340768077052a07f46f440d9827a348a05dc00b1c8a121c01bc00b1c8a00dc00680e11c3e4c8c05d8de901b2354403c806d00ea38cc67f8d9f08c639442448657115648f4691927f1af2398c097802d0a4203d40b18dc7043e193c178811681b302ec6f4932301c2387c01b8057001a002c722813f1b3e01bc03e8cff1c66118c7288489115648f4691802d025e1e9406c412f9156195c1d283b3048a04ba0bbc7a5063104fe0ce800b1c8a038470f813f1a4605fc0c08ad7031235e401b800d051502ee99180370016391403f80711c6633fc23180ba81c3060414e817719fe11a40708e5082ef00dc0058e4500e638cc22d80bb8e36394201bc3a502fe0ecc0708e5102ee348c01b8e1f01764c8c2348cff008601149218d791b8e381418a818905d62b7a05dd10d006e387c0708e5103060614991845b1c66108c80f80291aa2073c6f483b7075a02ea01bc24919fe00dc04d4249849244346a84249830a060c21080370052073c6f480e11ca20edc1d680d721f2118c719901f0177397c15b829b133d00de0bb8d23030a060c8a48dc7006e0384728804700a233fc6bc822d0492129c8868d51014e01640b68189011202ec4208838849301446bc83b702ee0e940c2818322920a4c6e38d2302fe0ecc12486611cc60c741788adf164e02e45aa4249830a060c8a48dc700a235e40bb8d23001639141d2817f07664ccc731831d05e2062456f41f98cc24cca0bbc0e11ca2002c7228181027e387c0bb804119fe11a414e417781c239440058e4502ee38cc80f8e5f0cd2108c09f8e1f0c86060c0bf818524ce032c2a48029063e099c6f481cd1aa2371c031829b007e0884264417781c239440c08177053904fe026813e82ef002c722846308b633fc70f8041027f13348dc40e180161c6c72240d99b8e087c6bc8e0502e2)) (q (ReplayFast.packedGroup 6 0x8b48444c6f80a631ba42dc85b112e0bca8edc011003202623a9c7530c7545f6025917c9cd70f7473550df87ba437c20b474587ba0e1496c47418e8a18343a051d9878209c21dbc3b70639386e8d78e1b019d472e32281dca373003409451b18632013c18b51af802e003406751ab808211322d2c5cf09ba16942a55179a2f2011418a4edd844a3b728c1cd070f7634028bdc25f018648ea624c13b026e3122869c69f21a51f0e8f287c2a2f30c5488f81ec84ef479413b47558eca1f8a3a5c2d10eaa1d2c68142618f6e09820a5c14f029600a28b6c3dd0ea24cfa8a3c5cf228d45a600680eaa1bf437c4265149815e48e2098c5d902fe49e409886b501a909e62eb83db04f135ce69383db02fe175c45e8ce11ae633fa3bec3ff0ef944962f28de18eca20ac287813b0ab92bfe3998de08803100457f511f862a198c18c511d87b6047c18d804b0321253624d894c9a6f0b4469b5111862e197c6cd50e38bd2438a055c0ab0779055603a8154a21b095413750f9900a3822878c3f921b9054e2fb8153035d3b3e32d86550e3d3aee7678ebb04563b5a877c5f921f5437e18692e4a1a71a2c3d350bb927224ba098c7b10b5a03542fc8683026140ce1fc841685230a4418b476f802e084216ac5190ede1d2c16a4eb78eca04ec75b502d8b3233fa7e4c45b1df53e2e168834e9ebb06ac03a90dc9e970f6408f80c503213aa604c88c700860642745d1d1034d39a6020809a9c03380476e4e639d0e3a2c1158e8e9cbf384472e822b1ba939567088e5d045e342a728c06d23a1391617f83bc9b8301b46e04e41a09a3b74114900c9c6707d41b38ece9c5f01bc0ad4e1fa1864b748894e1b8022056a70ac07124b938263bb85ac8efb1df40a983528ec722dc4b881148ebf1d7c3b1882324bd381600682109c033b341108f1a9beb0b440f389470f6a37d26fec13b0eca0cda169c2d301fa0c52151c0d705451f161e187c48da31d4480346cf87ba2034123460b8da2182c3674df9862a0a1c0c84df585a2251c1fe87b71a0537a6376829e9bcb203437085a8826343ec0984de183aa0c5a08cc3ab052504562f48f4a8007046400181149b0f074c6c346f98df203526eec13306a5375e2c990de84bb1edc12e83bc83cf0f640f38755062d3726036809c9b8f101c06b8f8a9b8720048ad4dbf83060b4c8774da381ca368a13cc11f04f136ee86e80a91a9136de03d82149b6344743664d958236047c0144d7988020b4435588011b2a456c3bb8d79089e1bc437a85ad06a20d4c14091a1004e055a6d6c5cf1a753516296921a894312846a44bf18b5a1ddc6a24bb797e205045db4da381c600a26cfc1ab21fa056a16ac2d50e61084e10981a29b370c5c18c804f03d9365616a874b22d136363ba8dbe9b0f0b4c0144d798eaa1e9a48fc5d707b6247c45e8195091233846b9c11b0051127e24f84a104c935560ca8d55032d35be02591289abf012c8ed4d558092033a6a8c3db1a9b065c0ca804923990ec61d8831c9a9306ac86e807501d535162fc84070b5a06ac86e877500ea45e269fc01f02b534ee21b84d485f70bec1de47ed8bf2101c3f648398ba620e269bc3ff077934ce44192fa9a63012c8164d2787b6247a691c5a509a9340e31d88b5041a0d421d8c3b105251cd639a8924916b1dc43bd863a84eb09d425f8885916a22122a0c2d10a8133fe1ed81948de71bcc37b863a99f71c6c9704cf78cde4d22674c17f262d339632890d299c3003c8f441238eae048a66ac5dd21e9332e3348f508c9f190499544418c9e110261fc3c925fd309e280922297d700bc99048ad87c242ea19fc22d067d0cf602e911082fb040c19e40fb82fa03ea3d7c41f1159144e20f85128e4b1ebc3924ba782ca36ea415c3ed105516a61ee85a8926b01dc49a41f7838607da452c06b1149259e03e932c8db7198c36d49418b7a45ea0d1c03d0345248e1e6928c923f174c754435780a20d5a488c42323ed01a6034891e91a30fe48ae48bd82fe2442244c18111790c0e181848890d7014c819484f87ae4b3a426c5d925f909a61258268908b01fc4b3464b80a6192a41fc197262a033a41cc195032e02a4895483782420662091c2d102464cda41ac20323b120ae2f28c3e8f271dc43bd86d48edb17c420087e88e5720243e846ef8df21a6e40080d48ca717cc40f86068b5b17e420387e88b23126c2dd85908b531d443e645a3a1ba0a722bdc077239515262eb819689bf1dcc3b643398cb64cba19bc33907220cda264c6b30ddd086610c81aa893b178c28793070ab51246018864512b9122607f872a890b017426f447980de452a239c1b103722bb2220c2f103b90ede12083188767213c0fe4297864e07fa145c4e51aa90a0600e91aa83ef05fc0c081c103762e9a0cec651243904fe09f8ac3021a2b7a09fc111021e2ae209ec643231104be23984cb05f9049e1bd815881e3012c09740e1809e00da05bc053006d0186030800a8117252c3a1406180c2086c1d283b3024e022c32f80370512013c0f583190f36038407880b681c3038467d8ce5044a33a205bc7170116086c01b800d024e01848738711027e04f405b8dfd045e390209ece09045e395205bc4e71a9a08bc69f408b824e01840458ce9016e1c4467d408b824e022c388819c81170184388808a824f1c5c030813d0f4a) (q (ReplayFast.packedGroup 6 0x4e5687a85bb2529455622b8243043633f466f845b08a233bc66d8545119d00ae10d866723aa03bc4958877115221d449b824500561874121821b1c62365c67a8e3902d60dc416f915519ea115c8cb84691c5a385c029864b265210fc3c7878b04ce38d42538e3f1c761eec305402b8436199c8ea80ef125621e490b887711521874122824327260b14015939519fa4d1c22f869519de33e431f8053265234029cac243043605ac231837126fa0b7c325402b8486086c3048cfd02d60dc404782df005607c29c9ccdf1b3a36942319154a72338ac22e8d0aa71f342471e845d1c4d4e36194832f1b2132b66738ddf08ba376a64bc3271b51253e6c18ba71cf11cde9bf87371b1e377c6b48def0656155c1778c968e6f0ca439b8da71ac2365c32082ef0e42253c89b4737984a21dc48787370aae38ec5d38d708e6f0ca43d88451195a325c3b587371b014e2e3328356a71315ac1545387a70e117c2328e16a70f38b422d8e18a70b1a242b88784a7071a1437d52038906480a9c0c7b70f6a073421086650c754dfe336866f1bbd4df67188e1d08ba33f27e1c6430c823892282c4b10c923f0c282535f87ae4d7a119c071008a08cc04e537b8ea635229bcc7f523754dde40d838511814dd61ea8190a6e70bbc1095371861247ba1d9c66f07654dbe0d5829ca4170f742e5920aa6db17cc1fc81aaa6d700cc32492a2a6d3012c143823103da18746db517d861645f28d3c06f24c139067208223043a3b327dfc2eb05da3efa83cc28710d535be1438d6ea0eb19e48d35073a0ea41e43dd9072a6cf184c422834e991712e41368c8aa2d30f548b45365882e3dc41fd8784a37300648dc536387ae1f329b0c80f10994d7e40b87cea4030b3c90047d38ea21f4a819c3d7102a091a6bcc1d7019119fe33f91fe8a67250439d85328eab01dc98e419f87e6067a397c7550e5d33861bd8d78892308b4248451d82fe3382220c3d5206504561f8811482470f6c091403b8076110216dc2db0a39484601880c8847701ac11d4bd180ea2f428b7c3c524213d4e1f98f52a05b1a948b742fb82fe0c2481682faa6bb15ac9a8535b862e4abc18a5359873e0d4a8a6c1cf22994d5e2a18318a6ab4994595535388120ef29a8c07d08a54d2600b800d01954d16346863aa0bb08b410f905c84c7098c35f53419dbe116c770533fa0e2117483e43b1876210f23e9c3dd0fa53d1e3638f46a67b0ea41cf8316a66f007c00880cea6670404094532f930a070c4da532d8bb21f4a21cc499084210e431d40af815e0ef2239c5fb08e54cae0df898a9a6f060469b53259b2a0652991c65f0dc54c8617e843b2006198418d53178bb2442c054883ea627195432c8316a60f178448952e1a5c210f2980c65724fd32ce2db85b319650ec602983b088e711cc55d92ff837e2b5a239c473036a2ae297ecb0b03722b5297dcabd03722bca970c3db023e01340c84d8787b6361c18c8317039a365296ec5d709a9086634591c904314b6621f80130c754b3e30e9324a02b197421d500589723232182c073008a027217dc30505f53aee8029049202a08841168ebaa093401411782251d75405675e82271ffd40168029015043a08a475d5015a092087c7725005a02a40141118ec4a5974c4c57181bf158d0ec61ec804d00a20ec2948c6290a3d3e2e03a80771f15497e98081c103762b5a80cd0190372070c57e5019957606ec5634d3f86de0d94589485d8bba15623a9c0171a7d1abe36383cd0d5d1d263a487528ba3174442e5017a02e1f5c80c51e990fe09c214fc255053d47962cd91e900c1470e167925ea26747bc24a8190910322041794349869244ca8b4c5d3032d312631d801503e1055632f81f081cf039c0aa4bb798922eda35ec01f05ae1af2098c40702fe1ecc1f19103026138262038e0925ea056a081c5ad07aa40cc20385f903560d147ae916101aa05fc3d98103077a0acc13e819125ea452a7b6c00f22d13d668ed8e2e9cc7011404c40e7803e006407347559cc608bc8f2472f9eb23db41168e628207040c39782dc86670fb43b2875523860cca4a8c3c70b7e2542876c1d7078a4a423b1c763081d22ee45d882a87070f0c1ae894121da462a171c38325950b860bc82e105c6062a41bc5d307be031441b4f0784423c1a95ec3ed0ea9169645390eb23de192c24a85a4a533229c87587cc906b0b5c41a528d87861f1a933c04d2399498e8d78e68a31b1a248c644a18b3e128287bc10f21ed497e12a83c51041493e24992829f8b0f243e44835870220d217bc36105ed0df60078fc486074b9498a812c815749e442683e30f6205fc1fc903322164b941be8303057a0b0c05542e990fe2084174827087c30f841de5239803e0064075433586c20cd2916c8051ee1488e16c83508a3b1474398521d8e7616f40878f1ea4370d8417947558bca1d52903d0bb0d99399e2e88e6687270e5c1668392a40304ec15351f785ae0d4a1cec6df0f950bd617a839ca3d31b0496b51c58e9a1f2a8a4c67f0c7523be1d0835290bb1d3c3e5415387fe054a171c2eb05c623bc13742e1878a0b82151c88d0545145e4008e0885670acc8a442e190b22174358888305c10e4e1a881f3053d0b861cb82e104dd0a9e1f68765238a20aa152c2d90e92145a06dc2a701b50a861528393054147961148f60a3c7) (ReplayFast.packedGroup 6 0x16ac3da83bb0b4216643d881cd09a6108c31d918d0cce1a6449689332242485c92a84430a420c4c3ac44d38f1638f2221cdf11b060174219c1710aa90ede3db85ab077616842cc8e271c2e108c8c64245848a0edc231805f0cca0244015821b0f6a1ec421986a5088637bc2a187590626134c6b44443a7021a0c6f886670cca014c2d585990c8224fc390892d236a1da422188cf090e378c2728d3d056201d48e886ff09b51da629085450e860bbc6b446a5888a4e04348868f1bda1e2c6f7864109c6378c24392b3119e34542a2802d24ee35a2219c3b7048a4e0401584330d0615b43c5821b074e0ed435283068e6f00b40178d0e8d5339c49438d7e8d4b118c9c0866701fa151446784870d4a392472584ef0c82352c03a823a8d4b118c352892b127e138c73846a581de44dc272832109c6056c03a8d56886709141db846300be11149c086670d220244015821b0d1e10cc3528e79127e24ac8c384490a9a1c2c72684e517a2356a352c6650f6a1ec42a187590626360c269c02f02e24864304443388c6017c90643b7848a090c0488ce700d60edc2a188cf08ae1e2c9068d08876f4e0412183a7076a341c32083b7119e151418343b780d6115c243894319f2342427186831a090916121824519ea0e9c1da938b08ea233c2a18307876e0b143254245a702086c3d88307048a377c71a805d05124b3c38b84d31c5a34742359030848b0c1c04885a10cca073421085990f6e16ac1dd918d074e0ed49c58475119e150c1db864b051237ac12280e8860f00ac219863f043602449c086671bbe183471e86a5125a24dc9c086831c721acc3c5878f1c7638fc3dd86c9094e0c1a352d3810cce25ca306d225235909166bd89211cc9024601580911bee09146fd843380fa15ac23a9130848b02446fb9381048a1a947014245812237dc9c08667048633ac6ec805d0056086c23182451bfe1824495893301de485c0fe84e5052a350403a91d11a2e00b4046424588c6091467b87171c0d0916231805d1256461c224854d0e16382c2778bd11a8102466ec80911bf61ab47018643048633ac22e86790066017410d843281231edc3da81cd084602447018659229102466ec81cd0056090c675805d0122383c33b821b08d247ec234803300ba159a048c42304361edc2d587b5077616842cc87b30c2615c4344918d08ae1e1431e86a9064207fc701402b8486086c3da83af0f660ed41a78245005633ac6ec8e031b2219bc3068e0f0e6e02446fb91fb0ed20a3c6fd47698cde0174495893301de461c90b9137089204ec2aa4091848633ac1228e030e6e19bc02e821b0f6e16ac1dd85a10b3207342108665231a37ec3b4892b126603bc8c39217226e112409d80908ed3090c67582451c061cdc10d87690f1638323b4c66f127d1cde23484631bee37ec34493808c1b090c0158ceb1bb201746c882451c06086c1d383b5244e21e4077921712560b14306845708d2118c6fb8dfb2716192c9ab88ce8c1b193c706930f1ad600bc761453f805a18fc98f445189724622015c2450486086c015894f0c1a379c6ce805d0cee46b40b58879242e1cdc70e8033011e115c9be87e705be114416292f703e2396430e853f124d1146006804f1aee40ec2284737848a379c0b582c50c960b7c3f3460d80561cdc335894f04360b1462486090d2a115c235846908c6183431f8cad065246b443b890f0ed21f5c6638e190e3a38aa663c8cf0c960b7c3f3816b273532b66f18ddb1bbe04bc6f54c49925624c449980ef1152485c8d68d8f00b60cac0b583710aaa0b7c3258dda8e6f00ac335894f0eb609141da83af069e086c16287371b1e37b402d816b0e161c2437f8de31bd611ac31f86970f4e24cc98792171ad200bc04747378cd601748d6920d01de115c235846908c624ac34a863d0e6e0b7c3f3816b1b4a1c2c6cc47378f6e1ed40e687370c9631243428e2297d301744a147378eb616842d385731c2e233c29085450a861cda4a7c245048633f46738cdf0436489c077892b00ce19bc121920d0d2a115c321864119de341c2a188ce805709141da83af069e090c10d87b50f6600ac4a7828f1a11253e3da87b3129e37c4147c689051d253e02e82970d12396c6d48c2502d621e490b85551c4e024422b88cf0a8a150c4a7455588d248ba14bc05d08461edc3da87b3039a4e0431d863d0aaa2fa414782971b512fa63da87b317d115563da87b30aaa2fa61478e5a8aab1ed43d984691c4e0a3e2b48784805709141da83af069e090c10d87b50f6600ac9c0828f271e32b49be878526fe15342aa883b88c611a470b45558486455467a428f851e331c2aa8cfd19ce2fa46774555998e20ec2aa4cc78f6a1ecc6ce8da91b2e364c9bf87850a9a112491b934690770c9c0b5883b122e3094718483b8f6a1ecc43b887923f2485c914808f0a9a00cc3c28e268aab379c6c78ddf1bb605ac32185548057090c122821b0cce00ac6f38ce71b1e377c6f884631076485c499893f0f1637ba41dc16b08c60242015c243048a086c01586831cb634246d48e3d08c630940b5883a8057090c147824504361ea4347802b064e337c6638d9d1b2e36942319393125a24ac4999121230e485c83a85e309c613a46cc93971b264e64048939b82e215146b05399890e233a9cbc4630c8600cc95191890a1e)))) (q (q (ReplayFast.packedGroup 6 0x1edc2d583bb0cca463409780e9244e3e346d046cd995a37b4359920712e50ede0008e19076e38943668ddb251601fc4228321203e15342b48e231c4e19a490746cd8cde017434a892b01de47541908f8d051e364c1978e26876f108c22287b70f6a0734331879f060e18ec1db8df71bb6199c30645918896111422b863f0b22386430bc7171c4116460008c6f119e1d5c0484555889615c422b800119fa33bc63788cf0aaa19043ab8d068aab112c6778457119e148417e84a7000231bc16f886b04ce164430b86190a86341c3a1894912721b342aa4591839a112c6778665060e339c9c086851a0a168421185990f6e16ac1dd918d1a12071c22b88cf0a424e04333800118de0b7c2a18d070e421d0c4a288230d66155605b8d008897108c3db83b90b561ed41dd85a1075e16643d983b5039a10642aa864308d21644183918d0c76199c34286e900ae01f403c80730896337c1ac82b719ae339c6848d05065e0a6c0e38c93192a0804373875d21e51ba62aa8469039a1644183845708ca1ba467381c70f6a1edc211863b0d0a34142d085990b560eec8c68d0919f2199c321841900020ebc1da8f8d2262337c1ac854d065e1c941128ceb0f3e341c390876b12a6249435987358e2e3402392c7b318be1f5c38e8d0a8dd3000418245918aaa1194234845700020c7c1828cf8863f198c32f861d0c8610641d783b5063e44ec02b807d00fe01cc66f8ce71a02341c66b866f0e163414359829b0b2234243ca834f051d16460e38721065e186c43982008aab00042b8855519fa115c1824571839a1964031455588ce106422b80011c8615543cf87951cb2396c32687211f1a367402d85712516379c0e3832f0cee1c2c72b859100f244c42a6879f1cb2193420c87210e3a1c5c72e8e530fae1acc8fa45919a9e379c0e383b9075e1ecc72b82b70536080464a88750dce24922b8c795075e0ed487283588aab115c7c68e0300020ebc1da8d9d02d614446f3834f064e088c0008bba851f1ed43d9828e8a234a2c98d884489a7016c0b585548893443c0d144439c0637dc7068d451ad50c8e0198064860f1edc3da842326890b8e49b87350d91078e2b681e2848b1b0c0028924800308c40004241919e15149ab41f1a68e079688780a483c71ed43d9868b069a1e120f0c78b1c4d00061208000828b013c0a240fb88b6068a052c64308d2495204fc4691c31024631f86411cca392c0978e3a80571edc3d9938280030ebc1da802b0122000405286ad1bce027c1a880fb1c62027c162807d1cb61ed43d890391aee24840f18e59002207840f287590af2056a0f1c17112421f9c72c82df25ed03ee10d809100021ab46f380a50056090c04f8e5b235a21e490b805d088a03ec70e937d0066456207dc6ad0002029401580911bce027c22293810d1e396c16287090c961e9c16f930f0fce05c46bb409f81f638749c086831cae168404f81cd0b321edc2d583bb084246347188779116a0e9c1da878b060e13bc6a780752295077e38e8e4281f71e2c121842903be00cc04f821b0f6e16ac2cc87b101f6394c14486ff0dc60afc38b8e5709ae40fc94d8d4e83bf115c309937c81f73964326809f075e1ec407d81df0f1e39741718173081a1eec5f041df8d82396421485ab0b32169c0f8804f009635dc2a58d2109ba0bbc29684b9193d03ee019805d04360a1c69084b92312232441e9158813f0174121821b0f6a1ecc30e865f0cc6079433281e31ca6396470e809f1c624df433c80fb23aa0c842b68784813f387472c805d04361ed43d986130ae2115c3c2832101f6475430793731aee03f404f40fb90ea44840d1936b1aee14848e940a58002090c3568cfc80c71edc3da842322910006048802b0486086c12281df19ce33bc3378643014a33d407d800100c6335c34a866f125a448412183231f1a33e2191c24304364c9c8bf8cd303fb129c0d2c04b050e473207dc243014a33d4337821b0f6a1ecc07d892b01de024c8ea8d0906424e1207dc6430cde086c34a40a58486086c9a3864308b601ac4a18d09083219bc0e38cc302661ea43d9892d125624cc89080ef230e07f48ea8449052a0c84191854d0bc6069468284ef09d21ba466b892500ea4744619851119a6029401c8829254646242dd8591121603ec0d1872483bf024410d81ff03bd0c4e0b9895c83ff118c30484631266485c93a41df848a0244015821b039a077c6ed8e1700ba07fc906846b1f1a38620ffce170f6a1ecc71383b70ae21a24309863d0f0a115c81041df812200ac10d864308d2077c18981ff224224b434c814926fe45946f841ff843600ac04881df062611a432192550a4207fc90b89330d3205243078def09a64dcc6b441ff843600ac04881df062611a43b4844303fe37bc0d18d6883ff11a432187b50f6601740ff8555064205c49c28d708ed3190c23492550a42086c015809103be0c4c269805d0d4b05cc2aa44d381fa013c3db85ab077616842cc81cd1bbe37c4211918d03c604b2189c4690c860ebc1da875b0cd60d4434c892d1256448407791ad1bbe37bc03e81a31ad215ac8a541df88d2190c019821b0f6e1ed43d8866309a619ac34c892d125624cc89080ef242e49548c491ad0a42129c3ac81e103be0c4c3718d691bd605c429f808f1a2a01648e68d3c89a7198c23486430f6e) (ReplayFast.packedGroup 6 0x4adc1a0807b0d0e1c5c30e82111ce214a4732452b844e00046b08d69256e0d0403d86870e2e18741088d7f1af614a669882ad09de14fc68644c989261e7c33a871b0012000470e8e2519de3f0c3498721125a24ac8da9187127a01a46c9852b0a4205146b687a31c5614a41138ddb256e0d0403d86870e2e08447118e21052a1f5c2644529805e1c6c70e895d021e14a439f452b80121e7c38d8e1d1f8619d4349892d236a3894390873d0f4638ac294c7bb0c2d14962c18144848b02fc33a871b001200042cc85a70f3e091470e8e251f861a4c390892d125646d48c380691b26210c67793310a4a14842a5873d1052197c71087bb0f4638aa292c001108633bc00483a70b321ecc0a28d6d032a05b48748bed17b61d941bf8bd4848b1e7c33a800900021c4c42187070c86091429081450a52341c6c080330a5614943fc892d125644848c3855302791fe600486928aa7333433a84fd0f5216841d787b3266215342a9849b0b0e22bc30288e71cf6168c0b680d711822fb2294c5210c8619d427e83a70f5216841d785990a52148c2968693125a24ac4979121230e25fc66d8cc500664cc409e854d0aa6126c2c388af0bf61814473883b032a168c87480d70ff223063eb84f6848b1c1c389800110861e7c33a841b001216642d380a51052152c5c040a58c860024000861d0cbe4adc0528d071cca37bc92a910f19ed029632187210d2624b489091b5014a4a8c218873d048a3402383c71b0e260004421879f0cea106c00485990b4e396467e864d0e42230445f88c5129624845c0854b1052187432f92b71ca6379c0e388230d66395c3838e5d0f761cf2490c5210a5a05146bb48c18c9a00240d192551aee14840a2471380121a8e2d083af26dd02fe05f86a289d313a447846a38e361c743858e570e3639743eb871b1cba380c1d383af0f661c4a05fc9210cea002400086430d4602fc4608693125a24ac8909187127a01a46c8884319d600cc11387170e1604f46ec8e071c1612e42648d17052a4da2460c3a7075e1ecc1178a4d0e3a342c389c417081a2df205fc713045e293438e870b017e342a389c71d1c221f5c3858e0a8d4719d4004800123f624ac4999187242e01a43518d911086252467546a380021ecc59180090cea47ec495918700d2190c4258a4d125a448446087d70d460c4c68546a38cea00248fd892d224224ac8c380690c86212c46087d90fae293427e841b0e2618144a786a2949b002400085a1075e292e249895390864dba351c00923f624b432180010f521ec43d98cc31a021a8c3cc8d06929f19d48fd8933242e252602f894380660232460c6430002230449f87071b4a210c1898d04927f1c2c73b48c1801200041d383af0f621fbc4608c730fe6105c63048c18fde00041d387b10f66142c2498c87127e230438b870b1cc236946f68d0526d214fc694493f98ca1fc463349218eb61c6c38e8e2b12421f5c49dc70b1c45248670e8df71276002400089210f4e4ad46b6493b845e08946778ddb124f124c11949218f6631d42498cef02e22f1a351c6b30e4224940e481cb14a2292c52687db0d45212e0358942908701142499214907739ec71580fb1b0920a602792468f7b381c1178d00862708bc01983128d471ef43df934f0bfd112e11191ac82ef1a8c31d40bf8fae3412004c44b08ae05dc17e8009017e1d763ae846108ba38623aeccf908b233ba05fc71b017d0026225845702ee0bf400480bf19ea385c233871b1c5905de05f875d000231bc22b88cf115605da3aec0bf0e6e00042d585990e2e35bc26e4737800216ac2cc84d701e213520bbc3a7076a1d5c0bb40bf8eba112c004845700024df467e8e3110d631bc17e88cf08c2099c16f84a70a42390c95985451a4235dc39b8003831205b405f80031096210a3aec00908961da422b82fd119e16043ae4769907633d422d8cee8ebb1d74163800908961b3400085ab0b420ebc2cc886b0ed21c5c26e8d5f21ba1f9e2398e7515a11da6225800900021d7436683a7075e16640ca913306121c7420b475d80020e9c2d083af0b320734374819521ae065c45e80c3226607b408d862300523d74392d01915a22de40db8b068dd34b2c5688b79037a2bb2366d19719f2118c7164647825e0bf22c8ce2d1a8e139c71c455589c6355a225c45700020282155c71b1c61045e7188e1d08b2390a004c4570002002418285548013112c2b884570002045c70e82fd119e02dc0978e530012191c2a18e58825f00042d58599016e41e426d4009822e15c42258e1d0cca115c1558d21005a4e043428e57025e394c359800110d607341838de7038e168421185990f6e16ac1dd918d1cb6233c29082fd094e199c63782df04ce150c72c87210e8625144a488231082002405e41178896115c2358591076e08bc113808b21ca376a045c423088a00043db85ab077616842cc81cd00a621ac3328c6f27020bf44678267060e463416f8685094e14846568dd91be237b408b926d1bde24ec390808a876f108c22280010f6e16ac1dd85a10b3207341db886b0cca31bc9c082fd119e099c183918d05be199c34284a70a421b343748e491ce6150c73887210e86251407792271f1a3692374d3810cce1a5417e84a7000221ac133892d125624dc077926d00021ba405b8e468dd3168421181cd0b32)) (q (ReplayFast.packedGroup 6 0x38468f40a5805e1cdc3db87b1014a391c05fc65f017d05163db87b50d3e1aac520863a814b023c01787370012000405281e503de07c4264852d18da29240ff81451ca507fe00087b70f6a0734078865f02ee34820f8c10900020e9c2cc80b50966066463b8c0b021a2f020f7c08f005e1cdc0f2800917ca4d1c22484c883cb0004331879b03ca2f940f78d311a4907be3db87b1017d07963db87b11ca602fe14486e2814b00bc39b8009000207fc00080090a02160c2c08c70811f00bc39b80090002029405f808f096607fa047c0bf0002023c052802f0e6e00242178001256a1324228852103ca160c0f741e583ca34040f88e5283cb002400080f119a6079469044c9800239940788d2a88a305140048001085f12c40ff40bf8002023c01780a50e6e002405f8e47085e347c122c15d048910be25c81ff8b0631aa0f2c1e524b10296000808f009e00bc39b8445001202940ff842f1a3e114424c8c6b097200dc723445180024ad4725804f00121edc3da81cd0cb2114472384b9086610b2228c001006d10ce5228176885f000401780f1048a391a216c7b118e61eec3d08e4e848b00bc39b8445001200043d88d31050e196424c8c7318d61b1c62541ff814a00bc39b800103fe057468f41ff814a00bc39b808f017e391c00092b51c96193400484b901c231ac890892d092e4d1c72140e18072114205fc00101c1029604780a5096212cc05f8145800219646988d250dfa138c69440bf896612c40008009017e0514636842d085e07bc0ff8d2119a6017c2b3934683ff00040788e071ca60c4c68041ef800200242d083af234e4dba0a2c02f0e6e11140a2849883c313946a9414589660004027809900da05140aec28702b905162728d0c817f000495a802f088a00243d888290612197c7328245017e1262052c02f0e6e000458c408f805e1cdc0008d7501f602940478c7700021ec463e800918d61ecc3cf8d810e76314c3d18585070a48c46c240a5805e35d42cc85a70a96198c3cd80a51aed03ee00084b1096635ec0788d0e814b19b405293271a1d02960008d30811f00bc39b8d75011e0004052879b1aee2f946988d0e814b00bc6ba8445001200043db87b5074e1ec41da81cd1b020c6412281ef002a011431d849909c619ec6bf408f80020e9c2cc87b1076a169c32f8663223e35ec6c0854b096231dc63e873b18a500be0478433092600bc0f086410cda051438d80090002029472a87170f7a1eec349892d126e44848da81ff19d633bc11280fb19ce336c02784c90d92182c30a82670e7e0b7c0f444c98002129c25c8cd3050e24d48d78cd721ce13bc68241ff805e078432081450012000411782271bee3764019853f2312345c2538287126a46bc6a090e709de382a052c145005e0784320866d00121a644999217014a017c0ff89431bed02962198585011e124c0a28001074e0ebc3d887b31a16105c918408f8866124c01781e10c82051405280090f521e3c6678e271c1e14a46849347125a24ac4999121230e485c047443383c2051405284fd001200043d887b308661814264878f0a53383c11782251a12249c6f844c98fde31cc63a8c710b6e17842ff891912e24de440d8c6088670ebc1d38145082e078401787330e36002400085a10f621e9c38b80a1086638446758e0726de1eec0f18c73044e3762219c00900021ec426484332306103465744c9845e05cc5df4433801200042d083af12a6342a0f0c02f028a029438d8e031cb6293467e81e103c6379c1118a4d19fa396c3c78e5d1c0600043d887171ca61eec0b98bc483c3293467e878f1cba380c00480010f6a0e9c3d887b31b3a05ac351857f0b0a1c5c72987bb178a2fdc5fa82230fea379c5f0868b26c900be052871b005e39643c58e5a805f0294017864303c23f0a017c145014a002400087a90b420ebc2a9892d125624cc8909187242e00bc7068ccd1c4a13240478a4b1a0d023e336803324aa134c99891890a1e178c24d9394805f051405280090002073433192b50a5210cc7138df71ada185c2498cef00be00bc0b8808e8c2f03bc3db87b50f66290463a863b0d161a0c6ed8e230dda2292219c001256a00242d083af0f16383c6c18433149634222a9c66d0ff110ce02f84328a53051405285290f16383a294c009000216841d7822f044a14a45258ce68a53249c3c58d08899308bc1128d07124e37ba0a2c0a50f3e05143ca8e78828b1e7c052871b00121e5472d8e270cda3f0c5268d090d2624b489080fb24aa360c2908145149a34246d4816709921ec438b80e90a4b1eec56944c98f4639f2122cc7318da1cec62840bf808a0c248ed812c814b091405f86750e36106c00480010f3e124c264852519fa341c3218693125a24ac890918701f601a466d8cdf1052051429080a48a4b02fc12284c90a1619d438d8009000214a44148309092a18f432f85250ff224b44959121230e49540348521028a368429f82871a2114960008309092a1e7c33a875b088a00242d083af0b4e396439085250ae636740348557119a243c3b581ab058e40645db4529817e0914264879f0e3600242948e591aee193439081a30a5a23144a587a30e7a39743dd852b8e2e394a294c03300be1e7c33a80090c861fe4496892b126644848c3921700d202340048001044e14ac0d18da71bde) (q (ReplayFast.packedGroup 6 0x37ac23d868d1e5e1a8a051c47f0609023e2698da080d31cdc03480bf1c8d01a60348e19005e38b42b88e430c8600240518e49011e332a051c069005e38b42b88e43014637fc1098e190c8600240478608814700bc71685711c86028c725806904ce3864664800900021ea405e8de3251601fc19083431c9a07248738e48839319ac390864308321acc66591f1125a24ac3ed87d9126e4484492924d24da1b2c0e4800503961dac25684b70f7e11dc95140bd805e38b40348e190ae2390c3218009017a023e496912101c2023a05ec66f0d25028e0178e2d0ae2390c2118e19001200043db85ab0f6a0eec2d08599039a198c183918d0c76199c3cf8e4d1bc6190c1d783b51bfe0d4411283290c1a07c462c40699c3200bc71685711c86190c39b800900020e9c1da81cd0146347c0f08e4701c2448449680691c96198c95a86db114e0c1c8bc8de319ee33e2034ce190c860384890892d0972106405e8dff199639240ff8069042708bc1128cf91f96378a0ffc7b118fa32dc11781f1890633e20f0c7b70f624c8a05ece190c860384890892d0f2a3934052c66b0d25028e0178e2d0ae2390c70c80090002012c8f781ed05be198c72580a3061200e46ba40a3805e38b42b88e430002012c0f686631c9603c47238e190c861064664873700121ea43d887b31bfe07840348c73191231f424185850b0612b425b857f19f232145e28c81190617840b58523252a156a034c7bb1c9e01a43c78e4c80d3193c390866b125600f601e8c4d14761b0c411403d8d8a1b1c52188228073190c0d182132242183c5e1402f801200040178737007a029403481f11c8619b432180a31c9602fc01c80bd1a3e47bc0f08309086a35d20f0c0011bfe08bc0ae8cf8817b00bc39b80a500d207c472180bf1c8e19b40048643031e038201cc267014a00bc03481f11c86190c0048e4700723924359828703c100e6034802f0072023e1438d1e807301a40178e4704ce02940f88e430c8600f400487b70f6600e425c80e111860a244208de3044e089467c8dff011e352c05380bc8147190c00480010f6e1ecc33180bf1a62391c68f84b901c2230c49c81ff04ce49b472482891bc6089c11280a283ff198c00081ed0db601146ff822f19f1028e67c80a31bfd07c60178737017e196403480a5005e002400087b70f6a073472387051c9219c435981f10c7619f43408e4d1bc607fc6b78d1e851713bc6a541ff838e192420d80e1117e208c390879b1c9507c6034802f1c8e1c1472486b3014a192432c80090002005489482671a62078668f84b9028b36c40704069828a1c140528069096212cc0178737017e34940d281e080d301a40a2803d005e1cdc3db87b3051207c427281ff034a3454113822519a6023c68b41ff80020ee41d78d3d1a1a08941438d4123de0bec06841f19a42012c14391cd09ca353a034c145014a00f40178737088a002400087b70f621ecc27281ff0e120a240f88e531cba353c6f3864901c20ac445f918720ea153437d86831cb601a46ce828b0f3e023c72c84990f7632da145cde7075e0ed4701835104463d6467e41f1814a00240f84289855e091634386fa83ff00bc0f7c737017d0516052802f0e6e002400087b70f62073427181451cc203c432f86e31a5212cc0f78e5703e319b435c41ef8f6a05dc34f86d682ef1aac544414589c6029400486490962051468280332312448449681770066002438c8e770bfa14120bbce570cda3d420a2c4e30b5616842cc85a7051600040368e62814b00bc70c80a5028a1c1470e40bf8f6e1ec405f4145805e386401e800109c613947118d43056a376c11282271bee33bc047c0451251013e37d8e22807b00f4000804f1a3603c4710802f0e6e0912027c03d0002023c6b692b51c4a013c0178e190e6e1ec401b8e21096a31f43dd8e2b0e120292047c02f007a1cdc3db87b1011e02fc710408f805e00f470c8737001200043d8808f18e631ac36384b518960a1c68d408f807a023c70e863f0cda00240178697125603bc22280010f6a1ecc24c81450c3a198c0bb8e2703de376c89b857f220907be7128e1d0c7e1a5c49888a9021221ec0f18e150886364c19082ef02ca0dc20bbc03d011e387431f866d001200bc70c869712561cdc00087b10f6607940bb8ddb056a13946a14145811e00bc2228499007a387431f866d00121a5c495873700021ec43d981451c4e05dc0f28fcb1bb507968c380ef0836071c89b90750ec21d944118c890d8631fa0bbc0a51c31051601e802f1c321edc3da81cd028a18ec34180a4828b00bc01e8e190e6e000452284b51a62346a052c4e31c45023e32c8009000207340a2403d805e1cdc00480010f6e1ed40e680a5007a196404784b1086631aa047c03d0cb20294047802f001200040e6879b02121edc3da85990b4e152c725842d0a5a29240bb403d814a023c01e8109005e1cdc00480010b32169c0f286630a9607bc33681f11a8a392a0f8c065221e40d20f7ce431cb212c42968c7683cb0294047803d005e002400081ef1a6207920f7c1ef014a1924047803d005e1cdc22280090002390c72e84b118d6462424c88c3008a24e40f6826724da1c2472b41ef814a023c01e802f0e6e002400087b10f6634c40f28e43096231ac63e8c7f0fe231ea0f2c6490cda1a5c496912100ca) (ReplayFast.packedGroup 6 0x1cdc004803d1c3a379c01986490962071c02e9189117e232441e808d0446380c3cf8e590096395c02286730055012e3d88709171e1eec72e40459a9e139c72b402b9c3a192420c802b1cae1acc41187210f2a396a015c2b1005500f601c800500b213f439b800900021edc3d9863f007a376c337822700ba33dc0e4892b052a03bc8ea8045096a346c69881a50c3a350c19e804e808b0c84017805909fa1cdc00480010f6631ac63f828f1c4e1d942bf8c78807b016401c800500120c8c890892d19ee00f41178dd91ea219ac3ca8df0807b0024002803900b23f041914039805e15c4211800500121edc3da81cd031e3884729803300723984342863b0cc6399401e8deb0cde089c02e8848807b063c01780391cc200040514039831e388402c802f0ae2394c0e680451bd60c1c3318e6500fe0004945868d1c6e00f42598d250096002414381e9224e0b7c2b5856922ee0c2401c4045831e016401e8e210966349401785711ca6001401984fd0e6e0024113903f034a354a01ec05909fa1cdc034802f0ae2016427e873700ca0014019805922fe2324890883d125a063c321803d001201140a48dea808b190c01e802f000a00240e683070cc6399432780e90f2a078c0478e06807b001402c84fd0e6e002411780bf1c0e1e5405280e8805f016427e8737005e00f405f8e34807b00bc70b803d1c62016427e80050106126439b800900021edc3d984b1064631ac8908227125a377c1448ccb1c7100f6002802f1c2e00cc02c84fd0e6e00240e68659007a38d432484b12312230c49c80bd04ce49b40228e38817b00bc70b8059007a38d42588005006600243249189117e03bc32c841900021edc3da81cd08fa44a400a863b0cfa1a0405e8e3d1bbe38ec225830b1bf501163db87b50cf605dc31d403d805e15c470b865900b213f439b800900021edc3da87b3039a03c437e8d1d0e1a38e42598e3f02ee18ec33e86a1197238f2002c005005e15c467a826904ce385c32c805909fa1cdc0048001017e34c471a8d1d0c9212c407088c3127249b43828e38800b00bc000800519ea38c402280fb1a3a0264017818f1c6a01c49bf803c81f7016427e87370002057201ec059005e385c004813c800b016427e8737000a00f405f8d00807300e407d418f80b213f40f74069817e3882032c0bf1ca50016002803d8002120c182400580d2108c02c84fd0e6e002400087b70f6a073467e8d0519de18fc3428419096218ec3318d0703c2334c0c78f51125a24ac89091b5249a01940d18431000a336c171861503e2339c14391ef05be0c2439f8ceb044a00f20f8c685251601fc19091270a9a15a43b58d08831f063c67e41e18c7e1a74890892d0d26063e3378ce7014701fc873406980b200240348cfd19de19a40518cd3027b04f434e40a380b213f439b81a509ce335a034c069014504f6890813c8147028c022800103da0a1c022800103da099c31f80590012063c68d84b50397332c85d926c831f011400081ed04ce19a431f8059001212c40a2d26d126e04f64968f508147011402c86b30012000470e8649096201a40f68d3104ce0514690406980e61874465405980b201a401780a3055502f6333867b0cfa1a0471c8e3d1bbe1acc39081c71045028e03480090b420ebc23d8f8d26dd016603480591276016403480bd005e04f4051870b1a0902f602c8069017a00bc09ec70b1c7102f602c8069017a0024000818f0f3e1c2c7388033083218fc3d887b3039637b40e3866f044e017467b892d12564484077847b0f2a04f48ea8c7318ea39cc361875e83974a2c19083431ce619ac39086931256493423d876b0a9a21120e4c22700ba0eca0c7c05900d202f431f870b08f61a440048001075e0ed4705822f031e36f4288834f1b4a37b462c832b052d063e34686891bda2fa4739405980d2063c02c81e10cd202f431f800900021ec43d981c90396448423d81f1045e31cc63a871d076e00cc070813d0d8e312c14382c71a5e1fcc63041f1817a18fc00485a1075e37dc01980e1027a345c25381a50b45072e334863f00122f0a0e4c0bd0c7e00245e18cef017a18fc00480012242038466981c91a61063e02c81e10cd202f431f80090002063c496892b224203bc3cf81cb03e233bc68380e10346334c0fe8cda83e31e7c89080bd0c7e002400081f1067a376c6f780e1034634546b481fd850e4dc20f8c0bd0dca44840fe879f0c7e002400081ff0426071c11381f10909084e6ed8d3d01c201e48e88d1483fb18fc00483b9075e0a5415b84851bb603840198d1503fa04f20ffc63f1bde07fc14a848483ff38946ac80e100f2474469541f1852a19a43598795224218fc0f88721124a11ec51f41f19c4e356c070807923a234b20c7c0bd0c7e1fe202cc1e10cd202f431f802f0012385c67a8059031e002400080e11a3a0a1c8be91ef1c760c240d18d7080b300cc334863f001237ec11791fb125a24cc890921701c204f468e84a7034a351c02c86a483c300bc0518493008a1b94004800107720ebc1198dc91bbe351c15b829b1681028e00080a283971a3403f847b225d072623d831e817b00bc05e87171c6902f62b8852b0e16002400083af076a1c5c73080bd08f6072407487950ad24d9c14741c98f6631d43eb871d1cdd02f638b80010146340400487bd044e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119404883231fdd12164c28033139e17cc23dc1b7132102fe01980bf139d023e01989cf0be617bc04744518b7a143c08785328893108c00e801508421c0c04d83b6885f0ffc0d540d381a600cc4e785090dfe022a069c70b137e0aac16384510556007438282c921ce005431181ed0c621b8c01180d3084211244ea899b132a1b1c2174477884610842c2857d0b02284450f8a1b0856111c27f908c88a300cc4e782ab0dfe213a155c2ab136910d62c28a74885f10bc21a8221204612cc7984435a14612cc7a4442fa0a212cc79d43bb9e7208847a242ab931606f44c240338dca0234019843505560eec2f089bf085e26d42da83e9028a1f82224c98b0046005406689d5137e18c4311899b0dc602e47a344458da20c0a048c09114e9110e2808442855700cc15542e38846007400a84210d560b8c24c44438a062a2221ccf2709663dd221ac08d13b510ce85090b308ba3c42218d08120de116c83d43bb811a0eea217c9b50fea276a213ca550fe2293a019c70b006504f654987f1152d00ce046813d006610c41ddc6310c560a2616086fa84873be42178f0480671c2c384808d084e1bfc21084d9094e18c431184232142431485986490e0a43041dd866d0066487c10d82891a624a048304033806600fc78880c9048634c2213c425084213f437f92dd09b2005401180cb13160b1c213443188622adc3fb8a8688631fd43f88a84885f116c78d442d909a151c9724427838226d21ddc42308424284859845b21810ede3b4937c876720447b84371931606d44c84343932206e44c2433d94fe111c53a42fd8846108419e909908b607862318eec811b02340f082fc867b108c210908d00d242aa191c42508421c0c37e92dc863f237c48e430b8fee1f1217ec1bb13210bee20392f484cf1b7c93c41e180460782046c2fd136a0b2404689d503e2008c00a9033019a26fc4c583d710120fec3d9899523ca2654318862b0c46108c00e801500460b1c16081ed133603ac4d1821504ca02e41de826703ea26bc16889a903ae03247968f230e1613bc79942679e6e3c9479c84ef0e163cf2046c2c9130a099c40483fb25ea27242fd8423003a005404c8995011a14344dc8447010e3bea046c01d002a026440483fb25ea261401386ab0b06271417d838506fe1e543cf89a9025a26bc0ad85ad021e1cec0468f8085f726543158623003a005416382c103da085475d42678bf618e4318862b0846007400a863504ce141c17d4267930a20241fd92f51392108c013801d002a026c4dc84470b0e173c1648995010e33cc133899102ae04e475742fd8c7218c43158423003a005431a84fd055626d428189b905f71aac21c82e38592026215ac6ab09320b2446342ab8a0226fa0f8c1f122150a5e3a888111099099e3d990ee83c317e40f042418dc24be2119c6df25f1085e2ec83e324f2091c10b413d8baa04f210bc6e1107d084e0f2933f1dc907fe37092d683fb0f4440d818e83e300540119033102a22b406741ef87c606620e5c3d1039507969a0846308d241b20f0c6ef080e35220e5c2d106ee0c620e4c2d106ee06961fa834e8347177c2808912831f0fe4964417794222a2405c8a5682bf2a6c08689f482bb108c71f8421003a005404d9390829308b46724145a2ce17fa09ec42508424bc2097c9fd037a287a051c5cb0f62109421380a281f705fc2e6804e81c31fcc54940a38302028a05fc5f3053902f600e8015013502de1fc92ba814b0b1406740a38be616ba048ca77085629ea047c9fd14fe06dc519408d826e04ec519408b8b924c32034c4691f9101961e8937680b3100c0d5405389364322027c7b30be243ea025c28101d50116087810b181900e662a8c07021a2ee201ac3d5107100ae0d981bd176100261cf8190800b00fc95140038b964d7a000c001000a31bc1d383b5000600242438240801300ac01a80091c9500d60028543007100260018005000231bc1d383b50e660c642a28038800700ac00293810cce000463780090616000c0228e4b0c821a4c022802b00020014637830b1c96000c9c080350d163934320872105be24b48da87430a4200e2022c003000a4e0401a87b708421ed433291a1000231bc185866705be014c0049329090e1e8c4678521008a398473b8e710c7e1eec34991b70e810116002848705fa129c029932900064e0401a868b0002199c435826700120114074863f028901160048001000a31bc18580532652121c3d182fd094e000c43582670f66011473d8e6f0c82072a022c7d7170d000e0029381006a1a0400140358f2a00040028c6f06161e940018035090e1e8c17e84a7008a028400293810cce000443582670012342c39a8d070f7618fc34990bb0c150116000800518de0c2c3ca87a5000600d4243835b00564e0421480450d1e111404883b7044e022a022c001000a31bc18587950f4a000c38580358002001405b802b2702199c63782df00121ec43d98e4b1bc6191c0978e471c9a1904390848f08ea494467c8e2d0a42089c3a181e51289000e000800518de21ac83c8665105200ac16f82671c8635dc6908487149a00d417e88cf19fa129c2908002807b13942aa4039825e4942015c005005613f40978216805f38c42718e56805713f43238005805e0014346807f02be4392002c039005e15c4002805909fa) (ReplayFast.packedGroup 6 0x13e70880011baa03340698e5f1cba19140278e7d0cd61a64496892b228203bc8098d85247e37cc42592271c7e480c6d5404f802a393c3db87b5025e37cc0e791ab1f961a2c31d8d2f009e39dc32e8669264e38aa097c0011baa19143378699125a24ac8a080ef202630946c28dab01fa01bc309823b1c7d034e0668e110002375412880d31be608746f98e1101c203ee3c88e7c81c30ebc1da875b06a24612069d1ab0e22013a066ce4f1c2200046ea85ab075e16641da80cd1be60874069825101c238ac22c8e3f090221443888dab06a639f473784d5065612c462d40e19c9e033406982511c2200046ea8df3043a38440008dd5074e0ebc1da88ab245648243c883151f7e36ac1a98e7d0656313a069ce5d08be119471f8e2b10a248ac3d340cd9c9e0ebc1da8fcb046e033472e845f08ca38fc71592090a21033673b8e4f0f02139c6ae40a3800237540518e111cbe08a410e8d0b1be602fe0388043047d028e00a821b000237543db87b50142342c116821f1cba37cc0e7823d0d0218ec32b871b1c5616841d78e4f08ce4dba047ce2b1cde00046ea83b90b560e9c2cc8d2f052613741369004809f39bc72780011baa0ee42d583a70b32136c6978293096a09b46464045820243f401cc39f032900de7b98e9502c23aaa019c0450071009e5d88bbd03662ea2011c011240900762f287ad0a1e16cc2ff891912e223fc3ef87dd0ab20e542744015802a0d0c4e74015803a1fbc01b8423004e0054210934d0146008c3018601027a013c87d83b5074e00042c2858101a60edc3cd87a5062e04b40ca82aa804700dc4da803700464d2c00e80fb13b6028c3f982fc804700743f7808b014600dc9a68033002a008c2f980d521f6171c2e485cd0b0a15f405f808f019a034c4da815f025d028e01b801d0fde009c00a80a326964b94216920b0259034e01b8a9701c229d200ec343139e0aac2e6817f006e007400a89b5130a06dc4c885f321f6161404d89b901a618140ae42ab806e0aaa1a1c037265d0cf64b88114809f00cc02783ad0fd504be21181bd025e27d427f8fa882bf057c097c447025d057e0af8423031213fc7a142fd946e06dc50142e38be21f92069c4230842034a045c5990b42181a01ec3f5007900de16380370116273c9958984856b1fc493241ed902216a201ec377254100de15a8015003a00dc283809b0bae00f41ea8623004e008c17182c1059245340f689951d760e14096819485c71c6c01b42b59036022c4e7803d002a008c067834307aa009c00a818f025a4dd201ec81b007907c6700821f045a419a01ec5d3222a05fc01e90fb0116273c318801d00460b04132834307aa05fc1fc85f708823a2c0bbc17d077904f600e80150926026a046c22f04563b32025c3fb222500de0258037130a022c4e7932b222e108c00e84210569012e02589b90116273c04680372066005421284210046032c26b84d90b9e1b0409e89db13aa262c4e285e11afa140c88d9174827b00dc04589cf011a40cc09e404b8116273c04680372066012c09ec9db0fe22752025c0371372109421092dd07aa175c04589cf003a065494185030846108417e870d086500de04589cf05c6110c1718423003a0054210804b027a42b484d8037013a05da01bc03704a21084025813d2136108c85682e302ef3c2422e89b8827b1c4401bc2e30c62188c013801d002a008c09e86e305920b040f88037019e02748a680c905fa29040bb83ba827b012c1718423084242b484d90bd08b626e2025c0330d82012c09e88150e3d04f602582e3003a005409e82c9013a0bf2025c6c10e32012c3cd93628647177c489428b9e22087c830404b937e2754363899a807b012c01e413d9512295c3638a92807b00f42d083af0b32022c4e780150046033c88a90dd06e100f6211803d00021ec43d9808b139e18ac00e8015027a36e4283871d05920b0438d8e3f084e085404e8e31044208b4673413d807a022c4e7828b0842350c3d887b3003a0054283871d1aba04f422e845b19ae3f1c6a7428b807a108401984ef1c46141c144845b0e36395a144c5a1075e168a01ec033084600f47248e2d0516012e31886230c5618d4011804a807b18c4311862b0c6a008c01e804b8582012a01ec033007a0a22045c81d01160c8c1fc801d00460b048de432381160c8c05fc6030b9a172423b8a14817b117c2358eea81170cf4300808b0a1602f44c58323030226e405f90fa867b194c045898b064726140d88990851300cc211859081a71d747168cf508ce385a05fc42308420ebc1d383b70f4a105a047c027002a1604094408b858e05fc04790fb0c020dd400a8023019e022c31882c104ca00741ea8195004e1094164803719f6453405f8411003a005404c8ebb132902fe00a817f004e4ac493985810259023e1ba80150046168416386070a12033a019c6310c5600cc4e780d301f60a2401989cf01a617340478323017e1fbc30340bf8e120c8c05f8033139e034c2e6817f011e43ec21184211c5638fc727845908690c8e05f8033139e034c2e6817f011e43ec285844914e902fe01989cf01a617340bf808f21f60e9c1d7801d017e45747ad8196817f11ec4c240919032181a047c08f0066273c2f78027003a17cc0ab860101a6108c21085850b0202fc2428a2b13da0cf409c8fe31fda)) (q (ReplayFast.packedGroup 6 0x2260e783071c0636740b5805b0002371401882290cc239647b28871242e0222035c06b0ad62112066d1411eca1e6472c406b9c06015c67e80cd00d5015e38e8056819b00041d383b501a603349578317013b014404e40cd8002371470183a7076a0c5406640d38002371470183a705a603f4066c79d1aed01ae67e83b702e62b2201fc0a3007e01ac11b80a080d700046e28e031bce08748c080110086011c6bb8e1d033a21a407780cd1c5e15b472d809300d6480c71840cd9c0600046e28de7043a0ebc1da832106a244dc3098e30807f00ec051871d1c8600046e28e030b560e9c2d083af0b320ed40d587150e12394c01f80cd0086011c02083151aee065470e84d51a420bac0c484b1182503367298e43000237142d5859900da372416282bf239e348426d84b504da2cba04fc09f08d61194677409f813e33e2051c7a30075023e00086450c82373a03fc0011b9608b4682405fa70e045a02bc6cd1c8633f42308e30809f379c6ef845f1bc500be0178e42807f395c72184e71a9d001601f914103ba448400281c508321ec43d9804f0e7232ec3738822807700ec0518e5c809f00fc8909141000a1cec0ee403b807638fc07d8d0b08c600046ea804f0c8a4784231805f000237540188566809f013c0008dd5045a033201dc0011baa00ec0518e5d0442015a01dc04f00761e9472e403b809e023c6c2803b228224b403f8e7d0cd600046ea86450d29023e0008dd50c8a034c2d5859906ae151432e90031cde129c0478d2f09b609b40ed886d127249b449f408f81a6151480183570c3a03742668e4f08d6023a06ec5a1075e03749b7403b8002375401d879f1cf50376069807f1cfa013c0008dd526ba18743cf83571cf6361432791450075034e06980dd01f23e346d540f98b420ebc099936e81bb393c0698e2b00fe39f466887b70f521ec43d9812f1a5e03746398c75027a31ac25784b1095239bc14692cf0dc61c44625935d0cb61bfc72e92651b5639ec73b896d0e42193c3ec88b1125603e429185510a2504f606980011baa38ac328803f00fe39f42d58599094e13543888e5d0cd6487a06ec0d3000237547158651007e01fc73e804f046a093c6f98e5d0cee0374253921e81bb01fc73e804f046a37cc33b824f1cba034c71587b1027a12c4737828d259e4d7406e8daa827b00046ea8651007e487a097ce4f1c5616ac2cc80b50966135c5bf40fba486013a069ce2b009e028c72e8469019b490c68540a38f4a013a04bc24d2429023e1b98d0a80ff1e540274057a1ca37ca027ce11009e342c03f80971cba015c05180011baa1914114803108c647844969141011d015e0008dd5012e3974322807f00ae38440278d0b045239f433580cd21ca38fc231849123c205ac0b8892b1b5636148c380fd0e024cc2066c0971cfa1e9c72e8e11000237540278d0b045237cc129844b01c221d423491411c56404c9578d84812f03ec00a807f00ae38440008dd5009e342c11480310f6e0ed42d3879b1cf63d9443480ef089637cc0e78681205a497203fc07f012e38fc422868d075e0ed49ae9342812f005403f81cf0f6e1ed404b8e5d0d0218ec11c80cc811f023c0ee4097800237540278d0b1c2205cc248407f864238440008dd5009e342c1148031075e0ed46f98351069e184c06940579c2200046ea804f1a1608a401883af076a015c190809700fe37cc1a7807d01a738fc89b887522823d9473d8789011e472c72e407f80ae013c68587b70f6a16841d78077040a01fc1078e3f0502033472e84630b45033670880011baa013c6858229074e0ed432a8657262639ec9c882ed18a1025e1d783b506a201ec1a940579c2200046ea804f1a1608a43db87b50b42169c02b807f00f638fc6d5816b012e39f42b9832b0aae317465482092722118c14086571cb9025e03f8e3f1a1600046ea87b70f6a1a2c14086a70922397202bc0571cfa025c051c28f1c7d025e6f9867900ae39f470880011baa013c685822900621ed43d9878b1cf63d9443480ef114a484c6d580750ada35743c2829b0d0639da02bcdf300ae38440008dd5009e342c1148031012621d48a08f651cf6028c03a807d1aba38fc04b84ef09ca038473b8e4f0e06094a051ce11000237540278d0b045200c46f98057012621e490b8dab02d6022204bd23d2721023e0008dd505da1e2c73d404f809e025c1288e5d019a37cc0478e11000237541d783b525063614809886901de30946d591810022011c715845b1c7e21442b5835102b5013e04b82511cba03346f9804f011e38440008dd5074e0ed400c800d00e601bc71f8dab08b6245c7158875247a450418b90131b0a02762a2812c812f03346f9804f1c2216841d783b5012e01b40378d5d1b560d3c0d78298812f013c70880011baa0e9c2cc83b5012e028c04e40cd809e38440008dd5074e16641da91ab046e1134051cd2f0086361418a819905d60624603404f809e38440008dd5077216ac1d38599076a086c0518e5f043a361418a8df305d646ac03887111a5e122c737829309ba322c715408f809e38440008dd5019a086c72f821d1be646ac03887110916023a066ce11000237541d383b5019a37cc11b844d0086361418a92a8819b013c066871b1cb9033670880011baa19143378699125a24ac8a080ef202630946c2924b1b55) (q (ReplayFast.packedGroup 6 0xde406785810eb204b42248585059249fc1db82ed08962692176c0cf002600942c0812d1a720de431284490b0a0b241db927f14ce291c5458a17010e042c2c282ec8897043c22582ed010e264a176c62d003607342be845305d9112e0e781cd151e28f439d844b1d450ede312801324fe009409686370eb2073c0e689e713fe27dc4f789e30e760edc4f8842b1dea414c10f9024876f27bc316801b0b92142493e912f076e04444ee444b9f1e087c7ca44498026006c2c2809a888705bc74840cf930210cc00980250b0204b42c2857d134a17340ca83df003618b42298625002649fc01289550042270404d89b7019e043c28483b6886b1b1c61f4433930226c40de8986884f0e9c0ca44258356100c0754423848a462a1dcc7f313ae0ee48b041a5839e074c0d2442190060bea1ddc76506690ee600d80210dde03aa1bcc585136e00942c083030b0a004c00d809b06f218b42be84530c4a49fc09683b9130207344d2810f05da261c4c983bb02e606f47cd838913610eee231845d1f4a05cc3d28f9885db3a6474b8e9308b63a743d2879b1d2a0bb475143b9804a16042c280130036026c1bc862d0afa114c312927f025a26044d28087021e0db474c8e971d2a116c3d28e9c876f0edc1dc8fa908ce3e821dcc45d08c23e8a1dbce991d2e116474d43798b0227021b9c17b0bd6126c9554129802600940e981cd062e0c543ab812886e305fc3d883e322050d0e0bf83f507aa440a19ac2cf06690ce62cb86be84ff1404580417787f217cc7ae936d11a206043d883d7109e205c20b827f02ed0cae16886dc862716043ac43078f5616f445742fd897a163c29842f188064572177c40300290bae066894085330f542e6830105320652174d0dd1eba044a155ce2f0022460214cd36d047a2342147c2e91f890a262f8880b07f61fa2127c6c122e5091619e88b6802b17cc8ae8015035508fe3e785930b361fa48818106847b02a40248014847743741cf81968473189c1bd82d10c52187406e42358b9617cc1f1819506024c548ae81ab0152005210cc7770ed9083e03c913084131ad4342803a840b1ecc20390fc83c7143c2ee855a83bf1adc05684a4802b00544594035802a00d20edc01525b1071600a9324833b00546c34171802a36520afc0150e91052e00a814a82bb00543a54149802a35ca09ec015123d04be00a8da2822f00546fa4113802a20e2083c01509bd03ee00a879281df005419c40dd802a340a069c0150de5028e00a88b4813f00549884093802a4c62047c0152615022600a86d480ff0054895405f802a40b2027c015236500fe00a91a08077005431d4029802a00a2018c5f50eea1f92017c37b22a1001601d80a3005e001401f871d006101062a28454806301049c4879900820ebc1da834f051e013c6ec8df11bc6363c235832b19ce01cc018404f80820ebc1da834f051e01ac348804f013e01cc018938d192e383a018c001076a0e9c18b83af069e2d3c9418030809f00041da83a7062e0ebc1a7828f009e4e345a7803100a2151409680192506094c589404f80020ed41d383171c1e36a4027832702d22f2a027c0011c1e37441768e7880831a441d783b5009e1b3402f80470f1e0d448c0878f0d9a1a4402f8047013600041da83a70d9a1a4402f922b062e006404e80890062117c6fd8e3d06522d3a01fc005005e1a440518001074e16841d78599053a168c9b78f5d0082094c01f9181032e003c02b82bd01d5015e8748b708083028c017800500d62c5a01fc041201d001606e80a3075e0ed406980a3000a03ec06e803b005e43943cc8001076a0e9c18a803119221ecc64e86a303c601ec01f821b21ce1bb403f403f800200fc6fd8db91c7638f46b880930c9d00fe047800123c224b48a0803f19c633ac8098cda807f1bb407786a91c15001601d80a300020e9c1da923f000a1e6418b40058076028c01780dd01f6041c3cc90e5011e00042d585a10b32169c0028db31b6a48cc1898ce2800b16841d7829d1eba0864047811300ae00fc336811719d63834707822d0c9e24b449580ef000a382a08bc08f05da0c4c6834113979e044c6fd8ceb029237da089c22b02e633d46728cee820f0ebc1da80510a8a49fc30e914f003203f4896878f06a503ee06e803b014600bc87280fb0e3a1b3207dc3af076a034e038823722e2034a077c7b70f66091206ec03b005e43940e78691077216ac1da85a7055a037403882372356498405980ef0e3a017c14440ef802a4824023810681bb0abc01d80a3005e439415682bf0d22000438e80ef01ba01fc277872e81f3143c2de853281df1b3458b40e1808e10f206ec0011bf608ac6dc40d386f20d4c10840cd867a258a049d145202501ae000809300d636ca049c001045608946d740899c9637fc6cc8ba71ae901ae11582211bb100be01d8719005d015e71d82ed1bf500fe6fb82ed1c4900c600080311b66373c1778d668063465417682f11ad500be0008dc50146380c01d803f19fa08a4018806b1bce017401780570112396c04980cd10e902266f380011b8a00c470182290c2636740b583270f0e044c72c402f8076028c01f806b1bce00041298e031b8a33f411483af076a038472d802f0c2636741a79284805f00ec38e8709005d01ae2d083af00d64dbc67e806b00ae022470e846703bd) (ReplayFast.packedGroup 6 0x106c46a88f90a620424087816d19fe11b453240458b9a17cc2c087b122164b9498a880f241604b493c81df008912de28884b713bd14460de898883671604288854b036627840de8a06836706cc0db89de8a9716ec3d6841f083a152c47a88fb11fe235c2af817b0bda23c22afc585053a106420f841b13c228c42f2855b02ce13fc236454b8b9a16ec20c841f0a5e14c4399810926c233fc0ca83df0a9627840878a248a971eb420f841d02f617b40db88f1140227944b187f324c914462888a2e8a6f44049324535a37e14c2294d10b266e1112288c1b713f1132e2a5843c898f17341ef885f047a065225bc1bd130512d62e285bf155112c618689010ab512b6480849191ee14c2245c5c903b511ee2f985cd0c0d10ce2f3817b083e1074183843288ef107c20d87650abd10ce480839c882b106400187330696042469c8411a066284a1dcc5e7036e23dc0bd8419083e0c343d58aa9150614c40d881091a7228821cec41f083604e42ad43718e66000a15bc20307020ff406d82b6869714d42c585368687422478d822320cd0c4e18990a708ba42e2189c46908c6425a186c41d083e22ba177c5f3029606aa174c4cb202901160bf80450b5d0a661f1931685270f7c0cb428b859e496a025c805009509f613e828b175e04445f3428b8216043c60d427d98222f3c0868c9a8027004c1a5423d802608f2104c013041108e600982ee802b004c00a421d802608e20f8c01305d1074e0098298806b004c01a40638026018a0e2c013038905c6009817082bf004c0af414b8026052a0aec01302b905260098148827b004c09e412f802604ba08bc013022d044e0098112820f004c08340fb802603ea06ec01301b9034e00980d28147004c051409f8026027a049c0130125023e009808e8113004c044407f802601fa02fc01300bd00ee009803a8053004c014406780ce494a0e8c5930355073e2ea839c839b1dd43f641c187e243820d2cec7034a418c10f8f12834b08b41108ed882530a2c06440eb9c82413480d821f1dd1033e10e9066813342248268221203501ae1e692650d8e3f4a030c1f11c0240341139042804b16dc8348940804317cc23d8d48803715942d74013819e27440e7801303a6073401080eb05820b24163899f1326265c00d89870196018403589a503ae02644d583f5034a0d4440d80250eee272c4eb87f11e6a406c0c48e41092e3e42035c0eb07a2018400d812880c303ac16380130042006c0658987132e0b244c982c1133e033c2088413082a01840eb8385134901864e886250c6e07340359103030201846e98d13131a1eec0c481b51b9a35944e5830d062501ae0e7852903ea0dfc4d5401b81d60b1c4cb82c913260b044cf80cf13a205fc1ea84b513ae006c4d281d700d6104420a91030a1a1fc401289ca80d703ac16389970592264c160899f003626940eb83d5039e02644d5834307ea01ac20b87190a2102660e781cd03ea0d7c7ff401b87aa264c0e7801300360734010809913020e140ce8ebb0f2e1aac7b889b71356021c71940eb81d6267c15d843303a212dc17885cd004a076c6a840eb9362033c075837103a103ae067843313a2070416289b103a203ac4dd85d708ee076e2f98509012103ae0e8899724ca03ac4b141d183a226c20e0c9b1038207464c681b71301070606789b10866264c4e882950596435c4dd83df02fe18cc3168625039e18dc0e983b903a21c4438d86ab038200140ed827d07fe26ac0fa906b20c212c482a41d183a20a4c1ad836906c6131c4d28d3713550a4e1e1829323150ee64d8881908ed0dc61dc89d0852722dc075c971052a006c010811501d645844eb41c183a207341ef8292819f033c16489b10042124440689cb0382085c4c340cf86e2008406781ff131a261c0da84ac86e312441b843e188060f821b8c9cb1362122c0e0898706e2100c12082ca8adb1fd45d24567901e3d9a1a5c0e501c600a40a58834868f0d2c1a383bc81cf4cdc18140af80ea02bc07345558cca20a22a9c61d087d02be07581a1015d15463b882d906a5152e0069130815b02b426190268a8f0f8c996453f802200340ad402b8fea1fc45f04027804e14fc5fc802b184514fe0d881b7181105761bd815c85db173c17642058bf208120c7c3d1031d01a623280688a670d84900452b8cd225ca263c0011cbd125e021902a846b0dc411a40bf892e02fa0cfc5ed033d0866401821883bf131c0ef447f88fe40da294c0011b5d144e0008d888a2300046e2450d80023752170c3cb05c10e4e7ae8d9e87230e441c940dd87fa0372282c1830d7913a63a98e1a82bb0ff40ae44e782f63d4a1d8d015076107161ed81c4822f0dec08b44e587e2438a271cd2725c1137e1ad904889bb0b6439844d58e9e401a269c7fd048d13261fd880525e912de23b89b0896b07440e987b307f60ef2257c1f51f2d0f863d883e0895b12444e541ff902a40cc1eb85d903fe3552254c51f10dd124e29c85648923482c01240cf83021ec4067448b931a272c0dd89b0890b1fc4415431d900216b218ac31d0f3e0c52240c5f3035511ee2f892ea88ef26040e189ca88ab0b3c90e430b8b6e0c2a226c1330ab5112e2f087e088931e542d641ef8bb207ba1dbc6ed01be436a1bcc97502290bb62838d3a819f0fe41eb9102804b189400980250c6e)))) (q (q (ReplayFast.packedGroup 6 0xdc6290854d0042161c01e834b08360dc40f1c5b30832107c20d816702da12b40f1437188ea123c678434b8b6617943d68419083e12d40ef88f506e10c361fc81d124f900f601e898f06960c344ec439d831e040a1a5c02106962004559434b869627621b8c1610a610d2e0e1880513650cde20385f91b764dd2186c0d50dca16b43ad841f083610742f18559120a20bc6e384fa839707d419b4141a482442c972823d22c100f601081b913990086258857d073a00f401081411562287414483fb0395050601e89d90696050425841cb8f2a4ac2010c1cb06e200842df8419083e12441864371804215f4307430d861a072c2be84b1007a2ac443186e50696239c20d841d09ea17ac06b916114610c360e5857d096200f4558878d155e218c37281790696008420f841b083a0c1c47384f0839700f40e585e7061a0dc409c8a0486e300842df81790962106420f841b0ab6077c48087ab11ee2ad41b8852e861b179c01085bf02f212c4290841f08361e34144875b0ab2157c48087ab077228020e5c03d069612c40e5834b0962008420d841d11a212749b641cb94720506431859b051100f625880210832107c3d6830d0bca10540bc85bf096a23d401e85910abe14c429781330eca0424088873326da289c0e58a24807b105418685e50f5a00842df8179036212d447a81870832107c2c8855f0a6204cc0a0875b007910564c484b103a6263c25884330b9249f40848415061a008420c841f02f612d42b94433882a0c341a584b1004216242d1844d1426074c516843313e5113620a830d0bca12c40108419083e16c40bd85ab11b2237447f88f9089a173493e81090a611136258841f0836281c226936c8b570d2c2588419083a16aa2d8c415061a0d2c2588419083a12d446c85ab897612f436380b506ea0b1c50445a38962106420e8aa114420dd40e980b5146a12f40bd84b511b11626186834b0962000c399884f0d8217940108419083e106c20e852f11ea23ec47f84b511be156c0bd84bb02664db45164415861a00842de85bb0bca12c420d841d0b12284c55081d3058210545168a5f11ea037c37688e509f5162625880210b7a40cc4e9441194424b0c539430d8f5a0e7425880210afa0c3450e85a307aa10442dd85bd153a091c55744118afa12c40e98a3102f6173493e81090042106420f841d0a690c363d6834b096200842be841b083a05e42df85e9061a239c27886ed0582298a1cec81d09610d2e258881d004216ac2de89d30b5600842df85bb0962104425880030e660f5c27e85ab0b62181c2f980210b7616242be841924fa04241a588f511fe091c54e8a2d073a27ca2d5c4b1103a13f42be85850b562a343068a950c1615f42c28a8d0bca17343098a0e8c1b15f42c285ab151a13f4258878d05122564548875b0b9a1eac50781790bc6157a2d5c4fd096200842be860d0c0e25642f985ab156228e427f8aa32066185c55a45ab89fa18342d5860b8f5a181c2f985db0962008420c841f0836184c305927d07aa04247b8853111ea23fc25a855902f61d94513460b940e277c0bd860a8c271eb4258802102f2184c2af81df07ea0dfc7b8875b026623ba309c7ad0832107c20e81791216157c47c87650a6204344f5460d8c26183201ec4b10042277c4f58111007a27a2306c5cd0b9218342e584b10c2a178c27f8aa315420a243d5875b0abd185e2198a048c2b15f427f8a9c8c2717342e4860d0bd21eb425880210afa106420f841d121623e4298861302664db430a8a1d140e04e44ef46158042107c20c841d0f5a242c47c852f0e6614c408484b1021a044430a855f0eca27a40e589ea8c2b15f44fd4613804215f42c88a1d0c1f04344fd460d82f213fc509459b8dca1d6c2cd449d8266035c24e44b5883e10743d685e511e1008601084b50b0229e225ac5810969182e09c81de8b37107c20d841d0bc613c498285588abf107c20d855e896b27e42be859b15561e3455487ab0c16286425a8179154a0864538813b0bc6077a305c59b07aa1604555828910160fec3ca84168c1318042e6927d06ea05fc3d98863015a14ea2cdc4b10b3618240e9860a8c1316ac2cd85a3103a107c20d8609145e281c69383d5144a3dc44f08a2702760fb41dd91190ab518262cd86090c17160450c46098b56166c304813907e6168c40e83d51ee216041ce8a71121220b43b288a312ee1f8c1dd86ed14d2019453046098b0227e22d5c57d138d168e2be85e50bda28740e98a308b3712c40bc87ad0afa160455289f90bca06c4517936d02ee04cc25a81de8b231eb42f281de8b1f17bc40f858b8a12181a0fcc2e903f21f2a2b9c8f50a6112c601089b283bf107c20d84b083b71c9c2ad40d38e8e034a010c021137a17240ed81de8ae301344be443fa3fe44c430e800d087d152e40391ff1ec6152a11cc3df10be03040ca80c5047106ce20c841f12821cec8c94021804206cc4ec455f861a4ab2010c8030041152e37a82e2896f49041c98753204d00862f8857d080200840efc98f036e260a010c40724821d4c01041b38afa16044e181b3096e077c288c81908f5077e0d98581096e01144c185cd0b7617cc3d684a70b0a106420f841b083a13f430281df11ba12f405a90ff06020424801839f0a6206ac47a9389212e384c3f988f10bca2aba0efc419083e) (ReplayFast.packedGroup 6 0x9ee13d8285077913c60508eba89a71ab43d344c782b613a407e90fe8473173411c4007800e243225ac0070c3512c60038826895b096c0a54477a53a400c87f444187b610ca19ac3eb066910b6372869a8833031c22643b99b7e251c0ad411381ca044a19bc3fb100a4b22055c0ab08ee0cdc0bb8b77159e06f422040ab81562e6c19b8acf037e070c575915316ed02ae5998b9b066e2b3c0df81c315d62ddc4088337221602d4972810908ee0fe41f180ab109a49e420b90df163a1ccc360835b21da2d6219bc477066e0ee45bb8419173610b45cf924122c22b3c26381bd15d510b6567833705762d1c1628b1d07722ddc1f48b9d0fe60f0c1b78762883310641dcc2c7066f2e7419b8b7708322e6c40c8b33079a11dc56781bd15d611ec284870b171610b406a8b5907722e7a20cc41916ed0cde5ce8b3308ee12b45cd81d3103a1604575818f17260cdc5ac44ad895a2bac0df8ace895b0f54599847705820b2440d8b47163a063c7b88b59020644cc5b481d7173e07d43f8900d093b4b54108807b24f5123e06f84e488f334e41ba85cd02fe1ecc2f88863051225640568609259a16ba01ac6ed006911de23b8b05159e06dc5bb81b115d60f540dc8b9b103a3dc45b48159026e2c140db8b7705822d1c07680df1ea911de3f78b05159e06dc5bb81b115d60f540dc8b9b0b0a3dc416082c9053a2da40ac8b4701da2c74050813701be021c7424441808a2baa219c5cd0602065402480a8885b0f6c18085cd19fe047c0548d4d09d249a2054c3ff05de02a48ae433792de0cda211d2e5047a442a20fc73b059e0d7478f81091b76064220ec915184d106e06b93028833070c567441181ae0e76376850111d10e6608a850102890b8e93c80930dfe1dcc171433d8be617342038807233e1c2c3f5433797160ca62e485090ca50ace8b085f9080e1ecc0c08809058e1cac22081030df20acc9398336847f20747b841e38ff608fa003c00703c606fc4c142a58f4e1a9c26e803a82bf057c3d386a7054a00ea18ec7770802167416c91f322b61bd4378808f238a00ea16cc2d9267108fe3d8916d0b520f743a885950b261b64369823f020e0ea439887e50dea023a133c3d70ffe1f3a010c3f90bee008405b41af8bee027c0d741d18186031c01441b38bee14542e9817f0352437411d809f075e4a2201ac2550381001e01a8989000e078c0e88983138e11e43f881b90bc2263c2fb83f9016e0dc40d589c3029a06cc4d3831d0212047c133812f11ea0cf44d0431d8bee0fe47ae8371138606cc4d38149137a16dc1cc41d183c600d418e89fb03a206e451841d1806a0c744fd8aaf03c6001c4c481d104662a720e8c4a707c617642f087ad08321354368880d154a4704535810f03a238a43fa8249088229f218ec00703c6262418e89d3006217843d692e50212263c0bd81b903a24a3c4fc431f863e17fa18ec1e3063a2a0c0e18a00863b001c0f18989136608cc3fa85e108321074194831d0b6a17fc48d88db09761b0497c43298a020c760e189f2861b0f0c3f9842284cf106420f85bd0a6100c62fb80b707f2442c9728021847a06aa003c989006a008400389d904ce0c340188aad09922a02018c9c70b6e1eac20f841b083a17d43ba84c910024ba401885ad14ba1b9451485df01be05ec47984fa861b2abc2648a8284cf00844e681bb138e263c104c775063903be28d814d023649c2003c80d061a49e400386df1545001e186800704ce2a72003c3e31cce213493c85d9000e134c8e040078e8e196c30c8419000e184420d87750062082407786fd212a413c84787670492256c8368873065208948ea430d894e008420c841f083a4be426a900701262034360830d0e66104429788fb11be12ec2808aad073a2aca208caa515560e7637a80308733140420c841d0bfe244c48d899911b60f7c96d84bc861b00841868aa70b762a7a1cac52f2322248a1c7ce6d02290c362d985b51531077e201812f034d06ce2de81b283a3106420f841d0b6614d201ac035130500f61ea92c0806b00f40f181df027204ec01a8a19140e282c0e88a0d251e28843d585b721f2288c3f8838f0eb60c321c7c5dd083e106c42e855f105a0e54973430d941a281c1bf83ff02660d4c1d092c083a3070c0f141c9871e23c201ac1e303be00f423c83d5027204cc01a81950ba60c345174035826604e401a83d502420124517819707f2074201ac133027204ec01a927b131d00d60e4803513850726099801900f201dc0368399025a0724538439982ce106420d85451dd5077e0f185dd007a107c20d855b120206e44c484770fde123c4c783f908820d6c0ef884d24f222b486f92e522161ccc3608109016a10b4534916f14b1077e4c487ef0372263c220835b073a077c3f88aa90822349c2198a6c83bf106c20f85dd0ab6240444a8ab515561eac2db85d31a4e077c93e8a6f071e0e6416482c702120bcc52981d714b50e763f7839c891f078c23cc1c3136511de01e81e3131206e420d841f0bba156c41689770386263c4d989c306e217e41ea89d910564b044d6444d80fe450a219c5e507da1d9409d847706c20b3c867441586fe0d521dcc3e90fe60dac29b437187aa0fe40f8434b829611e201ec03d03c700844e6403d807a14842a680210832106c1a583711c26161c24181e319d9)) (q (ReplayFast.packedGroup 6 0x2b6c0d18aee8b13002405544058dfe1c2493c43998b6a0e62104d31523a64b92004c0091596070c104429986de0dac62942098012186c5b94171837e2b9a004c09f02e21fbc00484050c364b2c0e0c51b0a6d05c60e085590c16082430585f70012100c86e809f0382162420592cb053205c22c4c2c1158d0706316860b0012027c26485891b1a1b940e191610b56035c0e0462d8a02182c004851f013e18ac98a82c1064518ae2fd82c10dd1182e30580088c4b2c2c3fa8afc8c472c2c3f88b0881cf0f8c2ec910b262a4b9473380e68c370b04004461996be1fc45ae461796de1fc45b645eba51e1d142f546158406094a305c2c1203116ae9aa8b7a883b0ff48d243719876244c61540af83ae3e42004c009099202ba0f6c6c708390706305896283670fac0e040af836602bc5c841b3815e002420f8acb261217dc0df8ae700620dc45c78b890fe207f40d941c183ea0a7a067c0df038102be00480af019e2b04066803103722bda067c0af0012033456081b915ee2d345a585f726120dc43f88b3d168a11540fe8b3a819b2b040df8adc815f00242fd881b015e0f5c94781ed1ee2027c28d87e701a20b241fc80cf2532105c0668abf0b5617f45618abd1af2206c38b879f26c5033609581bf15b62b7c56c813f0c2a2b82057c0af019a064656987f115a903360578009103603340c79309013e06445698abf0f5609541e6926515aa2b145618ab912c60fc416781790d6102be00480cd013e06fc057819103932bc43f88aee815f0024066809f032206fc00480cd016e035c0578af0819b033456992fd0fe20722066c09f03722c2c5848af5056a1fc406645ab95722b1455e80b90b5507260e48aba84ff2c2457a827f122518560fa81d71f0d07b63a882d503da0e1404787110ef21e9a309c37f06a5072e1b381ca8c230fc43d691c28c1f075c1374135826a49ca0c8c3d507f217dc1b890f11eda47340fe81ab23a60642306cb2912262db2305c8e5062518261d491108b5707d479f4529a66a2b721e3caf101722ce20f2c08303c90b8e3fe82e2862714042d542f7878e0bda187c30f0625012e313804a85df0ffc17743bb87da0eea16cc77105b10c763fe831c866f0f4419b44a380da231a10ec3fd04390eee09d83ba888b1354222413d82fe04f2004c0090946070c5654009816600221e0c3c10372140461b44a38a0200221e0c50117b9001e3d780068707043464c42fb8782462a073ce6b266e04b2004d0192612002407382fb0706039c29b43e784aa2532073d01926124b2c004910b07c617647358e67013e039a1cec8e3110e4bca0a2c1450229002600480d70fde0e7459f8b6107d62004294439d8fde070c1f38ac115960e744008ad480131c74965800920310e0e04f832382e2070c5b98b7b16fa4c1c595417195a62b5455f9307159500260048559038602ce2808b72801315fc04f85f70166498c00481a881671c642fb880d0fde027c2bc81a902a215ac059929d03c22cb45bf8323170902ce86e83ab073e08ec2cb81910166400c0b881e107062dc2131c4a304c50026925800921b917ae073910a8707070c5608ac515862b4c1c18acc8bcf2e1c3f88b848b7f2d3406f8b0a8b632c8c3f88b2082a70fb42d840cfa5aa054c3b780ce8b630fc459e45ad811a3c6a2d5c5df2151164e2c9862e86872fbc0dc8c44819f054c70281ae81330264067822504564032142c343050a3ba4113904c819f033c8214293830644d20f2c1e5267d096e12d829285ef0b3c08582f68b47329c652842b1945166e2ca8d2287cf0f941f38b3c876310ec33083b08b23140c5a943e184b20f822c4c7fb05f504fe09f8ae9159a042c5ab45358b1214d4588458986d20d8c5a7456d87be06522afc2bb167d15662808aca85031e0c3bf8280850b0a141a14313800239120f0d09900d2078484642438626090a28cc5190e61145606085148a47026c8c0806d0351147e2fb840321ba06ac0a6812e866307d419844bb95ee06e4560441f959606e4580441195860bfe0dc8af8839b14045c841c987de037c1ce409f858e406415d809e83672d9422a8b54815f0fc41ce409f858e147c04f87ef015e070c3fa82fb15a902be3f780af05f62df2057c7d5048214da04fc51f21ae0f7c98485f70302027c0e18ac115962b142da81b301ae072456a87b3080e05049208f5d15a6104456180af1b76177c280849b03220bfc8e386c1251a258c47284f70dca0732208c40703e22b340a0841f15a506ce9848ac507be17dc86e81a903660eac0a68151159a0a4c0149315018a3d2c569819115861cec08482cf06ba3c7a0e4c3e721ae1044565409fa1ae0f7c98485f703022b1c5b08b730b6a027c2ac8b7d0f66101c0a092411eba07c45bd8b750f5611545a88dbb015e064417f85df0a02126c8e385ff0d82246448d88db12ca12ec3e087c70a4607222accac7013e035c59f930916c20fac86b87d50a51027e9848b610bee43740d481b307562dd4149809f262a3d2c5bd845516a10a4e06080b30b2e0a4a22ac36108a906ce41b81b28a6f14dc3fb856c8a6f2df43f88b7a8a6b0d745894529967e2df41ce8b72863f0c7c613451f858e4b2a083c019001a04b2025c1070dea012a28dc4d50a511456062802889f745ec0a541058e5a041428f44bd885612f2142c22f1db9) (q (ReplayFast.packedGroup 6 0xf243d58965051d0b963d5887d05ca1f0c138452f8a5e3b248208227201515461d091dc8a5f14bc110822d1db514be832821f1e2d0cd64028334844714bc1118225045e3b62111d06304463c4a297d0851dce089c825451b81fa468a216c3c1120e4af21e0c5e5085900fe35d803e877717941dd876502760f02282c3f125c5080e101803a8967175494f43979f7a25e21c7c95f0222216a141c28325710dce40683968663126c3d685c302f204442878505115e216447a88e712a213dc259853082ef0fa445d405395a2014c2be8581159605dc1b98331159a0b1c40f8ab9157e25bc0c78ac2866305dc1b98acd103e161414e842b058e2ae40688331157e25bc56183d1070a4c847b8815919ba3caa1b9c0ab103e0b041ea81d306222aec56083b71ee22b12188c0ad15a905de1b9838f15a6204c427817706621b0456680ab0b761eb418884ff0b0a0a721c7cad30f1a2b521b9c51b15a50c4655d8acd0a1e0dca029cac715a22b2c2c2805301b2015c1888ad3071e12f62be80aa871f20642c28581159a10ac18f8ad50fe60e3c2dd849b0a1e1eb455c84bd02f206242828572897b2ae40bc850f0bca1fcc3d688f1060e216447a897512a214bc4158ac30e660734562438f81a20cc455f8f410d8e40547a643118b0a014c02b881901b217cc2c08acd085616ec18f8ad50f5a172c409857d0c0e034419880ab03f2346424d85e3062212f2029c5851032146c2a8831f08f6160427e8ad315aa1fcc029885f047202d45648acd15820e3c25e40538b822afc5668ac90d8e499421580528aa3146c2be80ab15a616042e087ab1032126c2c2829d088e17342be8acd08ee10ac2a88ad50fe638a484b85052262236400c800d097a02d44aa45518afa161410c854b02b233747f1451b9026146a28bc6c70a2e4992067c5ed019d145e699896a8a0b178c97743118a1e4a9a06ac40706221ddc06a45018432035225ec5bb093613fc25e44d38bda0954067c6ed019d12de5eb876517e5080e1fe82030702028c91144ad895a0d8c89f44ad97760da45e5425f8746097c6aa44798afa05da21ac4a50e5110865d68bdf02222f32198cab901722afa056c2890be2218c3d9817f0b9a0dd423c8959015a158a06ac80301aa10842e685f9080e1ecc25b42b381660acc0e18b72856705c407382b30661107e09d8139186910062db928c82a720040a943b99022063a1a1c82b02761572073c0b317220d0c3f7817101661fc40738b8e86870d0c0b8880d01cf090407343b3a2a6039a1a1c1c301660ee46588cc1076632840fe8342876700240598cbf08a232f40b8800906860b1c01e83b2868702cc1a143b982e202cc1dc8b7303fa107a1dcc0b3001202ac5aa853316ca00f45b943318166107a0b8c0b302e104b62d4875107ba37941c2874505921822059c1c3016503361e88f708167033418f9019019a17ec3f38093037217ec3f382c915e60b1c57a80b30fde0b0457b800901562c2419b812d0d8e104457d813b0839057e1678330825b0f541fd82c90f661ddc6e1837f058e0ee48f986f10dea14140af802302ae04b48d7819887730fec3bb8dc308020dfc37886f50e0a1c2c2ce83550aa2057c1528e371f9600fc2c3866109310cd61fd87771ee20dfc47741c1827604e461841538eee370c670837b0de21bd40af8586819b0cd4066815307720704059442d82761d9487a441d84aa0b3c1e281d7066247a444e43b981661fbc00483d5031e3dc4055851b0766185c1dc813b0bba1fc43b28b5d172e0eec1e0d11921e90ee65af8ba5167210d45cc43b387aa0fe42e991691a9a13a40d34153866a033405981b90a36188a066c33508e64b2c05987ef00120ee41eb928f059207f40959299037e0b041d98adb15e202ac09f8ad915be2b8406681530f5a0f140eb83bb059e09546b19000877302cc0e4c1bf03910e5e1ee87510b520dec16886d90da6444405184d286e3028c3d34335837e0b1c19a824115c50cd605982c70a6d0c8e39d90f6839b0f640c083ff06f60b4488491b1062e09740f3830f01460732059c1c301650c7e40086ef17e10c4e1ef832284ff04ec19a40b3816609fc8b080090156177406b85b5062509fe1cb827f06e2497c88580b5001206e461c85dd01661ff493c86c1078216d418f4371801206e41cb827f187217741e0837084ff02cc1dc827f0ffe039a13fc009015617740dc827e877306e497f4267827604e457d40938ffe49e42ec82670cb6012c049439781661ecc00481b9058e10741cb817f15fa101c2fc92411eba0ee492085f9080e002428b937a883b0b1c0dc80b300120e5c1ef80ab16a22bf420385f9028207c45bd839988a22dd21cbc1bf0b6a497c60c91610bba035c189c5010bfe2464472842d06250cc61f583308647101c2fc81f08167070c05942f384be10720e6c4ad0a81068e1df81d723b20e5c17940b383462df40d18399039a146c0598322873300240d18cb50732157a0e6d2cb0347068c1638b390012162405585dd25fa0fe42f58ba5039a244a198c367066116260df8af08347068c2c491530a35182e09d8afa8b130b1c00480ab07aa14042f085b50bfe24644b8881b10563dc4306455d8eca15721bbc37725bd068e2c481a30a0206fc1eb85e10b6a17fc48c897110560ecc57045ab87ae0eca0d1c2c7037e) (ReplayFast.packedGroup 6 0x14740ff404b80961fbc0e48191003e14da0c8c1c90fde064400fc01f042d06460e483d50fde012c7b882c9058217f416f81910b6206d430b80e703720db40fa85d7117a188c0ca83b9093a0424055813b02be228442b8175010e179c2c1850723a63f520e4d2cb00960cd407381c9058e2afa0e4c3c500960cd407381c915962ae42d5928f05922b14566838f15790cd60e490332595072602581c9032106668f7849503310cce9a48e68803f007c22242f5958e1fd456a41b5969a1fc45a5409381be2d2a025c31f0892012c0498472809706d422484c901560b1c1fd87ef1612012c1ea82c105923dc40ac8e1f089d012e1e48449058e2bd402587ef15ae05e416482c1066a466457b82f515f506d622482c70fde05ec0dc81b507aa0b041648f71158a2b4c55f8ac106be2af20dac1b502f6112402582c70fde0ccc1a183c905920b0419a919915ba0bd4570447d95ea075c579444f96122bec57b8abb15e62bd41e481f50276362c17a43358eee0dfc1fd83351ee236dc86c4449863e406220dc7f703762c221f5d1ef092a064a17cc3c503ae0db417c438f83ae0e3a1afc3c905eb075c12a87ab07d60b3c1af887d0f760bd2209c3a126b110066ee83ee871f0b3c1af838e870710841ee838287c344c41548079034d0f76085810f182d0e5639d8394878f02ec1e881b51755091612283c687a302ec0158bb2878f0efc8d441c5859e0712145c5bd0515054610c815087730f54200427b800209ea191c5bd06450ece2ac805280430f54010439d83020f82025c61d009502ee16f80ba8167129c059437987be37e20fcc48703f10d0e57a81b515b50cce58481b515dd044608880f8861f07d480642fd91b623dc17e41a386d2068a153c35d054d0b762818b6284f30f1c5c841c586be0cca0d7c35d02ed05063088378827b4c2405540ef959a06e4581401d85e6406496580e505662afc2ac85df003a0504565891315a5007617980e5001202ac16f80bb0566177c2ac8abf2596349c5668acb15aa244c00e8ad30eca071456240e5a596349c16f80bb203204f40d780ef04f2176c2fc801901ca0e3405581df02660b745638b7d16c237845ba42dd83862b3416e8ad485e70b7c17942b58b122b520f6c1ed05690bce03280ba811b02342d68ee8811b02348f1901a811b08a40469042852f061417942618e36018210ec71d0e2e1f32101c6a7073907163a8854702fe0f741fe82d106f60c5c130865f043a0dec168875107ba080c6cd41af8bae14740e241718f4611220aec26102b903be20180ef04f204bc8bd81ae817702ec0159019066e0f440b8854d08e64bf414b8d2715a62b343f8881b1ee2337416ec30f158905c62fd87e720320cdc1e88171037217746938b0b1606188c40d850f1ee20d0c57d42858c4218743c242159036033209ac00d25a102ee055828500120b741e88215005617ec04f903303721f9c88b80bb157e2b4c2eb8195026a2b543f884d2873b1a7c382871106e74a9401d428585ba08540158009099212cc1428b0916161fc42bf834b853a0cee2f085030289022634f8088850b15e4142413587a21ecc1fd88090bea1f4409a8416864f0e7425f42dd80564062142c5b70b66311a0b8c297096605c210ac02b0975054e6f2837282a320042278152805705440fe802b167505460158151167d073643984b480570c7c01541ada3a6041c74541299eda403a03bc34b1ca249ea015c15100562d44163815100562d4440d807720660ecc05bcac3037e2b7a03bc15100562d441fc818100ee0dfc1c4849d016e18641c4837f10362c4409481ad00c102de6e091db24f602dc71741ad83d207ac00780110c42104c16e828482531aac23e80a10b221c6c094407780561864015815116a2206c1648b1107f2105c1d081cd093a1df40d68077071906b658881cd035a4c7410a86290c3a434c3ac85430b0602841218b52850b000419d81ea839b03ac80e80a10d560262075c0eb08fa0a12015c31f064e05441dc87ef031e054419383b9039a2eb45f186d1005507360a8832707721fbc07381cd02a20c9c29b83b9893e0ee420d449f8836127c3688bac893f0acc367841b83fa2b1c0fe841b0bc22b8c24f8579196604544bd88eb0bfe140c2bf8b70893f178415980ab1a4e05245ba850f06862d841ff837b06c5106e0fe8b7c8803008430d43639f160e32010c5d724fa00840cb432782a206fc0fe8ac685470954151413182e204c4073430f8eca20ac4838cd482a3102c0a881c32596157c3688ad2839b175473541518bf616dc3fb81510386157c9848ac10156054c2ee8ad5039a0c2e27e8144839b070c56087f706f24c2405581c308164b2c6938acd0a1e0b441bd83db15820ffc1e187f70b6e060443f88f712ca10041858733039a442418b8abf02120c3c0ea82550d8e14c41378acb085202d42eb849f09ad05460a881c31589054618f855f0816070c9658ac115aa15cc1b18abd02a209541628abe82a30f943fb8d27159a0544055882b0eca25dc4bc882d111a33541938de882a3178400485f70292054420d81a88ae70f0c3fb8573013e05dc055457383861fdc55f8563848a0bea2afc1c315850b9e7ee90c31fa109de2e287ab078a02e413b926512c625b4358883105cd0fbe1f7904484ef1b1c05c827724c915761138f56851f))))) (q (q (q (ReplayFast.packedGroup 6 0x245d0402584aa139200fc4ed26a500760048b7880272e8c004c01f038606ec205804b25962aec00980ab00124c242fb80e5158a2b0c1ae801d1582147c0718489018e4c54937844d15a604241458acc803b007c0e1804b0816004c055800901ca2b0c0dd8abb26122b141ae809f157e02cc2b18ad4802700ac15f801f038606ec55d802b004a2b2c0098acd0b062b24223854d08060f8403b8abf003a2b0c0258abd0b4a0da40eb902f2021009600f840b2596070c0098acd0ba601dc55f801d158600d456981bb157600ac0598ad507d2178402581ed0d8e499405a896312d225ac0c98971112e220c0848121023a46ec2258485034604bc3ad86e5158a0adc55e4013803e102c0e18077157e0074561803515a616dc1df81bb157600ac0598ad507d217843d692cb0096143c4a080f9004a258c4b5896d02120ecc4b8888324de031c8dd844b090a02d43ad84e1158a004c4588abd0736183a03bc01f03860074561803515a606ec55d802b080602cc56a840b259607dc02583df21ae09641d98025159a20dc08981f1034e096c2d0813302960ef456282cd054d0076015804b0576007201ac01f08164b2c0e182f505be007c20592cb07c6176497287b1038606ec55d802b0806148418180ff05260e74119825e8057007c0e18ac100562b4c2db8035159a007c0e180b315aa012c19d81c8806b007c0e18ac100562b4c0dd83d101662b5402582ea8057007c0e181bb07a20efc56080bb01662b542f08abb08164b2c025910b07c602d40158abf035e095456283ff022a00d44ba80d710fe069c924824f041100ae00f840b04824b2a00fc02b003e061c315402b803e061c23980b3056a06fc0bc804b078e2b0401580ab013e4c2455f8141158900ae00f81bf0166061c15a8ac107e20f1c05d92cb08e600ac0bc804b02222b3440d82c705922afc55e825503ae09dc56585a500ee406c1bf8ac5093a0c3a03bc01f037e012c0c383c700560444566817901660ad456083f108e64b2c1638abf04aa09dc56585cf07f212841648abd03ae17841e787ab0b720b9417086c1016a0c2c26d402b803e06fc0c3804b15a611cc96583d707f200ac4088745251e0ae415e80b7253202ba015c1bf158202ec0c392cb08e60fe41eb804b102216ac9478417158a04ac09f8389157a1274257401f803e00ac03b82c1157202cc07380bb00960ad405b847303020fe4250881b058e0b2456d8ad903ae143403c80ab261217dc8a38ae108aa2ba203ccad906da2b6c0eb84510a662ba40988ae080ef4b2c015c02b058200ac00f80b30096406456380e721ae038c00e8b5100ee02ac98485f70a3e07fc244841880ef012c0598ac701ce435c00e802b16a2007c19a81e28057007c059804b0176051406780e701de0fe41dc802b035a128405583c900ee14cc17985df0b6e012c08a897512f6259447587c70bfe1b04176803d05b901de0a2801f01de02cc06780e7222e030c2eb927d017606b403f807907f212841ea88bd077201dc08184fd0a062e1c6d684370e221262081c1450166007c0678b4d01de0ee405585df005616dc02585ff123200f4164889b06be040c59140ef8166033c1ea81b9017616dc0258af916162bdc0c880ab022a25d44b2894101de15dc1a54191837202cc58592c106e1033e10b8191019e0ee40558ac10dda00f41648ac5038a2af210bc0cf042e445c06185d724fa02ec0d6807f00f202cc1dc80ab00962f2401e881b0b060b245ec8bed178e12740fa844720b5033e10b90d7157e2b0455d82a304aa012c06742a381664bf210bc191042e00240558acb076600945669169058e02d40f68abe832302ec5614145a03200ac00f804b028a2b1c15180ab26122d8422a81908547007c02584510323140c1a141458322178459f801f0b6e012c0a2419181662df203cc07900fa49ea00fc191003e2bbc0c8801f054640cc1598ab88547064400f8ae284d70e7c0d5401f803e09ac160838f077202ac059804b16960fc401582df15a6039c29990d7222e175c06181ad16da045459b927d00fe25e437682a307190e3e58481b915a509ae5bd801f803e09ac563437180962be455d853315f5007e40a801e832302cc5d28af116fa2b540c880e686bf02cc5b740af82562afc55e813f015d038e071917a86872dd42c18b70866b160c15f8b7116562c542d280a106da021c0eb8ebd0f463b3217fc80d003d004e1c0801309f64bb217ac4d515990bce01e8b3c835b0fe42eb83d5222e49f445e81ac84d702cc11980e6842f02cc56a40258bba012c01241ff958e2dd422a8b6081670c7c05941e387322b1a059c0b3203106661d1923a82630dfc2d2901a820704ec0af40b3858e0b0405984c901560f54164880905e6040c09882b30bae066491682ff02b2012c0dc847d15f604ec7e7413185e62b0c05983d5059220241798103226604c20e4c583159104c697d80ed009609ac7b481d7157d02ce18f84728097072402581ff01661fbc10b86250d9e04c417a41c9816614dc025c04b03fe072419a81e315f10cd619a81c908350cd60e481ff01662bf210bc0b300962d443fa8b5e83ff066c80c80b383fe1fbc09681ff206602ca0ffc2f303fe012c30c41ff85e607fa059c04b158602cc5aa41ff8392012c20841c980961fbc37c802a836b0e041b84191a51e) (ReplayFast.packedGroup 6 0x203438b857d0b0a181c0f082490b3a0e8416c808f03fa083403e913083d703742e58027101a1c3c34f808f05b2167430341e1a02a002409590eb014204fc0aa81731d4e3a847528e931d3a1f5c1158b2282ab03447948e951f3e3e64234933a8297315c1b58c6881bb16ac1494027a5f2009c4098052804f203497c803f004e40cc0f6871f0a121ba2013c5ab25f2203401391230b961ba2013c027101a085402a874d007600fc0aa871f25f20e841cf83d70dd203741c082cb03fa0834285807d0afa44c206ec03b014603741a882070595015640692f90ace4d8c3744027807e20340aa871f004e08743e583a30671009e01392f90b96014a013d2f900a600fc406912307461afc2cf839f07424b5c0aa871f25f217440a9850b004e0afc1c0861f0876098c313857d0f1647fc09580091a920d4411b8231053a084c09f817303ee3a5c22d8e98804f187c21d839f0742098c31380d103d60b2c2be878b0f3e47fc09580a100120d4402a820b029604ac09f81e10332009c1b68b5082ab4be40aa8052842b1d1c16c85950f9507b634f86a7007e20340e782470e8e0e8c1b9403f8dfe00fc97c8052807f00fc37e81558f36159a01fc03f0dfe159a085c10b1f5611647d2410b88be0852077c00d02a9034e61c81b1183100fe2c085850e1615f4409920b0b9620343a687470f161e7c89e84050dfe04ac89183a1073e091406980ab007e08dc8c7835104660aac077833309b103be00480ef01ce07b42ab813b169e042c7d5821588ca3e8201fc0690c9625f421d8253009a00fc26d40d381a61bfc10a42458dfe10144278056842b213c40982ca81a71d3406941fd8d3e1dec37b820d0d1d06660db81bd15ad057e2ba843c822730941129224806300c4029c0530dd1026615d82c5028a09140884053858e1ba415e801302061f9c1fc80990eb6014c10a82c900960474088819903ae0dfc40d8f7107420b041a88353064a01ec873825e80a71f9c0fe811d057a004c0c383ed0226040c3d683cb02f2012c16782c90222075c029889302be1ac204cc1a70592047415e801307e2095440d87e707f217a43d6810302260f2c0bc81110572061c1bf82db0fc60adc4ba897712f207cc44a8821105a223416683910efa0d3c055813321ea04c4947802b0b8a0334025810b051e0be43dd879101310b6e15e86ed00250ae612a85e903ea0ae215ec31f0fcd0ae637682b787e20e5c3f142b581be1414272888f0eb6219420041778e4a061c0bb82b3863e004a0bbc01d07ca040c1b283c30fe605dc20780ab116e22e42fb897112ca04540a284890566050493282bb02390ace0a486e8854f490403a9160854707d4127412d820604b4015829385fe1ba2127c3c1223237f2096c81b025a00aa0afc255034d04b681982c1058e04b40c38145023a00c4025824f02260b3c1b0810b0592057c088427192ca21fc1e687c915fe09c2058c0b10a750a2e3cd871e81df03bc218428182ce05b47bb427f8b0210f20f6c1ed08ca117c7f141c98392107c655427782ce3a7a137c53b0255097e80b901a84b7146416d8156849f050405c811284832dd40de8ae8847f0e0c1ee8c0e846708cc11f90bf08b2429211fc45f08b6427a119d0b1212a119485b41a3a0de41ec22e8ee281df068c0778fa302ca3f92077c45b08ca03bc0b28fec845f086c27840e38d3e1a9c07141b383661f5c0e5421f845e3a3c7b5821f1ec108be1178e8904423a1a117c22d0ab908a6064905d1e0e3b5203ec07d06b20a047b142178906495a0ffc5450a3507de0f081731d3907867cf8e951f360cfc7c441c383863b041179028838708ac1148efc823312b48f68bcc817b0e7c08c40698386078403480bc83e3259c66c41ed9fe63fbc22c8fe683c73a5c74d84651d39074e7688eef04423afa0e4c41f026e31020e2c1c506de0d9c65241c598c60d9462d41c383c2070c23384591df9070e7778461211d06fe2cb929683770d1c96341b987aa08fa0d7c3b70155052e0a591f7005106b62f985cb23cd063e40e818e81d717bc40f85c90b150266075901d0131069e160814483473fcc84081651f650666025836d0221064e01b8f730885057e1e2825503ae22041374031820600840978187009604dc1608145059204440af88a110ca0fba010c1d307f2064c98485f7004200c40d5800902660b1c0c381410056047436382c9058207f40888145083a012a0c9c1d302060b0401e80ab03a6064c0c381450eca1bb495e842d12ee04c444f8d2704fe012a0c9c03d03261d4c16083f903a635242fc8012832749ec06b9241058e0b0401e80ab03a6061c08e8145002609543b284e48323040c0c3804b0a66004a029c2cf0216486a004c00900a5061e0048b6a828b00245a4414180122e32098c009172904be0048b06823b002459a411380122bb2088c009163d040e0048ad081ff00245c140f99f4603be7d9845b1f51039e57284ff15cd03962f9915d19d20052071c7b50f6e00ea067cd3f06ce2d82061c5cd19fd02ee36f81cf0b2615c46eb40b78bae07440148199032d02ce0048b5b17422e541458b6a815f133494e409f80122d6c5bc8b6b06ba00245ad8b7917422e8c5b58b950fe60a2a03fc7f300c101e63b884dc80ef00245bc8ba3171a2cd43f98516809700245ad4035a4d206ac1cf8d4c8057)) (q (ReplayFast.packedGroup 6 0x23409c808f08ae028475b87951d5502662dd82fc811b0c4404680090042173455d82c10b1e06bc560408f8b0a00ca046c1b91589021e1a8875280fb05fc0c0807783322bf40d88ae280d705bc0b48f7a80d301bc717915f02ad00fe01f803280cb0cbc196884680af111c0194053a1ba06ac1c9804f047a109a027c7530a7e032a025c6b3039900fe0d18ffd1dbe1184836403d86f64d6a018c087006500ae24c8069006500762158032802700c401e8151002600c4029803d024604c401f801d05a20f6c0bf801f005616f43f9804b0e661f144b18971022a05141fe815c8097004c01f801d003e00ac3f9804b023a00c401e837b05a2014c1ed911d062e0754027814504aa015c03580b50a92050202bc03f007a00c402980770e4a05241ff8362809f00c401e837b00a60f6c1688317000200fc14b819d0656053c392404b806200f41bd82d100a60f6c025802b0bb2442c3a882910fa5012e01e803f003a1fcc02583ff0e49012e018803d05a20dec0f3805302fe045c1ed825d01464544950807b0062014c7a5803d05a20f6c0bf827b058a0de48ab82d30222125c027851522c6023201fc031007a014c1ed83f506ed00f601f803d066e00c201ec053007a00ac009804b0fe60074010812f030e00c4081813700ca05141648111058e047402b888b113a06ca02bc1870026012c018803d00561fcc00e8065028a014c0818021025e04dc3f782c902220e14163811d00ae349c098836703ea093c05582d504aa0f342de83db082e0ebc1d583a90bd20fb40bf887f04e21b1c0a09117040602d488681d525261f5c2bf82e7037608ba02bc97712f2227c44681b28097061c01f8031070a069c14a8053004204bc1ed817f10360b2420b810302220eac1d7813706ce07d47f081bb209900fe01e802b02ee00c201ec7b9025900c60188725007a00c400e801f00561fcc159403d807a012c018801d0206015c098810f06d600fc01580b308a204f201fc03d00ae00fc02987b904120c0c885812d057600641ff8e8a80af00c4392803f00ae00c400e80130132012a02bc053062600fe029808f0262174c08e8031003a015c0258103007e01f405581b7025e06441ff82bf02220fac0eb8583006602841f08447010e3b02047c04b020601f40558451003e00aa03ec01f00ae00c4081804b0af204c408787252612027a02bc0310e4a1bbc01fc11d028a00f4018801d0096040c1b582fb116e25c408a82b2807b1c94018c053007a00c2019c03f00662dc201fc0ff053a066c01f829d0b02063c40e807d08f202ac02b8ae517022e145a9873b064623f4430883312a20bdc5b18f7107a60ca499d407d8afa03fa02bc033053a00845b8403f8012122c5da403381fe0a74245800901fe0a7440c85810916007c0de8ae501aa15f45c380ab170a2e043f98451224a2d4c2208b62804f47fc31486270065007e3dc8027025a007c01f879f000500fe3dc8027025a160417f87b9004e04b4905813f0f72009c096920b05fe04ac406803f0ace1b640e7801f07161ab42c2843b00ae1c5c12681e300fa3e8c2358fa480fb11a42338fb2807f1e7c00f4033a262005c00c84a8803f0bfc00f8717003e00fc3dc8027025a142440685cb00fa00cc38d81f90afa482c09580090a16204c2b382bf0142229c02281591f1a0bc41568057045e090c109840d162901f600f87b9004e04b438b884e807f1ee40138581025900ce01987b9004e04b4905812b0f72009c09685f30302007c28480090a16172c40687b10afa00fc02287531a920e7c89187cf0da610d2022c03702d2064a01fc2ab025206a2019c7b9004e04b400f85090012142c905803f01da15f42c080ab02b204ac02292570065011601b8193038204ec09c836b185900ce0958199027e07047bf8f4f09de3dda00fc03f101a00cc356871f0f72009c09682bf059203e42be8813241616142c080bb008a049400f812b011e01f44229257226203bc129401f8da61ee4013812d1026482c3d8817f07c6401c17187470812042c0f7837d04ca007a092c0450f72009c0968581007e203401986ad0e3e0afc16480f91026482c3d88109027e05fc1f1900705c607bc204810ba66e0a0a022c7b9004e06b4096403381f200243dc8027025a204c90585850b0202840198479008a02ec085812502ab14d40a9c0cf16290496095813f02a9042e38887b9004e04b401f880d0516159a07cc03f101a1b7c0f6871e81771ee4013812d0b02161401f880d01f100ce3dc8027025a16042c285cb007e20340198607017603e621d90151d9e159a06ecaf3036e2c52019c0dd004e1ee4096857d02b2161405085811026482c2e5880d05fe181c09580bb0012034401b81c5019e00ca06ec7b9004e04b42c085850afa204c905878d109e000c81990eb0f360bfc004815901420344095808f00d22114117803318fe314c63b8c790776316a047c12b01a200240ac812504fa4cec79340338066023c06e8c21027630a206ec139026e3172047c4391ef101f608580f8804f0bfc047880d004e1b6436980dd03d61b7c37085810146054c18e803f00fa06d41bf82ca836b16140f0408f901a009c36c86d301ba07ac051803f070206d43a38585011e081c347938906a901f615f83fd03d603742c085cb004e1b6436980a30dc21b7c0a9831d007e) (q (ReplayFast.packedGroup 6 0x3fd40b38f088333066408881191de1066684881251dfd064e00e8098831f06dc00440d381a606dc0de8c00830f00c40e9417b9d3a045c74c417782f605dc09281231dc905ee8378ee3025e42020bbcedf021641c20aecff3024a3f9a0a7c1671ff1051608a8fec827b3f9c7f781151d6504d609a811102323be209acf05024a425a043c087215e3c3408a909c81f342f40928f1281ef048c0978f0881db3c0c0979094810f021c84981191de9021e09280868067015c01940eb81d605b40b08eb481d709dc7be40df88ea057c22940d7a10241bc089907a81a33c4408a90b2819b2b5400992bf001102e62858012815b0aec0ef851f09d1027e02b8eea80771cc401d40939dee0444781408da13e42c408a8f0e810f3c040888f0c80cb003493f40258b021614868400780260b1c16082c90282001c0438025161e2c945a688630dca1c2c04680651685023600980070582021c01292bf1699021e0a08013058e0b041648087015a1e34431828916421c14385809f0652033407680931222023204fcb3715de004c0688b8f025a02e405180f90156015c7a14087800e007c5d24025800e050400982c70592009438288631672021c5c880a100261c14431800705820ca42df80ed05922c8c0a080eb015619fc02b8e8d00622b52012c0070282004c40f82c705820b240128b391646021c5c883290a1203b42df809e819b0b24050409f81d606fc05580a115aa05dc02b8031043e38dc746408784aa0f3400985c1025a126c36380cd15e20dd405a8326804b050400982c705820b24056886305121c2c95f89590b8e2444012808711a2051406f80a1011b00ac435872f23fa087a043cf6d1b9210f40154065825a1b1c07b4025961a2b6458c8255025a126c0664007810e001c1f9817b011a1eb40a082c7013e037c37680d7165e0f340c38255004a153c03282cd16ca0fd41bf82b481af004c2e0812d0936139c25e409f810e02340a082c705820b245878b43164a1b1c096809f01ee1c2c38b80d701423c7207bc2c9014200240188f0b0dfe3c2204fc141011a0b045a1812d013e039e02b80cb814602aa04fc08705820b1c592808d16861b1c1648b0f0282004c40f809f0e2e1c6c06580a11dfe035e0188008819738dc06580e90fae41ac8658221044e411c1828f208197209434481a5044644bc1c2800d03d1027e372808705820b1c592808d16861b1c0a08013013e1c44856857d0cfd027e16082c9161e021c3dc808d0282004c40f82c70e3e4b3c050800900623bec71b912f026a08a2043c2c1010e007c5a54087800e17b41f9819b011a050416382c1003e2e3c59b8093013d001e04681410026207c16382c10592001c04380cb003e2c22065c3f10026234423c80d7171e2cdc2f4809f8dda04b41f3408780262d2c23c8af6800f1eb40098087133a2c3c5a18b2515ee17a42e086c7025a126c1e6802111a214a456e80d70d5e12fc0bc80cd11b2238c955825711ca2184443872309ee13cc0c582730dd6015c29380f703b2001a043c3f10f5a004c376814500420fe446885f326da35240a780d71eda372404f84fd025a039c3038b2f02f24e242e38255004a153c21e875b059a00ac3d287550afa021a04fc01311a2035c01086ed0bd2027c5978b0d15b6126c27b88ed11220a840c7858103ea2c9c5988b29019604f204fc6ed07e2004c8ef888f11c2027c02b84bc828b004c5808af50b821b1c096849b079a09540668ad706ea02d413a40cd8d8e17040ae8885028902360a08013103e0b1c16090330b920ca42848607002617bc055808d019a06462c08012819b2cc45818b4503222b32046c0130bde02ac28780cd032602345a58ad3032304e40c3408d8156004c0c8819915822cf40d8808d15b906661db818702722b120c9c0130bde02ac2ed8abf164a04e402b81db07dd064600983cd03222b040d881b915b9064612a83f507e605ec3d680df0dda061c247854f02661d6c1668612819b004c2f780ab0a1e2aec57b8b0915ea015c376842d15f6064447a80cc83230fc400985ef0156176c4b8888911fe1f8c14f855b0eb607cc0998414819b0c8c0668af8830f09541f792c50a0905de435900901e222620aec3cb25a505463429350829f0f3c1e68ada829306f4004414581721b1c25f402f802600bc2c08b74805f00bc00f8b7a805f004c2f98afd0bde02ac56381390a1e176c2c280570ab6242443383ef167e17c45be81b115c6067c4168977120223dc1f9817b060e0c8c24d84eb16a22dcc3f1842d02921d6c5b0820b07fa00ba0a0c585002500ce2368032826f11bc019413188e200ca097c469006502160428032825b13fc019412588ce00ca091c46500650476231803282331184019411788be00ca08ac45d0065044e22d803282231164019410b88d600ca082c5bb072900f6168803c820719bc08940e582420392067c21b019d03fe11f842081f3028c2a540ef8ade041206ad20b0025032e2f18330817712b408c8bbc8167173487f804312a9024e0498b08814715f4009409f89f2163427a408f84b20f4c1fb83bc811b0b040558021064205640568d3906ea0124046876502720b240478173013e0e142c285810f4a1e5401981071ff644c42318ff0813f3f7c14285850b0224443c8803324fe0792047c08d011e0d9c1db8b0e811f) (ReplayFast.packedGroup 6 0x1f2046c08d0126049408c909483af047408b8e9a83ab42e40858f04820b041408f8539039d074e85a81151e2507461c0853e839b073485c9097025e3c120e6c1cd0226047477c41cf8b5e00061d38000839b3c6c08a90a6839730743b28c1480771e6c353803a81bf154c06f41c583e2002206cc0d91f6506fe08b8fe683773ac475681231d6503667d481131f450266096809880ef01dc06c41b9a0c63dbc14d90c6834712c443a82008027068c00940df81be004a01cc039002506de2638012804b009400940b38166004a034c069002506d644c80128367402400941b1a19a004a0afc15f002506be13f8012835b06fc00941a18902004a0cec477002502a605480128333467c009419788f6004a0cac2ef0025063e2458012831b086400941878512004a0bac2f1002505569b680128007000c009415391a2004a0a6d15d002505269348012826b43fc00941218bde004a08fc6010025046e2ba8012820b171c00940e38be6004a068c5090025033e3038012818f180c00940c58b9a004a05dc5c90025022e04580bb1e1e048c78c40bb825e049485f408ba14a3bdc085909e8093045c08e8f0e80030124000808b00261604095857d0282142407180e1042e04fc6bb8d6d022635c2045c013000201242c0812b0afa05041d7850901c6001c09f8cdb1aee01bc08e83e11ae100060248001076a0c5400985812372004c92785850afa14240719235001244c40458173017603141bd914a8093004c30283af0b32065c0ca80491a4e046c2be8585015e017c96480c70a12038c01782c5235e498c89891d70175031e00985a1075e10cc0d58f5d02b5017e06380128093004c2c080130b0a004c2cc8195020e15f48988599032e02bc0ca804923a6041c92780070026017c05d80c78a12002205dc08b02ce144c6cb833f0279017e3db83af076a169c3c887a500be0d4c05d80c4811733d467e811319dd001600980050fde022a062cdfb19d604546fb40c3a116004a060cfe51fda044c7f940bb82aa02ea05cc819002502d63b892228163044475740ad826a034204cc099015a063c58040ad8132002405a8b55015a0ffc0588b64815b02b45c78013046a06f457340ad814602ac05a8b55015a2e4400987f3001211442c08b88816b00240568b91002606f457384411a4e2d945c480d5171e1fcc89284bc816302c400f8b8e816302b45c880130fe611542998b890aea02aa056c09900260cf40a48ae68133001c5b94091a3724a0a037c07700110186018836f00673b847728113029500be00985850026002403081b716e600bc58a8d2716ea01bc27e83db060202d406181090062007404c857d11a600cc055406f802617340484061802a2bf4030801300120054579836f1602349c58185cd01aa15f48cf8b0901562c2c3f991250b0a2bec05084e3006200741bd8ede80c3004c004801515e60dbc5808d2716060f6c18080b50186042427e85850142138c018801d01323b7c2be885506f602ac3058174802b004c24580150025014e8ce842f0421008669f8152802b0054061811f023611041ed8301004202b406082ca802b004c2808014809706640ce403580ae3b8200ac0130b0a00d400a80130e361e8423d40358182004c01082f10595005602980c1002600d403785cd07d60024010842300ea353400a818d24ce02c4025806101720e2c1909309015603140188581020903167778ebf1da20b2c38b870b0cde088414a8ef11de607ec8cd852a81733b7c0b68f98816303040098035002a47342e68d4d07420684029806f07d60024010816f0b0202c2029c0c1002600d40108053002900d62e685f30069012e00a801300de0304010842900c200e4025805380a64c2496382ad05e1014e27483ff22ba0ab416540398b9a17cc06381d1098602a407e814d0072014a030c47b0f4605da025c013009616040d3404b80260304004806f0b9a0fac0108031045e0b2c38b870b07160d1414a83211f1a064c3cf90571dae3c647628f151e263c5c0e3867304021c84328804a802b004c03785cd01820fac2f9802122160c0487f823b073e03f406280cf01ca005409082cb05620ab438b871b0a1202e47c6818700c2069e58d801d16310186004806100620694117838b068a064c7408f191d8a3c5413684b90fae323a0c9c1131d8208847694187801217341f5857d0156061c082cb1b0a1e2c645868b21020a2c420a5cedf20da047483840b1801204cc1ad84df0afa052c055853f0bca0d443ad8b1b0a1e43d40588901003a16ec24840b18532318a00ac301074e0e7c2f985cd047643fc0c0801501622552072c6050025033e8a7853d01c90316288801280df03140378497118e43fa062c5f324d206ac036839f1d51030600990d707be00840c0885f086617cc11c85cd001202d406280c1032a042400a81a707560ebc20381ad019e204c2c288190afa00c423d8581015613f40d781b10276064c75c81bb050e09820d8cb6116de0c3459e4193806204ec0ba885310aa226c0d88b9103262e620d8c13b0eca1fcc0e58b3e835f2d2c5b68ba505462e5a0d6d0d7004200241ef843316262c541b2885f018203142e68195002a101c5918239161e0c344098b20834f128c24b81a883471724910419f9d2a3e6c08a8f9881a30344850419da13642b408a8f088337)))) (q (q (ReplayFast.packedGroup 6 0x47c0238191015e0ba44678007014600b40408085001e003429f8424810b004c06380e50282028c0c8927f12fa10f43d384c1050a081492082a71c11020686e8175017a0b2a023c0470a4500b600980e50282064446780a304a600b404081490a7e4724042408181ca05040c8857b0f4e3db44be402d855a05d2009c0a30102004c071802d015314fc0d481ab08063db2016c1910282039c04040138102038c01681410322004a016c14103221e840168f5e8027004c02380e307fe06ac0a688cf004a18547b64013a1a210f40ca80a90025020605c8080813703343b28ac4810306440a080fb009a49fc4be9301018a066407980a301361e9c142804d24fe187c30e90d12602067438f86fb091a0ff415f82af069e028416b8081016d01360268051026903ee00380768137028c011814103224c0446780a3004a026c8c0825281f3001c0c0817f00ed03ce051819102820192058c0b11fca051475840b1816204640928fe281db048c0888fee81d32c6c590873b1621037e0b980571d3103760df80c081af03ec1aa409b804605641a6808592fa1e9a020ceb3022e3ac2012c0a3004900f604d80f31f5604647d9402581be037401e8025001100f60c880df01d200f406e8135010a0dec02081512412035c018813f0135035e0c880df01d200f406e8135010a0dfc06b40dd81be4824020815101d202140c8837f0f4602741a0837b0f3e00f407688cf009a1344054800b00aa03dc06e80310a5e026c3dd8b97021e2d7207bcad501ee14942974085832201040a880df01d203b490488cf010a01342688571015249fc02a86210c3a187c2b280b9000e0a9404e834d045e037456a80f7978a1fcc5de4085832201040a880df01d200f49048135004a0024990813f013603cc0b98f9e804b02e40d680bb031e136c0118024808302e40c880df0e3e00942678084807b233c0ff804107b600f207ac5af01df1ca407787a681e7026c0eb810b1f5103b60c680e88093012485f8f19023242da075c1cb183d03a605180df032214fc0ac80e7831e10f206cc0ed01b1037e8b893890055035e58a81bd15b103260dd815d025e042c7f240b181623ab2053c119023a3fca04ec0a703aa027408c8f1a814f4304859811d1e21027608b81d4810b008c039c0e3019d012e06b804b0222048c83e406386320c6c1ec8268809741c408b906c805b02ec067400b80c600b4005804b03223d7c05d9301009a375c06787a100c7002c01680631dfe3c2408b8f1280c7018c08581192169018e85e811d2159002e01680630e36037c005805e80b7031c08f805a8017031c08f800b02da01cc02dd2350a8a1334260805b039d01ce7dc811d1f59019e32b819101a210ea031c02d01ce3bfa02ec0c7023e10f421d800f0c42187c24984a5039d016e028810112aa4cca016c00b005a03ac02d811f018e017468080d101460644013405da71204bc0a7805e80b703ac01680f701f100b6039805b00c6027487280f30192418c0e3805d005a086c04281a50446233c2aa907902363ee47a491ff0552083c89e8f630cce3fe47b781b901d20cbc07a80a7034500b6872906300164e244888ff901d20cbc033887510ee45048fc81030a9a04842b0811b24d613144678fb91e9240f41ab802d0c7a18740ee912f05be041a081c91101d2439483193891ff2019c43c921700ca15145f58fb881930324079c05b214603ae051867e80e7016c07590a3248a01ca075c43f02be0034897861d023610ea031ce531c42195c031407380e60022064c6570cfe44e4006811b24fd016e02d809d9de2028c0bd405b8216040c02d809d087e002c08280650a8a3ed40b193891fe9027602d810b001615ac04e81050335027691a80ea80b7042c0058009020a05ec2a6811b0ad215ac46780e91fea032490890e500b61914116905f065e019c43a8877228247e40ee926b028e0b7c7da80f3013905ee0c88065a26247fc30e8064820b031c08f84c1020a073c2b0913123fe006494841038216426c02f938900e5037e06f90a31de2047484840df83a604bc0898efe80e73fa40b38ef080d70504004816902e63a440398f770142094403581131eea011c0d74073801205cc0b48e9100e621447c180df1ef211fc734811f01ca02847bf81351e4e3e143f287d7081a09e41618b7c81bf00240b481731d22037c08181231a6a01aa06fc073008e037a081c1691ee903b6076811702463e82076cfab02223e9204dc17b1d35025e04b80ed03be026c0898103248641fa081c16902de076a04dd24320ee05a40b781d8812f03b402381df012e463c31e81e1248641fc8c0809b1fe201c4081905883c303b40f081df022e0794921908283cb011c0b491811fed025e0ef81e10a8a0794076816102de025c08b8ff120fe09349044097808e420c04b8ff683cb3ec408b8fb683c303b40c880d101c103b60ef804903c203b4089811d1ded01260248f03021642c20f0c19103c23c0c0b68fb103c7034491a41e185d203a446780af023a3a0c765826d03c20144752813503122b6c06883b1027d0786068843c83bf42dc0ef8f19022a046485290bf018e059c0b68ffb1f7607fc2a2805101fa02bc4aa41df814207847fd924b1f7605bc0ef41e1814205a40efc24d210d076e7f8924b1f6107667f5924b1f4d024e1d683a5082e) (ReplayFast.packedGroup 6 0x624075401d800a1e543d281410146078c02f80970156007c0108017003a0062010c00501460644010837b024e452c00a91b8804304ac083801523ad007600f80a3000a1e7c02287a50f4605040f181cd00be02ac0c8816702723bf4775801d06fe0dec09580151606034401a401d8266007c0028141023e064400e838501a20c2401781a700de46e40c9805900a500760518005015604e4099814103220e2c0aa8b0301a200740e4401f800a1e943d1814103c60734051879f008a02ac3ca8191070e0e04083805f2296025c00b801902ce04ec7808b6d16ce2d3c3dd8c3e80333fbc757812f1fc5005e2ab813d023a044c756400f800a05040c880a1070e0082002c00501a2001c00c8ac7014600640668141002e19fc3d0800f003e1fcc7e680ac803f006400f8ad28033001405d80170f42028c00c802d00e60562016c0170d5a0064016807b001e005c3c8879b000a4c7438880db0b3601e4101402d801e005c3d080190f221e6c0028191005a02d42b280bb0d3e022486a82a4805b003c00b87910f3600140c883a9005a159400b8791000a02ec007869f0112435401d402d89ba1c442cd4021820e4a0a00cc017008e050400780a3002e19fc01f81690161005e0078141002e00ac9c480c9006e0504051800f002e03240158845041e3d8c0a4835519b9005e0518141001e001410b80170032063c0119180802f04cc010806d0292003c0028071002e02ec05180b9019e164c06b8cdc804305047348005001e06d405c81ac802f003c0a080a3042e05a40254005801e05040518009002e00cc0168005018e008410b803782d205da002c037023e001400b8009000e0504051819100fa009a01ac01d006900de05c8073006600b40a080a3002e00247b18036806b00d461b4037908a0d5413380aa800b05040008004806705049c48016804305040518017108a1e441aa8961028600240038191018a46e40108036805b028c01681410cfe005a016c0170012003c0a080a3032200b406480e5023e031c0008093004d00b600b80a3042d005e0a0800f005a005c01980411f9a02c2020c033002e00b400480a30082010c02d806301561e843c8879b001e050409c813b00c201140de8c0317f606341aa8c05017e1fcc056406380b6010c0198791005a002400781910196018403185410255016e05180ab00b6018e0198141000e003c004801700c6008401f4063808e00ca02dc0090272010c020802d00b6038c217405b801205040c88b03003a06f45ff4043808200cc3d087910f36005c0168009001e05040518191032e213405581391606010c00e81c9188600d41aa8413015a114405f9109185d010e01987a1002e065c0c88009014602ac09c8b030f3621343c8802d001e050402d81c9188616f4021405b801e1e4405180ab00c204243d08197032204e4581850f0d2205042dd853111f6235c02d8083025a04c2030c0610aae41b40b28fa080c341dc0b28fa68087143c34883550826010c29888fb11ae016c05f80c280b700fc046816b0aae04da021c1090185010601987a1002e002400380a30082065c055813915f9010601987a10f36005c0168009001e050402180410f36003c0038141032204240b280ff007e018c1d481a08083038c0c08169000a06b40d481ab007e0104137806d267a092c930404380661e843c8879b002e00b4004800f000e05040c88043027207045818bfd186e0634209850f021a05e42e1801d187a06c429887ad0bca30ec47a88fd079e23c44308169031612ac83740438012001c05180d2806b0724621818d0fe6311200cc0c101da0062019c0170282003c025802d001205a404c80c0803303747f140178e3600b40078141006a006400b8fd702263f6a00bc019006a1c6c0a08009001e05840b38043002e00ca021cf9f02263e6200bc1410142064400b4019806a1c6c0a0802d0012003c0c8907d1fb241b409781611dc200647cd4035828200b405180ab001206440b9816902de01ac02b8eaf0033028400bd24f0122010c00b8019014a02ca016c007005a002403e8035018e0184356806900b501860168141003e018400880a301560394004800f00ce1e6c387809f006205cc8398b2080cf052c0b9809e80c3001c016800900fa00d400880a30156000406380e5001e05040c8806700b601a40d380610062015c7708efd03860d9c11291eb256a168c76987a706924722034c0fd014601a40ab815b07fe0afc481814c80d3064400b800d237202944ab40678e3600b201ac011014602ac0048141006a05bc06f4035802200240a0800f033e028c055816d006900460a080a3230202840088069057e04a202dc001018e047c07280a3032203bc0e7404782823f32016c009001e050401680a12496011c356816f01b1011e0a080a1001e1ab402540419f3a3e640888f9a805b0104016404583220354803812a8083003c388802a805b0504007802b0f4202b43cd808700161eec02a803f000e10345bd40218d5a008200dc0411d5d004e0538fef02163fb2007c0f90282028c0c8801300b6003c00d80d100120384022401b8002031c08f802324fe10f431084c10035003e0098001018e047c07280f90282028c0c8800f07fe06ac016805d098203d2016c14100cd003e009811f0282028c0c8800f01524c02007c1410026)) (q (ReplayFast.packedGroup 4 0x83c89e9349200e00541c0809a802b0a3400380ab0eca03c41659107177612dc03f8bd28027000400287a5005605049c44011800200143d2814101460744012400f800200143d281410146025401240038026006a000c1410146064408f80c70002000c10b80d122620034013818502fe060c0e291b90051000e06380050282000c050800f0712004403b856d026a034493140118282000c008811f00b204a40a44003803a000c00a8191028203e408f801701a2017200bc059029203447b6843c802b06440a080af026a03ea001c01d01f2031c08f80050f3e1e543d281410146064400180ab0ada04d4061805f0742025c00a8017004645ac0e7856504b603448d74015873e047c00280a3002a09ac7ae8381007206da001c05f003a047c002879f0f2a1e940a080a30322025c001807702e200841bd838107fe06ac1a0813f003e3e4c00c8fab1d32089c58d40218156090400c801f021a2bc43b28ae0803f008408a811d1f49006600c8fab1d3204bc7d0401982da3c042968eea800700143ca87a50282025c00e80f900021e7c0518191070a0e241bf81870156000c00bc017050200640b08e988007000c055815902a601d40ad817d2472023c0278057003d008674e81131d2d007e00f816d006203a47d7401f9e023a647758e7f0a5a) (q (ReplayFast.packedGroup 3 0x4c467879f0f4a01dc803804d21a249fc00580650c3a187c04e871f0df60abc15f80f68007004c00080050f4a05040518191002a000c265843d2006004400b4003802a004c0a08001000a1e8c3cf87950f4a028c0c880bb019e038c007800d21a20154005806501560274024800302ce04e42ab8f010f762c22006c00d00a244c400bc03d02c2000a00ac0050282490a009c0050282490c0a0800500021e940158013019200540a080a3108a44c41078149000e00143ca80a3032202ac03b826706f6154408380c2802b00143d2879f0002050400980a3005621143ca808b0f4606b400480cd015606cc0da828d2262) (ReplayFast.packedGroup 1 0x28200149218001000a1e8c00180090176033c07180cd0faa028c00381410322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35107 : (runProg 6 (evenMask 217) (s35107,get4 s35107 0) p35107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h72 h76 h80 h88 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35107 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R u120 Z3295 120) 124),Z7492,(R u1 Z3 1)⟩,⟨Z962,(R Z4115 u76 76),Z962,Z962⟩,⟨(R u93 Z1592 93),Z5067,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 Z2466 108),Z6510,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z139,Z3530,Z7706,Z139⟩,⟨Z1127,Z4535,Z1127,Z1127⟩,⟨(R u108 Z1852 108),Z5401,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2605 113),Z6725,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3718,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,(R (R Z4775 u8 8) u72 72),Z1342,Z1342⟩,⟨(R u39 Z2032 39),Z6012,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2871 120),Z6853,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z3974 u8 8) u72 72) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1448 124),(R (R Z4861 u8 8) u72 72),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6224,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3044,Z7185,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,Z7525,(R u65 Z29 65)⟩,⟨Z993,Z4183,Z993,Z993⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5196,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z6552,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3578,Z7747,(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1171 u24 24),Z4615,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1906 109),Z5624,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2660 120),Z6760,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z503,Z3763,Z503,Z503⟩,⟨Z1360,(R (R Z4797 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,⟨(R u49 Z2895 49),Z6877,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z767,(R (R Z3995 u8 8) u72 72),Z767,Z767⟩,⟨(R u93 Z1485 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6276,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7248,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,Z7554,(R u65 Z62 65)⟩,⟨(R u88 Z1026 88),Z4276,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1762,Z5279,Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z6606,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z3633,Z7807,Z281⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R (R Z4737 u8 8) u72 72) u76 76),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1951,Z5816,Z1951,Z1951⟩,⟨Z2734,Z6797,Z2734,Z2734⟩⟩,⟨⟨Z531,Z3830,Z531,Z531⟩,⟨Z1394,(R (R Z4816 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u108 Z2175 108),Z6128,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2969 u60 60),Z7000,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4022 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1502 29),(R Z4943 u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z6372,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3179,Z7307,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3458,Z7611,(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z4395,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5363,Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z6676,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3677,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1309,(R (R Z4756 u8 8) u72 72),Z1309,Z1309⟩,⟨(R u39 Z1980 39),Z5974,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2775 120),Z6830,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u16 Z566 16),Z3868,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1416,(R (R Z4838 u8 8) u72 72),Z1416,Z1416⟩,⟨(R u108 Z2217 108),Z6172,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3015,Z7089,Z3015,Z3015⟩⟩,⟨⟨Z923,(R Z4055 u76 76),Z923,Z923⟩,⟨(R u93 Z1535 93),(R Z5010 u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),Z6418,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3235,Z7352,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u120 Z3299 120),Z7497,(R u1 Z14 1)⟩,⟨Z972,Z4131,Z972,Z972⟩,⟨Z1604,Z5077,Z1604,Z1604⟩,⟨(R u49 Z2490 49),Z6518,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z162 u8 8),Z3536,Z7722,(R Z162 u8 8)⟩,⟨(R u88 Z1134 88),Z4556,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1856,Z5417,Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z6735,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z3724,Z459,Z459⟩,⟨Z1347,(R (R Z4782 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u120 Z2070 120),Z6024,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6858,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z3979 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u124 Z1457 124),(R (R Z4869 u8 8) u72 72),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2297 45),Z6240,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3080 124),Z7204,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,Z7533,(R u65 Z34 65)⟩,⟨Z1003,Z4211,Z1003,Z1003⟩,⟨Z1712,Z5202,Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z6565,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3585,Z7761,(R u65 Z221 65)⟩,⟨(R u88 Z1177 88),Z4667,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1925,Z5666,Z1925,Z1925⟩,⟨(R u124 Z2669 124),Z6766,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z507 u76 76),Z3774,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1369,(R (R Z4801 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2153,Z6088,Z2153,Z2153⟩,⟨(R u113 Z2927 113),Z6906,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4000 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1489 93),(R Z4905 u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z6288,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,Z7257,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3413,Z7582,(R u65 Z66 65)⟩,⟨Z1030,Z4288,Z1030,Z1030⟩,⟨Z1789,Z5298,Z1789,Z1789⟩,⟨(R u49 Z2528 49),Z6616,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z293,Z3641,Z7835,Z293⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R (R Z4741 u8 8) u72 72) u76 76),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1961,Z5922,Z1961,Z1961⟩,⟨(R Z2755 u56 56),Z6803,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z537,Z3845,Z537,Z537⟩,⟨Z1401,(R (R Z4821 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2182,Z6138,Z2182,Z2182⟩,⟨(R u124 Z2975 124),Z7022,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4028 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1507 29),(R Z4978 u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z6386,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3183,Z7312,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3488,Z7625,(R u1 Z103 1)⟩,⟨Z1101,Z4443,Z1101,Z1101⟩,⟨Z1834,Z5372,Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z6682,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3684,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1316,(R (R Z4761 u8 8) u72 72),Z1316,Z1316⟩,⟨(R u39 Z1989 39),Z5986,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u39 Z2803 39),Z6838,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u16 Z571 16),Z3876,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1424,(R (R Z4843 u8 8) u72 72),Z1424,Z1424⟩,⟨(R u108 Z2223 108),Z6184,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3021 u60 60),Z7094,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z930,(R Z4071 u76 76),Z930,Z930⟩,⟨(R u29 Z1557 29),(R Z5015 u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6430,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3260,Z7357,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3303 124),Z7513,(R u65 Z21 65)⟩,⟨Z983,Z4152,Z983,Z983⟩,⟨(R u88 Z1637 88),Z5117,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2497 49),Z6532,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z166 u8 8),Z3543,Z7736,(R Z166 u8 8)⟩,⟨Z1140,Z4583,Z1140,Z1140⟩,⟨(R u108 Z1861 108),Z5511,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2628,Z6748,Z2628,Z2628⟩⟩,⟨⟨Z478,Z3738,Z478,Z478⟩,⟨Z1351,(R (R Z4786 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u45 Z2095 45),Z6040,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6862,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z3984 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z4875 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z6252,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7214,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,Z7540,(R u1 Z38 1)⟩,⟨(R u88 Z1016 88),Z4231,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1733,Z5247,Z1733,Z1733⟩,⟨(R u113 Z2516 113),Z6580,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3594,Z7774,(R u65 Z233 65)⟩,⟨(R u88 Z1184 88),Z4691,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1936,Z5724,Z1936,Z1936⟩,⟨Z2681,Z6771,Z2681,Z2681⟩⟩,⟨⟨(R Z511 u76 76),Z3797,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1381,(R (R Z4806 u8 8) u72 72),Z1381,Z1381⟩,⟨(R Z2158 u44 44),Z6102,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2942,Z6954,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4006 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1493 93),(R Z4921 u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6358,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7263,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3430,Z7592,(R u65 Z70 65)⟩,⟨(R u88 Z1034 88),Z4309,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1814 u103 103),Z5342,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),Z6654,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3651,Z7848,(R Z297 u72 72)⟩,⟨(R u93 Z1281 93),(R (R (R Z4746 u8 8) u72 72) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1968,Z5950,Z1968,Z1968⟩,⟨(R Z2760 u56 56),Z6808,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z556,Z3850,Z556,Z556⟩,⟨Z1408,(R (R Z4827 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2205,Z6150,Z2205,Z2205⟩,⟨(R u124 Z2985 124),Z7039,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4042 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),(R Z4985 u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z6396,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3208,Z7321,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,Z7691,(R u65 Z117 65)⟩,⟨(R Z1117 u24 24),Z4487,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1844 u44 44),Z5377,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2587 49),Z6692,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3697,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1327,(R (R Z4767 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u39 Z1998 39),Z5993,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2815 120),Z6843,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z579,Z3880,Z579,Z579⟩,⟨(R Z1437 u60 60),(R (R Z4849 u8 8) u72 72),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2235,Z6200,Z2235,Z2235⟩,⟨(R u124 Z3029 124),Z7165,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z934,(R Z4086 u76 76),Z934,Z934⟩,⟨(R u29 Z1568 29),(R Z5042 u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z6444,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3267,Z7368,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 (R u120 Z3307 120) 124),Z7520,(R u65 Z25 65)⟩,⟨Z988,Z4163,Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5142,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2502 49),Z6540,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3570,Z7742,(R (R Z188 u72 72) u76 76)⟩,⟨Z1165,Z4595,Z1165,Z1165⟩,⟨Z1867,Z5601,Z1867,Z1867⟩,⟨(R Z2652 u60 60),Z6755,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z485,Z3758,Z485,Z485⟩,⟨Z1356,(R (R Z4790 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z6061,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6872,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z722,(R (R Z3991 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1478 29),(R (R Z4888 u8 8) u72 72),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2316 109),Z6264,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7238,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,Z7544,(R u1 Z42 1)⟩,⟨(R u88 Z1022 88),Z4251,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1750,Z5262,Z1750,Z1750⟩,⟨(R u113 Z2520 113),Z6588,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z267,Z3615,Z7786,Z267⟩,⟨(R u88 Z1229 88),(R (R (R Z4733 u8 8) u72 72) u76 76),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1943,Z5760,Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z6778,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z519,Z3813,Z519,Z519⟩,⟨Z1385,(R (R Z4812 u8 8) u72 72),Z1385,Z1385⟩,⟨(R u108 Z2164 108),Z6115,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2956,Z6963,Z2956,Z2956⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4012 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1497 93),(R Z4939 u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z6368,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3158,Z7278,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3451,Z7603,(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z4343,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z5353,Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6664,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z314,Z3671,Z314,Z314⟩,⟨(R u93 Z1293 93),(R (R Z4752 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1973,Z5962,Z1973,Z1973⟩,⟨(R u120 Z2771 120),Z6813,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z561 u76 76),Z3856,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1412,(R (R Z4832 u8 8) u72 72),Z1412,Z1412⟩,⟨(R Z2210 u44 44),Z6160,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2997,Z7084,Z2997,Z2997⟩⟩,⟨⟨Z896,(R (R Z4047 u8 8) u72 72),Z896,Z896⟩,⟨(R u93 Z1531 93),(R Z5001 u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),Z6408,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3228,Z7344,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,Z7696,(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),Z4527,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1848,Z5384,Z1848,Z1848⟩,⟨(R u49 Z2591 49),Z6704,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3710,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1333,(R (R Z4771 u8 8) u72 72),Z1333,Z1333⟩,⟨(R u39 Z2002 39),Z6000,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2822 120),Z6847,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3884,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,(R (R Z4854 u8 8) u72 72),Z1441,Z1441⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6214,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3033 124),Z7180,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z957,(R Z4095 u76 76),Z957,Z957⟩,⟨(R u93 Z1582 93),Z5057,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2424 109),Z6498,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R Z3289 u56 56) u60 60),Z7383,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3296 124),Z7493,(R u1 Z5 1)⟩,⟨Z967,(R Z4116 u76 76),Z967,Z967⟩,⟨(R u93 Z1593 93),Z5071,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u108 Z2472 108),Z6512,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z141,Z3531,Z7710,Z141⟩,⟨Z1131,Z4547,Z1131,Z1131⟩,⟨(R u108 Z1853 108),Z5406,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2612 113),Z6729,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3719,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R (R Z4777 u8 8) u72 72),Z1343,Z1343⟩,⟨(R u39 Z2035 39),Z6014,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2872 120),Z6854,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z3975 u8 8) u72 72) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1450,(R (R Z4863 u8 8) u72 72),Z1450,Z1450⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6228,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3045,Z7186,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3318,Z7526,(R u65 Z30 65)⟩,⟨Z997,Z4187,Z997,Z997⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5197,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6556,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3579,Z7754,(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1172 u24 24),Z4619,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1917 109),Z5653,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2662 124),Z6761,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z504,Z3765,Z504,Z504⟩,⟨Z1362,(R (R Z4798 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2144,Z6082,Z2144,Z2144⟩,⟨(R u49 Z2901 49),Z6887,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z768,(R (R Z3996 u8 8) u72 72),Z768,Z768⟩,⟨(R u93 Z1486 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6278,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7249,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3376,Z7556,(R u65 Z63 65)⟩,⟨(R u88 Z1027 88),Z4277,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1763,Z5283,Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z6608,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z3635,Z7810,Z282⟩,⟨(R u88 Z1238 88),(R (R (R Z4738 u8 8) u72 72) u76 76),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1954,Z5874,Z1954,Z1954⟩,⟨Z2742,Z6798,Z2742,Z2742⟩⟩,⟨⟨Z533,Z3837,Z533,Z533⟩,⟨Z1395,(R (R Z4817 u8 8) u72 72),Z1395,Z1395⟩,⟨(R u108 Z2176 108),Z6132,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2970 u60 60),Z7001,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4023 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1504 29),(R Z4946 u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2338 45),Z6378,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3180,Z7309,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,Z7618,(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),Z4399,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1828,Z5364,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z6678,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,Z3679,Z340,Z340⟩,⟨Z1310,(R (R Z4757 u8 8) u72 72),Z1310,Z1310⟩,⟨(R u39 Z1983 39),Z5976,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2785,Z6831,Z2785,Z2785⟩⟩,⟨⟨Z567,Z3873,Z567,Z567⟩,⟨Z1418,(R (R Z4839 u8 8) u72 72),Z1418,Z1418⟩,⟨(R u108 Z2218 108),Z6177,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3017,Z7091,Z3017,Z3017⟩⟩,⟨⟨Z924,(R Z4058 u76 76),Z924,Z924⟩,⟨(R u93 Z1536 93),(R Z5011 u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6420,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3237,Z7353,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3300,Z7498,(R u1 Z18 1)⟩,⟨Z979,Z4143,Z979,Z979⟩,⟨Z1606,Z5079,Z1606,Z1606⟩,⟨(R u49 Z2491 49),Z6520,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3538,Z7725,(R Z163 u8 8)⟩,⟨(R u88 Z1135 88),Z4562,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1857,Z5434,Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z6737,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z471,Z3733,Z471,Z471⟩,⟨Z1348,(R (R Z4783 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u120 Z2073 120),Z6028,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6859,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z696,(R (R Z3980 u8 8) u72 72),Z696,Z696⟩,⟨(R Z1460 u76 76),(R (R Z4870 u8 8) u72 72),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2298 45),Z6241,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7206,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3326,Z7534,Z35⟩,⟨Z1004,Z4212,Z1004,Z1004⟩,⟨Z1723,Z5211,Z1723,Z1723⟩,⟨(R u113 Z2513 113),Z6568,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3589,Z7770,(R u65 Z226 65)⟩,⟨(R u88 Z1179 88),Z4671,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1928,Z5674,Z1928,Z1928⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6768,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R Z508 u76 76),Z3793,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1370,(R (R Z4802 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2154,Z6092,Z2154,Z2154⟩,⟨(R u113 Z2928 113),Z6922,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4002 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1490 93),(R Z4908 u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6292,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7259,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,Z7583,(R u65 Z67 65)⟩,⟨Z1031,Z4293,Z1031,Z1031⟩,⟨Z1811,Z5317,Z1811,Z1811⟩,⟨(R u49 Z2529 49),Z6620,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3642,Z7836,(R Z294 u72 72)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R (R Z4742 u8 8) u72 72) u76 76),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1962,Z5935,Z1962,Z1962⟩,⟨(R Z2756 u56 56),Z6804,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z550,Z3847,Z550,Z550⟩,⟨Z1403,(R (R Z4824 u8 8) u72 72),Z1403,Z1403⟩,⟨Z2187,Z6140,Z2187,Z2187⟩,⟨(R u124 Z2976 124),Z7029,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4030 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1508 29),(R Z4979 u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z6388,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3205,Z7314,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,Z7626,(R u1 Z104 1)⟩,⟨Z1112,Z4447,Z1112,Z1112⟩,⟨Z1837,Z5373,Z1837,Z1837⟩,⟨(R u49 Z2577 49),Z6683,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3686,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1321,(R (R Z4762 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u39 Z1993 39),Z5988,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u39 Z2804 39),Z6839,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z573,Z3877,Z573,Z573⟩,⟨Z1425,(R (R Z4844 u8 8) u72 72),Z1425,Z1425⟩,⟨(R u108 Z2224 108),Z6192,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3023 u60 60),Z7101,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z931,(R Z4075 u76 76),Z931,Z931⟩,⟨(R u29 Z1564 29),(R Z5019 u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6432,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3261,Z7360,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3304 120),Z7514,(R u65 Z22 65)⟩,⟨Z984,Z4155,Z984,Z984⟩,⟨(R u88 Z1643 88),Z5118,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2498 49),Z6533,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z167 u8 8),Z3563,Z7738,(R Z167 u8 8)⟩,⟨Z1146,Z4584,Z1146,Z1146⟩,⟨(R u108 Z1862 108),Z5526,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6750,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z480,Z3739,Z480,Z480⟩,⟨Z1353,(R (R Z4787 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2107,Z6046,Z2107,Z2107⟩,⟨(R u120 Z2880 120),Z6869,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z3986 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z4883 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z6256,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3087 124),Z7218,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,Z7541,(R u1 Z39 1)⟩,⟨Z1018,Z4232,Z1018,Z1018⟩,⟨Z1735,Z5248,Z1735,Z1735⟩,⟨(R u113 Z2517 113),Z6582,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z3595,Z7775,Z244⟩,⟨Z1190,Z4707,Z1190,Z1190⟩,⟨Z1937,Z5736,Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z6773,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z3799,Z512,Z512⟩,⟨Z1382,(R (R Z4807 u8 8) u72 72),Z1382,Z1382⟩,⟨(R Z2159 u44 44),Z6106,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2946,Z6955,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4007 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1494 93),(R Z4924 u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z6360,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7266,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3432,Z7594,(R u65 Z71 65)⟩,⟨Z1039,Z4311,Z1039,Z1039⟩,⟨Z1815,Z5343,Z1815,Z1815⟩,⟨(R u113 Z2549 113),Z6656,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,Z3653,Z298,Z298⟩,⟨(R u93 Z1286 93),(R (R (R Z4749 u8 8) u72 72) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,Z5956,Z1969,Z1969⟩,⟨(R u120 Z2762 120),Z6809,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z557,Z3852,Z557,Z557⟩,⟨Z1409,(R (R Z4828 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2206,Z6152,Z2206,Z2206⟩,⟨(R u124 Z2986 124),Z7054,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4043 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R Z4991 u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),Z6398,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3209,Z7323,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,Z7692,(R u65 Z118 65)⟩,⟨(R Z1118 u24 24),Z4507,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1845,Z5380,Z1845,Z1845⟩,⟨(R u49 Z2588 49),Z6696,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,Z3704,Z406,Z406⟩,⟨Z1328,(R (R Z4768 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u39 Z1999 39),Z5994,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2817 120),Z6844,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u16 Z582 16),Z3881,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1438 u60 60),(R (R Z4850 u8 8) u72 72),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2241,Z6202,Z2241,Z2241⟩,⟨(R u124 Z3030 124),Z7177,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z936,(R Z4087 u76 76),Z936,Z936⟩,⟨(R u29 Z1569 29),(R Z5045 u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),Z6448,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3268,Z7371,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 (R u120 Z3308 120) 124),Z7521,(R u65 Z26 65)⟩,⟨Z989,Z4164,Z989,Z989⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5150,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6546,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3572,Z7743,(R (R Z189 u72 72) u76 76)⟩,⟨Z1167,Z4596,Z1167,Z1167⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5610,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6756,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z491,Z3759,Z491,Z491⟩,⟨Z1357,(R (R Z4792 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z6064,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6873,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z724,(R (R Z3992 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1480 29),(R (R Z4889 u8 8) u72 72),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2317 109),Z6270,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7239,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,Z7545,(R u1 Z43 1)⟩,⟨Z1023,Z4253,Z1023,Z1023⟩,⟨Z1759,Z5266,Z1759,Z1759⟩,⟨(R u113 Z2521 113),Z6592,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3619,Z7789,(R Z269 u8 8)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R (R Z4734 u8 8) u72 72) u76 76),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1945,Z5788,Z1945,Z1945⟩,⟨(R u113 Z2719 113),Z6793,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z522,Z3814,Z522,Z522⟩,⟨Z1388,(R (R Z4813 u8 8) u72 72),Z1388,Z1388⟩,⟨(R u108 Z2166 108),Z6118,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2965,Z6966,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4014 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1498 93),(R Z4940 u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z6369,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3169,Z7281,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,Z7604,(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z4367,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5354,Z1821,Z1821⟩,⟨(R u113 Z2553 113),Z6668,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3672,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1299 93),(R (R Z4753 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1974,Z5964,Z1974,Z1974⟩,⟨(R u120 Z2772 120),Z6815,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z562 u76 76),Z3857,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1413,(R (R Z4833 u8 8) u72 72),Z1413,Z1413⟩,⟨(R Z2211 u44 44),Z6164,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2999,Z7085,Z2999,Z2999⟩⟩,⟨⟨Z906,(R (R Z4048 u8 8) u72 72),Z906,Z906⟩,⟨(R u93 Z1532 93),(R Z5002 u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z6412,Z2382,Z2382⟩,⟨Z3229,Z7347,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,Z7697,(R u65 Z128 65)⟩,⟨(R u88 Z1122 88),Z4528,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u108 Z1849 108),Z5385,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2602 113),Z6708,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z429,Z3712,Z429,Z429⟩,⟨Z1335,(R (R Z4772 u8 8) u72 72),Z1335,Z1335⟩,⟨(R u39 Z2003 39),Z6006,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2839 u103 103),Z6848,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3885,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1443 124),(R (R Z4857 u8 8) u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2273 108),Z6216,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u124 Z3034 124),Z7182,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z958,(R Z4099 u76 76),Z958,Z958⟩,⟨(R u93 Z1583 93),Z5061,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,Z6500,Z2435,Z2435⟩,⟨(R u124 Z3291 124),Z7386,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z3297 124),Z7495,(R u1 Z6 1)⟩,⟨Z970,(R Z4119 u76 76),Z970,Z970⟩,⟨(R u93 Z1594 93),Z5072,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u108 Z2478 108),Z6514,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z157,Z3533,Z7718,Z157⟩,⟨(R u88 Z1132 88),Z4548,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1854,Z5410,Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z6732,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3721,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,(R (R Z4778 u8 8) u72 72),Z1344,Z1344⟩,⟨(R (R Z2056 u8 8) u56 56),Z6016,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6855,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z3976 u8 8) u72 72) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1452 124),(R (R Z4866 u8 8) u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6232,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3051,Z7187,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,Z7528,(R u65 Z31 65)⟩,⟨Z998,Z4203,Z998,Z998⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5198,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6560,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z194,Z3581,Z7757,Z194⟩,⟨(R Z1173 u24 24),Z4651,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1920 u103 103),Z5654,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2663 124),Z6762,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z505,Z3767,Z505,Z505⟩,⟨Z1365,(R (R Z4799 u8 8) u72 72),Z1365,Z1365⟩,⟨Z2145,Z6084,Z2145,Z2145⟩,⟨Z2916,Z6888,Z2916,Z2916⟩⟩,⟨⟨Z769,(R (R Z3998 u8 8) u72 72),Z769,Z769⟩,⟨(R u93 Z1487 93),(R (R Z4903 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6280,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7251,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,Z7559,(R u65 Z64 65)⟩,⟨(R u88 Z1028 88),Z4280,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1765,Z5284,Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6610,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z290,Z3637,Z7811,Z290⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R (R Z4739 u8 8) u72 72) u76 76),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1957,Z5886,Z1957,Z1957⟩,⟨Z2743,Z6800,Z2743,Z2743⟩⟩,⟨⟨Z534,Z3842,Z534,Z534⟩,⟨Z1396,(R (R Z4819 u8 8) u72 72),Z1396,Z1396⟩,⟨(R u108 Z2177 108),Z6134,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2972 u60 60),Z7010,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4024 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),(R Z4950 u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),Z6380,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3181,Z7310,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3465,Z7620,(R u1 Z101 1)⟩,⟨Z1091,Z4431,Z1091,Z1091⟩,⟨Z1830,Z5368,Z1830,Z1830⟩,⟨(R u113 Z2558 113),Z6680,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z343,Z3680,Z343,Z343⟩,⟨Z1311,(R (R Z4758 u8 8) u72 72),Z1311,Z1311⟩,⟨(R u39 Z1984 39),Z5978,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2787,Z6833,Z2787,Z2787⟩⟩,⟨⟨Z568,Z3874,Z568,Z568⟩,⟨Z1419,(R (R Z4840 u8 8) u72 72),Z1419,Z1419⟩,⟨(R u108 Z2219 108),Z6178,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3018,Z7092,Z3018,Z3018⟩⟩,⟨⟨Z925,(R Z4063 u76 76),Z925,Z925⟩,⟨(R u29 Z1554 29),(R Z5012 u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z6426,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3258,Z7354,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 (R u120 Z3301 120) 124),Z7500,(R u65 Z19 65)⟩,⟨Z980,Z4147,Z980,Z980⟩,⟨(R u16 Z1625 16),Z5081,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2492 49),Z6524,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3540,Z7733,(R Z164 u8 8)⟩,⟨(R u88 Z1137 88),Z4567,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1858 108),Z5464,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2617 113),Z6739,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z472,Z3735,Z472,Z472⟩,⟨Z1349,(R (R Z4784 u8 8) u72 72),Z1349,Z1349⟩,⟨(R (R Z2078 u72 72) u103 103),Z6032,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2877 120),Z6860,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z714,(R (R Z3982 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1470 29),(R (R Z4871 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2303 45),Z6242,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3082 124),Z7207,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3333,Z7535,(R u1 Z36 1)⟩,⟨Z1005,Z4219,Z1005,Z1005⟩,⟨Z1729,Z5235,Z1729,Z1729⟩,⟨(R u113 Z2514 113),Z6572,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3591,Z7771,(R u65 Z227 65)⟩,⟨(R u88 Z1180 88),Z4675,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1930,Z5696,Z1930,Z1930⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6769,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R Z509 u76 76),Z3794,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1376,(R (R Z4803 u8 8) u72 72),Z1376,Z1376⟩,⟨Z2156,Z6096,Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z6950,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4003 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1491 93),(R Z4910 u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7260,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3422,Z7587,(R u65 Z68 65)⟩,⟨(R u88 Z1032 88),Z4305,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1812 u103 103),Z5318,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),Z6624,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3647,Z7844,(R Z295 u72 72)⟩,⟨Z1254,(R (R (R Z4744 u8 8) u72 72) u76 76),Z1254,Z1254⟩,⟨Z1963,Z5942,Z1963,Z1963⟩,⟨(R Z2757 u56 56),Z6805,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z551,Z3848,Z551,Z551⟩,⟨Z1406,(R (R Z4825 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2189,Z6146,Z2189,Z2189⟩,⟨(R u124 Z2983 124),Z7030,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4031 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),(R Z4980 u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),Z6390,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3206,Z7318,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,Z7688,(R u65 Z115 65)⟩,⟨Z1114,Z4463,Z1114,Z1114⟩,⟨(R Z1840 u44 44),Z5375,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2578 49),Z6684,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3688,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1322,(R (R Z4763 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u39 Z1994 39),Z5989,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u39 Z2807 39),Z6840,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u16 Z576 16),Z3878,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1427,(R (R Z4847 u8 8) u72 72),Z1427,Z1427⟩,⟨(R u108 Z2225 108),Z6196,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3026 124),Z7122,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z932,(R Z4080 u76 76),Z932,Z932⟩,⟨(R u29 Z1566 29),(R Z5020 u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z6436,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3263,Z7362,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3305 120),Z7516,(R u65 Z23 65)⟩,⟨Z985,Z4156,Z985,Z985⟩,⟨(R u88 Z1650 88),Z5131,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2499 49),Z6534,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z177,Z3564,Z7739,Z177⟩,⟨Z1148,Z4587,Z1148,Z1148⟩,⟨Z1863,Z5531,Z1863,Z1863⟩,⟨(R (R Z2650 u56 56) u60 60),Z6753,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z482,Z3741,Z482,Z482⟩,⟨Z1354,(R (R Z4788 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z6052,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6870,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z3988 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z4884 u8 8) u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),Z6258,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7224,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,Z7542,(R u1 Z40 1)⟩,⟨(R u88 Z1020 88),Z4247,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1736,Z5249,Z1736,Z1736⟩,⟨(R u113 Z2518 113),Z6584,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3613,Z7782,Z247⟩,⟨Z1193,Z4731,Z1193,Z1193⟩,⟨Z1940,Z5742,Z1940,Z1940⟩,⟨(R u113 Z2708 113),Z6774,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z516,Z3800,Z516,Z516⟩,⟨Z1383,(R (R Z4808 u8 8) u72 72),Z1383,Z1383⟩,⟨(R Z2160 u44 44),Z6113,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2952,Z6958,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4008 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1495 93),(R Z4927 u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6364,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7267,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3433,Z7596,Z87⟩,⟨(R u29 Z1044 29),Z4312,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),Z5345,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),Z6658,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3654,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1287 93),(R (R (R Z4750 u8 8) u72 72) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1971,Z5958,Z1971,Z1971⟩,⟨(R u120 Z2763 120),Z6810,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z559 u76 76),Z3854,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1410,(R (R Z4829 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2207,Z6154,Z2207,Z2207⟩,⟨(R u124 Z2987 124),Z7067,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z883,(R (R Z4044 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1529 93),(R Z4992 u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2363 109),Z6400,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,Z7324,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3500,Z7694,(R u65 Z125 65)⟩,⟨(R Z1119 u24 24),Z4516,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z1846 108),Z5381,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2589 49),Z6698,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3707,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,(R (R Z4769 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u39 Z2000 39),Z5996,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u120 Z2818 120),Z6845,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z589 u44 44),Z3882,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1439 u60 60),(R (R Z4852 u8 8) u72 72),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u108 Z2269 108),Z6204,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3031 124),Z7178,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z941,(R Z4088 u76 76),Z941,Z941⟩,⟨(R u93 Z1580 93),(R Z5049 u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),Z6494,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3274,Z7372,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3309 124),Z7522,(R u65 Z27 65)⟩,⟨Z991,Z4167,Z991,Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5172,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z6548,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3574,Z7745,(R Z190 u72 72)⟩,⟨(R Z1169 u24 24),Z4599,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5616,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6758,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z492,Z3761,Z492,Z492⟩,⟨Z1358,(R (R Z4793 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z6068,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6874,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z3993 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1483 29),(R (R Z4892 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6272,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3093 124),Z7240,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,Z7552,(R u1 Z44 1)⟩,⟨Z1024,Z4274,Z1024,Z1024⟩,⟨Z1760,Z5267,Z1760,Z1760⟩,⟨Z2522,Z6596,Z2522,Z2522⟩⟩,⟨⟨(R Z270 u8 8),Z3620,Z7803,(R Z270 u8 8)⟩,⟨(R u88 Z1232 88),(R (R (R Z4735 u8 8) u72 72) u76 76),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1946,Z5801,Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z6795,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z524,Z3818,Z524,Z524⟩,⟨Z1389,(R (R Z4814 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2171,Z6120,Z2171,Z2171⟩,⟨(R Z2967 u60 60),Z6967,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4015 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1499 93),(R Z4941 u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z6370,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3175,Z7285,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,Z7606,(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z4379,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z5357,Z1822,Z1822⟩,⟨(R u113 Z2554 113),Z6672,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3674,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1304,(R (R Z4754 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1975,Z5966,Z1975,Z1975⟩,⟨(R u120 Z2773 120),Z6817,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z563 u76 76),Z3861,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1414,(R (R Z4836 u8 8) u72 72),Z1414,Z1414⟩,⟨(R Z2212 u44 44),Z6168,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3011,Z7086,Z3011,Z3011⟩⟩,⟨⟨Z907,(R Z4050 u76 76),Z907,Z907⟩,⟨(R u93 Z1533 93),(R Z5003 u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z6414,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3232,Z7349,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3527,Z7699,(R u65 Z129 65)⟩,⟨(R u88 Z1124 88),Z4531,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1850,Z5388,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6712,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3715,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,(R (R Z4773 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2030,Z6008,Z2030,Z2030⟩,⟨(R u120 Z2867 120),Z6850,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3886,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1444,(R (R Z4858 u8 8) u72 72),Z1444,Z1444⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6218,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3035 124),Z7183,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z959,(R Z4100 u76 76),Z959,Z959⟩,⟨(R u93 Z1590 93),Z5062,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2455 16),Z6502,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u120 Z3292 120),Z7390,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z3298 120),Z7496,(R u1 Z11 1)⟩,⟨Z971,Z4123,Z971,Z971⟩,⟨(R u93 Z1595 93),Z5075,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2485 u80 80),Z6516,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z161,Z3534,Z7721,Z161⟩,⟨(R u88 Z1133 88),Z4552,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u108 Z1855 108),Z5411,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2614 113),Z6734,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z3722,Z455,Z455⟩,⟨Z1345,(R (R Z4779 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u120 Z2068 120),Z6020,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2874 120),Z6857,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z671,(R (R Z3978 u8 8) u72 72),Z671,Z671⟩,⟨(R u124 Z1454 124),(R (R Z4867 u8 8) u72 72),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6238,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u124 Z3079 124),Z7202,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3320,Z7531,(R u65 Z32 65)⟩,⟨Z999,Z4207,Z999,Z999⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5199,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6564,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3582,Z7758,(R u1 Z195 1)⟩,⟨(R u88 Z1175 88),Z4655,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1924,Z5656,Z1924,Z1924⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6763,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R Z506 u76 76),Z3773,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1368,(R (R Z4800 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2146,Z6086,Z2146,Z2146⟩,⟨(R u113 Z2921 113),Z6901,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z3999 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1488 93),(R Z4904 u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6284,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3100 124),Z7255,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3410,Z7560,(R u65 Z65 65)⟩,⟨Z1029,Z4286,Z1029,Z1029⟩,⟨(R u39 Z1770 39),Z5296,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2527 49),Z6612,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z291,Z3639,Z7833,Z291⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R (R Z4740 u8 8) u72 72) u76 76),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1960,Z5890,Z1960,Z1960⟩,⟨Z2754,Z6801,Z2754,Z2754⟩⟩,⟨⟨Z536,Z3843,Z536,Z536⟩,⟨Z1400,(R (R Z4820 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u108 Z2178 108),Z6136,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z2973 124),Z7011,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4027 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),(R Z4951 u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z6382,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3182,Z7311,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3467,Z7622,(R u1 Z102 1)⟩,⟨Z1095,Z4442,Z1095,Z1095⟩,⟨Z1831,Z5371,Z1831,Z1831⟩,⟨Z2575,Z6681,Z2575,Z2575⟩⟩,⟨⟨(R Z347 u72 72),Z3682,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1315,(R (R Z4759 u8 8) u72 72),Z1315,Z1315⟩,⟨(R u39 Z1987 39),Z5980,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u39 Z2801 39),Z6834,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u16 Z570 16),Z3875,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1421,(R (R Z4842 u8 8) u72 72),Z1421,Z1421⟩,⟨(R u108 Z2220 108),Z6180,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3020 u60 60),Z7093,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z927,(R Z4070 u76 76),Z927,Z927⟩,⟨(R u29 Z1555 29),(R Z5014 u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6428,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3259,Z7356,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3302 124),Z7512,(R u65 Z20 65)⟩,⟨Z982,Z4151,Z982,Z982⟩,⟨(R Z1628 u24 24),Z5116,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2496 49),Z6528,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z165,Z3542,Z7735,Z165⟩,⟨Z1138,Z4582,Z1138,Z1138⟩,⟨(R u108 Z1859 108),Z5480,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2626,Z6742,Z2626,Z2626⟩⟩,⟨⟨Z475,Z3737,Z475,Z475⟩,⟨Z1350,(R (R Z4785 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u45 Z2084 45),Z6036,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2878 120),Z6861,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z715,(R (R Z3983 u8 8) u72 72),Z715,Z715⟩,⟨(R u29 Z1471 29),(R (R Z4874 u8 8) u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2306 45),Z6244,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7212,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3335,Z7538,(R u1 Z37 1)⟩,⟨Z1009,Z4227,Z1009,Z1009⟩,⟨Z1730,Z5238,Z1730,Z1730⟩,⟨(R u113 Z2515 113),Z6578,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3593,Z7773,(R u65 Z232 65)⟩,⟨(R u88 Z1181 88),Z4687,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1935,Z5715,Z1935,Z1935⟩,⟨(R u124 Z2674 124),Z6770,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z510,Z3795,Z510,Z510⟩,⟨Z1380,(R (R Z4804 u8 8) u72 72),Z1380,Z1380⟩,⟨(R Z2157 u44 44),Z6100,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2934 113),Z6951,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z776,(R (R Z4004 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1492 93),(R Z4911 u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6352,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7262,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3427,Z7588,(R u65 Z69 65)⟩,⟨(R u88 Z1033 88),Z4308,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1813 u103 103),Z5340,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),Z6628,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3649,Z7846,(R Z296 u72 72)⟩,⟨(R u29 Z1255 29),(R (R (R Z4745 u8 8) u72 72) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z5946,Z1967,Z1967⟩,⟨(R Z2758 u56 56),Z6807,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z555,Z3849,Z555,Z555⟩,⟨Z1407,(R (R Z4826 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2204,Z6148,Z2204,Z2204⟩,⟨(R u124 Z2984 124),Z7037,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4032 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),(R Z4981 u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),Z6392,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3207,Z7319,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,Z7689,(R u65 Z116 65)⟩,⟨(R Z1116 u24 24),Z4467,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1842 u44 44),Z5376,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2579 49),Z6688,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3691,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1323,(R (R Z4766 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u39 Z1996 39),Z5992,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2809 u56 56),Z6842,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u16 Z577 16),Z3879,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1430,(R (R Z4848 u8 8) u72 72),Z1430,Z1430⟩,⟨Z2231,Z6198,Z2231,Z2231⟩,⟨(R u124 Z3028 124),Z7158,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z933,(R Z4082 u76 76),Z933,Z933⟩,⟨(R u29 Z1567 29),(R Z5028 u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z6440,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3264,Z7364,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3306,Z7518,(R u65 Z24 65)⟩,⟨Z986,Z4162,Z986,Z986⟩,⟨(R Z1655 u80 80),Z5141,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2500 49),Z6536,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z183,Z3566,Z7740,Z183⟩,⟨Z1160,Z4588,Z1160,Z1160⟩,⟨(R u108 Z1864 108),Z5592,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2651 u56 56),Z6754,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z483,Z3756,Z483,Z483⟩,⟨Z1355,(R (R Z4789 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z6060,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6871,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z3990 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z4887 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z6260,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3089 124),Z7226,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,Z7543,(R u1 Z41 1)⟩,⟨(R u88 Z1021 88),Z4248,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1749,Z5259,Z1749,Z1749⟩,⟨(R u113 Z2519 113),Z6586,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z256,Z3614,Z7785,Z256⟩,⟨Z1200,Z4732,Z1200,Z1200⟩,⟨Z1941,Z5759,Z1941,Z1941⟩,⟨(R u113 Z2713 113),Z6777,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z518,Z3811,Z518,Z518⟩,⟨Z1384,(R (R Z4811 u8 8) u72 72),Z1384,Z1384⟩,⟨(R Z2162 u44 44),Z6114,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2953,Z6962,Z2953,Z2953⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4010 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1496 93),(R Z4932 u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6366,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7270,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3437,Z7599,Z88⟩,⟨(R u29 Z1051 29),Z4332,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1818,Z5351,Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z6660,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3656,Z300,Z300⟩,⟨(R u93 Z1292 93),(R (R Z4751 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,Z5960,Z1972,Z1972⟩,⟨(R u120 Z2764 120),Z6812,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z560 u76 76),Z3855,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1411,(R (R Z4831 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2209,Z6156,Z2209,Z2209⟩,⟨(R u124 Z2988 124),Z7082,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z894,(R (R Z4046 u8 8) u72 72),Z894,Z894⟩,⟨(R u93 Z1530 93),(R Z5000 u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),Z6406,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3216,Z7343,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3503,Z7695,(R u65 Z126 65)⟩,⟨Z1120,Z4520,Z1120,Z1120⟩,⟨Z1847,Z5383,Z1847,Z1847⟩,⟨(R u49 Z2590 49),Z6700,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3708,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1330,(R (R Z4770 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u39 Z2001 39),Z5998,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2820 120),Z6846,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,⟨Z1440,(R (R Z4853 u8 8) u72 72),Z1440,Z1440⟩,⟨(R u108 Z2270 108),Z6212,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3032 124),Z7179,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z954,(R Z4094 u76 76),Z954,Z954⟩,⟨(R u93 Z1581 93),(R Z5056 u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z6496,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3280,Z7375,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u120 Z3310 120),Z7523,(R u65 Z28 65)⟩,⟨Z992,Z4168,Z992,Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5177,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z6550,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3575,Z7746,(R Z191 u76 76)⟩,⟨(R Z1170 u24 24),Z4603,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1905 109),Z5618,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6759,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z502,Z3762,Z502,Z502⟩,⟨Z1359,(R (R Z4794 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2133,Z6072,Z2133,Z2133⟩,⟨(R u120 Z2887 120),Z6876,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z750,(R (R Z3994 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1484 93),(R (R Z4893 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6274,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7242,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,Z7553,(R u1 Z45 1)⟩,⟨Z1025,Z4275,Z1025,Z1025⟩,⟨Z1761,Z5271,Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z6600,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3632,Z7806,(R Z273 u8 8)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R (R Z4736 u8 8) u72 72) u76 76),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1948,Z5806,Z1948,Z1948⟩,⟨Z2731,Z6796,Z2731,Z2731⟩⟩,⟨⟨Z528,Z3823,Z528,Z528⟩,⟨Z1391,(R (R Z4815 u8 8) u72 72),Z1391,Z1391⟩,⟨(R u108 Z2173 108),Z6126,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2968 u60 60),Z6970,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4016 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1501 29),(R Z4942 u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z6371,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3176,Z7291,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,Z7607,(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z4387,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5362,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z6674,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3675,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1307,(R (R Z4755 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1976,Z5968,Z1976,Z1976⟩,⟨(R u120 Z2774 120),Z6829,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z564,Z3866,Z564,Z564⟩,⟨Z1415,(R (R Z4837 u8 8) u72 72),Z1415,Z1415⟩,⟨Z2215,Z6170,Z2215,Z2215⟩,⟨Z3012,Z7087,Z3012,Z3012⟩⟩,⟨⟨Z920,(R Z4051 u76 76),Z920,Z920⟩,⟨(R u93 Z1534 93),(R Z5005 u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6416,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3234,Z7351,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3528,Z7703,(R u65 Z130 65)⟩,⟨(R u88 Z1125 88),Z4532,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1851,Z5389,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z6722,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3716,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R (R Z4774 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u39 Z2031 39),Z6010,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6851,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3889,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1446 124),(R (R Z4859 u8 8) u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6220,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3041,Z7184,Z3041,Z3041⟩⟩,⟨⟨Z960,(R Z4114 u76 76),Z960,Z960⟩,⟨(R u93 Z1591 93),Z5064,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2456 u44 44),Z6504,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3294,Z7490,Z3294,Z3294⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35107 ok35107)
