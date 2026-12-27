import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s37059 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905708437688) (lf 9002947946860493013028) (lf 57349)) (node (lf 103914386137229) (lf 963882476215304259) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711688377) (lf 123157382692916) (lf 16711688377) (lf 16711688377)) (node (lf 6510272597) (lf 96767425970224) (lf 6510272597) (lf 6510272597))) (node (node (lf 13356032135) (lf 3473695) (lf 9002947964452679057476) (lf 13356032135)) (node (lf 11879637157) (lf 105562780467216) (lf 11879637157) (lf 11879637157)) (node (lf 12953575601) (lf 117661971955796) (lf 12953575601) (lf 12953575601)) (node (lf 1826975) (lf 1099008061853302892) (lf 1826975) (lf 1826975))) (node (node (lf 17043571204103) (lf 3342681) (lf 17043571204103) (lf 17043571204103)) (node (lf 61026049777679) (lf 9150548916650155622428) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 828739305504964620) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 9076861010750892507148) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10182981059645083369476) (lf 774708756574732316) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 99517816152213) (lf 9298077842039919706156) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 1098963531162615828) (lf 1712209) (lf 1712209)) (node (lf 68727329300533) (lf 9002803822876323872788) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 1335431) (lf 8389599329) (lf 9076689888258703278118) (lf 1335431)) (node (lf 1302673) (lf 16644333688) (lf 1302673) (lf 1302673)) (node (lf 2056383) (lf 9150548930943806783542) (lf 2056383) (lf 2056383)) (node (lf 1007711) (lf 1062950677531951160) (lf 1007711) (lf 1007711))) (node (node (lf 9731907717) (lf 3391789) (lf 1071971067906293840) (lf 9731907717)) (node (lf 1400875) (lf 138548129792016) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 129752774959212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 639585920856735752) (lf 1990885) (lf 1990885))) (node (node (lf 1187857) (lf 3342697) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 7896026205547059920926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1925323) (lf 1098955283147685900) (lf 1925323) (lf 1925323)) (node (lf 16980484331) (lf 9076473702282449567758) (lf 16980484331) (lf 16980484331))) (node (node (lf 30238650327059) (lf 774708756708950046) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508519) (lf 7379517380278345973806) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 137998776467478) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664461493) (lf 9076861015148939018260) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 891809490222497840) (lf 4630814725)) (node (lf 1400995) (lf 6420241635954756255760) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 8265096213702441074752) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 1130537660042870852) (lf 1663131) (lf 1663131))) (node (node (lf 1155085) (lf 3309881) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 7822203199355556839452) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 828747552714588168) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 891787499989942280) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731956877) (lf 3449251) (lf 9731956877) (lf 9731956877)) (node (lf 12953460911) (lf 123155906297886) (lf 12953460911) (lf 12953460911)) (node (lf 121510062301381) (lf 1130511268139532302) (lf 121510062301381) (lf 121510062301381)) (node (lf 1648378493627318318) (lf 7674638246268285353998) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 118208171532435) (lf 11543273516) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 112161863598126) (lf 105015642742935) (lf 105015642742935)) (node (lf 7852433477) (lf 1130517866685792292) (lf 7852433477) (lf 7852433477)) (node (lf 136905775440055) (lf 8707754997987748134934) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 4764803079) (lf 3195157) (lf 8781541992974418231352) (lf 4764803079)) (node (lf 1368103) (lf 7084360451406527102992) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 116561655005256) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 138002668781648) (lf 15101304989) (lf 15101304989))) (node (node (lf 95117487743109) (lf 3342661) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460010125) (lf 105563585773596) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259987013) (lf 1107970729612066824) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 7674638245168773726220) (lf 7047274567) (lf 7047274567))) (node (node (lf 7674638247921714299016) (lf 783715955024183312) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12148170899) (lf 7379562415175108132908) (lf 12148170899) (lf 12148170899)) (node (lf 16040730823) (lf 1130494775867523092) (lf 16040730823) (lf 16040730823)) (node (lf 130857723101360) (lf 9076689875064563744782) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1269787) (lf 918841539252813888) (lf 1269787) (lf 1269787)) (node (lf 1405189058732695604) (lf 9298023803242437673012) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1761367) (lf 1062940781927301158) (lf 1761367) (lf 1761367)) (node (lf 8121147497) (lf 792723701350400036) (lf 8121147497) (lf 8121147497))))) (node (node (node (node (lf 90119) (lf 2072827) (lf 7674638259462424887334) (lf 90119)) (node (lf 34636696838159) (lf 13690830915) (lf 34636696838159) (lf 34636696838159)) (node (lf 516147) (lf 7379562420672666271798) (lf 516147) (lf 516147)) (node (lf 8120967255) (lf 1071953478740197424) (lf 8120967255) (lf 8120967255))) (node (node (lf 40133315338245) (lf 3195173) (lf 9003074065242245660740) (lf 40133315338245)) (node (lf 11879637129) (lf 9150485859658302554128) (lf 11879637129) (lf 11879637129)) (node (lf 581699) (lf 9298276022413756923988) (lf 581699) (lf 581699)) (node (lf 15101305041) (lf 1130537662861443182) (lf 15101305041) (lf 15101305041))) (node (node (lf 81604190059559036492267526) (lf 3539291) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510375) (lf 123155772080156) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614601) (lf 1130511268005314572) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 7305577264003856629774) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283283) (lf 810737553593761820) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 9150539918246993887276) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750363153) (lf 747682760361295894) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905641320661) (lf 7674728321559367811092) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1597579) (lf 211114555015232) (lf 9002947947960004640806) (lf 1597579)) (node (lf 1286289) (lf 16912449603) (lf 1286289) (lf 1286289)) (node (lf 1400987) (lf 9298276005921082507318) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 1130538758749208632) (lf 1810643) (lf 1810643))) (node (node (lf 1187977) (lf 3457327) (lf 9076870055333542608976) (lf 1187977)) (node (lf 11611234443) (lf 9150296715071022415900) (lf 11611234443) (lf 11611234443)) (node (lf 125907840344261) (lf 1130480481410842632) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 7305586267904576503816) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854089) (lf 3309933) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 7896071241543333707806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 42336231399437) (lf 698139315632504846) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 6494001589552452780046) (lf 16980484325) (lf 16980484325))) (node (node (lf 10256777031044682629126) (lf 783720904101576748) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93694038668630720082395158) (lf 100067235512366) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027399313) (lf 1130534358420930582) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618513076) (lf 7305658333195195957270) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 13221568645) (lf 3227913) (lf 8707800048277673082928) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 7527046280379342618640) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559213) (lf 9150548936441364922432) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 1130517868967493702) (lf 6510321741) (lf 6510321741))) (node (node (lf 42334217674763) (lf 3473723) (lf 42334217674763) (lf 42334217674763)) (node (lf 90673421238059478307651596) (lf 8264952078723155656732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 891797947497889800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 9076861008551869251592) (lf 7852564517) (lf 7852564517))) (node (node (lf 97316511015049) (lf 3391869) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702673) (lf 8264925065921484406828) (lf 11879702673) (lf 11879702673)) (node (lf 130306960629957) (lf 1130517865209397262) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 7231952417295469838350) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026205551422750854) (lf 918841538044854318) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 9298167915131978907694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726246480931749908) (lf 1098968479434702884) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1117028513516142806) (lf 8707800033984021921814) (lf 1117028513516142806) (lf 1117028513516142806)))) (node (node (node (lf 2617434119) (lf 3277079) (lf 8781587028970692018232) (lf 2617434119)) (node (lf 10847144912193109418018) (lf 9297969740255699828752) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575607) (lf 138551887888456) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 1130537660848177232) (lf 16980353229) (lf 16980353229))) (node (node (lf 112710479093893) (lf 3260743) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 7822338307344378200092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120453641) (lf 666609718919331852) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 7231952416195958210572) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161191059) (lf 878307490117713936) (lf 14161191059) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 9298023798844391161900) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040681671) (lf 882790749048438804) (lf 16040681671) (lf 16040681671)) (node (lf 7986913395) (lf 9076734911060837531662) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302683) (lf 12886237248) (lf 1302683) (lf 1302683)) (node (lf 12953526455) (lf 109963242962996) (lf 12953526455) (lf 12953526455)) (node (lf 65426780905495) (lf 1098969578946330662) (lf 65426780905495) (lf 65426780905495)) (node (lf 991349) (lf 9076590807967389319204) (lf 991349) (lf 991349))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389566573) (lf 7305793449980110340134) (lf 77978150488493595035746308)) (node (lf 10551960982613777399830) (lf 14227767363) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564861) (lf 7896107283534492270646) (lf 1564861) (lf 1564861)) (node (lf 8120868937) (lf 1107982275759226928) (lf 8120868937) (lf 8120868937))) (node (node (lf 1188989884648439812) (lf 3326245) (lf 9076734941847163109446) (lf 1188989884648439812)) (node (lf 12416491657) (lf 112159850332176) (lf 12416491657) (lf 12416491657)) (node (lf 1630403) (lf 9298276023513268551766) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 5239505895649074839560) (lf 942181) (lf 942181))) (node (node (lf 9731956871) (lf 3195235) (lf 9731956871) (lf 9731956871)) (node (lf 105015240155279) (lf 7527046288075924013086) (lf 105015240155279) (lf 105015240155279)) (node (lf 936859236700815496) (lf 1130517865075179532) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726059) (lf 6124994650483552600078) (lf 15906726059) (lf 15906726059))) (node (node (lf 12147925125) (lf 900809546141335580) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759972) (lf 9150593961442522431532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206733) (lf 1130504671606538262) (lf 15101206733) (lf 15101206733)) (node (lf 134706483601589) (lf 891794097059708948) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 7305739412282139934768) (lf 1409359877)) (node (lf 1581201) (lf 7379400270195359711248) (lf 1581201) (lf 1581201)) (node (lf 1548349) (lf 8265042170506912530496) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 1130517868833275972) (lf 1827027) (lf 1827027))) (node (node (lf 1138699) (lf 3244337) (lf 9076897092324469669996) (lf 1138699)) (node (lf 15771984011) (lf 7379472334386467536924) (lf 15771984011) (lf 15771984011)) (node (lf 125907571875973) (lf 1130484879457419272) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 7231916385199915925512) (lf 1925283) (lf 1925283))) (node (node (lf 44531361882121) (lf 3309935) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416622097) (lf 109961766567966) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928820162573) (lf 738675560569667598) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484269) (lf 7674593210272011567118) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429642899) (lf 878307491996762156) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 105564793733166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309199059) (lf 747687708499165220) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040562678857908) (lf 7305739397988488773654) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 11074183301) (lf 3195149) (lf 7305793459875714990136) (lf 11074183301)) (node (lf 11611185285) (lf 9297933711458680799248) (lf 11611185285) (lf 11611185285)) (node (lf 12685058205) (lf 9298167925027583557696) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 1130533262130511942) (lf 8389369941) (lf 8389369941))) (node (node (lf 42334217707533) (lf 3408193) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 7822239228152575868956) (lf 95119232770189) (lf 95119232770189)) (node (lf 127008023060679) (lf 85221278810120) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 6493920523659648335884) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731940489) (lf 3539325) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 8264952087519248678956) (lf 11879686289) (lf 11879686289)) (node (lf 8117504253868195217548) (lf 1071941932995690510) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 7674728318260832927758) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237129) (lf 11677491246) (lf 1237129) (lf 1237129)) (node (lf 1515577) (lf 7379517383576880857140) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 882796796832153638) (lf 121510330671253) (lf 121510330671253)) (node (lf 1117028512710705334) (lf 9076861016248450646038) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 10134560903) (lf 3391773) (lf 1107986671322595384) (lf 10134560903)) (node (lf 11745419399) (lf 7896026197850478526480) (lf 11745419399) (lf 11745419399)) (node (lf 12819292319) (lf 116561923440716) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 130852286480488) (lf 1826911) (lf 1826911))) (node (node (lf 7526974222789667537028) (lf 3490125) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 9298077833243826683932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416069) (lf 738675560435449868) (lf 5436416069) (lf 5436416069)) (node (lf 16577847527) (lf 9002839847275296391180) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 900827137522073616) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 7896107278036934131756) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040648847) (lf 936833944576983060) (lf 16040648847) (lf 16040648847)) (node (lf 16577880275) (lf 9076473705580984451092) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478020865789331144716) (lf 918844286085726280) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16711622839) (lf 9298077846437966217268) (lf 16711622839) (lf 16711622839)) (node (lf 122609976533143) (lf 828759098861748272) (lf 122609976533143) (lf 122609976533143)) (node (lf 991337) (lf 7674728330355460833316) (lf 991337) (lf 991337))))) (node (node (node (node (lf 1335429) (lf 1139548161054703804) (lf 7674737338654227218470) (lf 1335429)) (node (lf 12819095695) (lf 1117015865977405536) (lf 12819095695) (lf 12819095695)) (node (lf 2056381) (lf 7896125297933001785398) (lf 2056381) (lf 2056381)) (node (lf 1549304248956272712) (lf 1130512370469748792) (lf 1549304248956272712) (lf 1549304248956272712))) (node (node (lf 9731907719) (lf 3260711) (lf 1107994367903989830) (lf 9731907719)) (node (lf 96768164659336) (lf 117657408552976) (lf 96768164659336) (lf 96768164659336)) (node (lf 46734412161093) (lf 136354475212896) (lf 46734412161093) (lf 46734412161093)) (node (lf 843811) (lf 5460875831733246869512) (lf 843811) (lf 843811))) (node (node (lf 10671480967) (lf 3211625) (lf 10671480967) (lf 10671480967)) (node (lf 105015105872015) (lf 8264925058224903012382) (lf 105015105872015) (lf 105015105872015)) (node (lf 1663051) (lf 1062934733606715404) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 7674521152677973508110) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525670533) (lf 963877533110681628) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 138550008840236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712329) (lf 1130512368188047382) (lf 1712329) (lf 1712329)) (node (lf 136905641205973) (lf 8707800032884510294036) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 7305793455477668479024) (lf 2483134469)) (node (lf 303139) (lf 85771570872336) (lf 303139) (lf 303139)) (node (lf 8389140541) (lf 8265060184905422045248) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 1130533261996294212) (lf 1728715) (lf 1728715))) (node (node (lf 13624254603) (lf 3424567) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 8264916049926136627228) (lf 24741897609229) (lf 24741897609229)) (node (lf 7822338331541218279556) (lf 747682759421771784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 7305793433487435923464) (lf 7315726437) (lf 7315726437))) (node (node (lf 10035389073414974177288) (lf 3162487) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1369129474381414416) (lf 116558836432926) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 100344827939107644646129676) (lf 1130500273023090702) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 9076545759876487626766) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282159239) (lf 918841537910636588) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669463) (lf 9150485876150976970798) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309182611) (lf 882795697320525860) (lf 16309182611) (lf 16309182611)) (node (lf 113038991888536552793096246) (lf 882787997316579350) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1105927) (lf 3293455) (lf 9002893914660080746552) (lf 1105927)) (node (lf 15369281669) (lf 7895990169053459496976) (lf 15369281669) (lf 15369281669)) (node (lf 16980091037) (lf 138551351017536) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 1130537660177088582) (lf 8389369885) (lf 8389369885))) (node (node (lf 95117487743115) (lf 3195205) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390243469) (lf 100066027552796) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 1071941932593037320) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099008066820014244) (lf 7674584201973245181964) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 114910844559501) (lf 3342721) (lf 114910844559501) (lf 114910844559501)) (node (lf 3691421747) (lf 7896026213243641315372) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 1107970730014720014) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906513073) (lf 7674737325460087685134) (lf 15906513073) (lf 15906513073))) (node (node (lf 1515669) (lf 12080144436) (lf 1515669) (lf 1515669)) (node (lf 66524816023605) (lf 7527136372163099492404) (lf 66524816023605) (lf 66524816023605)) (node (lf 1098999269653364884) (lf 936839992360697894) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147509) (lf 6789194542823244169252) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 11208351879) (lf 3522845) (lf 891820485338775620) (lf 11208351879)) (node (lf 15503515783) (lf 7527136352371890192400) (lf 15503515783) (lf 15503515783)) (node (lf 4362592305) (lf 123158993305676) (lf 4362592305) (lf 4362592305)) (node (lf 15101321431) (lf 135250333057128) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980976582788) (lf 3178841) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026184060967) (lf 9150539909450900865052) (lf 61026184060967) (lf 61026184060967)) (node (lf 4899512329) (lf 792710508485935116) (lf 4899512329) (lf 4899512329)) (node (lf 16577781927) (lf 882782499758440460) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190509573) (lf 10939924496) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864341) (lf 7822338316140471222316) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071971074081079438) (lf 1062934734143586324) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 68727329415221) (lf 7674593213570546450452) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537312397) (lf 1008916278633300040) (lf 10537312397) (lf 10537312397)) (node (lf 16711622837) (lf 116560312827956) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951382) (lf 891809493645049904) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554745) (lf 9076689887159191650340) (lf 136905775554745) (lf 136905775554745)))))) (node (node (node (node (node (lf 90117) (lf 16712122552) (lf 9076734923155465437220) (lf 90117)) (node (lf 121506572181645) (lf 963882483530252364) (lf 121506572181645) (lf 121506572181645)) (node (lf 2039993) (lf 9298276004821570879540) (lf 2039993) (lf 2039993)) (node (lf 5839167561) (lf 138000521297968) (lf 5839167561) (lf 5839167561))) (node (node (lf 7305658333200028598407) (lf 3490079) (lf 9076734940747651481668) (lf 7305658333200028598407)) (node (lf 12416508069) (lf 7527172381168909221904) (lf 12416508069) (lf 12416508069)) (node (lf 12953559217) (lf 9150593983432754987092) (lf 12953559217) (lf 12953559217)) (node (lf 1843297) (lf 1130537662727225452) (lf 1843297) (lf 1843297))) (node (node (lf 25839664226311) (lf 3359067) (lf 25839664226311) (lf 25839664226311)) (node (lf 91276186993368266130636814) (lf 117658213859356) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7047028745) (lf 1130504670935449612) (lf 7047028745) (lf 7047028745)) (node (lf 13282196222757368004680) (lf 6124985643284297842702) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12147925139) (lf 878296495806578716) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 112161729380396) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395977) (lf 1107970730417373204) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329169461) (lf 7674674278363839266836) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1597575) (lf 8389599297) (lf 936839988938145830) (lf 1597575)) (node (lf 1581215) (lf 16643981379) (lf 1581215) (lf 1581215)) (node (lf 1466539) (lf 117659958689846) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 1130533261190987832) (lf 680011) (lf 680011))) (node (node (lf 1122437) (lf 3457325) (lf 1098992666073170000) (lf 1122437)) (node (lf 3154485291) (lf 6346391615862070296604) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 130852286586990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 6493920521460625080328) (lf 1876163) (lf 1876163))) (node (node (lf 9346855575561) (lf 3178861) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781442908838841073806) (lf 8264961087021922041886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663115) (lf 1130537656284774412) (lf 1663115) (lf 1663115)) (node (lf 15906726093) (lf 7231862345302922264590) (lf 15906726093) (lf 15906726093))) (node (node (lf 47830836371475) (lf 900809546275553310) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508503) (lf 7896026214343152943150) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027432137) (lf 1062934734277804054) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 6493992586751244533782) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 8781541988576371720240) (lf 9463472261)) (node (lf 1466531) (lf 6641602564839673528336) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 9150539929242110165056) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 1107993270875504708) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 15944059559947) (lf 3326265) (lf 15944059559947) (lf 15944059559947)) (node (lf 90671650296583557193433100) (lf 8264925057125391384604) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12027736550504451858498) (lf 1130504670667014152) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693637) (lf 936823496263729160) (lf 7315693637) (lf 7315693637))) (node (node (lf 97316511015053) (lf 3187075) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702673) (lf 136350046027806) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323589) (lf 891797947900542990) (lf 130306155323589) (lf 130306155323589)) (node (lf 201218077835310) (lf 792711606722494478) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 118209782145171) (lf 900815593925050414) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 116559910174766) (lf 135802505322663) (lf 135802505322663)) (node (lf 5704818709) (lf 90170356203556) (lf 5704818709) (lf 5704818709)) (node (lf 136905775308983) (lf 8781541974282720559126) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1543626759) (lf 3277077) (lf 9076689898154307928120) (lf 1543626759)) (node (lf 30239724199943) (lf 7379508356586416799760) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228309039) (lf 117661166649416) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 1062963871671484496) (lf 14832804045) (lf 14832804045))) (node (node (lf 112709673787525) (lf 3162439) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304812884133) (lf 7527172387765978988572) (lf 130304812884133) (lf 130304812884133)) (node (lf 40136939708425) (lf 1130538755527983112) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 792710507210866700) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 878297594512916496) (lf 1204243) (lf 1204243)) (node (lf 16308936883) (lf 7822284272944942678060) (lf 16308936883) (lf 16308936883)) (node (lf 14027382927) (lf 792718756500865044) (lf 14027382927) (lf 14027382927)) (node (lf 15973613744) (lf 936826794798612494) (lf 15973613744) (lf 15973613744))) (node (node (lf 237595) (lf 963877535526600768) (lf 237595) (lf 237595)) (node (lf 12416639157) (lf 105565196386356) (lf 12416639157) (lf 12416639157)) (node (lf 7986667591) (lf 1130533259983028262) (lf 7986667591) (lf 7986667591)) (node (lf 66528440295481) (lf 8707655926492527198244) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 155655) (lf 2056435) (lf 7305739406784581795878) (lf 155655)) (node (lf 52228882882575) (lf 963886881576763476) (lf 52228882882575) (lf 52228882882575)) (node (lf 516139) (lf 8265006136212335362102) (lf 516139) (lf 516139)) (node (lf 8120885321) (lf 1130534360165761072) (lf 8120885321) (lf 8120885321))) (node (node (lf 1188959098322862084) (lf 3227941) (lf 9076861041537218084932) (lf 1188959098322862084)) (node (lf 12416508041) (lf 109960827043856) (lf 12416508041) (lf 12416508041)) (node (lf 614467) (lf 136353669906516) (lf 614467) (lf 614467)) (node (lf 123709958095056) (lf 1108016360619688046) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9961448974183116652550) (lf 3318163) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510351) (lf 136349911810076) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455598217) (lf 891797947766325260) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 7674512145478718750734) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537312389) (lf 819744752848519196) (lf 10537312389) (lf 10537312389)) (node (lf 134702859460773) (lf 116559775957036) (lf 134702859460773) (lf 134702859460773)) (node (lf 1513262256791060552) (lf 1130494776001740822) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 136905641320629) (lf 882786897804951572) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 7158066364012550996100) (lf 211114286383168) (lf 9076734924254977064998) (lf 7158066364012550996100)) (node (lf 1581213) (lf 5829873768000938803216) (lf 1581213) (lf 1581213)) (node (lf 2056363) (lf 136351656640566) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 891820488761327684) (lf 1810635) (lf 1810635))) (node (node (lf 13490069641) (lf 3506479) (lf 1108015258624950376) (lf 13490069641)) (node (lf 15772000427) (lf 9297870667660967264284) (lf 15772000427) (lf 15772000427)) (node (lf 112713432342661) (lf 698136016694919176) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 7674584199774221926408) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898505) (lf 3162479) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450033) (lf 105563719991326) (lf 1450033) (lf 1450033)) (node (lf 59928551710733) (lf 1130484879860072462) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676941) (lf 6789149494732342476814) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256777044238822162438) (lf 878297596391964716) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730989123407855654) (lf 7896071250339426730030) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206673) (lf 1130537656955863062) (lf 15101206673) (lf 15101206673)) (node (lf 9298276040563618382004) (lf 7674593214670058078230) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 10000375941) (lf 3260681) (lf 8781587024572645507120) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 7895981161854204739600) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559197) (lf 9298122889031309770816) (lf 12953559197) (lf 12953559197)) (node (lf 8389402717) (lf 108862053875782) (lf 8389402717) (lf 8389402717))) (node (node (lf 15944059559941) (lf 3506491) (lf 15944059559941) (lf 15944059559941)) (node (lf 90673421238057828838834188) (lf 9150395794262824747036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430052551) (lf 1130512367248523272) (lf 14430052551) (lf 14430052551)) (node (lf 6778560549) (lf 6493893502061884063756) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059465) (lf 3416479) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460909) (lf 95669054717996) (lf 12953460909) (lf 12953460909)) (node (lf 121509793800333) (lf 85221681463310) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958119) (lf 7305739393590442262542) (lf 1958119) (lf 1958119))) (node (node (lf 1237141) (lf 963877534318641198) (lf 1237141) (lf 1237141)) (node (lf 9076653869361651925142) (lf 123156980039726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319301) (lf 792724804284579878) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117028513516142774) (lf 8781587010278994346006) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 4764917767) (lf 3293463) (lf 9002947957855609290808) (lf 4764917767)) (node (lf 10847144907794593103878) (lf 98965710602256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575599) (lf 8265096220299510841420) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1130538760359821392) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552835717) (lf 3293511) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 7896125283639350624284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047028807) (lf 1130484879725854732) (lf 7047028807) (lf 7047028807)) (node (lf 7986798663) (lf 7305739392490930634764) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013723795) (lf 900799095143424016) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 105564659515436) (lf 1482805) (lf 1482805)) (node (lf 13624729743) (lf 1130511268542185492) (lf 13624729743) (lf 13624729743)) (node (lf 16577896691) (lf 1107963581578412046) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 12885450816) (lf 1269907) (lf 1269907)) (node (lf 136902151184567) (lf 7822338320538517733428) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116164807) (lf 1130537658029604902) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121131113) (lf 7305739405685070168100) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 1106053) (lf 114852565098911132447113276) (lf 7674728331454972461094) (lf 1106053)) (node (lf 10551960982613777399822) (lf 1008923977362178134) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548467) (lf 9150485880549023481910) (lf 1548467) (lf 1548467)) (node (lf 8120967241) (lf 1130538758212337712) (lf 8120967241) (lf 8120967241))) (node (node (lf 1188989885118226438) (lf 3162407) (lf 1062958370959196230) (lf 1188989885118226438)) (node (lf 12416589961) (lf 9150539902853831098384) (lf 12416589961) (lf 12416589961)) (node (lf 1663171) (lf 136353804124246) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 6493884492663606050824) (lf 876647) (lf 876647))) (node (node (lf 11745239183) (lf 3309923) (lf 11745239183) (lf 11745239183)) (node (lf 131403519221903) (lf 8264916051025648255006) (lf 131403519221903) (lf 131403519221903)) (node (lf 110514207752328) (lf 85221547245580) (lf 110514207752328) (lf 110514207752328)) (node (lf 9224444023324234301610) (lf 6493929531958414721038) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295408773) (lf 900827138327379996) (lf 14295408773) (lf 14295408773)) (node (lf 9002857885867424759956) (lf 9298167914032467279916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712333) (lf 882790749182656534) (lf 1712333) (lf 1712333)) (node (lf 139104933028069) (lf 8781541973183208931348) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 7674674293757002055728) (lf 2483101701)) (node (lf 1843345) (lf 8264843985735028801552) (lf 1843345) (lf 1843345)) (node (lf 4362575925) (lf 9150485886046581620800) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 107762542248004) (lf 1827019) (lf 1827019))) (node (node (lf 1006739467) (lf 3309873) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 7527046286976412385308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377247941) (lf 698140414741495816) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 7674638242969750470664) (lf 1990819) (lf 1990819))) (node (node (lf 44533509398541) (lf 3342703) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416605713) (lf 112160789856286) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928551661581) (lf 747682759824424974) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 747675610448707598) (lf 15906480301) (lf 15906480301))) (node (node (lf 10671546503) (lf 900814494413422636) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730988573316399126) (lf 7822320302841473335342) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916691) (lf 792723704772952100) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 7674674279463350894614) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 7674728341350577111096) (lf 13221666949)) (node (lf 15369347237) (lf 94567664025616) (lf 15369347237) (lf 15369347237)) (node (lf 16980091061) (lf 123158187999296) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 1071965573368102982) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143932933) (lf 3473729) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125925) (lf 7896026204447548293148) (lf 130303739125925) (lf 130303739125925)) (node (lf 118210990497927) (lf 137997836943368) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 6789068428839538032652) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316510998665) (lf 3383707) (lf 97316510998665) (lf 97316510998665)) (node (lf 1581233) (lf 9150395803058917769260) (lf 1581233) (lf 1581233)) (node (lf 8707800064226900869260) (lf 1130534357884059662) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960209) (lf 882783599270068238) (lf 16040960209) (lf 16040960209))) (node (node (lf 1515671) (lf 954862082686738484) (lf 1515671) (lf 1515671)) (node (lf 35737953558581) (lf 7527091336166825705524) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 1130511269750145062) (lf 134704470204565) (lf 134704470204565)) (node (lf 1112522164304265398) (lf 6494001601647080685604) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208302727) (lf 3440925) (lf 9076861034940148318264) (lf 11208302727)) (node (lf 15503581351) (lf 9150404794865009737744) (lf 15503581351) (lf 15503581351)) (node (lf 12819226783) (lf 117661435084876) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 138004682096744) (lf 6510338135) (lf 6510338135))) (node (node (lf 7527046280383705464964) (lf 3178833) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 112160655638556) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 747682759690207244) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 9076626823570268815372) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465171) (lf 918841536031588368) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987412517) (lf 8265042159511796252716) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040845455) (lf 1130517865612050452) (lf 16040845455) (lf 16040845455)) (node (lf 16577880243) (lf 7305649324896429572116) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020038606868) (lf 918844280247222339) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953526453) (lf 112162266251316) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 1130504673351368752) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121032761) (lf 7674737337554715590692) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 1597573) (lf 1139548161054572732) (lf 891803992664358950) (lf 1597573)) (node (lf 8191210140077751713934) (lf 15033720928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564851) (lf 9150503894947532996662) (lf 1564851) (lf 1564851)) (node (lf 1549304248956256328) (lf 1130517868027969592) (lf 1549304248956256328) (lf 1549304248956256328))) (node (node (lf 1122439) (lf 3309863) (lf 9076861042636729712710) (lf 1122439)) (node (lf 101166211170440) (lf 123154966773776) (lf 101166211170440) (lf 101166211170440)) (node (lf 42336097181701) (lf 138553498501216) (lf 42336097181701) (lf 42336097181701)) (node (lf 106994141370981130044981282) (lf 6493893499862860808200) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11745222791) (lf 3228009) (lf 11745222791) (lf 11745222791)) (node (lf 131404458746023) (lf 95668115193886) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679563) (lf 1071941932861472780) (lf 1679563) (lf 1679563)) (node (lf 68726792233005) (lf 675618016410648590) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136348821) (lf 1008895937198424092) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 7527082325669036064814) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 936833944711200790) (lf 14027399313) (lf 14027399313)) (node (lf 136905641205941) (lf 8781587009179482718228) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 7674728336952530599984) (lf 4630618117)) (node (lf 319523) (lf 7379409277394614468624) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 9150503900445091135552) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1071964473856475204) (lf 2056403) (lf 2056403))) (node (node (lf 11476787339) (lf 3178809) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 9150359765465805717532) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 1130494775062216712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 7674728314962298044424) (lf 7852597349) (lf 7852597349))) (node (node (lf 10035389090457605750796) (lf 3252619) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879702701) (lf 9150548917749667250206) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114897932) (lf 828747553117241358) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298226494919463764140) (lf 6789194530728616263694) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642887) (lf 954857684640227372) (lf 14429642887) (lf 14429642887)) (node (lf 100617327796375) (lf 109962840309806) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929188018558074372242) (lf 891802896575283236) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775538391) (lf 9076680872263355498518) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 1006706695) (lf 3375377) (lf 9076680890955053170744) (lf 1006706695)) (node (lf 99517413499013) (lf 8264925050528321617936) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 7822338331533634011208) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1107994370387132486) (lf 15101305045) (lf 15101305045))) (node (node (lf 112709673787531) (lf 3227973) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304007577765) (lf 7896071240443822080028) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 1130534357481406472) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 6789149493632830849036) (lf 1892455) (lf 1892455))) (node (node (lf 14026940553) (lf 774708755769425936) (lf 14026940553) (lf 14026940553)) (node (lf 3557187603) (lf 8264961094718503436332) (lf 3557187603) (lf 3557187603)) (node (lf 14027415751) (lf 1130538755930636302) (lf 14027415751) (lf 14027415751)) (node (lf 15973843152) (lf 891790798524825614) (lf 15973843152) (lf 15973843152))) (node (node (lf 12416360585) (lf 878307492667850806) (lf 12416360585) (lf 12416360585)) (node (lf 1405158271937331252) (lf 7822284277342989189172) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1098995421161226388) (lf 1130517866820010022) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528440393785) (lf 7231916400593078714404) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13355835527) (lf 3359007) (lf 8781541999571487998020) (lf 13355835527)) (node (lf 100617059360903) (lf 7822284257551779889168) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362543153) (lf 9298276018015710412876) (lf 4362543153) (lf 4362543153)) (node (lf 1843423) (lf 138005219033192) (lf 1843423) (lf 1843423))) (node (node (lf 1171471) (lf 3211609) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 9298113862040845713436) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259970569) (lf 1130500272888872972) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 7674737324360576057356) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801187861) (lf 9664225296) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 7896125292435443646508) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978771065159822) (lf 1130533258775068692) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727597867093) (lf 6789194534027151147028) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12684861581) (lf 13422362691) (lf 12684861581) (lf 12684861581)) (node (lf 16711622837) (lf 117659824472116) (lf 16711622837) (lf 16711622837)) (node (lf 1108003719927611542) (lf 1130512369932877872) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712122612) (lf 936838889426518052) (lf 16712122612) (lf 16712122612)))))) (node (node (node (node (node (lf 155653) (lf 16712106168) (lf 9076861023945032040484) (lf 155653)) (node (lf 8117414155484147122316) (lf 1008918477656555596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499763) (lf 136351522422836) (lf 499763) (lf 499763)) (node (lf 8120885333) (lf 1062946279485440048) (lf 8120885333) (lf 8120885333))) (node (node (lf 1122313) (lf 3522847) (lf 1062957271447568452) (lf 1122313)) (node (lf 11208532105) (lf 7822320286348798918672) (lf 11208532105) (lf 11208532105)) (node (lf 869299194305118384) (lf 9298167936022699835476) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 794705) (lf 1108015261108060268) (lf 794705) (lf 794705))) (node (node (lf 25840603766799) (lf 3391835) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 9150593952646429409308) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455614661) (lf 882790748511567884) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361843598311496) (lf 6493920524759159963662) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 14295408787) (lf 783715955829489692) (lf 14295408787) (lf 14295408787)) (node (lf 134702591025317) (lf 7896161321232462676012) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535388905489) (lf 1130538756333289492) (lf 44535388905489) (lf 44535388905489)) (node (lf 112434528969722038816768052) (lf 9076626827968315326484) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1204363) (lf 8389402689) (lf 8707800042780114944038) (lf 1204363)) (node (lf 1843359) (lf 16912449571) (lf 1843359) (lf 1843359)) (node (lf 1466523) (lf 9150593966940080570422) (lf 1466523) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 1130534360702631992) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13490004101) (lf 3506477) (lf 1107999865462128720) (lf 13490004101)) (node (lf 7181033515) (lf 7526983236581629083676) (lf 7181033515) (lf 7181033515)) (node (lf 97926681115943859833552900) (lf 698134917183275016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 7674512142180183867400) (lf 1876131) (lf 1876131))) (node (node (lf 26939175854093) (lf 3195245) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715651726) (lf 100066161770526) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772246155) (lf 1107970729880502284) (lf 15772246155) (lf 15772246155)) (node (lf 15906726061) (lf 7305649321597894688782) (lf 15906726061) (lf 15906726061))) (node (node (lf 30238650327047) (lf 10940039198) (lf 30238650327047) (lf 30238650327047)) (node (lf 30239992635415) (lf 8264961095818015064110) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101206733) (lf 1130533258909286422) (lf 15101206733) (lf 15101206733)) (node (lf 134705544077493) (lf 7305649325995941199894) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10000343173) (lf 3178761) (lf 9002902917461288992816) (lf 10000343173)) (node (lf 1351717) (lf 7084324422609508073488) (lf 1351717) (lf 1351717)) (node (lf 8389107741) (lf 9298113881832055013440) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 1130538759554515012) (lf 1810525) (lf 1810525))) (node (node (lf 24740152582155) (lf 3359035) (lf 24740152582155) (lf 24740152582155)) (node (lf 90673421238059478307651620) (lf 95667980976156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027664485213765386246) (lf 882790748243132424) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693605) (lf 9002947931467330224136) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697059469) (lf 3219847) (lf 114908697059469) (lf 114908697059469)) (node (lf 1450159) (lf 138549069316126) (lf 1450159) (lf 1450159)) (node (lf 114912724033677) (lf 1130512367651176462) (lf 114912724033677) (lf 114912724033677)) (node (lf 201218077802542) (lf 8781442890692871716878) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 118208171532423) (lf 900827139535339566) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 117659421818926) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852433429) (lf 1062939682415673380) (lf 7852433429) (lf 7852433429)) (node (lf 135805995245751) (lf 9076689879462610255894) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2617368583) (lf 3293461) (lf 936849884542795832) (lf 2617368583)) (node (lf 56628540203047) (lf 7822230214356251344912) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309023) (lf 123158724870216) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 1071971070926241872) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552868493) (lf 3211591) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 7822320292945868685340) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416071) (lf 698136016963354636) (lf 5436416071) (lf 5436416071)) (node (lf 7986864231) (lf 8781442889593360089100) (lf 7986864231) (lf 7986864231))) (node (node (lf 1543675923) (lf 819734301515366416) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 7896071249239915102252) (lf 12282388627) (lf 12282388627)) (node (lf 14966988943) (lf 1130500273425743892) (lf 14966988943) (lf 14966988943)) (node (lf 15839396016) (lf 8781587005880947834894) (lf 15839396016) (lf 15839396016))) (node (node (lf 253979) (lf 1008911880586788928) (lf 253979) (lf 253979)) (node (lf 136901614297269) (lf 7527172400960118521908) (lf 136901614297269) (lf 136901614297269)) (node (lf 5839052823) (lf 1071947981182058534) (lf 5839052823) (lf 5839052823)) (node (lf 8121147449) (lf 8781442902787499622436) (lf 8121147449) (lf 8121147449))))) (node (node (node (node (lf 286727) (lf 2056427) (lf 7674674288259443916838) (lf 286727)) (node (lf 10551816850382935736334) (lf 1008922877850550356) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 417835) (lf 105565330604086) (lf 417835) (lf 417835)) (node (lf 6510256201) (lf 1098975076504469552) (lf 6510256201) (lf 6510256201))) (node (node (lf 9740205138888510980100) (lf 3260709) (lf 936857581124190278) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 8265060158517142978576) (lf 12416589989) (lf 12416589989)) (node (lf 680003) (lf 138552693194836) (lf 680003) (lf 680003)) (node (lf 843877) (lf 1130538762373087342) (lf 843877) (lf 843877))) (node (node (lf 9961448981879698046982) (lf 3514795) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318524477583) (lf 138548935098396) (lf 97318524477583) (lf 97318524477583)) (node (lf 114362699792580) (lf 1130512367516958732) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040960235) (lf 9076464695083194810382) (lf 16040960235) (lf 16040960235))) (node (node (lf 12147990677) (lf 878301993364799516) (lf 12147990677) (lf 12147990677)) (node (lf 134702322458773) (lf 9150548925446248644652) (lf 134702322458773) (lf 134702322458773)) (node (lf 1513254010118275088) (lf 792718756635082774) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 139104664576213) (lf 9002893894868871446548) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1089541) (lf 1729450434685042752) (lf 1107976775717945382) (lf 1089541)) (node (lf 1843357) (lf 6420169578360718196752) (lf 1843357) (lf 1843357)) (node (lf 2056347) (lf 138550679928886) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 1130512371275055172) (lf 2056413) (lf 2056413))) (node (node (lf 13490069641) (lf 3178801) (lf 1108019656671527016) (lf 13490069641)) (node (lf 11745452171) (lf 86871887822876) (lf 11745452171) (lf 11745452171)) (node (lf 125908377215173) (lf 1130481580922486792) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 7305658325498614562824) (lf 1892515) (lf 1892515))) (node (node (lf 44533509398543) (lf 3244399) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416622125) (lf 7896107270340352737310) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162629) (lf 698140415144149006) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 7231871352502177021966) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546515) (lf 810742501865848876) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 8265006131814288850990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167571) (lf 1107970730551590934) (lf 5839167571) (lf 5839167571)) (node (lf 9150688575524852891828) (lf 7305703369191469744150) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 11074117765) (lf 3293449) (lf 9076734929752535203888) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 8264916043329066860560) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980123837) (lf 117660629778496) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 138001997692998) (lf 6510321693) (lf 6510321693))) (node (node (lf 24740957921293) (lf 3350935) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238059478307602444) (lf 9297969746852769595420) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15503794375) (lf 936833943771676680) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 6789041407241773760524) (lf 16443613413) (lf 16443613413))) (node (node (lf 11879456911) (lf 3473789) (lf 11879456911) (lf 11879456911)) (node (lf 1450157) (lf 7084360466799689891884) (lf 1450157) (lf 1450157)) (node (lf 130305886822541) (lf 137998239596558) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 7674674275065304383502) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659209) (lf 1008913530592428078) (lf 10134659209) (lf 10134659209)) (node (lf 9076626847213796245654) (lf 136351119769646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 1130500274633703462) (lf 117112149942421) (lf 117112149942421)) (node (lf 1117028513516011702) (lf 9002947939163911618582) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 4765048839) (lf 3326231) (lf 9076734934150581715000) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 7379517363785671557136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575583) (lf 9150539935839179931724) (lf 12953575583) (lf 12953575583)) (node (lf 16980353181) (lf 129752774836328) (lf 16980353181) (lf 16980353181))) (node (node (lf 112711552966797) (lf 3342663) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 8265060165114212745244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 4899528713) (lf 698140415009931276) (lf 4899528713) (lf 4899528713)) (node (lf 7986798631) (lf 7674674273965792755724) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161207443) (lf 900809545336029200) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579237) (lf 7527172396562072010796) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040845511) (lf 891797948303196180) (lf 16040845511) (lf 16040845511)) (node (lf 16443662547) (lf 9076861011850404134926) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 13087801408) (lf 1269899) (lf 1269899)) (node (lf 1515703) (lf 8265060178308352278580) (lf 1515703) (lf 1515703)) (node (lf 118211661586583) (lf 1107976778201088038) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077753) (lf 7674674287159932289060) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1138821) (lf 139104664527037) (lf 882796793409601574) (lf 1138821)) (node (lf 10671546511) (lf 1117010368419266646) (lf 10671546511) (lf 10671546511)) (node (lf 1548459) (lf 109963377180726) (lf 1548459) (lf 1548459)) (node (lf 1549304248956272724) (lf 882806692436803640) (lf 1549304248956272724) (lf 1549304248956272724))) (node (node (lf 1188989885118226436) (lf 3211559) (lf 1071965570348154950) (lf 1188989885118226436)) (node (lf 828759099600830600) (lf 9298113855443775946768) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1728707) (lf 138552827412566) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 6789032397843495747592) (lf 942183) (lf 942183))) (node (node (lf 10671480971) (lf 3342691) (lf 10671480971) (lf 10671480971)) (node (lf 96218744414351) (lf 94568603549726) (lf 96218744414351) (lf 96218744414351)) (node (lf 114362699792520) (lf 76974069186572) (lf 114362699792520) (lf 114362699792520)) (node (lf 1941613) (lf 6789077437138304417806) (lf 1941613) (lf 1941613))) (node (node (lf 14295670933) (lf 918823944650850332) (lf 14295670933) (lf 14295670933)) (node (lf 9002839869819446395028) (lf 123156845821996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432081) (lf 1130511268676403222) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 9076689878363098628116) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 9002839867066505691184) (lf 4630585349)) (node (lf 1843393) (lf 9150287701274697891856) (lf 1843393) (lf 1843393)) (node (lf 4362575917) (lf 109964048269376) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 138001863475268) (lf 2056415) (lf 2056415))) (node (node (lf 9597722763) (lf 3424565) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 7822194192156302082076) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 1130485978969063432) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 792708308187611144) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44533509398537) (lf 3482023) (lf 44533509398537) (lf 44533509398537)) (node (lf 1369129474381430828) (lf 7896161313535881281566) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100344237589254090412032012) (lf 1130494775464869902) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 8781397854696597929998) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12282224791) (lf 900827139401121836) (lf 12282224791) (lf 12282224791)) (node (lf 101717107859607) (lf 7896107279136445759534) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 1130500274499485732) (lf 16309215443) (lf 16309215443)) (node (lf 66528440148023) (lf 7305793441184017317910) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 13221798021) (lf 3162383) (lf 882806689014251576) (lf 13221798021)) (node (lf 12148056197) (lf 7379481334988652527632) (lf 12148056197) (lf 12148056197)) (node (lf 12684992669) (lf 9298276011418640646208) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 1130534361642156102) (lf 8389369933) (lf 8389369933))) (node (node (lf 42334217805837) (lf 3547567) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 8264961085922410414108) (lf 130303739125901) (lf 130303739125901)) (node (lf 15503909063) (lf 1062934733338279944) (lf 15503909063) (lf 15503909063)) (node (lf 16443547813) (lf 6789077436038792790028) (lf 16443547813) (lf 16443547813))) (node (node (lf 11879456909) (lf 3178881) (lf 11879456909) (lf 11879456909)) (node (lf 1450129) (lf 9297969755648862617644) (lf 1450129) (lf 1450129)) (node (lf 8707854109071898132620) (lf 1098963530759962638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960177) (lf 8781532962685419290638) (lf 16040960177) (lf 16040960177))) (node (node (lf 12416376969) (lf 1008905283517022260) (lf 12416376969) (lf 12416376969)) (node (lf 66524279136309) (lf 100067638165556) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269653364932) (lf 891803996086911014) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 7305658340891777351716) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13355786375) (lf 3473693) (lf 9076897063737167347768) (lf 13355786375)) (node (lf 12282290311) (lf 9297978747454954586128) (lf 12282290311) (lf 12282290311)) (node (lf 864796144030826654) (lf 9150593979034708475980) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338079) (lf 134150821412968) (lf 6510338079) (lf 6510338079))) (node (node (lf 7527046286980976582794) (lf 3244369) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941189349415) (lf 7896161312436369653788) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120437257) (lf 1130494775330652172) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 7305793435686459179020) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190509587) (lf 954842291477438480) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638464533) (lf 9150485875051465343020) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978771065159878) (lf 85222084116500) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9224480056519836713138) (lf 7674584206371291693076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020038606860) (lf 918844288233209928) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 136902151184565) (lf 8265096207105371308084) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108007568553951430) (lf 882802294390292528) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 991289) (lf 891802893152731172) (lf 991289) (lf 991289))))) (node (node (node (node (lf 1138823) (lf 1139548160517701820) (lf 8781541983078813581350) (lf 1138823)) (node (lf 1302685) (lf 15033172035) (lf 1302685) (lf 1302685)) (node (lf 1564843) (lf 112162400469046) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 101165472481336) (lf 761931) (lf 761931))) (node (node (lf 13490004103) (lf 3326247) (lf 9076870049835984470086) (lf 13490004103)) (node (lf 101166882275464) (lf 9298275985030361579536) (lf 101166882275464) (lf 101166882275464)) (node (lf 97926681115943860034904130) (lf 138555109113976) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 6789041405042750504968) (lf 1892581) (lf 1892581))) (node (node (lf 11745353871) (lf 3260777) (lf 11745353871) (lf 11745353871)) (node (lf 131403384938639) (lf 8264952079822667284510) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 1130534357749841932) (lf 15772262603) (lf 15772262603)) (node (lf 13429788191944845590604) (lf 8707538820807587446798) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7822230220957683957892) (lf 10940022812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772796967) (lf 8264952088618760306734) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843409) (lf 1130517865746268182) (lf 1843409) (lf 1843409)) (node (lf 136905641074869) (lf 9002947938064399990804) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 882802290967740464) (lf 2483200005)) (node (lf 1351843) (lf 9297870661063897497616) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 112163071557696) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 1130534361507938372) (lf 1728667) (lf 1728667))) (node (node (lf 13624270987) (lf 3211577) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 9297933718055750565916) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670170696942895236) (lf 792718755695558664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 882780300735184904) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035389090457605734408) (lf 3277175) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751783085) (lf 117658348077086) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871749) (lf 1130504671069667342) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 7231916388498450808846) (lf 1957999) (lf 1957999))) (node (node (lf 14429905047) (lf 1008913530458210348) (lf 14429905047) (lf 14429905047)) (node (lf 135801968418983) (lf 9150503890549486485550) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 1130512369127571492) (lf 1744981) (lf 1744981)) (node (lf 136905775538359) (lf 7674737329858134196246) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1543577607) (lf 3408145) (lf 7674737348549831868472) (lf 1543577607)) (node (lf 125906229502117) (lf 9297942718657935556624) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 112163608428616) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 1130538759688732742) (lf 15101305037) (lf 15101305037))) (node (node (lf 95118293049483) (lf 3260741) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915728511117) (lf 8265006121918684200988) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453701) (lf 1098963530357309448) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 6789194529629104635916) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559497) (lf 774698305241579536) (lf 114910844559497) (lf 114910844559497)) (node (lf 3691405331) (lf 9150404810258172526636) (lf 3691405331) (lf 3691405331)) (node (lf 14027415695) (lf 738675560972320788) (lf 14027415695) (lf 14027415695)) (node (lf 15973843120) (lf 8707754993589701623822) (lf 15973843120) (lf 15973843120))) (node (node (lf 1515657) (lf 12215148598) (lf 1515657) (lf 1515657)) (node (lf 1405189058262908980) (lf 8265006135112823734324) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9003002017000365523092) (lf 91269867831334) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 991351) (lf 7305703376888051138596) (lf 991351) (lf 991351)))) (node (node (node (lf 11208417415) (lf 3408159) (lf 936856481612562500) (lf 11208417415)) (node (lf 127005875364007) (lf 8265006115321614434320) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779568176) (lf 136353133035596) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827031) (lf 1071986464089030764) (lf 1827031) (lf 1827031))) (node (node (lf 17043571204107) (lf 3277145) (lf 17043571204107) (lf 17043571204107)) (node (lf 25841409253391) (lf 116558702215196) (lf 25841409253391) (lf 25841409253391)) (node (lf 7047094345) (lf 828739301008433164) (lf 7047094345) (lf 7047094345)) (node (lf 1108016365720617126) (lf 891789699013197836) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10182836931262867980292) (lf 13087408144) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93091568025198314593337380) (lf 8265060173910305767468) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1071978771065127054) (lf 1071941933398343700) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 68727597867061) (lf 7305703368091958116372) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14832345229) (lf 13423370312) (lf 14832345229) (lf 14832345229)) (node (lf 1581241) (lf 9150593965840568942644) (lf 1581241) (lf 1581241)) (node (lf 1108007568553853078) (lf 936845489918836784) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905708437688) (lf 8707800041680603316260) (lf 136905708437688) (lf 136905708437688)))))) (node (node (node (node (node (lf 548869) (lf 1024123) (lf 7305703377987562766374) (lf 548869)) (node (lf 1302559) (lf 13691543628) (lf 1302559) (lf 1302559)) (node (lf 499755) (lf 138550545711156) (lf 499755) (lf 499755)) (node (lf 6510272585) (lf 1130533260654116912) (lf 6510272585) (lf 6510272585))) (node (node (lf 40133315338247) (lf 3178789) (lf 1098986069003403332) (lf 40133315338247)) (node (lf 12416589991) (lf 7896107262643771342864) (lf 12416589991) (lf 12416589991)) (node (lf 565315) (lf 123159530176596) (lf 565315) (lf 565315)) (node (lf 15101321425) (lf 1130538762238869612) (lf 15101321425) (lf 15101321425))) (node (node (lf 25840603750411) (lf 3490139) (lf 25840603750411) (lf 25840603750411)) (node (lf 91277957943850287122169870) (lf 9298167905236374257692) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 882782501033508876) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361843598295112) (lf 7231790287708884205582) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 99516339626131) (lf 878297595318222876) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025301) (lf 8265096202707324796972) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395921) (lf 738675561106538518) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104933028083) (lf 7305793440084505690132) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1335435) (lf 8120967233) (lf 8781587019075087368230) (lf 1335435)) (node (lf 12953313425) (lf 16912769148) (lf 12953313425) (lf 12953313425)) (node (lf 2056371) (lf 123157516910646) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 1130537659237564472) (lf 1827037) (lf 1827037))) (node (node (lf 13490004101) (lf 3359023) (lf 9076861048134287851600) (lf 13490004101)) (node (lf 11745468587) (lf 8264852999531353325596) (lf 11745468587) (lf 11745468587)) (node (lf 117111747322053) (lf 630578722877046792) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 6124994647185017716744) (lf 1925351) (lf 1925351))) (node (node (lf 44531361898509) (lf 3244397) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715618958) (lf 7379562407478526738462) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 1130538755796418572) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 7674584203072756809742) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447049751) (lf 10603749406) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 9150404811357684154414) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432081) (lf 1071941933532561430) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513108) (lf 7674584207470803320854) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 11074084997) (lf 3211529) (lf 936845486496284720) (lf 11074084997)) (node (lf 29140078338053) (lf 7379472327789397770256) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559221) (lf 116561118134336) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 936857584546742342) (lf 6510321749) (lf 6510321749))) (node (node (lf 24740957888523) (lf 3391803) (lf 24740957888523) (lf 24740957888523)) (node (lf 90673421184014633310388236) (lf 7084360458003596869660) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12027736542807803314182) (lf 1130511267736879112) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 1098953083654569992) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956873) (lf 3375485) (lf 9731956873) (lf 9731956873)) (node (lf 12953460911) (lf 7527055302971760164908) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323533) (lf 936833944174329870) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958123) (lf 9076590795872761413646) (lf 1958123) (lf 1958123))) (node (node (lf 118209782210711) (lf 918829992434565166) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 9150593962542034059310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 1071946881670430756) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805189939383) (lf 936831192845123606) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4764852231) (lf 3162391) (lf 8707800052675719594040) (lf 4764852231)) (node (lf 10846928735012479320070) (lf 9150395787665754980368) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4228243487) (lf 136352864600136) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 1130534362313244752) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293049477) (lf 3227975) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 109961632350236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874311) (lf 698139315498287116) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 9002803818478277361676) (lf 7449927751) (lf 7449927751))) (node (node (lf 10134659219) (lf 878301992559493136) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 8265006130714777223212) (lf 16308953267) (lf 16308953267)) (node (lf 16040730767) (lf 1130504671472320532) (lf 16040730767) (lf 16040730767)) (node (lf 1990771) (lf 9002947934765865107470) (lf 1990771) (lf 1990771))) (node (node (lf 1286299) (lf 1008913531800387648) (lf 1286299) (lf 1286299)) (node (lf 12953526455) (lf 9150485879449511854132) (lf 12953526455) (lf 12953526455)) (node (lf 7986667543) (lf 1130534359494672422) (lf 7986667543) (lf 7986667543)) (node (lf 8121131113) (lf 9002803831672416895012) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 548871) (lf 2072701) (lf 9076626837863919976486) (lf 548871)) (node (lf 10551960965571011592206) (lf 1117009268907638868) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94905178124558540946620442) (lf 7822320307239519846454) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8120967253) (lf 1130537658700693552) (lf 8120967253) (lf 8120967253))) (node (node (lf 9740205138888510980100) (lf 3309861) (lf 8781587036667273412678) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 9150503874056812068880) (lf 11879620745) (lf 11879620745)) (node (lf 1614019) (lf 123159664394326) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 1130538762775740532) (lf 876645) (lf 876645))) (node (node (lf 9731956875) (lf 3162467) (lf 9731956875) (lf 9731956875)) (node (lf 131403519221927) (lf 7379472335485979164702) (lf 131403519221927) (lf 131403519221927)) (node (lf 936859236700815496) (lf 936833944040112140) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 6051207674188580175886) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295474325) (lf 864780749122306076) (lf 14295474325) (lf 14295474325)) (node (lf 6936804533563976614036) (lf 117659287601196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 1130500273559961622) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576181) (lf 7674737328758622568468) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 872488965) (lf 3162371) (lf 9076861025044543668262) (lf 872488965)) (node (lf 12953297041) (lf 7084252365015470014480) (lf 12953297041) (lf 12953297041)) (node (lf 9224227824150015983770) (lf 7822320312737077985344) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 936856485035114564) (lf 1810587) (lf 1810587))) (node (node (lf 1646729) (lf 3211569) (lf 9076870070726705397868) (lf 1646729)) (node (lf 15772016811) (lf 6420241642551826022428) (lf 15772016811) (lf 15772016811)) (node (lf 117111478853765) (lf 698139315229851656) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 6789194527430081380360) (lf 1990891) (lf 1990891))) (node (node (lf 26939175837705) (lf 3285391) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189365777) (lf 9150485867354883948574) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535388872717) (lf 1130485979371716622) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 7305658328797149446158) (lf 16980484301) (lf 16980484301))) (node (node (lf 12282159251) (lf 878301994438541356) (lf 12282159251) (lf 12282159251)) (node (lf 93696104703966975552176150) (lf 9298023799943902789678) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430150867) (lf 1130538756467507222) (lf 14430150867) (lf 14430150867)) (node (lf 9298262528114529304756) (lf 7674638250666331865110) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221601413) (lf 3326217) (lf 9076861030542101807152) (lf 13221601413)) (node (lf 12148121765) (lf 9150359758868735950864) (lf 12148121765) (lf 12148121765)) (node (lf 12685058221) (lf 9150593972437638709312) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 1062958374113345606) (lf 6241820749) (lf 6241820749))) (node (node (lf 42333143965709) (lf 3375425) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390292621) (lf 98966515908636) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512007) (lf 1130517864806744072) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 7674485122781442850828) (lf 15906676933) (lf 15906676933))) (node (node (lf 14026940559) (lf 3506557) (lf 14026940559) (lf 14026940559)) (node (lf 12953460909) (lf 7527082324569524437036) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898132676) (lf 1062934733740933134) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958063) (lf 7305793436785970806798) (lf 1958063) (lf 1958063))) (node (node (lf 12416376981) (lf 11678277678) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651826838) (lf 138550143057966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 1130504672680280102) (lf 134705007206597) (lf 134705007206597)) (node (lf 9150697582724241866934) (lf 1107967979624923158) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 9597689991) (lf 3375389) (lf 1098979471933636664) (lf 9597689991)) (node (lf 12282355879) (lf 7822239221555506102288) (lf 12282355879) (lf 12282355879)) (node (lf 12819292335) (lf 9298113888429124780108) (lf 12819292335) (lf 12819292335)) (node (lf 9298167940976408625308) (lf 138004547862632) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 6346382602072256233604) (lf 3457357) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 9150503880653881835548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259986953) (lf 675616918174089228) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 8707691942095406694412) (lf 6912794663) (lf 6912794663))) (node (node (lf 7748434236364146507923) (lf 900799095143686160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 7822320301741961707564) (lf 31339638579221) (lf 31339638579221)) (node (lf 14966907023) (lf 1130512368053829652) (lf 14966907023) (lf 14966907023)) (node (lf 16443662515) (lf 7674521155976508391444) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286173) (lf 918844280247222307) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 9150503893848021368884) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 1130538757541249062) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131065) (lf 7305793448880598712356) (lf 8121131065) (lf 8121131065))))) (node (node (node (node (lf 1204357) (lf 1139548161054703836) (lf 9076680881059448520742) (lf 1204357)) (node (lf 12819095703) (lf 14362001475) (lf 12819095703) (lf 12819095703)) (node (lf 1548443) (lf 7822338321638029361206) (lf 1548443) (lf 1548443)) (node (lf 1549304248285167688) (lf 1130511270958104632) (lf 1549304248285167688) (lf 1549304248285167688))) (node (node (lf 9731907719) (lf 3227943) (lf 1098987168515031110) (lf 9731907719)) (node (lf 101166882275492) (lf 116557896908816) (lf 101166882275492) (lf 101166882275492)) (node (lf 1613893) (lf 9298276029010826690656) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 7674476113383164837896) (lf 843843) (lf 843843))) (node (node (lf 11745222795) (lf 3178857) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971431) (lf 7379481342685233922078) (lf 131403384971431) (lf 131403384971431)) (node (lf 114362699776136) (lf 137998105378828) (lf 114362699776136) (lf 114362699776136)) (node (lf 68726792478797) (lf 7305586271203111387150) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339626117) (lf 918841536836894748) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 136350985551916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 891797948437413910) (lf 15101206729) (lf 15101206729)) (node (lf 139104933028021) (lf 936830093333495828) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1409392645) (lf 3260675) (lf 9076626843361478115376) (lf 1409392645)) (node (lf 1008911880251736208) (lf 9297861653864642740240) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 4362575901) (lf 7822338327135587500096) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 1062957274601717828) (lf 1826971) (lf 1826971))) (node (node (lf 11476770955) (lf 3359031) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416811) (lf 7895981168451274506268) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412670172896167502018) (lf 738675560167014408) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 7674674271766769500168) (lf 1876069) (lf 1876069))) (node (node (lf 10035244958226898321416) (lf 3195253) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1369121227842879504) (lf 9150539910550412492830) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 100344827885064449117683724) (lf 792718756098211854) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 9002758783581515202574) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429708439) (lf 918828892922937388) (lf 14429708439) (lf 14429708439)) (node (lf 135802102669479) (lf 8265042160611307880494) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 828752501791981604) (lf 14430134419) (lf 14430134419)) (node (lf 13798705064518622167094) (lf 7674728322658879438870) (lf 13798705064518622167094) (lf 13798705064518622167094)))) (node (node (node (lf 7231862348606289805445) (lf 3244303) (lf 8707746009480191049784) (lf 7231862348606289805445)) (node (lf 15369412773) (lf 7527055287578597376016) (lf 15369412773) (lf 15369412773)) (node (lf 16980091053) (lf 136352327729216) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 1098987171132375110) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017446539126980612) (lf 3178821) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 9297978754052024352796) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430036103) (lf 1130533257969762312) (lf 14430036103) (lf 14430036103)) (node (lf 15369543845) (lf 6789140486433576091660) (lf 15369543845) (lf 15369543845))) (node (node (lf 14026940557) (lf 3244417) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 98967589650476) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 1130537656418992142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040730801) (lf 9076680867865308987406) (lf 16040730801) (lf 16040730801))) (node (node (lf 1220745) (lf 12080930868) (lf 1220745) (lf 1220745)) (node (lf 66524816023607) (lf 7379562419573154644020) (lf 66524816023607) (lf 66524816023607)) (node (lf 990909030104334484) (lf 1130512369261789222) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528440393833) (lf 7674593222366639472676) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 10134610055) (lf 3490077) (lf 7674737355146901635140) (lf 10134610055)) (node (lf 15503646887) (lf 100065222246416) (lf 15503646887) (lf 15503646887)) (node (lf 1581121) (lf 9298167931624653324364) (lf 1581121) (lf 1581121)) (node (lf 6376054815) (lf 138005084799080) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980775231620) (lf 3424597) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189316623) (lf 8265096193911231774748) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047028805) (lf 792718755963994124) (lf 7047028805) (lf 7047028805)) (node (lf 16577781959) (lf 7674728317161321299980) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004465157) (lf 963877532305375248) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864357) (lf 109962706092076) (lf 64325255864357) (lf 64325255864357)) (node (lf 999913480043151502) (lf 137998642249748) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2007157) (lf 7305658332095684329492) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663780156267462668) (lf 963880284506996808) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1515701) (lf 9150539922645040398388) (lf 1515701) (lf 1515701)) (node (lf 999917328870719638) (lf 1130511270421233712) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121032761) (lf 8781541981979301953572) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 1204359) (lf 9335178535360133824700) (lf 9002902911963730853926) (lf 1204359)) (node (lf 15100797085) (lf 15033983072) (lf 15100797085) (lf 15100797085)) (node (lf 1564827) (lf 116560447045686) (lf 1564827) (lf 1564827)) (node (lf 1007709) (lf 138001058168888) (lf 1007709) (lf 1007709))) (node (node (lf 9731907717) (lf 3375405) (lf 1062963868517335120) (lf 9731907717)) (node (lf 101166882259080) (lf 136349106503696) (lf 101166882259080) (lf 101166882259080)) (node (lf 97926090784102505085681668) (lf 107762542403652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 7674485120582419595272) (lf 1925349) (lf 1925349))) (node (node (lf 6420178585566483398790) (lf 3309929) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7010555477762724118670) (lf 98966650126366) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 1098963530625744908) (lf 13758980235) (lf 13758980235)) (node (lf 13429720636300764741676) (lf 8781325797102559870990) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1237015) (lf 10469531676) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 98967723868206) (lf 31339772698647) (lf 31339772698647)) (node (lf 1712273) (lf 85222218334230) (lf 1712273) (lf 1712273)) (node (lf 139104664461525) (lf 9076734914359372414996) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 7674737344151785357360) (lf 4630683653)) (node (lf 1368227) (lf 86871082516496) (lf 1368227) (lf 1368227)) (node (lf 8389107765) (lf 7896161332227578953792) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 1098986071620747332) (lf 2056395) (lf 2056395))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 94568469331996) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172895966150788) (lf 1130500272620437512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 7674737322161552801800) (lf 7047258149) (lf 7047258149))) (node (node (lf 79724190736521) (lf 3342711) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702701) (lf 9150593953745941037086) (lf 11879702701) (lf 11879702701)) (node (lf 112713566560397) (lf 882790748645785614) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648378493627318318) (lf 7305703364793423233038) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 100615985488019) (lf 11544059948) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 9298077843139431333934) (lf 135801968418967) (lf 135801968418967)) (node (lf 5704933445) (lf 936838892849070116) (lf 5704933445) (lf 5704933445)) (node (lf 136905775440087) (lf 891795196571336726) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 2617319431) (lf 3457297) (lf 891813888269008952) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 95667175669776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 9150539933640156676168) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 114359612014672) (lf 16980386013) (lf 16980386013))) (node (node (lf 112710479093899) (lf 3293509) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304007577741) (lf 9298023790048298139676) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899528773) (lf 1130537656016338952) (lf 4899528773) (lf 4899528773)) (node (lf 7986815079) (lf 7231916387398939181068) (lf 7986815079) (lf 7986815079))) (node (node (lf 14027202705) (lf 878296495001272336) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 100067101294636) (lf 12282405043) (lf 12282405043)) (node (lf 14966988999) (lf 747682760227078164) (lf 14966988999) (lf 14966988999)) (node (lf 130857723101360) (lf 8781541969884674048014) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 101165137297544) (lf 900827140743299136) (lf 101165137297544) (lf 101165137297544)) (node (lf 1405189058732695606) (lf 9150449850652492824628) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1098999269653250196) (lf 137999850209318) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147449) (lf 7674638258362913259556) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 13355901063) (lf 3440927) (lf 8707800059272789360708) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 9298023783451228373008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575609) (lf 138552156323916) (lf 12953575609) (lf 12953575609)) (node (lf 14967038111) (lf 1130534364192292972) (lf 14967038111) (lf 14967038111))) (node (node (lf 25839664226315) (lf 3293529) (lf 25839664226315) (lf 25839664226315)) (node (lf 34637770711055) (lf 8265105201110486532124) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436416009) (lf 828747552983023628) (lf 5436416009) (lf 5436416009)) (node (lf 1621361843598311524) (lf 936825695286984716) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10182981046450943836164) (lf 734173611149213724) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93091568025198314593337364) (lf 9150503889449974857772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978770662473870) (lf 1130534358286712852) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 66528305913909) (lf 7674638249566820237332) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14832607389) (lf 954875276826345539) (lf 14832607389) (lf 14832607389)) (node (lf 16711688377) (lf 9298167918430513791028) (lf 16711688377) (lf 16711688377)) (node (lf 9076798001593970114710) (lf 1130517867491098672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437688) (lf 8781587017975575740452) (lf 136905708437688) (lf 136905708437688)))))))
set_option maxRecDepth 524288 in
private def p37059 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ce600680010dba1fdc35f911e9e0b218c1cd8131010e048402f805b010a01642488f0522063ce48098dd91e62376c10a811f0ad615bc0e581d3002a00947bc900d039217842f985ed099640ac32187e5225a12f4824c6d705353ce61cd91030ac63cb469a8d330abe156c282849103a63cac87f84d90d521bdc79c87e52092190c0b685bb0b96200463350ff83a614146998d35092217b432190498a823dcc14d4f05a0921244431839b025e04c4090805f00b6016487f9013201237647988ddb042a0c4418583130ad615bc78281c9002e05ac0b6842f0c86120c0ff82370cb644bc3ad4f0580be04c402d9049025e218c87f8f31010e0bcc80981cb1ef2074c80690090626409c2b7856b1bb6376424885e10be617b4265902b0c861f948969131204a3c148115133868e08da898c6cf0a9212da897c6cf0a9212fa896c5bd0b9e3fac1bc9028a1ff017c02d834521fd43be3318642a093218c0978131010e048402d8085001a00040e581d321de41247a08f0b1e9a0c3c1408f651ec63c9c3fb86dd22414126186903b2092411a7f5c00b00023faa894c94510c14126186831d209637f46ff903306320c5410a8059047e0bcc248873f8fee1b7414f80550ad615bc08b802b02d605b4217864322521cfc824512b928624aa894c1ff00aa1b5c2a482e3097e097c32d8447046d43be431812f068a43ba893cd531aa2190a890c6bf06ea447e381824d223b448c48c50ef83a6016437d849100b602142b18f3d1a7234dc28284d90ab6157c2f686430a820a7c7b9c6d700aa12ea782c6e50e7f1ae43858703122e20c4495873e91bf242c46f486390c60e6c098805d00be018402c8f731e0a3ef48818faa9e0b04bc098808700be018402c81cb03a643bc81f901920ba08fc13f86f50502423c782908ca1df04c4043812100be016c02c91031e623de48068215023e00940e485e10be63fdc3f2902a9ee7218c1cd812f010e017402f806100b243ac8778fad1f5208fc13f86f90dea0a041438fc51f863efc7d28f731f6143be1cd886321d6017402f805b00b2440c788c5631e2143ae09780870242017c03080590396074c877911d2242085408f8025004e159c0e485e11f26402c7bb87f51fef170c0058001223d3e4e02c800b000209fc37c82811f26417c7c890991fea170c3f283751fd7060487586169f27003400086bd1fd642747fb8f9320c21f8c1ba85c30c2e093447d9123928a22227f5cf051fd6418c3f088909ee71f8c4484f058fee3c1444885c31ee54486043805f00c2016c02c8f2f1e123d2c11f827f0b861bd48918f5ea23b021c02f805b00b2440c2b18561224143be02f806100b60164877910321ff158c79448638262021c02e805f00c2016c4319125223244742b185611e223c7c14082871e363c3c78a87f711231b7435e800d000243fc38180d11242092c41fc83f1121449643181cb03a64494098808700be016c8938f311ef2403418985c3204e3c148115127861e0c347b28f0b1e9a170c7828f62a24b074c0e58863010e030402f806100b6166418491251e5e3ddc80583130b864074782901aa24b021c030805b061e0c347af8f091e96170c891cf051eb50c260e981cb092e021c02f805b010a01642ad85630ac20c24890cf2b1e063cd42e18f051e650c26248823f06121bec26c82810362015c01580bf83da02fa888c5c31e09218e097813100ba018402d9111025e04c404381cb03a6218c889c06100b63d0481f8f7f206615c42e1904b1e0a411a431c1d3039604bc043806100b6444c43190ef9e7e40c47be85670b86410c8208f05801e000435e86dd0fee4482431c12f010e017c02d80590922158c7948f3b1e0a1bec2e184d90bc217cc7a387e521de033c4318f42a227074c0e5812f010e016c8898f45801e00042b185611e763c147a18f450fee170c35e86dd22431c0c87084a2a23f185c87788fb128a033c430817ea23b3c5c1868fa8a23724747bdc92f11f9218e35e800f0016000425188d911ba20d441c88fb10c6185c0bf87f71ef5446678c830d1f55445e32e851b0b221542887c563221d445601281c8a227125c0428512a2233ebc789cfad0ac63c4a887c5610649443611f827ea21711241a5910987fa1212883c11d0649064e0c281930055441633185d6a20708fc37d827ea203236c429c93b10a543fe36e90e4a1fb24bc43149279276249a87dc76b0f4d43ae875886092af24ec4ab50f99012207287bc94511b122864a588a0a1eb439c595822b1559439e11190e6a1e7237c485888ea1e3112486a50ef801e000424f90ed8c2e2364875c94511f543a645a894110e5439e10e8ae0a1cb003c00086bd0942438e38190e191b2251448c50df8eda16ea86ec2a70641436e34e87caa1b31bc43e550d78482090c21750d5854e0bb2869c4150641434640484570e72207a420c84110be04ea867c8d110e3252c43850cd849e113c173497189261254321496d92e225b401550cb854e113c21750c983c619640f950c78da612f2862c8872187250c44948a9926a22a2453c953114d43062d785d89293252c4a450bf919e21ee4a9887a9107243444150bd889e0ba2487c9171286243a421c84310ed42ee0f180cd03ea42e609d90b790e2252c42e50b5a16a2dfc0678a4ea16b033406a8a8ea167079433a84610421) (ReplayFast.packedGroup 6 0x21c03086e50bda003c097806103a61fd481845ed801e04bc04380610bda1b96090830d0ace178411f81cb03a606f47c9907a8be302ec18a811e8bdb1784007812f010e048403081cb037a3df47fb903920f60c7408b902a8a8322ec45f8831107224e448e83098f721a44381400f8612218c098808700be016c0e986e50a823cc480687f5042a074c80681cb1ef2048406085ed001e408a16bc367085d003e2b8902700b244d48888fd72026003c16b811e801f15c48139111202644d47eb86d700aa08f42b7856b0922009405d85f1001e13347b984bd0ecf198c2aa45f18dae015411e8ddb1bb20b6c12f836b1e4616f42e2912f2052437c321400fa04e376c8128713001d0b5e36b8055047a376c6ec805906220c2c08b833b2276097c0b5836b085e3c8c16b85c5205117b610a81d3201a072c7bc8ddb1bb2124409080590bc217c42f681bd1fee404c265856b0c8644b460785c520521b4c25e84b7002a19ac32e9133023d15060e9830900be016c2b18f2b0a821fdc79945418612016c02f856303a6072c7818863010e15022afc79d1001150602d805f0ac23cd42af855b1e5634cc69a8491010a3ccc14d91111e5a141402a86d71ee644dc2a085bd0c863c8c2e583791e6d1cfe3fb87e5205907fe32181ff085d1b96184812f0262017c02d8f290ac6402216bc6d300aa0b5c1c5825e86131cfc1dd83c1078a0ed437283090df612444318131010e016c0428059001a00040e581bd036a13643b38f4d1ed23c2c3f282811ec620547934767824201640068001061a15c408f828103da02ec28b8f530ece42a47ff8f9b20d2428440ac6df22411d9e7a9800d001600043b38f831fda386c83286bf085e1b743828919106a2184444824d04960dac1bd80cd058241ac0bf90670da616f440a8f048ecf3d4c006800b00021d9c7cb8ffb06ea0f7445e883510c222240be80cd04911d9e7a986dd0e0a247441c88bf07ba0dac36e8f530e0a246441a8889001a000478387670d7e44d41bb824b1ae63e7406882c1085e1b4c7cc881510061ec42538c7c8ecf0dac36e8f530e0a245c41889391eea37041bc842f20021b4c7aa400f8d6a1d9c0074f559ea61d6c40188150f521d9c3db4f539ea641943f0906c9ea71fdc3f290a4921f448c45e400f8dba003c006870b0d721a6c48787049e0f3e7c89a90028e7f1b941848131010e016c02c9103061a0c3c14082871e9a3d947b18f27039644d478546e5861208fc431812f0262021c02d8f411e0e40ec39f83b5078a0f041dd904d206637f46ff8059039606bc7bf87e50ae2412c82386e5226a3f7c36b8055227602ec217875f0e0a0b8c48e825f10720dac45f83dc9e93114c22b825e8e7f0c2409781311e0e40ec02d8f41047e021c090808500b2440c18e83150632074c819904b05e608546fe8dff09221cfc8234f3d907223f430b4f238016000487f83dc9e0f0c240978131010e072c0e9911286131bec043805b00b23cf42b183091f8a440c1da8281092201640e581bd09b215842828f551e923d4c79191351e0d3f161a28f3c86131bec24880590612166426c4f45a16a2bbc0688aba86133cf40608059061206f4881430989960c2279ec6fb092204bc02d808500b2158c69c8d371e8a3cf428284d90ab6157c2f686430a823dcc0e9829e9e8b016c043812f0396074c7a24fc1925e22fa782c8030f61218e1cd812f0262021c02e805f00c2016c02c800d0002218c7828fbd1e2e3eb47d4830d047e09fc36d86f905020a1c7e28fbf1f4a3ec435f87e31e731c0c48c88351112092c16087591f813c161cd805d00be016c02c8f051f5e3eac88c91029e0b0e6c02e805f00b63c4402e806100b6016488183451e25218e1cd812f0262021c02f806100b6016478288631eb240fc80c830d047e09fc37a8281050e072c847908d1fe6417489a8f8e90c73c14431839b0242017c030805b00b2447c8088f2f042a3ce408f81cb03a600540128f7703923fae2f0805f00c2016c79785650aba375c6ea80851fd6190c2d79049226f123c89b4feb80be0184805901b0fee123c2a08feb0b3212e27f5c08700be01842de85cf1fd60de480f4f39825e017c0308f05223e401c02d8f2f06160c4410a8dd71baa0e6c09080590aba159479c81c902d605b42178643090607fe0ff8689046d3ce6782805f00c2016c88f8f2f10c640440979007022e0c4c80e808700b2072c0e981b11eee402c89d8fd506ea3ce480d513b891e08f402a802aa23f3c14431839b025e021c090806100b601640068001047e447c13f86db0df241ec79f8f611eb60a041438f251e961afc3f18f5d8e06246441a888904960b047ae507b847e016413f86f50df2085408f85650396074c00a8025039217d42d7913920f640e483c8f8720a20a0489a8feea2731aac34e9137897e163c25e511f9e0a04bc030805b223e3cfc1878f5f00c2016c784c1cb03a63c2489b8f4a9ebb1d647ae5137810e018402d82811eb63c9489ac3751e71447e0308f05025e0c346fd8df910c640e418e8319062a08541cd80870242016400580010396074c7be90310aba159408b902b039205ac0b6842f0c8607fc3448541046e11dc226866f0b7a173c3fa904506f20f8487fc181225222f2815c1d32062072c7be848f208608fc02c81b1005601547ee83752082)) (q (ReplayFast.packedGroup 6 0x410c80086bb06f21e1434a8702a0871dac36986b4a07f02bc05184910b7a12f436990010b8a40c60eb8f74a057170c2515027891e431a812c05d03560014048501f809640760fc8f5ea0330e9c7ea500d919a248437f500b806600bc76c5009891213240d4839911d117a637585e90991401e7d680611ff3247c0488ff7921621321e7c6f700ea13621e6c3cd08360f3a7f5c043027e3dda448c23911213f5611d8fc49f9b08ec1d0826d1f973c543824fc9912e215e49d88569f8b1b8c034826c8f9f1dac3fc87ce9f8708ec0b2839f04da06ac44c8399925e21a21cac39908260e527dec67d099617d27d9c1b70cfe17e27d8c18f0cce17625a6cb5517c2110c5a64b55887210cc21a8b548f63146c2bb47ab8f621a843d54faf85922534451c935114531163be877f188902f62be8575017a047a7d6c6e10e053eae15183069f4b1b5c12f4f9f8b9a190a7cec0b501dd3e6e3b587a881bf123c36b825f030e066c01580df097d3e6623783c69efb3df47cc8f7d20c93e663f790a29f2b23344904f939286238c79c4f8f8dc21b8c80c424b847200e4160824a9efb1fdc3f5906a9ef302d408f4f77816a03ca3e8c76b0f591f363e686a90fa13dbe11f8f698df209fa29dc46b0a753d96247865b0cba12fa45cc94111713d8617482f1055203c27afc0b501e13d760f681e701e13d662d887749eab0904154802a9e3b018478e4f4b874209b279fc6ef1e7312242634f378fd61fdc83a4f35891201b42644f3386be10ba798c23f0dea1ad2797c26d1e5b430c4224f0f89d23c3a54ac67b0aed299654a8a690ef6299254ac77d0efe2a52795c08f11132224792c945108d22c649d88b09e3f1c041358f15a186245a456c94311593c3e7878f15011d23ce78288f29e3b12242638f1b811e3c664718f1592862112789c2a7063d23de4a088f69e23012425e47718d6a202c3b886429e1f122411d889311c609b43da84c89e1300444438943105d3c1e24384a0898712242614f059286238a781c23904951db6405876c981f121c35e84f309411db63b6864291230dd435f803d0499219635e84f70e05218e11d8069073e09ac430c3dd1126250c45d483d854e02ec08f48398f46206a07cc1b70cfe086a07ac0f5002a03e241ac587027520ce2d187648c3b1e7c3c686b48a770a9c19e83248a6f14dc30e853a903b19a440e48159012206c40e876b0d9a1ad22f6c05309710c2e2db85630bed07fe00888351065021e0e981d1053d003e35f824a801b04c402e806100b6003c0ff8fbd1e2e00342b38fc2801b003c02e81ff00c2017c7d4812f1f5a3efc00682870fe63ec2006c00f00ba07fc0308fbf0dba003c02e81ff00c2017c7d4812f1f5a3efc0988fbd010e003400082811f4a1afc79c41ff801e04bc098808700ba017c02d805903fe3ebc78c8fab2232440c7e38281050e3e9c7d987f3061615c47e54565907a2192185cfc70dba1afc7d98491001a000444887031f6e246441a8889049a092c1b5837506ee0b047b78fcd1f92014c2e986d3097e1cbc3d887af0f7a200a0ffc00f00ba017c02d8f1103fe003c02e805b0ac6158478f41ff801e017402d81ff050e15942b1830a8acb07fc140800f010e017402d800d0002158c78d8f0f0dba1afc3818919106a222412582c10eb23c72185cf1b0fee3c520ffc00f025e0174030805b1e25003e0978131010e017c030805b00b20034000800f03fe3d6481f9019061a08fc846830b211e1bd413f83b5078a0a0482e90911fe61b7c3f186bf0e06246441a8889049a0dd40e58f8e861742340e581d31f1e417489a82811fe507fe007805f00c2016c2f68f2f03fe159c80e41ff801e017c03085ed03fe0c2c3fa900b07721f74810430b801e017c03085ed10c6021c090830b102a017c030805b1e5e085402c811f03963ddc00a83d100be018402d8f2f0aca15746eb8dd5010a406c14d911120221b5c89b85bd1e460de480f88318b96173c321430b801e017c03085ed061620560e9900a8617003c02f806100b617b479781ff022e072c0d78f770616406a188c683046d0c2e043805f00c201648889135202244ec7ea41ff801e017c03085ed03a6402c0ff805900b6018402f8121001e17b40e98f2f042a047c00a8025039643ac0e48f771fd640420ffc00f00c217b402f805900b6048409790071e5e045c2b2855d07a20c2c18882151bae37540428341224a40440ff913b053507fe0b5816d03fd17b6007812f00c2016c02c823f0bda3cfc4188f5f061e1bd413f8f5b076a0f147a58f610dbe1f8c40a4831801e04bc030805b0bda3c2479f481580c2016c0978f3f1eb6021c006800105023c9435f8f5c8bdb003c043812100c2016410a85ed102a0c3408f8567004a072c0e981c9078a20c484e909520c21f8c41c4831907220c43f087e520bd20e6401859918cd20c68318f95213244d41408ff8902b003c097806103a640c440a87f720812056030800f025e074c81881cb1efa37ec6fc85ed00b2048410a85f110c6021c2b3855d0aca410c41883c1077609bc08f8015102a07fc0309031010a410414f911120721b5c89b85bd0b963c8c1bc90449063159c82185650aba074c8188dfb1bf2016409082150be20724012816b02da047c18c81ff102b11dc1ef88bf1072247482086e58dba1c122f6c00f025e) (q (ReplayFast.packedGroup 6 0x7e447e88bf0102124437d84d9047e1f3489782dd0906471a16ec39b07860ef41ee82dd06d603bc012819ca38f07e42de8185094e186c0158f5f0d0602e42bd8681046d47160b48642a387213c466892122d5470642788cd12423fec8a5808109221bec26c8517047e3fb43fb91b9a37e45aa7cfc6cf1ff917462e88f9ea2d73fec38190630d763ff480090430e1a1b947ff514b9d563fb47f9806122d63e9c8a58936a2d73aac7f980610a2a131c7ef916f0bca3f5c8b58bb5061a46e23a8c7e307461d44184c6df0611128e24384a2a37b08ec136516984761b8c8b4516b85e63fec37084891d56018426488e312862114472894511b2024c0488121005a0014805900905bf0b7c103810522d546e61878578a34b0c3c7c750a9847644f418090a8a2bf1b8481f50698246023a7c7c07d047e0f147b442df8242131c7ef8eab1ff6007483482df1f1d452e42788cd11da3fec80ec6e11e7124fe001808e8613248449f83088ea32334427886d2049131e8dc8eab098e0cac14c915f1ff6140c02e8751012645fc048901d1ee91d467fd8503109e233449091bd0bc2452c7f980811ff6140c42788cd234a440c49086fb047e12448d38751237f1a3438347519ff621943a88ff0a34f1fc47fd51a5927e24847fd839b076e400c36f87e10611407680e80351fe121a602e917f10d245528a5cffb0a061224370806122961322263d1b9098e1244755832b0532020437d84d90a2e457c04086fb047e3fec281805d237e3dd48d291a6a37f01747fd8503006202448d2c84f119a24848d291bda00646ee36f87e10e0946964908ffb076e46943e787d520021aec38351b986560a7a8dbc117005524de49b8090a34f014c2488093012204a48058f27016a15bc0158169234d1d467fd86e50e063ffc35d875120864002899c39b226546d62f284c8a09708ec82551b38dc6431a8d8c0b90c8546be35e86dd0e0146b6097808e898f131c7f951ab8d761f9c7d651a98dc241721c3c76b0da60e1a263ceab00c23fec27786e10912452c263501d80a6123c11f8dc11b7e04a40978f271db201e405a901d0056152c29f81692285469e6e08dbf025e3b648a4901ca34b0edc3e64f959f2a213a8a5cffb09de1b8447588e31216250c48f88450122024c8a58ffd23471ae438051479e4a02422f7c5ef228d468604582bf233f213419b890b1165467644e869b119a24528cdc89312864666422808aa32f15bc3215195892201fc2f984d8a32704a40454fc380d23f0a8c8c6630bb1463e2e881de924b2514492457d8a36190a2bcc5790c6615f28c6c893128622ec1ef48618742218404a518b92862152496c93b1259462615f86c30a6645728c3c8ad066d46167e19030926722744668932918b254c462840e90d321a4497884aa30705942e1803f0301431e11d90c6a30319ec345517f806202428b7c5e522dd45f642788cd11da13128bdc03120f545be244916ea2f3114c1c7516f8dde45bc8bbc39f21bd177e0548a6c8bb7176c31485dea2c701b48b151758356059481851738f8617ea8b8c48f097945be25084c8a2db042c42b88e6a2d73de479348ad915a224a8b4c39f04d9459e31c85f4a29b123c027914ca2cb0bcc3a05163a13a128404a51618a3615ea04ac23b0129457e0e98fa691f723642e1894511f6186a8aec70b0e3d456e0fc80f0a2b31dcc3e551578bc21f328aac1650355454e2d98642a2a312241d385e921be128625088eaa29f017c048514d8a9a12ea8a5c12f1db200d40188ff11eea153480e51498a9614fc32151478bd6190a8a2c1d9012200c47ba51438cfa190a8a0c05f20f741ec79f513f8dce1d0289ec6e71e7140760258121025240747934f119e22227289bc0611e7144d6030909ca26711ec1ef512f877a0f0c217512d8d1a3c72488c94512221a6a49cc94312714496423808ca2433c9404643878ba60e1c3d642cf809605540fc80b7059e03ba7a5c23b00be02563768f4a8127024c0008094a23f121c01a84a2a2331bbc78e41cf839e3e9a889c87110f94446157842e9e4b3c9446c50ff84020672875c0352089437e11d86ef04d93cbe11d839f1e5e024a863c2f704d542a647584a104d542860308093109e23344768f3ea13b122437585e3099141d602981de9f1f016483a8eab00ea01c40398ff31f4e3e3c27584890bca1324475890b123e42463f88702a0eb140c83a500da01a227283acffd00b241d4040807f1fae3e9c37190911eea00c484cd06d0121424684881d91fd94246371839f0fee3f5478a9062a0eb41d47f986e100b2423e81f8090a0f7238c4a18845012141d67f980311eea0764370848900b23fb43fb8fad122e250c47184c90bca072c7d3506d909e2334490870085bb0b74167842ea0d743dc47244a19216226a16fc2df01e6149c2a68ff1006a1282834c013003a1ae47fe86bd05be3fc42a680f2a0c71ae438150618e06417679c904d9e0a245a49bc031126d412e17c826aa0931abc3d35045890e1b1c2e084a2a07f213c788c8cd11da3ce249bc1cb1ee9131624484c48f0b19ec11b45fd8922141c78845fb8bf618c42fe46958b5e17e2043c49100ea02bc37d84d90bc20a2411f87f7207e185c47d88fd11f225144978943126e247443386e51ffe15c43a88f2703ae3dd40438fa700c605940d583a32006) (ReplayFast.packedGroup 6 0x21e7fd88931fda3e9c184806b1fe6219c0d4807305e20e8c80187f700c63c9c1cd9103023a06940438b2e85e33e9c184806b1fe6018c79385711ffe3e9c184806b1fe606a42838ff109b6224c7918fec85d70bac20a82f0897b18ac2bd4309835240c46e081a91b7e12f4449830909b6219c37d80730922136433e8ffb09ee3fc42be90010e123fb43fb85e11f4e45541bc886b121623041ee457d8092124436985fd0976173c2e5857c8e1306a481884bd10ce06a40398ffb0736440c38486dd120d1c260b888f91f4e12f4449830909b6219c37d81a900e6124426c867d1ff613dc7f88fed0746400c2f588bb0736440c17980490fee08fc37f8917128624ac38489078e9e3ffa384c73d0e8215ec384862b0a36410c2ec84b8917706a402484911b7e370435b88bb0afa12ea47cc867035212f41cd86fb00e61244449830909b613647f68fa70746400c2f5910305e63fec27b8ff100921fdc33e823f1b7e370418e856b022e3ffc321802b0dba05bc3b988bb0dfe245c4a1892b0e821c243858f9f0d6922ee0d48ffb0d6e1aec2fe85cf2001219e4498866913b052408f486d8c4a103c47c8906861f13dc187486783523e9c7eb8069097a3fec3718fed0612136c8c2849110ce06a2184cfa7097a12440d48ffb1fda1fdc1848fd704761b8c1cf8fc5113a2334480892110ca1c0c7f886b70a0e17f42de861710cf17842f383cf20050c260d48289061115060eb81a8861312f437d8fa71fda3fec3fb81a900ea12447b484d90bc21504043900307460c24466886d22e9021e37d81a900ea124426c8ffb1fda1fdc3e19103010e3fc43a78f1f1ffd150625e86fb035201d424884d90bc23fec7ef8fa70fee02a4544886720061b7c1d1854118260f7c13783311771219e7fd87f703523f7c0548a89014612f437d8075092213642f08fa71b8236fc4338f112205219e1cd826f17720cc41978c3307be2dd445d8449128644bc4338f5502c606aa7b4c0af03513c8e7fd87f703523c7e36e838720613c463a787629db300fc1874eab804a03ba47ec6cf229921de43b840f11f3243446548e3919a227225ec1a903ae12f246cc51f0aa912f625e889383ba06a2426c51b0aa91d4611d82f91e3d16ee78a8700898f1b8478844bd9fe63fec7f687f709d63dd437084890352131c7d385e50992238c4a188f90c2e16f42e285c320023fc4369848f009202bc25e44c783a206a21e1c70d0d690e1e01f886521c20c3a16fcf150e050b7682e870084ff18e42ff41cf8d02146c2ba41a99d563fec28180059d56131c7eb805f04fe0b747ba81cf098e3f5c8d38ffb0dc60014382410d8ff20e1a002c2dd1eea3fec755810d098e3f5c8d386e307863fc4029823b0bc2246448b891f128a250c48588d910ce224c426826b0122024c1798007000a402c09082df03510b7675584c71fae469c7fd86e305b905360a6811e898f16ec13f430f890e1af481542cf806a024213fc10d0bc2131c7ef8eab1ff63fb43fb830f059e016402f805d00b63f5c7d38f27047e1bec2f9830d200609fc1cd81c7061223344278093024200347bc8ed8859f1d440e58fed061e0b3c040829a859f3fec7f687f7061e3aac7d382cf2006215437b8751092223f48df8ffb078645ac7f848fd861e3fec7558fa7059e400c37b87f7021a17842638fdf122e247448f8943125e242c433889311fa21348b486190122024c8128fd70d0600148058121073609fc0d481f9068224de103823690ab08fc14d47519fda0c3c7558ffb0fee04347ba917f109e233449081df0be6400c36f8704861f3aac7fd87f7021a17847f9851509121b8403084c9078623ac4718ff11216250c48f88450e06418c04886b71ffa4534805410d821a074c7d3810d0ea23f5c8d38eab00ba0c3c8a24785a19e11f2187cffb0dc6213c42688cd1216248444d870320321aec801830f20011d4608685bb898e0a1c7ef430f9ff60c3c7eb86e3109e2134466890b11da226c7ea839b0f9e1bdc7f98483891246d2187c6f9076e1f3a086c10d03960c3a1e1c0351ff22192187ceab061e3f5c02f8ffb0dc63fb43fb8f7505bb0b748bf430fa296043403f84911d563fb47fd87f7047e1bec26c8517061e016c79385711ffe0f0c7ba816700a600ac24180b5123e3b64485800d109a024a1e1c10d22961bec03f823f098e3f7c755830f00b63c9c186827f073612442b88fff0ad615bc7fd84d90a2e3fb43fb8dc11b7e0f0c241891d123e24bc48588bf109a0f740498379001a400476c86d3077a013c2a584be89071b947fd43c39b8236fc2de8f2306f220c4800430f821a3aac49b8ffb061e400c36f8fed0fee0b7616e884e877b1db4321816d0b750c3e7fd914b021a01fc24886fb09b2145c11f8eab1fda1fdc2638fdf1f1e46941868fff1e4e1b7402d91c3126d04367558fed1ff61fdc7d3805d059e400c0868fd70dc63f2c8b442dd919a248438242cf8bce1d42086cffb2296020424886fb09b2145c11f8fed0fee46e448e892f117e245c4a188551d563fb48e0809302423e9c02e80912016000c016917f1eea3fec8a5808109221bec26c8517047e1fdc2638fdf1b8236fc0fc830f059e0ef416e8f6905e60c3419d83411e4e03bc08680b9040e1e142bd43bd8ba62012187c081047e0c3c2b685691ed2174416e42cf859e)))) (q (q (ReplayFast.packedGroup 6 0x422a0a4d0ab23be0a24817814909b6141c84d915123ad0526024828f200a42ac0a48f0100721afc1499073051240bc8f48fa11fe207348588fd106ee01a412690c522d147a6149907321560a3c80291df1122448c48c91d709fa13ac8f3d1db214d479687e888ca3c71fc416f51d9a3b242aa8f0c6ef03ba07440eb90731fa240ac7d051df8dc64776144902ea3b30a24149828f200a40bc83986bf0dc647647d08891224624643f98702a3b307347e8914580d20e7c8a2414980860524853828905260a3c81790050dc6477484584f323b1477627e86bf0dc641cc3808919122e2474891914d1f82224484d8fa10a0e3fc48588f37039a0ddc1ee839f1fa105260a4806f0ace42bc36e8043051e40148ee908b0a8a3fac7af833b043a3de28eed1d909c2476e2b1909aa3b3010435f8701123243dc8918f071e06149c15a8feaa3af0a4c1479073200a1fdc35f8702a3ab422c7b680650dc6077483987f7228a0b7c1cf8fa1039a3f427e2c6e31f89474e0ee90728ab3017c8bf45538aa618ac2ac51d18dde01b417c8f26a34b00fc8d250a98e661d7a473c6e109ce3ce44738f0511ea245c85451cf863a473637a910c837f00ac0df811e8e233f2c7a444838b721dcc0b742d580d6120a159c2d50e220aca8e5c4690909472645188c6a38f1a3c8dc516d80ce241c17d916c855f0abc35a51c38c6218e42bd51c1a1c21c1a479c8f31e7145ae782916aa37f18dc3208576a3730bec3a051b58ba612fa830c6e10d7a41828d9c68104350ace05b82b2a2031b0c059803b057e035c8808f0692831b8c6e040fd8dde1224032823b02ca00fc0ff80fd1281469e2968c0e9ff73fec2c651a58b86127a8cac51b0a9d46162a584bea2ef197c40b517580d245a247dc8fb11a945be32d85d6a2d7245c7b94fc59f8a3e7a8aad1510e0d3fce7f98f9ea2a3245c8a6cf0511253fce8618ff2a2971c3448551458d7a1fdc0d248f391e616320c4c18902dd44d635d87ed0e053d2601d8f48a263121420983c6a2071b1c25149538ea2225c3478952a1bf1aec38050a98b1a1c0429390a8a1a31af43a850bb8d0211c410d4dc185ee3702854c6b70975410e3fb8706a0633ce48268706a05717947e1500b8af6146c804c0b901e1401e1b0816ea00708fc015500186ca05ba7ffc68d1e0d3ff628d85509ff723d446d45df873e177a442c6ef1f85189644286249ff30fc41e64ff3922e1c1e383868d0e093fc62e990269fdb077414b4fdf8a3e02fa6decdbb1b7a190a4b2c23b12ca46f441d889a9faf14bc7834fcd905e235a7e5d0e11ee53f1678a8f729f4f3dcc35e803f123243dc2514fa58a4615ea7cfc06523653dd6371826a9ee71af43804f698de613627acc8930943128447c4f498a5e303a79fc8050ed6200a793cb7511253c8e35d87ed0e0d3c7e36784ba9e1f18c431c85769db3148c0154dc182163f241354dbf80ce2ee644986ef05ee2dd64768b2f91c609aa4a2c627128925c687e8010927b1f8c49e4953925a1d024a5c6fb09b12516315857692871bb478743bd92e20ef22bec5070af925060359008927b1b8c7e6493b89de401a06fc23d01bd24d622090ba8ea31b8c3a8492f8dc61c12495c6e72151218602f8860924301b48b74309891e0c2248ac4eb2355244e02d91b2921b017c863490b891e410a484c06d22a117a624485e891e301b48bb400f8472003a41cc809107107ce0f181f2841b0794106421383ca084a409c8071025092611c8248849b08e412641f583c607d20fbc1e303ed07c60f181f0893b121c24e449f890e127a252c487094908460f28210841f079410742678476099a264c489099109ae11d826a84d308ec13448d589ee3b62442c8d5110921e646a8878919b243447848c3919a230a427c8cd109d20ee485883a91ff242c47f48eb921623aa42cc90b10b123be49a88ee90bf24d442f48b5928222d2464c94b119120de4a588369197254c46548b792a622da482c92f127923d649d88f490a32514428482f928620ba34dc9150d35240e489869a8c4b242431248cb92061892464c9050c49103e465840e918f23242074837918e103a008c837002120be4178010907720ec008490780ce44f247cc06d21bd0f3e24883ce918313b489a48bf847a3e9245dc80b1eb1092e362824a912701b479f40f983d203e240ec809103917b624785ec90d708f47a44867891e44c22f8c0790be105be0f5816e8eeb202c3ba42b384820aca102c1e70409097e11e825e8973123c25c44bf891e12fa389c80d0e25206e404881a9033202440c48179012205a26cc49109b10da61218368843707a410d481f9012207a25dc48f097512de24784b68e131bdc8ca45cf8102440a2a0c48f1ee50e1e33490d08613151425d42f1835a00aa136c6f904d90b7e27b838683531bfc3478740810f06a40e8808684db1dac3e941a58dc608ec16f826c810f021c7d3830900c63c9c0358ff310ce1bec0d4807305e215c47ff849109b219f44498fed1ff61fdc36e8dbf035237040d28ff10afa400435d86ff123a24bc45f83dd06f240c20d2cffb09ee3c8a043cffb11263fb47d3830900d63fcc43386fb035201cc24882f109b20e8c80187f70bd6018c79385711ffe1b7433e800b000236fc6e080870a8213dc7ba8ff10afa22ec80086ff0b8a0de448c91290301) (ReplayFast.packedGroup 6 0x52476481631eda016c04881631eda42bc85586dd108a3fdc903912b123e413c8e3870082c7050402688f32136124411e807b016a00ac0b1915b1f423f240a48ec91d0e3a142b1856b2416413c16c8f771f3a07bc335854f232e22fc0b6836b1fa20174048817d21fa212a905c56306561d7a8adc04d047a3f24479909b092242bc85586dd02923b249078f6d016a01ec01581671fa20174905808f1fee247c9098f730e02422c35d915b2161484e0a48ec9009a23cc84d8491047a483c7b6807b016a00ac0b38fd100ba3f24905808f109223d40b488f321363a1c7428563232e429c101858d0a4e3d7a905c04d0242482c908c563214d483e0268fc92422483c827521182923b2402d90af21561b7417d8129011e21247fb88b1123e0cdc7b98701056a422c35d88bf071a42c2907c1491d92016c7e48091240f0524764805b215642bc42290c3050240bc8c2c3011ee93f26479909b215642bc0a48ec91d0e3a14000802d000600cc01a8031200a422c7d086d72412429c903920b230a3db49078281205e0c040858fc91ee9483e85781491d92413c17d810b10ae212404951858dae02d403d913b02d215ac2b791970ba24612906c0df01dd482e0a48ec9025604d47b6904f03f20b647ce52098a0a47ea903d0ab005a05247648033200a00d484580311f42456c85886bb024242bc902c6dd0e02480648f8ff70125456e36b85d3071a12fc072825e91e742bc85586dd02923b24260806111e6048479c8f1d11d600b401a891f2116456c853851511cd23ce0a48ec900c242bc85586dd11e6013c84586bd05b923ce0a48ec900c242bc4798f6d120e23b4475884f123e0244260857922b742ac0a48ec9006600d4018900521163e8436b8545097e174c48a90b091e702d40a48ec900c242bc85586dd240200cc01a8031200a422c7d081f922b63e74293854505b2429c827813511e548060a492011d91480e36e82dca40342bc3738061211d47fe7c98886a3fb014c7f851fb809e0c228fcc0351e39465e2b59196a0971ba482551f78b1a23d442451f38dd224323a2c37723e51d0e3a186930e8947d63658f06a3b71ba4017812323b547ce364824ca3e3138c79c51ef909e02427ebc6cb1fad47b60ca8392a3d71474389490f921e0f728f2d1e50301479e2e191dca3c31ba402f812b23b70c040478f2d04d54766845814909f23b228eac8eb1e71474e2738700a0d7149c79c906b1e0d454e0328a88a28b00e415d8f02a28700fc1ba824c9e1301a41cf91bc951302cc0928dc094870104270824d223a3eb24aec6270bf122f60ca90c08d1f06c40b7460b8b5e450a0a4c0a90291177e331884c8afb010436583e106ea238441f824c87c3170c25143cda2a21c020a4c1d1029106a61ba8891121e0f820a4d0ab117a426c03a85df1eda05248278e871d0a06a437186dd205e42bc0ee90730fee0f344a5867d0ac2429c27e812d0e0e2a2430588010afa422a1e6c8bd2136077483987f709b6141c845860b0e0d06a645e909b1fa2177c7b6806312ba06a481783cd09b6141c8458f730c17246487b8f088353178403a8f6d0292413c17b8a4304d63da444b90c3215e24b448b91b903521a3c305875092bb3f444ae902f03ae3e847e191d29487136c8ea495d815e0f3645e909b00ea0f34780894b05160a1433e9073200a17e42d78a43050a401435f828b20e61fdc021895d0e06422c27e84b90a8a429a45ecfd10bbe3db403185e5228a40bc855828b050a1b842759073200a13243fb86bf117945162f280630292413c17b90ab0dde13ac5ba84c89e1323548ec495d851621943fb9072917b41347d645df879a3c048e987f50bbd218e2f284e50991177e7e885df10c622f489190ab12ba4012431d00510c60e6c85583d1200a01bc0a486bf052e473c85786dd0dfe290e48c912312bb22448ec486387ba0dd48ec45df816a01bc7438e8505220a14839902f215601a43719169073e1fdc44c90c30732245c432908b0dae44ec0b181ab0bca426c28385fd0ad615bc2a0866322a50f367e8895d1eda02bc4318a4305220a14839902f079a42ac2ef84fd23b6429a521c86301820524827900505d600e415d8a471e12422c8e9804903ae0f448028fa102ca0dd45218249072a223436990fd22e216f40c048638292413c09990a7228a422c02481dd03ae41cc7d08165006e218c8ed900506ea092444690fd030216f42e291710da642c28edc285205e47848ed48638092052482782b505760cbc8028285117e40bc855836b0dc61fdc43151458292413c01d8f0923ce0aec8028291050a451483951e783ba075c8398fa10b8647748028285228b40bc8a290aaa3bb1b2c78190f309453c2627884df23cd25764ae91d892cb1074176495d83ba00dc7e881650292413c09280b300c641cc4ae900520e63f44142902f079a42ac1cf86e312c9257601b80c1048a08e415d837505d625747848248829305248ee4f3d9e7a23a28eac50723a947a637191d7a246246484841498292075c7d08293051e42ac83990050dc6224488e91d6829347a485381491eda01940eb8fa1215613ac371909b05260a3c83990051122221c861826b060215848574971807e121c0b28971230547a627e90aaa3bf19f48b051d983ae3e820a4d0ab0292422c8ec84f309c2479a8ecc14923b2)) (q (ReplayFast.packedGroup 6 0x2f9a92ac6af0f5d0c9e36a825e86470c9c20e8322a4a719f40d885f8a4a3044c3a7834906492f9e15182c897a349445f383d717a149461ec83d31825493e0c785d686870d0c0a28324a49b2084634524b8f060dfa924c5b702dd491e26b87b0a48b113487c52438c5217e2920c523017d48fe06082c2915711047d0878310f2254432a4883910622aa91ec26f06410df61ac83d506f948ee36a86d1103d48e6260857e8cab1c6c32a8812a46f116487c523584e200aa919c403053d48c63cb881a9207148c08780be907720ec481522f8e5a1c9435a51d988ae4762916c0e101b200aa911c6330aa9487e3679170a42306542ec51e9917221fa8ecc65f2115473e36984baa32716cc0b75169831a0e4a876c5af0bed42c626a86b4a15701e4015509b81360a7a845c73121f141ce3b687aca07f10741744f1f81aa3c7a817c46b064940161ac88c485970dcc1654f1f89323e8478f85369f533c7c29a4fa18876193c06a817b03ed3c7e47788749e3323344a74ead8bb217540298f1e9d5309bc18f483581a204141978213106a3a9e42f888080d73c64754806d00d63a9a754cf191d5a01a47544f1980ba017c0308fa89e03017c27686ef1d93024478c84c89d0f1b2c8a2403f8b8600fc87684a29d0b016c8c94203809606740f382030c85231e09a80928e0b01dc2b9c1672275058e8a2812f1e550526382816302923b242b98061205d15ce3828163205e42ac37081491d9213bc81f802d006a422c0188fa1005e3c0479c81491d9242ac27786e111d6247c0ec88c7200a1b5c855870502c605247438e8520e644d4858838d04be0b6414e8079016a123c11e802b02d2061490d854b0a7e15cc321503f82923b2485584ef0dc240fc84d51038faa1c1a853c079239d426e0a480911d910c1e35f8033108e211489190c3001e09347ba843b05460c1a463c1491d9242ac463909b09de1b840308033211d413e019812f1e564872463c7050ae2058a006c00d01210c1e371805f1eea46f41ac8463060e22a4463502f8ae2426a7f8c03122fe3c941874fd1842a07223abc5c722051c163ab81d90e093db637187f710c91c16839904f02923b247b6805b1fe2422c01a90a7011e21148618705205e47647e89169215547660e58756a14f3db40a48ec90256429c82787570e0a40bc0b181d9039641cc7e889212421413e7f891d885ff1afc01986e300b6211c42291232186003c12689131eea46f41ac843b05fa0bfc462889f05913fc685592231fe23c043ab8705205e05247648f6d0a0648b490f8121025204ac82790a703f2151407a82b505b2401401991e9001d487e911921ea45b3fc4780875700a63db40a48ec90d6e1afc35d900521620e3412f82d9209e04a404952238e0a40bc0a48ec91eda016c42290c321561b8c489922f237a413c911922d20e548be7fb891f0e0a40bc0a48ec90dc6489628190909fe31d5c0298705205e3db40a48ec921561b8c9128ff121621aec28187eb20d23e5438152258e0a40bc0a48ec921561b8c7b684db20d22114861805b237a48b49129072a45b1c148178757073e072c7e852258e0a40bc0a48ec91eda42ac3719069108a430c4869225209d48ae2b08554a44f00c427c83e08eaf3e840a48ec9244e41cc0188f6d00b61d5c853812b01163fdc48f81491d9242ac2809042a3370dd412447579f42058c3ab904f233642aa914c5010e01489e0a48ec91f421c1481790ab0dc6466c82785030ab248967fb891f0e02488e35f828d2009482e36b920aa3371c1481781491d9200c47b6805b0252466c7cf52219fee022a3b7c76f06d143fe02590fea433013c25c51f9825247e2382c1491d923db4382904f0252016c8559219213613bc9099005050641cc857921f8292024c764521d8d7e451290dc6d700aa12fa90cc1630ac21d9290bcff7242b247c38352138dc213bc01992078d7e471a382d0ab02c63db40a48ec90e0a481c28084ef214e48462b0909aa40f0524764805b0502401401980908e0b058c0a48ec91eda016c382909b240e14042b090a6a40f0a1c83990af9fee247c8214705908a3c140a487051d9123ce357869f0f591c16277901c82c742ac85788f30e0a401435f86dd0e0223cc0b18f0102923b2448f8ff7001a052476481631e0223cc48f8ff720d23db448b90af21561c1480286bf23ca481c853520f8d7e1b748eb9144a0d300bc02d90688e0b48447fb891f108a430c47990af21561b740a48ec9242640bc02f904b209e483c3825213a4223fdc48f88f3215e42ac36e87050fee0a0c839521191e6058c78081491d924844006c00d0125484647981491d92058c780802f215642bc04781310246429c7b69207122e1fc4372520f8fee0a34839520b80aa45c2903cf0511e642bc85586dd0ac63ce484d51e5805e1b7409891c7a0da023a7e4d0e11e0d23ce0a48ec90a0642aa0b1d0ab02923b242818162837f47941264163a15e42ac36e81491d9223cc84d8163200a1afc7e4805f00b640bc7b681bf050e413c380891f1fee024c09a9210837f05240b19073053e05247648fc900b63db405a805f205e08fc02e8fd100b242ac0b190050d7e23cc84d8491215e1b740a1830d0b9e06fc027804b21163e847b9911d22853f268558163200a1afc7e490af0dba052484c8ec8a2b7149c78341639f92) (q (ReplayFast.packedGroup 6 0x256e17d814f1a9d1ac620b842905da18bc32081ed03d6034c89d8557253208f401580ad048a1ab420f909906423e4c4dc40d38d5a105c21482ed03d6107c0f686b112b6268494c9003064a0c8411f802b091e034c94889b52502344a4dac1e71306033c0a7895e81a726840f389831a32371406780d31369400e4d0929903d607b40f489ab13723e4c73e8dc505f20bec01c8de11a9e08fc08f802b024226d27c9c9ab253219040f5863703da14c48ea8f931cca15d417c8491200637628eac64103d618dc0f68997047e00ac248857e9f2707b40f489bd8b3e047a4dcc9ab03d607b40f48d191a360be417d8cf319ca08fc08f802b091e167c94849a193424a2c68c495b8d621ab420b842905da19040f5841f0c5e07b42aa8557091e00ac11f832112b6265c4d589a11f2634624d0c2bb057e37124cbc99705f60bdc6f249978c8218dc317863d1a660be4893495b83da07a44ad46b18d5a105c21482ed0c8207ac20f862f03da07a47028cf71c1236cc35882c10aaa155c247802b047e0c846e589ab060234dc4adc595023d1ab620b842905da19040f5862f03da1ab47028cf7015a36cc16086b10aaa155c247802b047e1a946e5922b049637e444386ef00da430c13581e91342159c2ca8d37020a256a358cdb3058207ac0f692990a6214cc6fe8df5091e00ac11f86a50976142c14c40ad99ee381420b842905da19040f581e70c5e07b411e913b0056155c6fa84910a661b0c01d8df91372265c06689730d6227d478380ad11c232f4427928e8d63138470046ad882e10a4176864103d6107c31781ed137a4754356831f0d6208f489d802b0aae124494e8cf319ca3414685806517721384689529d857e4a744d546b1883e105c21482ed137a1ab418f91d50c8207ac31781ed1f260afc35889ab0056123c2ab929da53214cc93ccdd105ee34fa7c9ccf319ca33c417b82bd13551ac620b842905da475415f86b10b26079c15f89812532033c2cf895a8d63105c21482ed23aa1ab44de86a50c8218dc31785550aee4a6491592908d5b475420b842905da26f4320862f0ace15542b8856703d607b435682bf25324a44298848f22763764723802b010e1bbc03686a5049612ec44384db1f251ab62b381eb03da07a494e8cf1057a4a64948848f00561acc35286ad0d6212ec3a79279015a047a94ec5711a16159c68781eb03da07a411e913b0056341494884dd13ea1d3c08f80ad0a214a6e796808ea53307ac0f689b7137200aa948d2910a6214b468252919a1e14cc71751d5882e10a417689bd03d607b46f091d5005608f435292911c6e48ac72786ef1a3208f46e282bb03ce260401c86a5253226dc25d80cf09b6256c78e80ad19a94a6668c823d1b8a0aec320862f0aaa16542b3895b024a353a915c6410c5e4a5c91584baa52f141c14c5291882e10a41768de1047a371468c82bb0c8218bc24b8e870aae221c4db90c30a5e398c94885611c9d4a46377806d2521475620b842905da26f46f08d190c8218bc24784910aae38dc727803b0dde01b48ea8dc505761b2c4dc8f030a5e221c73190c32523431c2b38d4ea3ab1a8c12f8e6d1bc21244727806d0dde123c71b84e10d7a4a448ea806d0dde07b40f4889b123e3e7c13591d31a9e0bcc731814b8296047a948c48f1c6e124472784e11bc201b401d8cd5053a04bc1c18385011e35e4740884721ee1d5a4dec64103d618bc0f6823f0056123c2488557137a346471b8e4f00764a446e2828519aa39b4097929589f64a4e3708f1ca523123c71b803b03ce0aec4dc8983019e26d6736895f0922393c2478e3709c2003c4da888f015a3fdc66a928f80c2023a4dec62f0c82123c2ab849121320af436289b9137a341468580411a261b84270928da3ae003a4dec1e7057a260c24780390a6614c40678e2f1c660af44af8491091e38ac36286e1001e222c89185ab116224644de8339104e1bfa84cc491091e079c84c82bf1372260c2998531019e38bc6dc8e2b12be0a146628e3309de16a44da50999a0a342c67886c3050a3294689803509f601843709098a503105c21482ed1a3233dc68d875f25024a2668d8d190d72105c21482ed19ee07ac20f81ed19e60c8417c89ab057a33c411e913b005634142488d0b00da13843a849ab83d607b44d589a900554a0636e86b903d607b411f802b091e12446828d0b09c21c0448b8f0525124a04945c2bd19e14a260f681eb2276341436e823f250e00ac2488d0b09c20a1489b8ca4a50f07b40f5913b1a0a00b40238ca509f61c0448f8ff7250b0244742806119ca4a0e2b18d0aa503124468584e10b3226d241cc66508a620e279ec5e31e7a427293fc0d503e949f613783ed053949ee0ca83f703bd49e614c823d0056096435a52778e461cac35a5275892a12442fb52738d9e1b342ea52718cfe1f0c0e385f8a4df1164336925921f21e1c933526d83820714015526b871a0c9a934c2ad0649499e39487210d6949963c787a10d69498e354869d0f5947f632692608c67146c074854e880f134428640e98da647f48b880e904090b3631c86330bf10b1e1668407058d496e1a2925a84ff19f413f857ea2c3164c8b05261888203340fa525f8cea2caa92ec6670f2a496292dc26f0645496622c881aa46f19b491b523381520d549195257831a0e525f3c435065a) (ReplayFast.packedGroup 6 0x268488085611992034c29989310d8a092c891891919a21b84275870081a722cc00480ad082e10a417689a12202034c2b08cc9057e00b480189310496222c42989b50166049406b50038c8218bc24b84df0aae2db2069c0ad001222cc4d091010c8218bc80184970a66155c069500389b624c466286c50a0a334466486e11493475c12540d389b602b400488b3082e10a417689a122020afc2b38cab024a034c8018a48a2030afc20b842905da190431b862f0aaa3334298868b0d0a2df2801c1e71566105c2128931198a09140298caf095e2de40bd8b4f04660e3c1fd8b7d0c1e2dfa4dac567195526860168ca50092011c68289a119e226d46894b478bae170c5bc49b58d86003c447912311be24648d38d0f0ac2342c27086e10e0122ce00489b51166342c056802d03d607b42b08d0f026a2d1c89d8d0525221b0c27a8ffb1e0d2d1e4da88b31a160024056802d19e21b14880888f1fee15c480148b3936a00240568b4719ca13b4016812900c2023c42390f7224622cc67886c5220122ce0f581ed227601444594b47805a2d1c7c98d12a20326847818cf0968f04d42b38d0e936b0024056802d025e1d944da8b471f26159c6a54f9380c21ae427786e1238d2d1e030812f005a2d1c7c98e3300aa370c836c24b2442223a7c9c12f09c6034a5a3c6b909de1b848369068936b00b42b08e4b136a211c2b38e851a8526d635c864103d618dc317863d03da43dc891824b1b7a44ec71589238a6613ec78347419e5a41a2356c88f1fee0032083d1211e0d034e2999100801310a406982f3015a00b420b82ed0012041c3568931057a1b147818887111644ac493874119b2012471d474192621b1415e82f30852107c38587410e3e1b9c49180492522443c71549238852107c6528cc90266443c66646ad882e10a417682f3020e107c19286ad136a1c2c0518ca5026646246668923221e44ac89f8cc8936b33640238dc68d5b1b0c01682bd1e06221c445912b124e1ab436184970e161d048c4871f0dce4a0c9484107805a041c4da8ca50092011c68289a119e21b0c19b8f03115f448c45749b5857e0cdc4578925224646241258931926201540248cb6926333140238db8820f19043178d1b19b20afc02485571c7614cc35840098852107c069832505e602b401680091342041c3628f03110e222c89588b1066e10a420f82f3026a04bc6878d1b221e1c2c3a086e71a150026214841f01a60c9417980ad03d607b489d8009026a04bc6878d1b136a443c3858d0b0dce01843a08f3911d624c2004c05103da07ac89d82f3005a00245a391a1136b341427189b4968f07b40f5913b168e023a004c1ed03d644ec0048093168f211c42490f711620cdc15f88b39a0a339c36192268013018400489b5116638ec72984f5137b158c73249b59a0a342c27a85631a1d22ce15f8337115e2494428918901ae38ac2b19290820f00b432086370c5e18f44d08cf1025e0cdc45788b310a23fdc045800900c2035c6de85310ac6021a069c0ad082e10a417680d31342041c5a38f93137a32dc09791d5136a36c28eac0d3168e26f47c98cb7025e105c21482ed015a041c4d0802d23aa44340168cb7025e0a7c6e183b51b0e017404586dd0d721c2c32086370c5e18f442388491fee2494458891f0e3e26e438085311a6213bc04385631b79475636d86fb1b76370c03086b909de471a84ccf95011d26f63628f93168e105c21482ed015a034c083870b134207b40f4824b1116249c458871f137214c484c8ccd137a32aa84ccf93082e10a417680ad01a6041c38589a10d8a092c44589270e3e14c445889b9111e04bc19b82f9213204bc4d080ad005a190431b91d50aea173c91284db241e397a912cff7129606f4045805d1b35475620b842905da167c529509983da07a469989bd1bb13e4e5a3841708520bb405680d3020e26846528cf10d8a00b4781912312323e4c68950039d0a33927c9c6dd24492d1e05180ac829707b40f4814a93730bec09283368d63027c52441079342371c3628d1b005a092c445888f10a63fdc46f81070092336409789b91cca14c435849b98c8218dc317863d1d0a022c89380610ac6394a358c0d70012022a083cd1b005a190431781e90aae38ec2998b4716223c1c08386ad81463362083c6410c6e18bc31e812f09c613d406b8e531cca041c2b1912681a702b420b842905da19040f581e70c5e18f40f6913b00a2155c0698e3b1a3635f429982bf156609545a7817b0bae2de2069c62f0c8207b40f5913b0aae02b420b842905da014402381ed03d644ec016825501a61ab43588cc4936b0be4374805f12530cdc456826a8d6307b40f5913b1c661b7428191a31f2a0032356c2bf03ce14cc361918915662d3c49488df1e0e12940bd8caf09f635d2069c04703da07ac89d802d1a0a32943618d1309f61b7494391a31a1e246487b91a6815b105c21482ed0c8207ac31781ed0d5a034c11e8245227602b401585570d6226d415f90992512344a4dac4910c5e19042ab842903ce107c68c8e7d1c6e393c4da83211bc20be44e480d5130d26d6373803b050a3354736812f09c601844adc08f1f2a3dca358c41708520bb406981ed03d608f4015862f0c8244ec2ab80ad0d5a079c20f929913061ac468c8e7d1c6e033c297895f1cc6256c4d5814f0649))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc0f68d1319a2397c725802f234213a424480611092023415d8dc3047a44ec2a885111c662b8c4f789f5018e00ac0288d75224a43dc0ff8175093d02366898cd11cbe392c8d0884900c213a4017864103d6079c31781ed02c6370c11e913b0aa214447198ae316da27d4015805104b635d45f2817b011a3c9424f416380c213a4017816290930184274802f03d607b42978e332276370c0b1d12d02c50ed642b89b5007e07ac0f68491244208fc015802d1a26334472f91a123ee44ec0298dc31aea0aec27f8e8b108e212489188b123360cdc70e82f30b9e0e6c1da83b71b3e39e42f38868a3ef00fc4da885719a2488471981ed03d6124411f802b005a344c72f852f09ea46848fb52898f0e1dd28fbd1f71d154a1e0de81dea50b023c796904aa443215c4da803f03d607b46898cd11cbe37749108e3322760a62910d2851ce2017c097802f0a5e13d40478847108a43dc8618f070d1a2434910528580be04bc01781eb03da0be48258897113622c47fb8337011e0aec27a8dc3227638ca941c5631a95489614f83ed0b9d215e01f89b519a24a0c91285631a26352c0598e7105f6016c097802f0216215c4248e84a50726d472589b519a2489473886e7007e344c097802f09da3c72940c02f006a341293ac6410c6e15fa915d0c504d548963a98008a44315c46a54f1b80a249aa52bc0611e3623024dac00914ae1d4c4da5213a42613ec2808e2ea42733342798cc494af295c4dac9b50a0613f46664a57936a140c52b89b5007e329466c8cb70576487444588b1137232ac2b184eb1991295e4da803f085207ac20f81ed2276140c6528cd9198a1384664856319560c9409282fb03da07ac11e84910056079c2cf8593145a295c128920f81aa29028eace2b231236e28e3d2931c55468609a812f1a1d46260309212a27f190431b8574a12301b43a849b5807e07ac0f689b521223294662913b196e48748918919221f1fc438350918fe242448878d04a24315847155091807e07ac0f6913b221e33c40198707123e3fdc848510fa42e0036017800ca1234a14745c093001a04d468749b5807e1fc44da4e879d0e1bd43788dec9d0f3a2c37c8de4969f018426449b58d7a07ac0f38b4f0e060b7c48c891f21ee448c7fb89b5194a32bc01d8e870946411465b85bd19ba0144801c38d03392d3e5a789190e0d2d3e37186e103d607b487b912311aa1c1c48f8ff7136a32946648cb9195e3a1c11f8cb700a2124401549b5806a024c0068135250a343a1e1c70d1e6100fe0048cf71c0226d46f887f7007e32f40178503001a211c7fb90f72246247c1e1848f092237d46fc88b38dc221921e1c7f7116637d435e90451eda21945248e0d1b961b6c36e8e110d9a1dac11f83c31c1122ce0f581ed227622cc6d9802b0d7e08fc38186e31b9500fe4da803f168f08f411f8296807f38044da8df100122d1c5a787f703d607b4015848f092237d46fc86bd03ae07446b18d8d0bca00fa5a7c049008e01146fa8db30afa358a5a3c4f7200642424dacb471c0200244da909103a636340f581ed03ba2d3c015848f092237e428989f78bca27da5a7c23d047e0a625a3c9b503a607ac31b81ed24ea00ac559c23d047e077414c49b59c0233dc00486370c7a00b44988b4f1b962acc7088b470bf226d426d84eb129637e24dac931136a29225a3ce1103aa32f4281800d1f2a2922559c931005a0a2c37c8cbd0a062d1c6fa8ab303a63632880c147023d424626d84f709fa37d46fe906d8d9e214a5a7cb4f0a0613dc65e9003809237d25a7c6e3126233dc84889b5805a246448f90f71fee26d40068cbc968f0a0c0068db3108e43dc89190450946093470685bd06d61b343fc87d0956701742818931005a01540298db31ac645fc4238ff72246247c126837b1c1a292470887f90ed60edc3e54a498dbe1f8438149b5809201146fa88d51ac524c635e86bf1bea01546d948b380aa014c6d988911ac5214e2a184ba8d5b056c4b642c18f2a206a125c3f1090902b6353873a801302b40048e0519ee0b046fa8049197a01546d9802d049613b427f8df91bfa158c69b805b024641b2125c049197a01546d9802d0d5a092a160c00919ee3814056802d0d86214c1608db3008e014465e8d6309f2489c470884f0019214e3178641092e155c0048cf71c0a14cc056841708520bb442980511ac6125c317863d168d214e3178641092e155c0048cf71c0a14cc056802d082e10a41768853197a36cc29986c30496223c46f84f91e0d214e6d980451ac6214c1ba81dd1be1214e20b842510a51ac631b857681a7158c6a74009801202b406980a319a9034e00480ad01a638dc68c802d025e39b427d88b3252a393c2b88e7d0dba1c4435848b3801202b40698e37005a34644598dc500a239b427d8d791a9e016c7f848b39d0e223c7fb800d1d0a138c27a88b281a7346401680550092371466a80d31261268602e808a9263003474284ed09fe22ce6a78e4f0d63158c73140d39a32211c891921d1cd90026056841708520bb400488b301a6029c31e862f009201142eb86410aae011c4d082bf0d6214cc5b68b791262400c2788d6d0ac235c2498c1e71566105c212817b10a72d3c0ee838e8d63012415f893110a638bc94881330d61214e2b08e2b1c661b1437084eb1491034e05680091166) (ReplayFast.packedGroup 6 0xbe41da428b995601e465e8cd1053a32ac03c8cb900b201ec66486ef04d6225c458828b19aa2254891921d196e1b4400982bf05cf0ad41fb825e857f32ac03c8cb900b201ec66486ef1251052e01f814b199232f40408cb9194a02cc062805912823342145c2bf066d052e26080fb0c8218dc2bb803f029632e403e8cb30bca18dc31e84c10bee329465e80c50852105c14582fb19b21d4c1768cd5057e167c525428b807e052c65c807d196618dc31e84c10bee03ec214841f05160c943a985e5194a32f40628429082e0bb466a82bf149616a466884eb16e10a2e01f807d1966179431b863d098217dc0628a5919a213ac2cd8bb4829700fc65e86ef194a02cc06280591b8103160a5828b018a04940948ca4818b0a2c01f80c5194a339403d807900ee342c6798ced05ce33fc276892085cf02340bfc03103b2339a062c28b029604bc655814b025e0a2c01f807b199201e465c86ef0476122403b8cb30266333402c80130852105c0f386370c7a17942fb82e703b232bc0b280370d5a225444d912903fe23ac06180c5099205fc55b84db09be16f4176921f19891ab682583b58ace3362173c14b025e0a2c65985e519721bbc0998ccd007e0164214841703ce107c2128cc1078e0e7c4788ad31136033406788eb16b2306426482ed09be150c662428b829600fc038807300ea01bc14582e70bca07740eb83b5024a34ec69988851a510ed667f8cf3110a339a173cd0b024a350a145cced024a34b20a5c03f085218dc20f863d19ee052c69b8123197a01c403980751b1a0c7c6fc85f70bca07746e58d8d083e10940f48df1078e0e7c59081051745052e037807b00f201dc65e8df91b963634050c02f011b1794780403f811a02bc01f8593014100fe04680a3007d051e0a584f7028d052e71584eb1c65051e26f8e4a807f25cc0f681eb10b200ac2488009011a0284429803f082e107c173875302960a2c14284850d5a051c1da82bb1b8636dc270884988f6277a356c1e713064a64067815b12bd052e21481e7083e0c840a58997130e26ac06a89c885cf25cc0f681eb10b200ac2488009011a0284429803f0c8210a420b8637083e0ad4173828513721ab47158dd10dc201b442488531ba2159c5448d3e937312446ee8e4b0dde01b44dc85671512352a4dcc4910c8210a431b841f10911ab62488429083e1ab4190814b132e27142708dd51a86394c7cf88ad13711ab624885670d5a13846ea8d43138f1b8c8a9499380ca3702356c1eb03ce07b44c989f5019e1ab24b9c1ed03d621640158491001202340508d0b10a634143a98d1b0dce344c27086bd0e02245c78282d503a233b242cc009011a0284429803f0852105c0f3841f047a08fc17387530642052c4cb89ab138626144e3814701aa13dc68948538d9e0124285885290930c840a5857e8143212472f808d014208fc5b688491c5e1af4687803f03d607b41428087228a448c48c80a30056124472384e10dc23dca424c08d014208fc5b6803f03d607b4424828510b21244051802a90b321647198dc31c9614bc01d82bb0d963c0c26e90f31e0d216632086370c5e18f442c89731e921c4447086e1107e48746de49739c5636e4370921d0d7e475a42cc4e709e638aa42bc4910aed212604680a1047e2db4682828b050a344c67f8cf10146010435e84f303d6079c0f6802b0922342c37091d3123243dc89184a3049a22442de836b033a339a274c4910ae9051e4b98d0481430234214841f03da07a40508147064244020a3c0a103da07a442480a1028e02321dac6410c6e18bc31e8d0b057636f2050c4170852215c17383b5011a00fc54180a1018e0aec085921d111e237c2748f4924f113a64df8b6c8217352c17b8ddc818f36c417b8d3081430ed401f8a830266107c214831f082e215c17381e7014226a44c282bb018e36c469880650216216444d80a79b623e7c6e140a1876a00fc5418133083e10a418f89ef082e215c173808d0c8207ac31781ed16da154405384e90056028415d8db909e6370a050c0a114812db60f581ed091e012401540a7876a00fc5418133085227bc20b885705ce023432081eb03ce18bc0f6855109d200ac0538ae38142291a541c9ef076a023401f81eb03da342c6798ce509222b8c01580491a0a2a0c7e28d1295c702341da841f08520c7c01f8cf319ca04b417b80a912c12a0e68284f31a2527be3208637098215dc260808d13de44fa523ca831462035452349ef83da07a40a3884892e70aec6dc4857811a19040f5863703da08f4023802b092215dc04681ed03d608f4023802b0922190431b81e9028e215a274c491011a00fc6858e2b026614bc4b9814709223754214841f063e350c17b89c8876b02340f581ed076a391c24884e9136b08f4023802a89d313a46ec8d0f011a00fc2148417083e0b9c04382bb028e0c7c6a382f7014226aa274c3b51c8e343c01f88691a8e049427448698852107c0f681e9023e15c419043b59a1e00fc320863703da07a426083b5024204946a38857823e1d3c2ba43b5876a130404686410c6e051c2bb43b583da07a41da84e910931d3c08f44e99bb2343c046803f085207ac20b841f03da0c7c6a382f712c62584015804705ce021c15d8a40876b130489f4163811e211c87b912d1e0d023601f8857136a0ed432081eb03ce)) (q (ReplayFast.packedGroup 6 0x7a426e431383da07ac89d8e6d00923354214830f082e0bbc18380091a32079c0f483131c9e1b842778061148e048c6a784dd823e0bcc1868f3916ea3782189c04919aa10a4187841703da07ac89d82ef060e3464736814d1cc6079c2b18d4f0246140c5234307860e0c3e0a68e6302ae39b40a68e6312b638dc1898e4f0ac239f426e802d0086012c66a8d7909f60c3c36e814d1cc6256c7e58e3689bb39b40a68e630626393c2b08e7d0dba12444ad8e370d7a07ac0f381ed01de1d140158563056a378411e8d4f1b8a0194180804109b90c4e736814d1cc6256c71b86bd03ce07b4358895f0626149c4b980ef056a0b646e2804123ea238441f8f0292e7257c0a68e6312b638dc35e802d00863c1c66a88e100c247ba189c6e1029a398c4ad8e370d7a079c0f680f101ea00b4021804d056a33546e280611e060c4c443495b809e256a4afc14d1cc613bc2708cd51c6e010c4adc5451eb91ac6736814d1cc622742a28e3709c20534731889d0a8a38dc29384c11cda10a420b81e70c6e18f40f686b119aa010c07781d105d2368c2fb89f712811ac635e86e1006a1ac4783489d8852105c0f381ed01e203d402682e88d63018446b83139e0a47c2183c009050f05340af8e6282a713b466a414d8c8218dc2c083130aee053427e8e6c829b07b40f5814d1a32054c027848f0d6201d401585070626353c14385810852105c0f489a302a20c1c4b682e9020a0cec4e146b199aa13fc0a9848f029a346402786b10e8a378466a83131a9e016c09582871b8a00cc65081e1011e0bfc736474583d607b411f808100551ac618986370c8216042bb4153850e371471b86cb0082160431786410a9e0c4c6a7814d1a32079c0f686b10242054c66a84f500b6023c34b8847056a43dc07b804b244e35e20a9c429082e079c0f6804302a60ba407b46b18b0218bc320854f1c6e0c4c6a782871b8a053468c83071eba0ad40218cd5025613d402d86978d9601047958f0286271a5c18944dda4563c0a189c14d1a32137470281430b020c4c03c8de11c9e160426e8e05029a34640a1831300de33541438dc5006601dc0468da28627190431b81ed03d2047c18985748d2f053468c858109ba38140a1830703da07a403d833f023d1376143814d1a321604214841706560ba40a083078c82079c31781ed01ea03bc027854e850f053468c85810c8207ac31781ed047a01341438de1060e137489d802b1c6e153c2488f5d1c9e048434b813f19aa00d488c4697829a34640f6804d0b0219040f584dd047a00ac24886b089bb13742c086410c6e15dc0a68d19009a079c0f686971c0a050c16c80ee8d2f01bc66a82871bc213747278307026a428226ec059060e0a1c6f0814d1a3201342c0864103ce18bc0f6807500f633546a7812b09ba38dc2a7803501ee0ad416c8e0505ee467c04744dd80fe01ec03a8cd500b2353c0958da3060e0a1c6f0814d1a32013473686e31e5e38841468e0505ee244c44b889b11623fdc19b808f056a00c445f83831af10c1e44e830700ea13947274307829a3464026823d03d607b489d802b092238dc26e8e4e850f16043208637050e01e43a24287829a3464026823d0b0219040f5863703da00ac2488577029a34640f6804d0b0218bc32081eb2276153c0a08f5c829b03041438d4f029a256c1838de100f20a0400443079cda1a5c66a8131005e017c047884721ee05341438d4f0b02190431780c10aaa07ac0f68f491c6e44ec2a0807b0a29053634b8cd5005e04c41438ca103c2371473685010d7e05346f0805f23ca023c8278306829b0a1c6a780c103da07a403c8009061a05324adc697113b13fc66a471180be023a34bc2871a9e1604320862f0182155431b806f113a0024189830d1cfa37842ba86971c6e39b437484f389e61c424a0c1eb03da26d2143c28719aa03ec2c086410c5e03042aa842903d6105c31b81ed0aee124403a86971c6e14bc4af894112b600ac02382ee92bf1604320862f018215541438cd50c6e03ec2bb86971c6e14bc09384db1cda3fec7a4495b8b02190431780c10aaa0a1c66a863701f615dc34b8e370a5e01d4248812703d6079c0f68941005639b42798ae2928327c42798e6c8d2f01d40248b6d0a0e1a9425d428781f6160432080c10c6e1a5c143803f0e8b02042bb4287850e388434b802f03d6079c27f828120d2371473688470d7e43dc891824d1fae1d14448836b1c6e3a046bc80530ba60672143c2870d2f13fc8348f2d0166049c02d8de10d2e368c0179069108a042417b8e0512823f547364941805e0e7c7108e6d051a24a46e246979bc2016c27f9069108a250486191bd07361a5a4a0c6e31cd91a5e4228f0500b607ac0f488931c9e01fc0e485f3029202540e98e20821308ec8c590c304d6099c0848697034220ba494c5010dc6481a44ec1ed03d201bc44e80089243484c4ad8e2e915f2a6c442ca81104e2a7a42cce531b4e02346f246ad9c0213bc6fc43cda16a28d21dac3b5079a048c0938ccc879b32940958d0e876b32ac67281311a8d0afe457833685170be48c3904a829700fc0a58cab00f6332403c8cb90dde01dc6598ca5197a03140108cd105160be466c82bf199a139c484871119c2331437883b50e1a242c66e86bb07990ed63b282bf807e052c6558079197232f40628ca50516) (q (ReplayFast.packedGroup 6 0xfa01bc5471eb9002601b814d1cc6002466a85091c9e39b437080391c6e01bc6e286cb09b6022446b90f71e0a246416a8fad1b461fdc0ea8e20811300dc0a68e63001233542848e4f1cda00e471b806f1b8a1b2c02084db03d6079c25183e10b7a35e4022819d03b60dac71087f71485002601b8085011200e471b806f1b8a010401b84db0132024404c80d31af201bc6e2814d1cc600dc73680391c6e1b2c0208239090e136c650842d0c8207ac0f081e70c6e18f40f4884721ee448c2518f07049a003c2de864f0b7e0dac21d819d0406004c68c80090572034429480d5019207fc1ad85631a9e0a1c51580fd0396368a07ec209041621b204cc14d0132398a069c14d1cc600dc73680391c6e136c7f8809980b6034a037c0391c6e00dc26d806f008e014466a8d791cda235404c80a191c2213c049409980de011c66a8013009a002468c80391c6e0484091830d1a9d022601c851280df01bc73640838fca3cf2037c03700de02bc66a406f807238dc35e823d006e136c0f581e703da00d40378e4f092200ac02c8ff11af2024442390f7094643ac2de90031d0101be01c8085006e13042894039829a398c01c8d1902ae256a01cc14d1cc600dc2858cd5005e141472780611cda1b8426d908e806f00e405080371a9e01ec037815280e31b241bd81be806f028401c80371b4601c403f8152806f03f471b8039002605347318083006e3354019802f1b8a346436b8308806f00e404c808304b6028407e8e37029a398c090808912b6335468c8037061d020e05080fd1c6e00e40a68e63010604844ad8d190246335403a8e4f09d639b2041c0390136053473180fd1c6e057c4ad8d190166067c07d81751bc200e402c8cd501060c1c42281a302110c1e01c80590115057e0ba8de101fa38dc01c805900260534731809919aa0c1c68c80b302be3814244c2f7084b04248cc43078612056436b829884b700e403a81751c9e067c6f08637083e109431e81dd0bee38841e385e5073e29c20d1c30104b505d60508039010201cc0a9c1531c9d028601c814d1cc610a420b81e902ea33540508079010201f46a78e4f1b460c1c090815f02ae38141768d19005e41a40598847108a3c1413881a3162e2c3c1968231164d068e2448059034607fc34c8f1c8347068c2624307807202840408e4f091201f46d180791a9e05d466a80fd1c6e01640a68e6303d2256c68c802f024641a40598a3b12d6211c13a81ff034229b2050c17519aa03f471b8039029a398c6f083071a9e053c03d807712b6393c6d180a11a310c1e6f0817519aa03f471b8039029a398c1838da300fe393c37784dd12b6346401781231e3913760a68e6302be055c7028d190e822432183c0fb1bc205d466a803900b20534731819f01060c1c090815f02ae381468c82f7065300bc83480b306270424422430782ea335407e8e37007201640a68e6312b634648ed825b8ac239f20bac1e9007201640a68e630c6e18f4037807300ea01c40ad8d4f1bc2393c6d185f70dde179416a8b2d150e23b40828b2e81fb00e412d80811c9e0c1c01c825b0102393c03c8d4f02ea03f4702807323f2335212dc0fd02ea00e412d8cd5006a0ca47028de119aa0c4c727432981fa38146f0825b19aa00d40ba803900b205347318429083e01ec03f8d4f063e368c17b8129011e29544228157021202cc68c431380b21bbc0468da300ee353c094929b1219096e6f080fd1c0a05d401c84290c6e107c31e806f00ea01c46a7831f1c9e368c2fb82f70bca2ed207ec1750072053473186370c7a057c12d8cd500de01cc03a80711a9e37847278da30bee1bbc2f282d5150e239407e830f83ae35e212dc03904b6378401a817500b202444228f05007201f46d180811c9e0b54183c6e11cd9096e01a81750072016412d8e2101223fdc48f8f6d1cd9096e146817500723714365803500b2004c0f581e70122211c87b912309460f8412685bd1af20dac0ce417582ea13e466a4175807201d426f8e4e807339b401c8e3709ee0c3c68c8e6d00120c1c01c8e3702ea0c346a780b30d7a00ec243862f0c82155c214841703ce0c4c66a8123148e28c44b582ef00a2096c6bc8a6302f605cc251805b1f990c4e0ba80391c6e18bc320830f0aae3464214841703ce18f402280470bae35e417785c315ca316c06a8b6e861b053473181ed03d20c320bac0391c6e0c1c18780091cda053473181ed03d205d4186c563023e393c18686e109c2378403684dc82eb00e471b8307061e3464736814d1cc610a40f5841703da353c0ba84e109f6393c66a84910ac200ac4a082ef062505d601c8e37060e0c3c0048d1903d607b44b6812319aa077414781d71c4237142be8d7880730c1c1878d191cda0534731842903d6105c0f381ed091e44ec1778039005605d418985611c9e13ac4b68991019a26ca189cd4f047e378421481e7083e39f4194830112c2261406689a882eb0c3c0048307007239b40f681eb091e00ac11f8de10dc6053473185631c9e01b427584dc80730c3c68c81ed03d644ec6e283071cda053473181e70092014c66a8d79062612d43588e4f0ac6353c281805b024602cc01c823920d225bc0ba46b19cda0c3c68c803904720c1c00481e709121b84277806109ba353c059812320d205d65188a85108e05d40ff44dd83da) (ReplayFast.packedGroup 6 0x79c0f680f705ca082c6dc406f810a00240f381ed01fa06fc07b82e51b72357436784bf0ba601bc6e480a71e2a2452070c0850012079c0f680e1050e0ae409080f1006e03bc0a882b505ca2384085800485730a1c070929305710546293815101f90ae600481e703da391c2a38037028a03dc6a182b505ca016c6dd808f1112003a143c0e1026a0ae4423808f00b2018402d82870282350a15cc135001219040f386370c5e18f40f690f722460ae48e38c0f0a4e03dc15a82e5001e4a4c6de42b98b020214004820b8a2a23f2070c0090026013c02680e10416149c07182b921ee054471580fd1b7204d48c440e1809a004c04286410c6e18bc31e82b501c20ae4891800f1b7a4a4c09481351a62159c00242b9850e211c472808f025204d480e8d430ace391a143c1ed03d2018402f805b1baa350c18e811e84170134025804f03ce03d4090820b04b7211c049420ba3aa43dc94988d51ad9042600481e703da37e403086e10212043404788471fee43dc891891f03b6082407b89310e01082629385470a9a37f46078df483b7002415a82e5001e36ca086c1e703da0432084c0610012079c0f68121021200b401a80f10a9a37d2084c1210012079c0f6810901e200dc07785270a9a37f415a82e51bea303c6d988e1021720fc007410982421b840f3804d1b66042c0278df512621b848354003813200240018121021237e4704806103b6190431b80370ae9076e4989202821703d415a81da8213048400481e7026a042403086e1021639942a3803701ea00b402682b51b8e076e8ff800e82171b8400481e7021603f47ae80f5005a013c02682b51b721afc946410b8dc2018482e91ae821300240f38e531c8e151c01b895b01ea00b40268e2b056a36ec8d7911d001d000e04c810b047e042400192931ca61b740ed81ffa40246ba0edc00903d607b4715848f009e00ac0a98059240d06fe07e81e703da05fc07880f7028a0b9404340fd8a8e15347174003847e00240f581ed000200b40018035006600c40d1815322da05fc03c802b091e47546b482e524d603f471f41538c82079c31b862f0c7a07b46de81531c55068e0f381ed1c76054c6e3417f83ce07b469f81531a61042604c800903ce07b4084810d805a05fa085c0990012079c0f6810b0dc604346fc815f1e3a05fe01a80331bea36cc0a9c54d05ca03da086c10b0dc602640868e5302a6057e0168f1c82a70434651805f018200240f081e703da44fc2a3803701ee05141728d511b8e00cc17f808e821b1b8c02f82f912a6412a085c099010a00246ea8de500c246246d886d105ca013414e825f070a37a407ec6bb2405026601f80c500b2026407e807900ee054c085815f021a33cc6ea8d89005e1b840478175908a055e78282d4821b00fc07e807902a60264085815f00ee016406286e302ea4a04017803119ee342c67681571a36339c8488f2f0d7633fc0868d1e82eb1b8c01f8059018a023c42290c31eea05d417c8f1d1bf105d601f807900ee21620afc03f00b203147008d131bba39c4017928482a70024386803f01fa01dc03c809900b203140af8153007e03f403c80210046021400486b50da20a620afc0090ea61bc40af8e4b1a1637546cb8e471cb600bc280929b2031057e0ab802f02be13b46ee8d9f121239e20afc4ef011e21147fb8f05123e1c1c0af8d891b36250c6d6415f8db60b520abcd1319da33cc69284ef1211054e0048753007e03f403b807901320164062815702a600bc6898ced19e613bc3708f2f02fe33fa0a9c0c5007e016404c80fd00f201dc004875302ae054c27691191bb9055e7258d0b1baa365c723802f0a02023c4228ff72186247c80c87071cb61f9c3b58e5682a71b8427780c51e39054635e8f06829b452c73a410b89da140c72540fd813203f493a41098d5a37e47008e090dba3c7207ec099237e03263a98008813300fc042808101320a62059c50520d9026601f807b010201fc02c80c5010a002414e80990ac2034c0598e091bea372c69b8e0119ee13ec8ed40b3816603246a88d4b1a66434469f40c9819221147fb90c3123e035c48991f31ce1035e6ee8de5235e3742069c505011102ce00484db01124a0405980d309f637446c9891311363fdc4d040d381664a046898d9f1bba042c06b40b39a9613ec69f4099810a00fc040829d00f601fc02c80c50132034c0598d4b0a02351a059c0fd0a02366c6878dd9005e02cc24440fd9a26367c6ee810b005e035e059842481a701ec03f808100b2034c6898d9f1a963774085832881a70164040807f00f6035c320863701a615ea06bcd471b36343c6ec80c9005e02cc17b831281a70084004870d0da2008c37986b500f601fc040805901a634cc6968ce50dc600bc04788451fee430c48f90190e02356435d876b1aa9034e04080590192211c42290f710a2430c7cf8cf3005e02cc7a48dd100121b4400982e701ae149c26785408193023c834817e813300fc03d808100fe00840048dcb1a6e380467b8d8d1bfa1b8c017850123c241a47048847108a3fdc38686f321ee430c48f8f49203237d4708890b21be3832044c5430a8101be367848f0a0608fc32081eb0c6e18bc31e81ed00a61d140158dbd00fa1b846c385e505aa23a47bd806f243e12fc2a1851480df16f42e986170fd6372201cc151012e)))) (q (q (ReplayFast.packedGroup 6 0x23b44758ce111c6247c37888f911e20e6c66087cf19ba2454668406f800600e40a581e900fa3de41798151199a01bc65c886919921394007406f82a201f4037814c82a301f40018039029600240f38547006e158c4ad80f5005a012c0268cc9198a0ad46578cb709be479a0a6c0390006052c32081e70c6e33342ba84910e8a00b4027804b009a33146578cb709e2170c36591dd09460ad446d80f511ea043629380d78d0a162a03ec003007205040a54039807201f404d803e80fb002406b807c821707442fc40fd8296013414f40d78026010c01f400f80da003a059c06d1255026602086cb1e0501f60f381ed01de1ccc078406f83da07a418e8079023d003e3778f26800b1b2c8a140038006140c00180990012136c47e84f91c65000e214841f03da07a40018e0100fa37740598e4b000a004c0078121026a04a472f8d4b0ace0c8408f400f8dde057a002c00300fa377402f80991c0200147198035010a0024007806f011e370c42386d105ca097c87b829d07060e146ba87571ce902ce001807d1bba017c04c8e01000a38cc01a800903ce07b4059801300f6003c0378d4b011e370c423884505ca43dc86180f7218e149c7ff40b38922000c04c81eb03da02cc6e180c7847a013401540b3813201f40018ddd1c02017c0028e33006a02cc047884721ee1b2c037804b07c235d203ec003013238040028e3300fa12443a2804b009a35d46e186cb0166024c42390f7244d02ce09a81292506397a03ec0051c6600d400481e703da392c030807d1b860b9402680f7001e149c0b1407d80c2001471980350012079c365806f009635d403e8121026a04a472f8d4b0a8e159c07a8e71056a1b9c8ff8f0280fb1b2c0308035011e211c87b83e080df001471986cb006a00240f381ed001e023c34b8847056a43dc8ad80f6801f048409a80371cbd001600481eb03ce07b4247804f0a9a23f407b8f5d056a0b940908dc3006600146ee823f0e8a00ac725805900f201f40478d4b1b3e211c42291231e0a3c0c48385e90d9239c473c8e87029900160198121010a017c0478847108a448c8618f0320961a34738890d1a9605142b8851480070264042800903ce07b40018491001e02cc0168035006600c43a280fd00de03dc07082e5000902ce00780030132031c059810d092213043a2804f224238ba059c0990006003c063849101661d14027804d1c5e37d40a981290ac634fa059c0990006003c06380b3001207ac0f680d7227603840438e651bfa376435f817e81af37440a8805f1bea34fc09480d7011d0386367920881af37d44cb80d68167002407e80c103c2079c0f6801300b2020403d80f71eba068c1728121016636e40478c9f1ba20bfc69f40c7801e000c04c800903ce07b424b810b01c2004c02c807b0346151c2b0803701ee048415a82e5011e1a5c6d980c701ad068e6fe81a31bb10386085800f00060384086c5611bb2017c08685610ae2068e6a381292536244a070c10b0d7a125c0078003092202640708dcb1bfa017c0d1804b1fe2358a0d1c0090a8e07ac0f381ed006e00ac07b8121047a0ad434b8db281c305444cb80e100b6035c094808e81af21147fb90c3123e3dd406b40e19a6603840bfc05f0ea1054604280fb10d2038409081450dba376402f89208217003c001849101321d14025804d02a205fc0858129034635c42b18d2882170214214841f1bfa158c08541a382fe04a407086dd0b863e9a0bfc5710ac237f40948d4682a3026400184910e8a012c007920102fe35c48d785611af904362b08dfc82170c9491240e18c8218dc317863d137a449a007c00301320384007804f00960134085810d02a215c40a99201235e35f40bfc0a111a9054e6dc86bf240a38ea0a8c04f021a013402584910012054c6dc8d691a7e1afc02d808f108e3fdc891891f049a1c041bd86df0dba38fc72181511c75054e027810d009a012c050825b2402448c35e84a30b7a00247b987070dbe1f5446a8d5d1b0609341b5877f1b021b343e841518e1a1dac3668f30821b00240f38121026a04ac6fa8d370ae2382436e8f73123243dc891820903b603d2085c00f0026000c0858121026a04ac4348d368217024c04c800f009a012c027801901c2000c7fb891f0216043402f8928821b3fdc48f884721ee12440048dd101ae357c38686f30eae3dcc6f486df0d9a37b43b586b4821736e46d881098d7a029e3718700801f03840018491013200240f581ed0e8a003c293854d014e0424085808f108e211487b90c30412303c6dc8dd1047a244c015807b02fd042e0f581ed00b2017c015823d1b61042600184910e8a02141228298814f00240f381ed024204d407781db21e60822007c00309221d14070809903ce07b407b8f5d056a0484053800f111e3fdc047805f00b6050469940a79eba048400481ed03ce03dc17282b509221d146d98db100be1b8c145808f1b8e21147fb90c3123e244c7b980a681c3000c2488099010a00240f381ed000200b401a8033006204343a2813500de1b3c2a684bf01ee0ad41728d5d1b62174c1458dc903461fac7f980a78ae205fa037cdb91ad21b44172825f07060a72001c099010a0024001810901c200040168035006600c40a986e100de160409a80a70a9a47546b486d105ca097c93583831c7e385482e9134814f) (ReplayFast.packedGroup 6 0xd3417f4a3188ce084a515c11b236d27de0828467125127be06688bf13932f9c4e2c8a310e9270e2d190a8937b1e9c1c949b9830e065c01549b5836a0eda498c345126126ce25385529357117c2308b189353045401542af8846105421482ae93470d8c3ba49a18a421c4a4cbc36100550e9618183a5041926463358204930f18e42ba4983809e145a157d0d7055e10ba4b9c46108ba2c8a4b7c33106662d224b6c04d1f39257e22f895e8297067c130814a92d7093c14c4961907a3de4866495f88ba2e924adc48f092214324a9caf7037e31aa1cbc859072d13a624984e8929742fc23e4947809e12fa4a1c4a70a9d250625385da926309bc057829c907f1c6c41f492b855647aa494c6770425218e230821288f3115407682ec87cb30041f28c9b18a6208c64c83fb08f2201464d8863172a1c5421c879b081616644a6894f1146210c45f8b090cd631e439d80d10e1a2f9c3b18345179511e664d83e518a6208c64c83fb125224ac4028b09172a22fc43a88a310de229c0668c5310da10e43cd878b0b3211e43ad8bcb0e7a117c15182c3060a091413080af053524ae64d8c53104632641fd88051936314c1f2882319320fec494879d0cde0d344194929993219ac63c8835172a1c6c068880508721e6c3c5840b08f225345e588a317cd24861a6824f05fe0e3a489c74f0af50f9664d8c5307ca24364118c989213069c480c677042123ee0ca85da91d306fc63c48e58182213246ac257053d22fe32c926091130d143a2875c90db0cac198833317962e5412782a72179216621182ee87cb0f9464d47c18f7a1f0435a483f81a20b22391c3450ec51c3e3a3874b0d6911e650f8a1b0e8a1d42205c7770f3a204c3288c8687cb314c21c8a1f14361c3c205845f08f211745e58c2707ca201440187770f3a1e6c3c587c1190e1d1435a86510ea21c943918715172a31e440980d11f5d1c3e629843907f620143bb879d190e194441f870f1796216438a8813129a253c451884310c62e5415182c907c203045848869831a1144102486387f620d242cc3fb100a1e2c3cd88030ea2287c50d86f10e8e1ad241ac34d10691c3e1fd883f100a1e7464386510f161e6c3bb88030faa10e450f8a1b09b61d143a887151026251c4a6894f10f6217c451884310b2323c30c87bf12021ad4387884f0e4a02140068b95058e0d14122829e90b31c5442c8b9507c22c240c68451040a030410e82c71682091433b838f04220d7c0d38c2690b3286c50f8745067e21462cc8762907f0cac1998b95106b02bc3e8c24f053d1c3e50f8a1b24ee31e43a286b50e4a1c3c5ca80d1026e04f407d85810f9f19f42bd4785889e0cfc12e8757854e0ba23a8c5990eb51d2626585fa8e8b1d243a686b48e83119c41a44e780aa48321d8c34507610d6e33d835a865311ac194414d89c205320a2c03d028903f628180fc80df139c03747398dc6468a373c4ed14ad1b2627392028d7f1b848e946b189ee23ea356c4e120c1037e02980de81d31b4c074407d8d7601f234cc5b724a51a5e2d7924e8cab11448b445598a061562327c03d2335190602f91848a53110429444258cf6109231ec67b04150c1e22983068573111415c463789f243aa2f4c4430ca916fe3f08f36876f1a041db415f8da2057a070c6d301c116ee24887448b1f19b492c458b8102252a2bec055117d14a632b927e8a17195c3c2927e8333066410244dd88a606543d18392899f09bc7cc44898f7a1f0493b44258a3616442bd441f886a0ccc23e40e9896e19ac07443e18ca649820dfc657037d0ede239811d04350ec61388296875f0ebc35a880b06c6432a173c36105cd0ebe139874d21b90dee0e390ba86b7167419bc57b0c561a2a194c34721a61212189c0fb04250c3e2378ea8861b1e749084309836a11c41e343078f2e206217fc4230826093c17442e786420c9405a90aa857319640fa4287883a10441a6873305d9096e2f18f2080f301e47b7420b8cba164434541a3834615ea104c739103907860c7820483b7164c42641bf819e07d20d1cf7900f615d20bfc38f030e3d520b1c45d065a0a8c23e840f073a0c0a0afc04d05ca097a0a9c53d0a92190a0a8c6cd0785053601a86bd0dc2024449d8847108a43dc78284a30c0a2d3a0a0c141203d052e1d88409075d05162e2837b030103f635e90eb0fd6438a070c05323690326331851b0c15031e0f581ed018d01f636f87d70e0501be036920280cf16ec13540598b1e1ec201cc7eb0e0500de1cf81a4801301dc0e440038072000c02c8ccd006e32ac0a5800919a213f40378cc90a2a019c37088fd1e7245ac662406f800600e402c8ccd19a213f465e8037195604b40a5800903ce07b4248806f0e8a32e417b8fc51f3e331444b854d116203dc15a833680df333466884fd197a052c009804f009633146578fc501fa170c65c8fa70dbe1b746708cd90e9e0edc7b7405980b2000c01c80370296002466880c919b21b740378cc909221d14070804b198a478c657406f8c8218dc91c4059800600e401b8cab197a002465c806500b2332466884eb1771016665c814b197a03842b08cc519b2334435e84f70ea100de001803902960024037801300b2051401b4059800600e4037807b199201dc659807919721bbc31b863d0bee016465e8ccd09ca4744431890919b2)) (q (ReplayFast.packedGroup 6 0x1cc43ae4b7581ba02fa596c445037d05fe5a4817f18a511fe22290c885ff13342bc417f82fe11fc0bf82ff0836113c12783af875e0e3a57fc73315ab164c3b049a38b6a1eec3c589a28e4b48bc4d086b4874b164c28d8b7485ff12040bfc17f0e4a2d2417f89e513ce0e92531c6f910051c9619f817e85ff0fcc17f46ab872a0ebe0eb829e874b0a9c227824f05d21c5400183ae85ff05fc19e86aa852b0d7c1e3417f9692314c1f9817e84b72544409417f869a2d2422781210e4a279c4f28295049e096c1af8275071e05fc17f823682ff065c0bf425b869a1c9414a824f02420e9411b81ef04b60a7a1d2c725069a0bfe12782ff053d0a565a4872513ca279c1a68121049e0a5459682ff046e026c0bfc24f089e05fa17fc24f1692326c22781d7043a0e541c78add0eee0e9417f4961935246ca392c34d0d57113c242425b8b9e093c11f844f02422dbc0398b2d221a2584355825b02ff1c94866842302fd096e5318aa715aa07442fd8aff034e096c78b4bb59d363b2c0988f40970f189c315857e824f3a6c74981271d652dd6265867d0ae92cb6127844f008a010c59649878cfa261a4cbc2b9216e04da1c0c381085d06ce34089a9043615ec0d98ed8874b196422287150e66204c1d28c388e4b039c392478581f61d3c1924725889e07e406e8997071d0ebe3c28725075d2dc614f829716df01cc7b74b5980e647325a4c47702c52cbe19f82a716311e163968784963311cc58c4b2da19a108c1c74b2781da19ac4264b219e1e17da58bc34504e62c5c1914b198e9e441a587c4530ca929c63cb88049477114c1044a1f871e1cc451d48898e2a22224d5c79d032a0e524b9c6f10fa521662278859071d23a61a682ea8c431e5c2c7416382c629c426ec79707f620121f2c731060d0eae39982ea82c7058c47483e503ce11440c683ab06be0f8c1c7823d0c4211bc21782ad193619b426e8205009a133c0dc81bd035e00ac50c8a0d0c0a284a310c3ab06be0f941f1818d08a20e3c0b18c9b0cda081410e80c1135648dc38a82e519322f2c5ca8be7114223443fa841e87570f940b18621031a114464d866d0b1e195491b8205043a1e3c3d087150e6203044b98a1b143e309c64c8b41172a31e43a2926707ae10d4199841f119e2344469887b116e228442f82c9161e103407d83450646098437c86fb07560ea43da819f0bf6323a58bcfeb05392c3e10682130276067c0d386710b0216146478c6509962c3c31c85f6961f083410981a70ce2323c2658574930f261c2fb462192be0f940b1821d161e25bc6138c9917962e545a083d70c412c3e64d8af78e6248da310c4350546107c467839d90f604141ce8621042523960b8819503e607c432980cd170d0f9609083e506be0f8c472886d046d23a64048c9a91cb058c47488e514e2114c32a8c9916122f2c5ca8c79086e117c3fa850a91cb048422788e514e3058c64d486d84de0c221f2cc2702c611741f28c9b08a6195464c8b09172a31e41eb84370666142a1f2c45d089e326c64c8b0907ca1cc41eb843710e22344436847c91d30484198896f1792113c472c655103b114c1a6824f0e623d8417f8191071d1956397881c881710dc0df43e599362c24398881d086e23a21d8c1d3076d0b9e39985930cc623920b1c3f702c60ec4538880f06d60f940c684510872208c3a78a1b143e2e5464c8333068a1d8c3ae85810b261c5463c80d115ee2c3c42e813d010a0a7c1228255058e0b9c4518655129a102a587c8a112920b1c205824524ad2bde63282050cce219c64384991dbd2b962c284990a6d0b9e20d842305cd29c609083b102c629c411b4ae38e9e164c3b14a71868a10e42398a85172a21d419988a3023a1a043a78a71064a31e4150883e95a71a043a78a70951318a431c855694e304748b043b182c60a9c227833f14e2063450f824f219a0ec41c780dd01ce2a0e121899694e3058c0908237067e0a9c227824f05d21c54001872d0e4a11cc50d8a1f075d295e07d8324929f06dc1db489f8a66414a42dc62724450e964a78843037d058e21c816306be0e944b7882317962e5464c845f0546216c437889f150a20fc228818d14ae31e242dcbcb10f6229c5418b4108e20c240da8261060603ec8d943a582c60d7c22783a5031a093c1c743a59796113c0b1835f0872208c50d8a1f161232641d2885b16822a0c43e8871129243240b88a70950727dc64789ef8f86200a42dc1e908e206d41e587c10c672034155842e874b113c12e879b0721058e21c880f100e0dac4af8a8312de208c1f28bcb184e2e5464c82a302c611440c6821d168204141ce885b113e20fc63c866b040a030409d8be70586160438a824524ae1e74319439d83ca21ec45383a51189058e5ca82a30872201c5428b0910de21c442181e313de229c468840f02c61c6c23e80fb020a31e41ce8b410b26146c18286810e7a15ea543c67d22c12a165ca88bf16112a0e4118c991497292c4014a71889e0d341278395071e102c38a82fe85e306cc1784a6d8b3214520b1c439100e21bc4388843114e23440b1499181da2642531caa7020a2b0a52cc79b1009295e1c7866b048a48fc10248419082220252acb13117e2a9a0d6c1ad232526a608c89a894970d341278a4721363dba523c34d049e0a5a521c5af1f61290609082369477) (q (ReplayFast.packedGroup 6 0x21b63c4886c8ecf146c07285950ecd34a63328d289bdb11845a04de98cca187440d4de58efe2712225c3591b4d0f9e22583e6990b1b543d44bf597ea32145ff4bf58efa2fd234bc6670d2d378636a87ae9bbb1b4412f43bf8806200a004cdd9001105ae1df816a9bb3009400f811e86d30da42174dd58e6e1e4c40c416b82d637463b983689b970d641d6c46507592a9e0f181e5154d37263148fbc9a1f1b343d74d05835e343a1b7c79d23d907de0f18d0506de07da4c8c45513210666333845501ce06626e3c4d50bf5371633f869497eb1dec5fa424b88d2092a6e1c3591389370622682c09b7b08ec8ce82689b671eec6d94dbb8b6a190a6dcc7bb0b6a17d26dbc7bb0f7e48ba6d9c7bf24ed0bd617a83a88ee31bdc3b84db188ca309a6d6c74f0eb9369e151843b106d11e639984789b4710fc4094d9f8d3a1b44472437387de133a162c8a1106e0dcc1624d9b87a6252a6cbc16d0c850bae12982ea9b27094c14b4d5988060a724e2c43d1ab22c5a206d11313ed00860138021023d0c0e2068357138a0c0a642c77f1909363623190049b13118c1ac8876993f10f458b90e9193d361e1b383c8897b189c25e4d83867609bc23790dc9b03009400b80f09afb112468f428781820a1a6bcc7150eee204a6bac4cb0a2935c63b285670eb935b640486650b5e465c2fb4d69869a2c4e3998b128413115c1044d63a19e2c5a6afc1b52365094612880a3053d357612987ae858319941604d5982f60dfa6aac04301e135463978ad49a9f1cbc40b4d4b88ba309a6a3c3d31a151cd6334873499ff0a5c67f829c9a871e543ff4d3f8ed61f2a1a0c4011009052e1a09108823b0edc0a5811c9a771c549224d3787fe121239ac7350f26205a699c46907cf0f9c2424d318cd21cbc0ed439d8cd21cbc28d839c9a5b1e544024d298f2a205a1b7c37506de4724161404b80963aac87f4d0588763412692c76b24c61f2a1b8c3710585346e07d819f1a360c3a68fc3fd13c9346e21184ce86531d3c1944d1987a6309a689c7771009343e1b284ce9a17117420f4d0590de21d446288a306d933fe023832686db10341b682c29367168c4d94cf3837a19f434a4c9f82f6492a56ac74f15a92c663cc8804962f10f4329817b03e524262328908875b069c33b83ad23d208424f2c347193d2226067825a86ff43a41bf486d8f321ad2434c63b0c6a17da12dc659088a096c15c46ab804e00640784391984e32643da8c8e82ff10d4164416387ee1aac679816313ca279c444886908a60e440bf92370b1e1e3c3d086550e8a2c5c93346ab99e604841c882370d560fdc43646ab87220d140908cf307ee058c4f382371112114c40484dd1a0a206c35586291632253c67f84230f9a1dd2682c9e710121e3c3d08cff868a11cc58c811d04e60aba355c2570d5533de014801b01dd0bfe07d82fe99e70e44235888908a60d1c1f9848499e3433c20f4ced89a21452673c45d08f92226444834507212c86265867d1641047608e8ce691130fdc4444ce78e9e0c8a66ec4a72209222666e888908a2327c1c84ce5855a4902660c241047e0c825a4ca2b169132f6290860a995f28ac18f92412469328e1398322976b20348884889976a058c4448adc90db0d7c436488982fe058c5b38c51117e21e44a8865908860e4462889e513ce243440287770f361e2c4448812976b0e442238c9e96930c8c934827b00552b0e025804d07292ae62299230921b243464d4127824e2ed4091812b1dc10e461fb8390950b16dc32149c584c20f1a2bcc57b0af21484858419b8f3a199c0cd48698cda21a24b7c38f0daa0e4a1c8c39119b924364868c5292a7146c2c9857b0e8e32ba426c96f109a2eb21c8c22b0721066e0cd90c091cb0a5c14f8073221920ee2d1875a875f19ac0ed4391907633941a98391075e114c40d8669107220ec561817f157212142368cc0909b0cc41978b6690770e4422983af1072206432a8715179632f422080cd065e0a8c4a985df938a0b221c8cb0916920e42132c7150b26177a131c26504c620ea1cec84d0a9e013c7ce439183c60ebc0bf839d18a22eb45b38807088622fc066832f054621bc43a88a3058609141ca8191030623941c8841113ca279c0908ca291cb0d5c1af88c508c6302a1cec4471796088c1d7817f196e32f4220832f054623941af839c91cb0334220817f07220e4c1228cc511c90e7664d839d150933960b18adc875f0ebc66e4ce19ef2004c7ce4cdd82c6314a66cc5930eb53356331854e99931a048b04a558dee1f2a1d7c223075e32f45e587a3088e195452a8cc1961211a465b82a3065e11044a9839d90de2d041ce8c2692a711041f0895294ab0d4c24243af8446111c1a991cb06a62f2c2238485088e0d4c20d8a55048a0eba589c5930ec929560bf8c27197a326c151832f196e110c6608b1314aa33164e282c29983110c151832f073a21bc5424cbd82fe2e5212dc87904b532e60668996996f119c5a04cb38d9a1d6a589cb13019a2a9a657c5930af61d2c35a92770da6153a50fc6270bad20762db85f682ff05fc40e824f089e0fdc0c68a1e94770a9c19d82e8903b05fc51d812102fe0fdc40e4ca3994608da655cf7900263d7a652c0fb0275328e0e589609943166417f4c9f88d6121262dc731183340fc2424be5889e1e8439b88189773) (ReplayFast.packedGroup 6 0xc7c5d4410985f21422007c285051e0a440848e03001e430c70f8ddf0c2e07446d0461780d223c41cf904b1c9a099c284cf2f1ce504260078f0521860a4414782850842109c2848109123243dc0e883c70c2e1b8c7cf889300d23c248258d3d1c4a0b542b88e189127202c31a863b1b2234bc4498daf15fe36642fb806d0fa6412c3788da895ff203431f842d0c6a18b411e84910dee1dc45d086d10daa36546d28dab0d82158c6ce48938742458c1348d9905f215c46d44617850a07440078f051b16185c79b82d51bad185e0e882851b160a446e7842708420f1c147800f0a12042448e8f7b127218d431d86170dee37bc2fc85e7074602bc608461791261244406880b047a2e8435a8dd30daa37ac3f686171bde0e8c3b488d78bce1ee230bc80b0fa6178430b489389222034405823d0db61b7c5d086b51bde374c36a87d30f9637ac2f087d50c2f170430b46bf8dee17cc3e94509a18610842138dcd1be61b8c8ba8d8f0a120f2470983a1012a23e40328dfb1a7237cc70987e3008e1afc6fb86d70a0e17f42b884bb1826157c57f825e8d7f0b7c0e68d648a13430c6f99043123243dc8ba8d8f1e0a203431f842d0c6a18b411e88931bf6124437b87090ee22e8428486d10daa37dc6ff8e070d82383a007c291051e245c0078e03208637ca007c91711ae0a4414281091c3e377c35f8e4d22c60a1414889170212377c46b86bf1c9a003c73d86bf1c9a0a146ef82911c3e0a3c406880b0832108411e82f905ee39cc6a686f10ace3d64730839b21b234dc5d08e350a1a212435a86d10daa39bc3608e7697432034405823d091e1b5c35a46c18d821704296849c8d7f0a146ef8291051e2034215863f085a18d4210862d0c7608f424886bf1c6a2e8473d87710d6e1b4436a82530baa39bc73b85c1208a127401d85270a5a345c7308feb0a120c7c6a682f717652e86142828f05221afc71a84870922377c70f880d10161084213823d0f661bb41d083c917421ad435b86d10daa39bc73b87db0ed236f47398f231e5f0bdc2b88d4c9e47377c1d086ed00ea09a444c89050f7217840578f689b7b0be43858dbc9743377c1d0842b08421bcc1908e7305f202bc5d046bf8922377c70f880d085618fc405842d0c6a10843168427047a1b5c28387710d6a39ec1e486f307420c8473982f917410426406863f085a18d4316823d0d7e124408486d70ee23cba084cf231b9e042470b4f238922203431f880b085a18d4316823d1e461dc435a86db0de63cd471e8e450fc61b9279ac6bd235e1c0c3f18e8c9e471b4436a8f2b0dc63c8c6f54f2ba34644d474146bf9e563cd48218e191b9e385c35e86bf1c36159c6df8d3c9e6f1b843718dd69e6b2034405823d091e1b5c35a86f11e5f410c8dd8e289e573cac70c8e550fee1b92795cf2b20863892796c7f311653cae37291d10fee373a793cf271a8a34d48488d529e4f3c148618f9f1bce241c6eb4f259c9a38d42718cd29e431af435d8e409e070af47814edf8da63b7a78ec3f513c924ce371870280cf1b8c03348ad8a3643ba0a7c0350d86128a004c14f042a002217dc2fb0dd209ac49991b8866b22b419a4f17805e46b278ac6ef1e69358e6b1847c8c6318c43454f0f8cc6175260cc44918313b8622688189dbf196c8604ed988fe444c1084ecb86be0f8c8f64eab8e5e34a2754c44d0ca93a6e3268a38926f1a0c49b4e93887a07ca5dcc34f17713a462018804948f0fe4523493187da24c20a6c06102991e4621b87909bab115c6ea4d0587da34120d6c1850359339608b8ce4885310a40018715082e0bb2285c4410a15383633e8e0c9d1711040fa4e87837a45ca42bc49310ad1e46220879089d313a401549ab87f626aa740c01d002603da505c6070c1a282a347c1830d1d39f633a8673167939e636984be9ceb19d451f4a31820a28c2738cb99165a2afa736c127025204940968e969ccb18d431f857a9cc719f42fb4133826a04cc74849bd8c6226f272dc01d002603ba4a3c6fb0d691c9602784ba8db315344a3425d8f3609721cbc3970971097612e86d885571ad415587249caf1a7426c4e538c7218ac2ec4e4f865e2daa725c33106662d2a723cc350c1a311a6afc4711abd390e8b3857e804b009400b80f296d319b440f4791888a2da20c4c5b303110d8e1b187909c7f10dc0fa4e3ba416154a2c1ca910b062a2a561cac31eed381670282048d1f16dc3474e37837a0a52719c6cd20921cea717c437086a2aea715c5cf053538865298a5f065a2a0259dc46908d6173a59bc64d0c92191c574439780aa0e5a59acb370c12183c59a4b37966e180459d4e1d9c3a18243078c809c3b324c3008c8a9c0b189c7024e158cd2153a578c66b0a9d215611e885486c3033c55140e381c600aa0c4c36103111a3e1b0868e815b1a7405648bb8c9619343248af08f231e4445d4e11802a004c08f4afb8c9619343238afa913f227c8334e0da2ce15d26fcc6cf096d251e3678946957b10dc21a843915792a9606880cd15490e5e227804f00a60e5a61fcdf91892183c61f45eb8bd6465a704c1b70bed156e2d7860b0ab617da593c7330b262c9a702c62b0ae937f66fe8c430c1a30ca700c675041d37f6309860f185d37e63048601188526f631c857e92df0e4c3b5896f137937d658b9113121137c600f80130339)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e045800f053a00dc16e8ba10de618d436b823d091e18b4406863f085a1dc403f86b90db6019c3f181230dfe379c48b891f0e16140c8958ff7001a024c67a81212412376c0958d35042a45947bc40678d722e8436d8def1d1a017c281889320c6019c48f83011fee356c2ac800d0126361417d8d2685bb1ae4045800f053a2e8436d80371bae048c72e86f11caa0b7448b891f21863fdc3208d4500ee140c2ac800d012635bc68682fb82420b6405a84e685bb140c39c41238fc640347a5408d8a06453a045c037001e330c6e7808b1c2e023470c8ba10de6389470f807f00aa123c11e8123122e247c8618ff70c8234f428185591ace059c01580b5001a340a091ce1f0a06443a046ce1f001e330c6e7805f09de46a4887408b9b9e022c70c8e1f0d7a003c66184e30dde017c16e408b9c3e373c11e8037001e330c02f808b1c521bb427d84c91ee5022e248880d0c7e202c21686350c5a1c242f986f70ee2136c3e987c90d6e0e6c3ea81a51c3d00de00782fb006e330c6e78e1f1b22017c371808b1c52048c0468e17078e3dca264c05f078f247c7fb806a811b003c6618e1f0246017c406863f085a18d4316823d091e1b5c3b88e19235218d411e848f0c5a203431f842d0dae1dc470c800f1986387c09186e31016202448a8e27011a093c16d8c851c461f54831408d8c6a08f4247862d101a18fc21686d70ee2386478d8d6700620232091c4fb09de385c70c86f71741022e00780371986373c02f8d911c3e406444d90c31fee245c045850300fa389c78d917f1acd022e17d80371c3e003c66182db1c46140c35c8dcf1b2240648618917014d01a601786b9124500de17d800f101a202c11e80370f6601a41e38ddf00be3d2c44a889b1fee169471a8487006a02440458f2509ea1244730850906d6048c348825309921ad2348c6ed04760c9c12f8e770d6e1b443b48e6f12221c2c2b08e728247013468b81230bcf158c6a645a59bbe3d2c44d8ff70f662e84264857d06d614263f288608993377c02f82d91a2e00bc04581230262353473085630ace1bf21e3c2fb006e1f8c36f8069069a0f1c38386ff0a0213ec27786910d720f741d08f4b113224143db43dd9bb6374c6eb80d31bc50f1e3f18917123a247c8618fc11fee3d2c6c5805d07460f74035836b0afa374a034c00f19a632ec65a90192186245c44c890507421f8c37186ff0d22235a01bc2fb084e10841e3800f101601a401b8cd3197632d467186e322ea1bdc8618ba10f96245c66382cf8faa219201bc491101a18fc21686350c5a08f401b8ddf1b1637bc02e86f70ee22e8436a8dd31bd61324035403780be00dc36d86f71cf636bc8ba889b21863fdc48b85030b4901ae27d82ce806f017c248880d101608f45d086b50d6e1b540358509006e179c3e940379b5e3a3c3f680368bcf1b8c02f880b0c6a18ec2fc87cb0faa00dc3818d951b56055e0ab89188a1301ac71a8e77006a0244264c84702af43dc31b406b8a0613e471a4069884e10841e3800f02ae2e84034806b101613242848cd31976338c663839f0f961af43ea81a48a1313242f385088993202c6d08daf1b32365479b87d30f9617843ea84c9209a22ca2f3c39f0bce23c48ba8e4c8bcf202c44c889b07323fdc81280910bc200d43e98e448a13202c6ef8dd71bde374c3e586bd006a05d63ea893a82af003c03582fb0db614246ef8cbb1b16375c277817509de00340488cf500620b646b08f1b1bd644d40ab89168a131b6c007806b05f614243788e7b19c636bc72e84ef22ea226c8618ff7122e16960068091226a349c0188e8f05b23c6c6c24509801e01ac17d842708420f1c37e85a5073e32d46d08d9909de21a43e691a90a11169631a863b0bee1b6c8de90c3122e1f342d285e697471ae437f45e78faa003c7268e550dca140c66545a58f9a1f5436d91bd2186245c44d8ff711323f0434e800f069a16942f38aff89d6334a2f3c00f09de0f74792836b0af91696007870719a60f74048836b005a097a284c7d5196a36846d484ef0dc90bee007829c82130e843ef8c2a80d301a466384ed1c5901a626f84f91995003e406863f085a18d4316823d050a0a3c148800f021207442f3850909221bdc3b88ba10da22e9c2b084f709fa36546e98df71c7238f471880690e16158c17d8d408a13109c21083c709b6011c215880b0c6a18ec2fb85090fa61b5c25d86f106422bfc2758dfb1bae366472a839f05f213f45d18e490b4a181c5d24aff89d6386230bc7d50dfd179e0e88109001e0a4414286170c6a18ec2ff8f37084e10841e384db0a1213ac9058e191bae366472e8893073e179c7e18c211ade174c4004617850a0a440e88109001e136c14780470c6a18ec11e80750bf23da426c869d15fe2e9c2fe84bb09fa185a5d3c4f709fa38c257fc4db00ea18d431d85f909b21a7436d8491085618fc213856303ae05bc01580bf23f613dc7228d951ba6385c6b585e71f85224e3f087f71c51185e21584210642109c1e48e6b1bfe376c70d8e671ea60e8417c8ba72152157c12f450989d613dc716410983a20a146ef82911c3e36840848e4d0dde075c8158d7682130a3c70182851bbe003c14881d10212377c70f8da109b614242b88e730dd2075c6bb8fc30bc2179c1e78e7a8a13377c70f8da1073e109c21083c70856) (ReplayFast.packedGroup 6 0x17c8258ba10dae123c0168001051a003c406863f101610b431a862d101208f439c80690de21dc473f8e550a861cec48a896b1d121fe464240698e72017c8258f9f1742022c37980690ea60522045cba10dfa034c73f406980fa2e8402a805f1016202437e91390ace16f46ab8385190a35143ea8f3c806f0e0c2be402d805a00dc000800f19a6377c02f828d1c06202c0348e61026a022c0468e730ae239347ac9119073600d4017803121b238d468b8d771cf602d41d387051b41023617c904b112e24b43a1408b80020a34701800f19a6377c01680691cc200dc406842b0c7e202c31a84210c5a202411e831f1a9a39942bb885705ee1bcc5d086b51c6a1b4436a82571cde465473b852d177a2efc3be8b9a80d3017c0348e4d0ac2158c7398d4d0dd2412c094889b13263fdc49f4069a3a236fc0598e72805b00040078cd31bbe017c1468e03005a38d4792803509ea39842b08e732096226c7fb85631d0a3532016c00f19a600b42768e4c805b00046ef800f19a60a3401683f70af900de2018000805b0ad45d086d700be380c3798e73005a345c9048e61026a0a2a016cba10de639cc15a805f1c0604bc1454001801e00dc045800100d20a746ef802d011a200a059c5671a99023631a808d047a18b4406863f085a042471a848f0ee2393427681091c6a2e843788e730c6a023411e862d101a18fc216848f0ee239343df87c100be050c0598d4d00ee059c7e84143a2f635da084c08d001e125c01a81590286453c42390f7034a39bc3618109244e3c6c6bb41a5901a202416d873b1e36149c8d28d768287003c24b8159006a0234406863f083218d43168809084e08f40a18e6f05b61d5439d87591ce639842a891e1009a057c6a6839300ee02d40b384e882b3136c3848f24828739dc363808d0832109c084814303960e4a0a1c7151cee125c31f862d0c76097c028804d1aee177468b855706f2171c2998bea821300d402f82d91a2e14cc8a38f06811b1b54748402d80d200040458037101a202c11e802d174238d4243808d09221ad435b86d10daa094c7378e77021217cc3e441099bbe08ec2108809084e0f2473d86ed07423d2c3ed876911c630a45ae87190d350236000802d1742377c0078e4d1e4a042440587c90f9617841cd808c805b01a40008ddf001e0a7401b81090dee1bc47268e73005a1f341cd84ed1eb100b62f084ed1e0202cc0168035005e00c46a68e351a2e35dc03b82d90286037c7ce41098002377c0458421084e0f240848e7a812b2f446048bd707aa30ca046c4a11e2901a6000800f19a5019e24288488003022c01b800f0842109c14e806700d232ec66386e30d7a023466580950002019465681590792338c3f183a1034a1bfa12ac57119b506960078ce30d7a1b8c40588091232245c87b90c3127209a417981a50bc21ee43b484f705be337c2518cb10daa0c020d2c00f034a002466741a5801e13cc6078ca90a4e013416c81431eed0566248800f101a18fc405842d0c6a18b411e85f30dee1c243b887c909b6158c36887d521ca333c2968cd6812b003c0468ccb0dc6202c7b68917218602548de8ce307361afa046cf2d09c201b48d4406985f601a4277870700ff13bc03091a880d30bec033800f053a022c01b823d00d2374c02f86e300fe3d2c8618917127a14047188ba30eb238e203fce2d1016391403f85f30dee1c2435b87d309b60e6c0d2406985f613ec8e0808b05f601a427d86bd02b23fdc48f89330119056604582fb00d20564046c6371bd501a627d86bd006a203440588090daa023436f87031232245c48f90f721863fdc88f8f071e9616f429387af04aa093c39d8de300d202440498cf500b604847bb8d34811b1b5427d86bd101a18fc405842d0c6a18b411e808d09221ad43b886db0e06247c7fb82dc860316f41c687ae811b13ec35e80351bae24cc48f8ff701190bee3f9808a85bb37bc0acc05f00d501fe406863f085a18d43168e451c5a12443b8406fa28e447a033c08b0fee022c007829d00ce01fc17d806f09de056416e802f242e453a17dc06f0ba60c0216ec00f053a0b745d088090d721aec6918e8305b2153405642dd8116003c14e806700fe01bc0ac84ef22a224ca0acc4ef00c22e840ac802f19ea0b642be8f1b1bd61aec48a8917123e3c147fb88c1012637bc09086f11bce241c3648d351bb61514561415985f624ec16d86bb1e3637aa037c4ef00c201bc6b087f70247485c8bf406f89de01842608ba1001e056428a907b09de00c40918d7311fa458c6bd8d850d721bc40378d7e82b313bc5d0805505ba00c4091815905b215148b18f771b0a34ac37880b31afd0c0626086d700aa003c25f920b0b46145217dcde30d7224ea16ec4ef2281048e017803119d501fe033800f011632ec27587f722a9019e36b848f001e022c406863f085a18d4210862d084e08f40338cbb19961dc41e48ce30fc60e8431a86d7047a123c316880d0c7e10b43b888031855019e5d0800f053a022c404806700fe375c728805f05b602b43ac854d1c92343428081310fe600bc84c870680ff019c045800f053a2e8436b8497091e203431f842d0c6a18b4404823d0ee201fc16d80d30afa02b41a9835506d6153444988030d16048c4308e6b0d0a2432091c3dd19ea04c4457407f9bc6052402f85031279)) (q (ReplayFast.packedGroup 6 0x15147304031800e2e8436d9136800f001c0008281005a380c1418e1f00c238d401a8091108a212c7828fc1006244f4739403180c2202c37a8f39098a1bac2f08e7b22661f4a003c001005a01843ea80310db61bac5d08e7b1c6a001c01a85e122fa0242018c7d500020a0c0168e1f00c200c436a86d71cee38d43ed803500bd00c63ea8001050600b470f8061006238d401a80391cee1f6c02fce7b000e17847644039806a20344058809190a1e9c12785bd0122211c87b814f093e39bc293873a806300041418e1f17421be43f28e7a805b13bc016807f208500b6000802d17421be427786e100c20a0c71487e1206100b60a6802d1c8213bc37080611e7223b4475884f123e024400691a30062342471c8d6b071a057a016c4ef0dc2018482e91aa800f202c37c87c88003003c000802d000e32ec01c8dd300be05346eb405f892213ec406863f085a18d4316823d00be37bc3b886d51bd618dc3f591c080bf13ec35e80351016202436f87e114920b7c48c8d6121ee0e0c05390450b7a37846f54039801e001c65d8001051a37340168ba10072375c379805f1bb6034c3ae405f826a14045d086f31bce18d4247823d0dae18b4406863f085a1dc46f787e124021b9201cc055001e001c65d8001051a373401684c100c200e428a8ddb026a239a01cc007000200b41468dcd001e32ec27784c117421b6c2158421007200bc0188cf51ac215140708deb0d76245448b8f05169e230416a85e11bde362c37883b9064200247934039800e0004016828d1b9a003c65d8055101618b4404863b00720484097812919ea34d42a28f770282486c4b582e50bb2378c64286b902e900e60038001005a0a340078cbb09de01845d0880b10121b9c0478f931bde3fdc6f186f1123e150c6f38915015a1b946f5896b021100de09a9200800f0004201800f005a1b8c0038001051a32fc01c891721863e7c656807d073601a4782891900be337c35d806d1996022c26d84f709fa331c6678089006d022e66f839b011a338c3b4849121ee08ec406880b0c5a202431d823d01162e8435a8cc70baa1b4424385c119ae244464487170939022e379808a811b202c52a406d80da13ac84e8f1522ae338a045ccbf085610841908cdb05f22f3203ec26911f20be412a8cca80d3003c000800700d200b201cc00f0002001c016803900d31f5402f87e719bd017e4058809011900e60168707000e003c01c8cc7005a1b8c26d86ff0d72335c04484fd199d00e60078007005a1b8c35e803919be1f9c37f4039805a1b8c000880b10120e141678c84800f00b4003803909de017c2634039800e430c48b889b1fee00b43718001051a202c40480390166022c36b848f101a18fc21686350c5a08f403e86bb00d2396428087710e0e1f847474039807202ce0598f2100be04c403587eb1c8104c637186fe8167202c404808b870a32143ea808a814f1af427d911e8117140c49740398b02202c404803900d20e1464287d50a061c1a01cc6e31016202401c83850c2e321201cc6e30116034c0448e5909b600e2045c03709b6141439c8e50806f1b5c21584190c5a18ec90591fb0bb20bb401b407da452203431f842d0c6a18b47248e690ee239ac3eb86fe80f70b9439d4007805a140c00340698d721aec7418e6901a63962003c02d0002202c4048007070a32143ea806900f624ba034c03500d1001e02f802d000e01f448f8ff700d601ee02f8001051a00b4003807b122e412c7cf8e3d1a8215c48a68e2c80fb3c84053407b8dc6017c6fb80350d7a01a470783c7007101a635e880b10120e1436a87af190a16f43ea84a321c224ca003c02d00020a34406863f101610b431a862d101208f424786d7174201a4003807b0de61dc47058e1300fa383c1c28c850faa1b9203dc00700be37ec8d58e0f22be1b5c4058809070a1ebc2e985591ac9001e5d0805f122e3c140038e0b0de640746fd400780f6001c6ff407b923e3fdc48b807b001a33ea03dc6d7241245346fd4007923e3fdc48c89250dae123c02f86e30476203431f842d0c6a18b411e807b0afa0ad4045808f000e00bc0188cfb1aca057c70386b90e161b2438f89111bf6149c3b880e11c261da4707408b8afa0ad45d0813119f6057c70386b90e161b2438f8dfb0a4e13342a0407b870645fc6b2406980be00b43718001209601a40458e67026a01ec1c283831d1235fc35d80310e023e54388407b80be412c36b848f0dc646f41cd880d0c7e10b431a862d047a01ec74687711caa024c4228ff71e0a247c78a87070bc21f543e6407b80be412c7cf8d531742202c40487b320321bf46d4807b0166347478b8ff7123e01f43838e8902131f5464240b380be057c05a8e7f22761ce40b3891f1afe3fdc018808e811701a40168ba100be000440588090de2022c8af8f170166042439c807d028605640af81491a45056640588091d0605268818c8482871b5c4068809070a093c7418d230a9a1cea084c02d0002017c03491a9011502ce4638e6a81172e8437886f31f3e202c4048d451cba392480c81351b32022c7fb891f00fa1c1c72c87d5011b0e14642408b80ee017c78b808f1a1a00c405a85731add01a602f904b005a3e7c5d08069122e247c7fb8f1701161bcc04685671a890236016805f235201a2045c6d71a3a48248a68e5480d3) (q (ReplayFast.packedGroup 6 0x123c26f84eb207a0a240e890151f72075c37785e51f863e2a050c4910142137c27b84f12119029e0ee806a8143124424780a120f213f483b40a189d6139483e40958cbe024e33c868a811f0af404c408d8b2603ca045c34d1ae102260e8806a810745d4862889080d701ac247849100ff13b428184f920f101ae247806b00fb137c2758ebc80d71244247806a80f711244f2406d9416284c3018a0c80d73ae4034c4f71d81019e24984950d121a1c321406180c23ae42728eba80c313c426f8ebe80bf0f8c71b403b888e3c7201cc0cf1f5100de021898280631dac1e287d2805f16bc50f90ec805b1e8c765400586ea00f412680050d8a41e44299092801b11ec1ba803d02ca00b400685651dfa223c15d8248805b059401e9183028a060483c90970b7a0124813400d801a0ad415e8feb001f151c849400d80860dd401e864f1116223449390fd1f8205f400681ef214e3d7c84a85270a8a151c83c90930d964572006c39b07b5002e37b890a80131efc2fa40078f3a2012000c00f0002002400386fb1742002c27b84f919a5002e66385031c69001e0048007001e332c2818e4c8013001c0008283005a002470c8e4d0016003436a80391cb10036005800d0002001c0048e4d005e39241408283005a00c40ff8e54806320344058f311bf6386420c8421090a11ec4ef85a912d1002e004800700020a040168e4d05063864006800f10162024018800b0fa200dc3838919123e43dc7fb80a7007616f46cc87af039639642e38d6e806f202c40487d50fda321472c400b8012001c0168001050237ec0978d0d009a04a46a28121001a393435e803504be3e747bb836b03de07e42938d6f1e0e237447090fd109e05f4005806a80630024003802d00020a046fd812f1a1a01340948d450242003472686bd0506386401a86d504a639647bb87ed0a4e3f243834009801a0024017802d00020a0c140823d00be1b4436a825304b200dc018403b80ba01aa01bc0371c06398409485e6806f048401a863f0c5a00dc09781290076153c6888f771a9100ee030803b0ac634f2030c5631aad00ee3f681570e0d00de6f98e0f0fda00da018c001050600b411e805f0daa003401880351cee02848224031806a00c471387eb006f47048224031a15e024a006c009005e00b4003800105060a0411e8e2d1c62385c71a8df700be1b5472087ed0e0e247c7fb80930252158c6a04009805e00b4003800105060a0431a84270c7608f436b8ba100be09cc13b82790df238647268dfb1c9239743f185f50e0e247c7fb8093001a04a46868d450a8a050405a800902de44ea017c02d000e00041418281047a00bc36a805f1c3239346fd8135006e38b45d086f91cba1f8c0184037847a000401786d500be001c01b8e511c9a0a046fd802d026a2034404803b0a4e14bc39d82e51a1900ee35e803501423c1a01bc001000e08f401786d500be0a042c0800f101a18fc405862d0e2a00dc2a785111c5a14b44fa8f310ebd00de01680010502001c11e802f0daa017c6fd81351c9a2e8436d9201234500be016800105060a04007823d005e00ec01b86fb00be2e8435b825304b2095c03380690e02246448f90f71fee01844638df680d3380c71a8da1026a00d4296805d020d019e2c086fb010218fc38a862d0a9e124421584210a2e1c2426c880100ce01a40d881bd046208ac2e780f5195d01a60de809480cf387c70b80fd1c4d00de01d8715005e00b4003800105060a0470c8e4d006e37ea030c035234d00ee017802d000e00041418281047a00ec03086d700be38646fd8e59026a480489a4061807600bc016800105060a0403086d11c46381c01bc0371e55018601d802f005a001c0008283101a202411e805f1c3239647169135006a13cc48c8d0d21ee303c293807b1ca1017e406880b0922251a01dc00700022034405823d1c9a39bc24886fb00bd00be016800700020a0c140800f101a202c11e86db174200bc01d8e4d1cde124402fc6d10d6900ee00082810506001c01686db1742003c11e802f0b022034405841908421b7c01d813500be1b4435a84911c321444033405f9c4600e4741403b800e0004140880d0c7e10b431a862d047a37ec7098e0709221b443b8402f8c7e160431687150a9e1b6c406880b007614b401788d50d6a124428889f48077385c71a8df71c8204d401cc7ed00634804383402f8c7e160431687150a9e1a3434980350a5a3c1c46d90f7124e23d448c871d00621c1c01787f71c4d00be3bd877d005d00c670181350b1900be316863b0baa2faa016c00700020a0c140800f101a202c11e8cd31996124437d8ba10d6a1adc36886d504a6096466b8cc319be1fb4383891d1f82246487b8cc701021bec36085c1208a333c24e803b0a4e32a42b08cdb199e32fc39e802d22664432016c42b08420c941a18f76800f0004141800f000e334c66186e1005a1fdc38389171e0a00bc6638ba10df2338c2f184c2805f00040078007005a334c1418cc30fee1304316863b092e144c01786d519be17542e0880518bd00be007800700020a0c26084970a2600b4140823d1986334c3fb8cbf101a202c20c8421090a11ec4ef8c3314c61ad2016c00f15fe001e2768001050200b470182831c3e01840038ba10df239ec01888ed109e02440178d170106024c2de81352436) (ReplayFast.packedGroup 6 0x124427a813d09f628142c480af13e113ee2c38585015e27e227ac491084e217443884fb09ea27544d691fd131113ee5028995136e193474544f590be234c42e8871084e13bc4c084fb09ea266a27dc121047e090c11b898f0612351c4c544f5889a11b44f2897f130a13ce33a874089df10f40df44e1848608f48bc449189c21242274c0d117cd139e22f89ce88db07a4404846c89c70304264c385020a2102262d2430d1511fe2628225046611fc1fd899d144e2694264897889c3033406789b6881b103445f44c9847e291c42a8b47137e02141958345197204144e744c788ba33c445f44c5944e208c51044c3865a11f2260c6691a9d12964128a2689472acc5a344a18cf2082a041c66d0105127e43b8fa0893b168c4a1446d88da113486b447f880611fa24ac65b07e911fe21386a50d6619ec2ce868b0cb6003a1bfc37f08fd124e1ac8c9e892326040688994891f168434544898032009c07782090d5511ee4f483d313b9109e32f83f58b3a4602044c33f01110f761e98dca82670f4c6e1412f8f4622f2093c1271cda04cc74f812f1d9d0c7e06880cf157d09a61928269063d0f6e2328c2a80c301fc03043c780fa3ae21e2c001101a202c14b8b4704e6057200ec01d002603c202cc67d09960162014c0290a8226aa1e1c8070ca223221dcd11304190e3e46183de871b16dc0e085f8858b0b146d143858cea28c21c1c0cd0bbe47f21a1c4cb1cc5045e15380dd022e490219cc65f05a7165c8c040a585a60b8c217409d814a027401543018e1a1bcc0ae42ab809e1b6425f86d3103d001600282aa85f7001454142f9800a37a2178c00513710b7e002886c85bb001417842db800a36ca16cc0051b6d0b560028b48859f00144a941b3800a06ca15dc0050af10abe002870e852b00144b0428d800a28aa145c005135109fe00282ae84f300142444269800a0f0a0a8c00502a10966002922e84af00143a24255800a1f02124c00524d9064e002819283ff001493741cd800a499a0d4c00524ed0696002926483030014916417d800a3d520bac0050c39059e002881482bb001435a402b800a00aa0adc04900ea141c26c85fd019212ea0acc0490971055e405862d101218ec3d487ab0da6175a0a7c69d0f91038e26a827e81b7108c20a838e818f001406d80e2807f0014063803e829b30f44138c7c8297166c28b41498b521d8a0a3c3531a65050e2158142828b0d543b24005828a1664002414592b6001600289fc8287000417441419082084a098c44707ea1212084c72f246d041e22b8731103103f622b908a81a7234420f40ad8422444c58b40a78cca02863989244811b11ac226814a81131cc43ab408388b20812036c669157101ae7748e9509c63baa033c35907aa1ed41d640418cfe3822017c6650bad00a63ce88fa80470cf4878401b8b2e1432007c7af1009003633c85f6800b0034007800509d6137c050806b091e1254014801b00da08ac01186071332056c0eb8977220a280c6aa80cf1df1008e00d800509d6137c035848f142617940e88fb88037124424a80891cc500362ce80a0800b020c0358491091e001483c800d05260a3c14480ad1fde40443fb81a91f0e07347da9175073e4632006c08313da0014248848f001a3fbc035808320f20ff405687f70352034a006c48f0922001403580a1028e056c83c8e2d092a00a41488285015a4044371800d1dea003c03381d103ae08ac7da8f871aaa3f0c88285e100d9003e04189ec801b123c248800520f201ac04180a1028e0a1480886e3052202b4716800d00ce07440eb89e71f6a3e1c3038fc2801b123c2488005014241e4035814702b6006c81c828520220a4405689c71e9e1b8c71686a312fa019c0e881d704463ed47c3800f1f86097c3038162800b124427b806b000a3fd405480a709ee0284041806b0d46006c142828f001a097c0118593136225a4248801b0052278407980d11df9008e24890412036417c111802308d608ac0e88cf71f7e0a5477e839f131a259c06689ae80471244011801b0052047c7ad82f712c604940468efc801b124427b9041203601ac726848f028e028424a800d0446003c7ad82f7005e019c0e88e63139a181c4e5402f88d63c4a007c0230052047c2b3846b21b9003624884f7014e417c726848f028e0284041806b00ce07440eb89e71f7e181c309839f13c600bc74389da800b124427b806b014e417c002901b003602840ad828920821b2c014800d00820ad415e800f01e5010624884f720be026444690fd092207440eb8fbf1f220dd48c1400d892201ac26d8289208202840418efd0576451444588b1067212441449041024a3d6c0e881d71f7e00347c8400584c201043658245010601ac24883d1000a22344478fc111be03f425282970a4e124427b80a100d6006c014815d020e424c2998efd069a03ca083c759014103f627b86110b860f7c7c8839f039a3efa002c49109ee0284035800503ae3e42069c1d71f0d020e03581dd014201ac04180ac81671b14781402f8922123c50c8a150c1a00bc50740ad891e02b426f84eb20a902b6248848f20be13dc82840838922123c3fa847b015a020c82084f72071020e248828f0512020c27b8ff5203607440eb8fbf1f220e7c0028375121d020e248848f1fde41e480881d103ae3ed40418f86815b)))) (q (q (ReplayFast.packedGroup 6 0x21ba03dc039096a19340f1848d0916088c03d89a70b8e274216dc2db119517560378dc10d0e21cc47b86410baa193c4ec45d5942200e425a864d0baa1a363bb83408d0f01bc6e080390d0e3aa44ff852913760f944e984ef046225d2343c039162e27641838ab90cd22824294873113810b6e33a82da80df01bc4f5463f85be1ff231bc367251101be25a8039104a193431f863700de193c4ec8b1710e623dc2ea86718eee3a42327c9a3060e1e5c1fd81cd0f7e1ffa037c06f096918fe31f8641896a28443008a168c7f12d441280390c9a121c2458a290cca34a475580fd0e2a28241dcc9c101aa14a41dc88748c6f284451486359a5213d439487210c5f1efc3dd815c836720240f4851b0e6a164c69886690e5e1954321854f082216d42db804f055e06ca312c0c11a61187620a89a08c2f0d641ea8de48bab00e4243848d02f61722169c66305a500e601c8a1d0baa267a2f3c4a70a8d17562f385d514522844306860113f6285c26585fd82121664029850c8beb135c73145e78baa179c92e8a288bcf08ac2f2ca23104e27aa254cdb90a1a12a415745e383fe1efc40145dd896a208451145d5845620944f541878b6e07040c390068b8f19d431283848b4b100440144b580722872155c333047901be4128a2880a7116433682ab0106014c07084bf0d9e01ba01cc0390b490b6e11189a685a7146c30585af03da07ac16981bb09ae43b2169c193005612d42eb403985b618f401c82d313e628041fa865b0c0627fa16dc6790072082c504403985a627ec16d899f0b8e161401c45d3897212dc0098e568b8f08cc4bd45c18cbe1a2a2cbc7150eb50b4e1698225134d14e63148e62877323bc29c4039890e122c205865700710b4e19c8a2905a608b4119880703ca1234245897b133e1964465886f165a18f450442d3845a08cc2d284610ce219dc4bd899f142e132c2cb82d30c7a18a44a28a090bee03ec596819f0771169611a89ea891f197424745a18156077a28fc51f0325163633f90ec8aff111c79940358d9613e401a4579869a15ce129829e8acb24342b28567904a209c64e4565921a31644108c568ab70a9c209836505d21384026802a8aa30cfc12b875c8a8f168c28b44a597ea2ff46418783192d128e399802288ff195c49a42018e621d82032c2f700ca099a00cc0190401027600c809c8603006418040c78032031a005c0190015001600c800485f3006417c42f180320bc216fc01905bd0b7600c82dc85b3006416c42cf80320b3a0d9c01903650aee00c82ba855f0064157429580320a52146c01905190a2e00c828a84f3006413c42598032096212bc01904ad095600c8254878b00645b64249803209220c9c019032507fe00c81fe839b00640e641a9803206a20d2c0190349060600c818082eb00640ba41678032059a0aec01902b900ae00c802a8767127431c8cdc80330064251423d886608f200cc35500310c8e06a89c90a510b6e33083f480330d4c00c82db143627a4116847e803300644bc42db894a27a213fc253147509a62d7867d00131354004411b84e2046c191416b88061d3c1a2875d068a0efc3a787bb168e05ac13f8b19078a20142ce871500061efc4a7867d05b609a4333855a84ff16bc25e9273057509a63a786cd0ec609fc134859f08d608da16dc5af0cfa17cc0e5857f170e175c290890b1ca505ae1a28b47077e1f0c3df87bb0f66253c3a785af0cfa03ec0898d71100a2c643b18715039a096416d877705be1e741e2859d0ac615740018cff0c8643b413083190c8a199c0cf816b176a10c42a385510766155e5298a911472035412d43b394ea28f45348359076515462a888711292204c2b28acd15ae0d6455583b38cea083c43f88b90aae0eca2b2c1bf23fa2e022accc7f037e2c322abc4651859154643e8e01168a2ccc556831f04b5151e2a3887d168236c4106454790e225244098b93160e14a463b45458cd2207a2a1c7630e1a1d92284c345008f0a7402382968a030f041dd842e89f70594031882e857f0d9492442bd8d3a12ea059c0b3057a0afa064c0c90b150f2e3de8367079513d63ca87fa89cf16c445644e1867e4352037c45916d100d601a806e88530b84168912e840307ac0c084288097080402542d588de0b5224ec6630939029600080a480631be4018407d89da01f2248c6dd174511ee1a7847a847f0d4411f40938cb6024a244c65b05a50e3633f838c805b114c016427f883a09fa0a1c41902851206393892a881300046da41f7888207da131c23b04c50c0e2048302880b19f46b642d599820b5215dc67d05750e5e6fc8396800b0abc002436d880a0db223dc45718b511e6221883e87cf11a41f3436f87f60dba236c3531a6d10ae1f889ee84ff10ac13f43b586ce1dd21d5c5af06850bbe0c7899084870a9c23c4241865e132211fc0e5075508f62308d9b1211022622b808881df0f4c2854027819e132200cc01908ae0484120823d0e620bbc91b848880430cc4264401982420064013802101e603bc0fd8654804334c409088090946124411f844d08da120486b862f248a1d641a38021076908fe11f8491084e048411b808303b2215211fc21d0922128c11f83f710a908fe1958345140e26fc4f4823f0486139c4ce89d70a160f44184847a8923075c25181dd010a0cac21384e10106) (ReplayFast.packedGroup 6 0x184c5454737889e2482393c6f70a290e5e25b86d3072d1c8e26589868e3f09a4002471d98fa184c62e47198e96001238bc5af24e11c466e286e58f7e1b92387cc0519162c5c58546d188ae18a42da881b0da243e22bac51b0b2615d2385c2590e151c360f481b708091c2e1a6875e8e1301347af4705987a2f8c2778ae08dfb299437e40098cfa03f46ea81070c521e1c00480048e071cc46ea81070f0e0abc1a6875c8a4305ac33e84cb0b3202f46dc850d095a0aba254c439086e2c321d2c5930cfa132c25483a482eb1994290852302ea064c2ec46fd8dfa2a4a2eac1eb1509124e1e9849289a70fdc41a418b88aa00ac1cc818b04090bc62ea8294817b166426580bc8437093c1a690bc838b07145ef8c550f06310a0e2cc4517c21dec5ed41c18436071422a81c11b92081210dc38d0cfe115410d85fb059a1bfc20e84d30732081405f82f08b8f171c34b4701953e183c54b46ff8c52257237eca9d0f06299a37ac71302b9171e8e78a428a4b16d486c438180020e02124c0bf059a149431741c1832e07020e2c0dd049107060e281c10b8d1bbe14585b7232e398a375c5890b0e3172374c4d50f7e17ea373c5b50bf11b962d782df0c5e12cc787424981ce0922022c04501051b862da87748dbf26f473146dd8996027453646db8b0e0082364c1bb0d910e6606e83988c47188c29a46d18e6e1eb2365c73109c1038e4d1825d0f7e1d2c071425d84b20974002430d8b5e198c18646c9836200aa361ca9f10422a82352cb4310422d1205ec0bd0376261a2eac28b038a171e124817d0b8d1546540851f904a2a8227dc4fb041a0b1c0508665069e1cc4218844d1a66442c20e82e9049e2c0c6498c811846185c5fd44fb841a041c163846b9baa1e1c1578bb888bb088c163443184560b1a1dbc26f07da361a163c20d084e0b1a160c45705810bfe39881071baa1e1c2a842c7991e0b1c1068655082e10c4334872f102e04241048a990b26076c8ca80c1009e3e74167868105fe0d1456a42ff876e2c0c59e8bc50c9a0bfc71f43b795b62ca45d5864d03ea0bfe8898384859f146c3b682ce858f0bfc11b8a9905fe11ac35180f5189a209c1068c7316062e3c649858708160ccc23f887501f6217c45188ef027a021427d8ce5076e072c16e89b5058e117461187150a160f4c1838bfa89f717545e2850b06461c541838bfb07a6357c611446b989a209c17f820d153208dc083877701fa1994597846b18e62c0c6498c810b0e033c20583e510ea2fec42f8133027606ac61142c78a6e0b1c24b824500ad0bfe1068a99189a209c10e866d01fa147c3a78c73171e39f427d8b3d1926161c19980d124ba07fc64081410c1a0bfc631451f8cda03f435243b3936612741d98e5b0a3d1afe3078b84890312040ae46bd8f0e0aba17fc59905fd0dc6450843308be0a8c1b88da68733039c01541ab81f6357a008c1ab07320042106c20d19291a6e237923c8ab7100c79f88050ab6200a143c6f90fa508361438235041909c6138809b1ab112362018250841b083419582870d362a64106846b989a0cc45e2430f8806200c52588051e7e35745b84287991e123454c820d0d7e0a1c35e822b044639f4235832b08021aac20a8b3d16062e3c8fe886f10f61b0c1378d05061e142414646c3984611943a78a5704251af65e2832f171d0a1e64786bf0d7a2a6435f86c30446442c5e28b03167a0e1443e8871165a0ae41438c728d8708ac35f44e3887a07d2013c587004d083664a84e3046a138c10686918b3a1d3c391420d89c631343618691041a2a62363c73310b5083611285d50872167431e8c73019e102c437887110f623445e28b3d08fa04141e885e5132e08342c28085033e318c0ef880501c2145a361c4e3045a2c0a360c0c110b51afe25a8c8e89c7323c41284e3189a323c35e822b0d7e16041a38f108d7f12341a3846b15321aac20a8b03171e03343c285e48d7b112424686ab88022792271c6ab189a138c2468c8e89c7323c2008a990446138c35e8bc5167a2e3c35983848d7b08ac58144e388921ccc1a78687090a318c5e28b3d083a162427182ec8d770d346c946b594621ace88991fc8d573134111822b1532323c6398587167a2c0c5e280cf020a1792352cb3d178a31cc2798b8e8d471a8c06880cf156d1a8e5bd80cd15d51a6e3a7859d0ec5117622e8c2285af202c16b44fb88c22cf201cc03909f5098e01c8262802300e40084693807220ba348c82319251a1e1a7848a8497112412546518ca21e0c6d14479865e0a8c23c46418f161e6c15745e5a1720ae209ccea7027117768e185b3051900de01b80f31eee3e92121c33f0485175622f8bc48b8f148c5ba45978e7a165a2adccff0df209bc3e94131869e04c225ac825189912364108c9289171ccc419448784b2156a1dcc66d01410bd643e887f106e22e417a4387892e176a075c7310d0220240f483870cd234c428d85931c2a1db4369883101d60abc0029171099a073a192c25706490b6e157875a84970d3c125407b849e48ca037c6d3096d00e603d82db1d5201bc5048039248a1994246406f80de288a01cc039096a1934243848b0e2a1cc41dc448d896a183c50842db945201bc2ee407b80de179425a406f80de17545148807007212d432681e3091a122c200823112f601ec4e088bf05b6)) (q (ReplayFast.packedGroup 6 0xfa3ebc43517311f26595882516891f065a1882716551ee6570882716151ede3a7859f0ec51ebe5e68821179d1eb655f84f314711e9e15c852917311e965f2878f0f47167c15787608bbf14a406a85de8597110c38d88070a520354437887504b6231445182ca8727111476c82b902e203041c98d7905d91e16616882118551dee5cb882117311dd66028821180d1af65858821161918ce0f1887724c10e5e0f19261088221da100c59f020e375435e820084bb18cc4d183970ec61d2c12e476d8eda22ea3b8c7a50bb51db66e08b368eab2964157436181a20d823a9c59b1641127e1ff87650a86127c4014749838e070c14a46d18da2033c0688aae8da3483c51646cb863e28e406a8a528b071bac2c1408b82fa022a245c5af0da111fe199847e88530004214419b86a6066a1c4c34d09150e061c48380876f11bc1db4271868a09c2246c34d091915fe234857e89cf202c27342178866085a31bc4570d9513ee00484fa866f1ef431b40c582420312038c67b066d00f601e8070870711041c146dd8f1a1e7c31746bb8e961efc26a8e0c8c93117c52f41a588a6069440d40418f860102317c2af057517fe22987a11031127e394862e861f11040f18359093d086e4138b9680a3393c5d8404d84be01440268082808b010c02241f58cfa182c83940bf957a085c5a640218f2207d2004c0210892347c004403f854e00fa004c009017d066e057827a80130024010834f0496100413485ff11ca1d1c0cd40bf8042002405380bf0d850026010834f089200241f98485083a0c3c398821a801302fc0108449069e34cc18783b900122a7c54b8a6b1472185c53b430f817e1b0c0108449069e34cc187434b901a32f2039c07303a2134205fc0211afa02fa078d24d18cd02fe05f802106962c4a05fc67d004208ac22486491a6602fc36e868307fa442c20d841d08421d2407886ba8e93008411582232216116c20e867d0c9202fc36e844901f632ac17680bd0e621a9433a821310fa21c438288210c2631a238fc0cf09c51c1663e8c9d165a2c2a35dc021221611243248d33017e1aec59d8705137a1c3e0dd85f48d7700841fe8649053903c60e881d7013602bc05192490dbe134401584d50a4649043e786bb000a47ec2da85f91a7e041c2ed80f08e0b19f459d8f6f1c85149638285fa84a31b241a140bf817e1b740108649089234cc853857104f607441284487904231f205fc0210892192469980be84a317ec2928e62817f19f4324802108920ff42428251083610743a588e504a60abc2da848703ae074404d92490bee00ac2b08569017e0b943b244878e9608ac13d910d003a121c3a98126890f1124176841d221504e61c2810502710cf687c88190cca498a13dc3fd053900fe13d8487007e10ba011c33d054e112401140c58006031438a889c890f0d9c13e84868c172024332860a805f16bc01747098d42436a19acf4d206604a475b42f7a08e3b0c0948f6280cb0bdc1cf833500c91c162da87ca85a719f416942bf83be17d40c941c383860afa078c66f01e23d748d8402380461c2417446dd8042192436e8803100a3cfc16c87bf18321b5400245138a26201236ec4010041144e28685130a2918fe317863e8337200c0cd88048c930d3c0104513809239e2268c5cf1ede17ea0eac4d11006144c0ea85fa8c6719f42cc84cb0ec61d946dc874b04b1003e79f800e83371b5431741999ef201de03b80e389ae17ea045c02b073202fa020c62f1ba218ca010c683004222bc01080090aa1008634180e3004208242b240218042066407e8be5020e1e3c157800509aa2e1c398808a804300840cc80fd0cca18a4398923701c61a0c6fe84cb008208da010c1990e62066c413819901fa199408387770e6248dc071814d1616322c3878c05179a161c09980cf10ea0cc40108c2b10be2d0c652837a842f10fc21e8ade8333038c0cbc6830ac9038e0048d69032e038c10b81990e0a2cac437887b070a2ec419f874f02d62144723458d899614860578a6c8333085c2c681990a42171a2c6c0e317c631646238783087e30f432482170b1a0cfc3a785ff88061d7416c88028b1b038c5958bb1070a21f44a488130e2a391c2cc8740842f085c2d79271165e06dc7d9858d0f76173c38f82f188061aea10bcb2f08560d3418741c18a0613dc75d40e38e0635a441280e3180e065e1fd875481c720940718b4518fe161c2198197161a1564067886f004221ec5e781c1216605ac0cf8c8d0e9218346344197904a038c5a288250382065c64685af03323ef42e341c188661f0c16c8c2d07a6061c5e7819b867e36b20cbc825032e10ac616419788660f4c0c38bcf022e183463486990db9061e230876c81c7209463f8b2f179e0cc422f8771180e038c5868437081621c4468847d07a21d52071c9a30336061c07187bf04ba1dd41cb828b05e2166410b8b2081c7061c0cd819705160bc410b81c1072e038a0cbc19b1346113c33f80e7032e0814314877b0eea13542ff8215170d1dd612e877500091dee3a582af04ba1dd625883968ee320945978bcf08be0cc463f8587086608745868559019e21d4438885f11a204ec23e80fb07a60dec616476d8662252c1c24769929e08da3abcc470c1e315a097c665025d1d5652c89a310061d163df80048e830d343b24739953e) (q (ReplayFast.packedGroup 6 0xa8c19685290bbe21bc38a859f10f617fc40c82130f1e03ec317412f8d061d5c0978564895705342558229095f086c2798884895708a427d41978066065c4138b42832f00cc595406d832e12ac03684af0a1f209464a44af80da2102255c1970956209c4128b0f192112ae0cb8c4910422c3c6254197961e065c2578825061a12aa257c197061a0e947234197961e065a255c7610c1a3232207c40f1916183463340598b2a0162236c5af0cfa132c2cd80ab0a1e12bc1288523021e15da02cc4cb015601642878111021e12aa1c9c67d0b2a491a130c599164104c65cf882f07f600cc130844708da08c41f2824b069e04c400484fb0456106c20e845b1cfa09343238bcf16362ea45628909034e0e4a236c78b17860dbe223846d06dd1e2e5a58843108a08c452f88bf10f225443068bbb06821e2c3bb85e917811e2e222864b0682168c3bb879b0f16204c38a82da908b08ac562484390862f3a3aac59307f6268c3aa91de90871e5c1a0426184c220945d844ab895600aa130c82f09ba09845d7482f8f5e20e45e6860f17851f5e5e688271761191e3268647158111b620d846c832309845d84033832200cc1118bb083230644019822317c5134630484d0808f0a5c0238ddc8f6b10548f54191844206423c8c6090c0e30ca0c8c0330322088c62b86830aca20e43078c468323088c019819109f60934220c601188d06468738a8116d6014422082a323fa033443a88a3058609144d58c4703220d7630082c683230fec34781b71346193c37487910ff629640ae82a323fa033419782af10ea0d74451871505862684122841d01b6064414a47a18c02182457c47798c02181c61746c58f6a30b22b3c71b06b9147e197835c89cf0f5c5e944d18c022fda261c0e50e6638ec11f44398e96146c27382af035212cc66a43f98c12183c57a4033844200ca183c3f90ac900ce1838033104e2f32183c033060e0f864138c04860f00cc23b8683115e0c1c01983e1001220e470e43e1860e00cc23b84530caa08744138e2f10720cc422f821b0f720f840a682a306ba033443a85871092142c38a885f08fe09141e885ff103243e409e80fb0f1e02146af82af1c562e1a207c6130c1e31821f0cc8b16160f845cb43078ace00ce183803309f60f941608438860f103c52f840f006629ac10e8a3900da0c1c38a8a5306462a42207c033081e13745cf440f80661374207821d159d103e01984dd08ee103c163833116ae0d7438a8d29087318045fc440f886e07bc198867f036e2d5c31a82a323fa033443a887110be228c46881b30586130c5f9824507a2161c23f813d01f602141bd81df1be2134414d435d85460e0a182cb0d173247f45504033806609864128bce806703fc019882509f609343008c8c849b0fec00340338a3e00cc07fc825180d00ce1fd833108ee1fec3bc821d08ee1fec4128c7f01a2161c1518a2508720cc422f87d501ea1fb42ac81e310920e0c23f886f10ea210c12286c501f603fc08188a710be357c09e8c2d010a00cc126829b110e448c130869312320c141ae84911a2a103a3bcc2a307f608743f683830e2a164c3208804887310e43eb4761874a31a2162c43f100e2524162461f802e004c0e441c18c3e0704422461f89e213f427f8ebc897b3b0c2758ebe86e31b3492a873a86af1bc40ae415182a20d442cf87310ec905460a884530caa0d5a1a4c59f097a167c3d0415182a2216c1188bdd0ef22fb20a8c34902a23aac1ab415184620d5c33481090e5e205c3bb8151161220bc629415186920d5c2d3815086af08c430f4349972a300411883570c3e1cbc2d3837106921d821b8cc9904522c241b88bca8ec3199440b87610f3e1e3412b436586ca06148c9437183c610ec629861f065a0f6421a837111a10d5e11883568c4b0a8c22085de86af30041ab8229161232646138617190d0d5e600862504520d5c62944cf8c2230c21abcb091932321c5e583d90efe18144e28c8f06ae06f41f684ce8c4b0884312485b8e5e169c0a246258452189242bc5170afa0a7a2eac67d0baa031a312ccb70876314c5848c99190e0cb41ec8d628c3f314c3bc8c7886e318940f8c8711d1607c430f8370906f220c7d5404d88b219b491d804c8f4b1cc41a887a5020d20be6138133190d1de63bc87b786921eda3c0c349015249f23bccbcb0ef21e045ca8c0108a60c8c38a85ff10321e3c1aa87a28f032e5422f832d054610dc285884907b209149198c988ef308a458443a987e234a44178d42854b0d540548d58812f025c0154183830606440154263888a201c1ac81730ef20de43c0883707520a9413148559a323002154c2a9120514d607d87528a33146429a42cb85460b2a425c72d0ec91e861a4845310361e843c782570ec50e4e1c9887c909303546628528908f195c06a81f70a15211683e84f91d850f1e03f83c68ffb043c01546418c821d6a261cb57173e10d621a845f09851f6e1a487da85ab1d3c16a415186aa0fbc3b187650a861ca412a87fd0f0e054467f4841896a312a1c9c87112920e4a41fc36d1b4d20d65228529145d20be394872104a90a667f58298902b0d143ae47fb96d620945cc411d868a04723fcc26905bd1fce36786d31dc11fb6570882516191f9e1a2874d1945086e10d8b6a8fc7444c93047db8b521d343b1403f8002) (ReplayFast.packedGroup 6 0x2a5a29ac01314bd12d61a9875c88db004c54541e18cce07821a4c385020a119c41b4311a172138a152c2a30c6509063518241156d080658b8b78829311241a78d36828b0cfc86e411180260c42056c43319cd004e11881490d06004c2b28201104e324c0888201002605244138c930d0615940a6822916160d2405682210cca2d0c07e8461043614a4437887b2166051410940ad80260804413814906921a0c2b280ad054a30121a4c6750b9502b610088270026052464982291616322c58b886f10f6183463382211686118405685350425044633488091a62146c08885d4854b00a4089874f069108060a48013189a08043ab846d0c2630d2100c01318ad051607d819f0b5e19942cf87530dba3ab440b40138f6e05140098351080602a42b988031e7e0b643d14013829200a40a2842b054a100c9198803100a3dbc0098326828b05240a2885b096905160a484b50bb22f146398229160605141008b8e8bb3052462644b5896a32522d4c8071b4d05261188148850f098c409404791ca011c6cf825f02ab004c8864149829205543a488390f2d05560a4879b050e1cbc260879f0f1a34c40aa87a2850f1d2414388270bb216a43038c668bb31e6c0a482870e9208a43dc8665029a1e843c680fd0436209c30385d918cd1e8607e821b104e1e822ecc5d90e2a073419187db17991e8640d88170822105438a925106462f323cdc7490f2f178470e47918e9e21423a4c1490e921e3e2018d2c8e931d242d487788e93052442d87490ef3181c3008c608e4f180457e428782921de4143866501fa16a4055835510a2145c28a874f0afa489494b4287850e1e422ecc78d0f3e0b6a143c1490ef219942f08795075213d414385a90156201439387d30b6207642ec42878ef2052427a8d2907521e5475586650bc23ab42d8828705491de60a4885b0bc230fc3bc85a90e9302ac28b921b246503fe07f8be282931a0c2b28149089709340a5c60106dd0526341856502960d44300836f0c0e01f42d480ab029214542a186f305be3a420a5c6830aca181c0a5807c85eb24240d381e5086608f41e9835905e901664038bb10896303200bc059002e09422e5c2211685130e3998767098508061a8820084a316dc12844398b2610e2028ce4b00a1130e2d384c28a671cac419450788e21d22231c4610a650e4e22689e480db1784036411182220e4a154c131173900a61b5802881b3036415443c58092141c81385cb00ea0f1436988ad09750bd623182f48ddf07a437740bd8cfa02f22fed25d0bf906ce33e81b28bef129c74984e302e203043c789410d9a17da3c7c94119ba16c43d443db9d521fcc25b40ad833e06f41ed86750159052e055814b0afa48ca0eac7bf03a91e2e0ec80828ec307fc2f181d30dd103ce07980b903e91d561378cfe8e232a1c16346bf880602bc42b46b5831e1a5c2a680828a67119c5d8439d8b260e721b2d09f20fa14cc77f41af835e0d920dcc3f10372077a359c70f02e9191e054835502c107ae0ce81eb23890f367a283cc8bef2a2488241758b5e05d4305451d8cc607a433f81b70b5e17dc34a8711101a14742f745d7831e199c7d885d70f321c92317ca530b0e2e0a310cad30065187e15181f68c1f1b2c54845ff85be20122efc0ab0bcd166e22f8ac48aef181454f45678c3e3a0488a80f68a4b188411b450f8d6627da257c0a924f500de3a7867d074a166426580371c09069633692370e420692255cb8b0c022e3a229cb630c022d921f2c3e50d7e114a24ec3f313c90fe63d083f91601114e5c683e58c0218245c4436186c22a945884325868a0c921e3c83514f10dbe623882519190c365568a3f24c22c52156c0c70aa501fe28d849c80fb30d44128c6880d30f1c03f807d00d1097629285f6825f0ab47ef4029805209740368029026200cc097822b04623aa454c8e7d167a28c443e8871061a47f45c7430d956e13cc575425d846213ea097c231041901b6014806d046200cc098812f00120c34115825d14a6002433a8a3110fa21c436587a70f590976097830d001209741f98a5906de268c2798a970cfa0abc05e83138c1a2a2a186c12f1072193c004830d172e183c5c5430d89e61c02097c231025e0c341158aad168a28fc58a832f0acd0c3632788391686183c59c412f84620022036c06d005204c40198231001204bc11582bb95e619d454886b5170504be118800907e608ac754812f04bb19d435e877b0d6a1b0a0d1cc8d1042322a04fc51b0b2619f42ba81a309aa06a40ed406d805200cc036823104b9025e04f809684bb2ccc00483f3045604be52c830d134619f42c983a50eaa0abc7088ce10aea45c426a81a90aa501b65998ea90d4900a60988029058e04bc12e806d0452143c229879707ca206438a8b8f06462c0a036c06d005231ca12ec4dd108104be014812f104e324a097cc4d005301b40988033025e193c25580290f92097411487ed028a01ec3fd414586461c542cf8144805312ac32783fb1346497c3e48a5904ba08a40148ae104ba119c3fd852910de167c157887b06260aea12ec0090aa213cc3fd402986a200a42cf825c8957193c0cbcc3d104a31fa014c3fb0f3a00a40ca80ab0b52168440085f30a2904be03681310d06065c097814d095615943dc84af0f4a13ea257c43708a6119c33a84af0436))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec042864d0d0615943e08d5f00ae055462b8c2b08be03ba0aac827181a185c62340578d02202433290f9102e104420a8417248246cc16e81cb00ae125c28c8830817b1a0c2b28655082e19a42608013073a0b3c34087c0813f004c05e8155013e029c1b484fa840311ac083409f845602f404f844d06d610041a98147034f20144018cff16e22dbc7c78f1b03bd027e0aa83fd004a027c0098bc10da2161c07a8bcd0fea184c5dd85991dd9055605e809f004a055405383b9020e1cc40d38dd50f0e1c6425a41a7802613ec00481a70446080427783f882ab02f404f80250456004c07a844d028e0d4c1fe8223090a116c1368dc10eda0554579858704222a8c55a86010c1a09045588599093d08462798aac82ab0554108826484db004c07a826d15e62afc19784f301a23b7459283d5155109b63268211170613bc132c86f10f60e1458a4211865e0a8c0668edd19f207da100c86f10f60e1459a41a78c0231c20aac4ef23fa0802061c0c315e613cc3048aba8187004c01382ba817b004c05e87af0186002427d824b01960aca061c0bd0f5e0d4c200836b018610ac0a48803100a0c9c3df815519fd030e05e87af06a60dac009820d0c0e2eec2cc86be817b08ac111809f06a6009400982110012112427d910b028e107422d8265019602f400984fb11760e1443e887f10e222e4303830501862b9a065c5a5068209b40cd40c3834e21c40f2843d09c63a4c06080cb01860bb438a8559087a252414342658d4a1af43c2838500ce21f443884ef18f9084604f88bb06a611dc0128265061a0b6c1ff821085b70994151832f0876004c07a88bb05b62ab41b08b2503c6498467c8d88842322ec18687d5065e004c07a839b0856083410883611dba3b8c1ef8fc10c0e2474383430d8d4a1af43f18384860b22ec56c871f18390b6e00984f30575099658a8013070a21f44388e710575084628784f315e505265b88802822315f42c9919502be3ff204fc22b0446027c75480250026044410684fb02922c6c562867508562d2c5d491fd08ca21bc43d82110426067c07d83a50cfa2a1c5dd87470c1a2f0c3728694829310ac0128149155a2b640f28467070a0d6443e8b0d0b522afa0a4c42b004a052421e864d03c60b6c437887b070a2c545928b450546099216dd261162e2e2a0a4c43d0c9a078c215801302922c541868b25168a0a8c4378265900e36320a4c663087a19340128013070a21f4438894909c63a4c18280c102e243043bb826482230444562811105b605241b4c60117850b6e34382b38c0e2eea0a4c1111636027c200802500262d2c8fe886f10f624243038ba9177609e41d94111813e00940888149155a27dc43e860705661a1c57342b392923aa45868abf15fa2b9c328832f0692168c2cb41499d522bec0a482610a1e098e3008b3884c318045c541119ad200947548111155a27dc43e846703ca004c5868abf0c960cbc1518607058a2b9c38a83b28223027c012864d02220526224834f02921a1c399841d05da0304271886f10f60e1405e4111887a19340f18ea9004a004c0888b15173227dc233887d10fe21c44a488b909c63a4c06080cb018609845af81a704c60996132881284c32c54326809f0ce60b6a088c50f0a3e1c541d980bd8c0e2cc204fcea9004a1af43d7809f04461a9204fc64d00260e1443e887124c22c5c3bd81a309f619341b5838510fa21c42fb860701e10096012821d013e009405e8223079614d40098683115e2a44540864902220b1c27d842b14a638840778260822311b41e580130d0622bc1608d2914a61c545488323150102f604f80130d060424754872f09820f2c4578d290eee172c30082c7017a10ac13040bd82662a02012c09f10120dac0098683085a02f4457811103ce07fc92e8459246e2bdc354869d0d4e172c27a84750c020b1c2f1878b004a0acc1b444f587e209544014111817a0442187c30f08d90f1e1f88804861f004c34188af05820ea413084f512121ecc43e83dd10e20f1a05ec22b002628fc0098a5f002610b405e809f1b8211dc40784670aee2a6427d842b002603d43ea8a9114722a5c4148a530c1e29dc30689570546246c18787071a2915de04f80bd1b8211b6009846c8a9f11340a3446d8c022a5a05ec0130e02004c04f842d0a6a153c2368a99089a1994922881b0e521e3415780bd0e7111b6115846c8a9f004c51f446d88da004c2bb8a9688db113405386651a76004c2368a9f00ce29da236c0131a660cac5488a390c4a294a216c0131cea027c34181091d521cbc26088af147e34a43c9878708c6172c1e58601162e0b1c437887b042603ec1578a868797004c51c4261802629da04fc6330bb214d40098a3f08ce39d404f842d041a13ec1e5887b0422084c0cf80fb0a9e172c306826108d9153e00986c30dd210ac33e855108020dac34a87bb16320abc1a98047096910b600985510d86100430086070b9611b42cc8b191e7e0abc21644b38026160a216c3530ec50f2e0098e9b147221bc2ea84e285b7198c200851b0b2611a413c81db0a9e030425984e310de21ec108819f07960b6a13cc2791005027e00986c30bce08341d2867d08da18342e5866305a610b44058439013d179e30086070b9611b405785e68c67004c11185508bb3004c11585508bab004c30745cb8026) (ReplayFast.packedGroup 6 0xccc8fe887111a201743008607183e24c4630408d811a0f2c05685cb004a1d3c0098a91068a205442887150b063c7c54540ad80fe023401280270122004c3ca8635058e0c3c51f809f87622012048c07f004e004c048821b09f603f433284410c02209c6454091804e00941b582b5011a0d14048804d013e1d3c428840e813f48dc3908459068a078417c87e704e60a62048c01300fe0094341876900260d1416386070c121d3c4288c66811b009c01283451aa101fe012808d004d01660098a52806b004c54840278d0600d42b28027004a0dac03f8345080602bc7488059001d01fe013803506de183403e40598daa0a7a01ac025006a009c1ff836b001e2014366874f1029015e299800e806b009c0d18025068e1d3c428860d01e1009e34180350aca009c333802500ae0cfc22a824303c203743c885d70b6609c40c54057804a1a0c01a85650026015c02c8683006a1594012836b0bc2156a02cc345004900d61158027804e00d400984fb004a0cfc303879100f900d60128449067e004c27d82230d5634cc35286c30d7a1e1432680671212327443e8871165a138c24380c10945009e01380130d061594012803500af05ac1064035804e0094303807d068a1e42013c03500260834012802702d61af2013c0250026083401388bb01ea05ac012834700261b0c3bd92610e9e339443a887911de254442880130d86033425980f10c261c7464e85e902361c6c3bb8193070e14da01ac025068e00d402b874f0c0e21445734057804a0d1c02b805908021d3c303885118ba2ddc63480d10e36344c12d4059804a181c3c880f080af004c3618a911542183c529871b0d1a096a01ac025004f0d1c57140258026027c01a84fb004a1f5c0c882c106d10096009803509f6009402c80570e6203f410492370c8a199439383310c0231c42c384ef019e009c43883111672234407d805d1abe307a02bc02500b2004c01a84fb013e015c0a5845505de08740f081970f92030436d4057804a0164009803509f6027c03f838900ad01fe3f6864d066210cc41281970ab2161c067802710e20c443e488d101f601746af8c2c80b3004c01a84fb013e016407e86650881016602c809f002600d427d80250296004c27d8b27187a161c22a81ef0d0615940f090f50182132409c86070656021403e8a6d0b323a44266854305bd0166341809f002600d427d80250fda085c02c8c3d0b0e13bc437887b070a181c3e4807d0c020dbc2b28c5900fe0cac20180af0ae635644018f3f0df2001203fc80709de21d4477885f10de033c0f185e5027a03ec04285991abe29b428b8c0d099a173c24b84ad1b1a001429b82fd0f1220448144059806a027c00984fb0c020dbc01a8733002613ec04f807f00af181c03e4035813e004c02b803503220164562925d178618043b082c680b300d402c80251c96027c5a5864d24c221c4468805d1752064402b8013075210ac1ae8bc280bb0f4c0564059813e2ec401ac057006a027c02c87fb24ba009402e8433043a2c540c383d10bc612aa02ec09f00b21fec01a810900ae497402981ff16c6114c30681d516c101661518025065e00d402b805900ba04242c792370f261c543908091043a07fc92e8b33167203440bf88a5119a2b9459880bd899a17f2048c43b09e6061c1e984f51839017601a809f004a0174048819680bb00d404f805d00b22094012832f0876015c1a481870e7a0f441e98c2d04f2336202cc025006a027c02c8109017a07bc87a40bd89e630f2048c4f300bb08743e44059804a00d40f7809f00b230f427990f480b3027c62c803503de015c87a864b05460094197809f002607942318385069221f439e8059058a10ac38a82c70c0e20ec03e40518cd202f201ac025013e014400980ef006a2dac55f843308be193402e8b830c5e13bc0678027062221c458a80fb11a211f46af83d316bd017604f8b6b00ae004c2608eab0eee2e2c099860116be10ac163403581de009404f805100ae004c151815501ea00d45708af30b3603442798aad00ba2bf40488ad906b20f4c68588d1080633f46808da68123004c081405d887634a41d4871515b20b241e988a111a2342a01ac01302aa03d4151843b01de203c012809f00a2015c3ea836b0d06193493080cd0a3e21d443887151146234469482c3048a08dc048845f086a0f441bb81f706ea348467481cb03ae03846f88cef194e0a6c4018d0700ba3dbc01a81038c0210ac22e4091819a0a8c21d864d24c221d445182c3048e217c61e8829188e161c4ac8311027a213c081860d012105560128057013e0144077815509821e1c39a8eab002606ac1ce82af199106ae59c8601073a0abc38841559d561cbc1c2834910fa1cf443891fd15fa18343ad85a315cd03be012809f00a2015c1b587fb017e1fb4151864d24c2033428f886f10ea1c5443d885f11460e1416187c9048a03bc0cb847918b2117c28583d30b0e11fc0d58c2c81df100c326809f004a164c3ad874701de162403e8805015e1454401800b0a8d03be3408311027a03ec0428d5f1c561ec202bc09f0fae027c10d86830aca009402b8109029a13cc10e87c0817b1a041ce82ce80af009404f821b0f720334151832f08761934930887511460b0c122886f10f60e14477885f07061c5400980bd029a03d42c38311027a)) (q (ReplayFast.packedGroup 6 0x11d4102862d085e1dbc3ff40158cfa17ec37485f90ae2158c2da870a8013030c22a8013086200543dd82d9003e022c153833f09c200240fc81b12492106c13f83248117007c00a80130862030c3e18f6f0f761efc1788004803f030c13880c30806005406181e708aa007c00984310f86087423a8041013615e200ac0130862030c0718455002a072c0d88399040a18ac246808a802b004c21880e30cfa0052071c013086206ec07140158bf20b3437f85b70029032e08b86990315030e1168af70ac902261d585c68027001c009822d02c60242009c22d002500a633d8642802700ec115800700da004c014821d1682309c42a835902660eb2009c013011200a205ecd8304de0bc412b4029805202b6407856481130fc41a28d0504de142416a4029800e00a40368c9b043a001c54d866d1682022461382ab01fa2e52044c58f246e1e4c39084f4805308740038013006e00a464c8c5316822e541ec8ded0cee019c20f8c27119e21ec43180fb0e9e496a014c0070026079c22a8c9919362d04044863700ce094c06e8029184d004e1168012813f208c6024013800e004c01d8163006d023601a88ae8077001c6004035800e058a009c21d002500ce4118c8a802708b40038b41045a001c5e5808d013e00cc01d822d000e063c333846103ca10fc403836b006e0414198803f13ee0f4443e8881114222a442a8013172a201440184791f5600d43cc8c790e7a030412a82790f6a081204fc22d000e2f2c00380330122118433b81e5007610fc198803f13ee21f44a48c870b5a0f0c32880070e2a228408281e5100e027c5ca8479006a31e406083ae813f001c38a8b270e8231e42c0852b028102461168036811b08b401d880f006611dc2b2407f800e0e4203ec09b04ea3562009c45503c2063c0d78013073101b60038c52807708b401d8059800e2f2a01dc22d007500fe198845f129627da01dc007193600cc01b80071682001c19884590cda117c21989f7047a21f443d86550b1e48dc07e88a1119e1c54366872108fa0f6401d84f5184d00ee0038c7509d22e4201bc007153500d6450883e8067001c116822b18a500560c58015011500a6153846f05ae095c19f82a708de0b5c0a2827d007e09641744025836a3fe2009c09b0371002622a839921a9001e004803709ba002401b8839000e00944a78e1c800f002401b8839000e00d4009803b104e2d0c02c8b38804b002401b8839000e00940198263005100ee0038035165500de01d821d00da02340128035006e002401d803305fe024423980130d0601f403f8bf30b0e11fc07d80f9058e180404f8bf8811b009401d8033001200d401b8013043a1a0c4a7809f058e18045ed407f804a188401dc00701dd00260128035000e1f2401980ff0d061594009824d015a0dba003c685040e00d40098683000e01fc292800700fe20e401a80130076086c0048e1c807700d4003807f161e053441c806d0cea009427980d1026200ec0d2874d011a209c23083331916050430680fb1942319a046c007007601fc587883900a6069401a8c470c1a30d42cc84cd0a1901fe0038035004a00dc01d925d17f2183405e8be880fb0094567403787c22f8a003c035004a004c341856501fe09341b7807f000e083427d860d00fa00ec228818d006d001e01a802501fe1a0c2b283fb006a009407f86830aca1804003836e80ff00d401280ff0d061594225802880db00d400986830aa222bc04688390b960166327835c8077004c49b8035807601641f98a71007600d402c8839004a03c4019806d166901660818035807601fc1f98a7100763aa403f883901e208ac1f98025026201b4014803500b2030c19783e4806b01fc1f9803b006a0166127847a806b01fc01d80f104560f2c75480350052004c02c852910de21ec484854f14ed01fe01d807f0402032a03fc03b004a004c06582b500fe13ea065c22b0122023401d844d004a2b3c8fe886f10f60e1468f8130812300945ab403b804a02440788033007601b435280290c0e04e40658b3082730244223814681e3111c24e403b8076024422383f313ca03c4126802909a61de201dc091088e0fcc4f2802901e2093401d826081e300ec048844707e62794014877b0c0e134c078403b80760094048844707e6279409880290a1e08ac35e824d0e4d04ce3d983be8077024400986c3007600a4126846c81230244081c22301df009458f4091804a1dd4009809116ae002412584fb0c0e032c5f44091804a02441158ace8123023433a80250eea47f4437887b070a04c41a386ab082610543a7902f01f6084c1078465033e0dcc5ea408d804a004c535407f8c1213440538b52804f2c6431f4025804e009404882ff011a01fc92e80bd171618345bb407f804a009c04882ff00fe004c0468683013e1a0c3b484aa811b0094013809100fe004c046925d021207fc10e874d020603bc05e8761058e391c73e86eb0c020ccc59c8461047a050460f811b81f6496a077c1030212497400980c101a203bc6384103a4ba004c2e58313017b02f40ff40ef8f16178c1ae408d804a01fc009868301de023408d8afc815b18044a782c6811b03bc0468013004a01fc3418133015a040a099c02500fe004c3418c4702371804081c769058d03be0098025004e024403f8683013f1e5404f8236815b) (q (ReplayFast.packedGroup 6 0x162158225038e00d410e8403036e1ba4110894f044619fc0f481b30c6a147434a87bb1632009c002834b002a02fc322818b019600d4930887510e2228c468825902c6075423c81da84b3098c061847c839b012483a41bb8bda12e402481de836708940e38035043a088c0dd81b3020601b20ddc403050e071c10e8225036e1ba41118f3f100a06ec0e6879302ba0abc4d0875b083a10548d990f90ac614e20ddc8050eee062c0fc80350376040c0d241bb806a2c5c0bd887510e623bc47b8103037609640ea4287899616641d285128497088401b41c78442089401b40d9849600d40e3837b03d210140ff80d9037218440dd848b068509fe4d183fb14b20012125c2210495073e0f4851b0cd217bc0e7427d84fa13fc27e84e51d8109f625e850309da423213ad05720ce14bc777426987c64a1a130d21f0972409c2a242598ca6161424c80cf0c46172211fc6cb019a2bca072c48d0529036622b87311baa20643c380050d4e13d205ec0bd0f7a0eda044c045046d01ee036808d02960f6401d405783520ab200cc6cf0ec9005e00382310aca01ec11880070aca005c2cf8355045208c4072823f0111005e118801700320754114818d0cae069400381310b3e0d540ff8783162e21e44a88da30e2a1d9200cc59f06aa08a411880e5002e001c02b8565047e1aec425866f000a19f406c880b0f7616d46dc86990e1e025c0c08019232e058211fc84b04d218fc357800483a716bc15f40e5846208a40728007060e0222072c35103a608c400385650b3e19f4374876501570b643738258802f130c1a880e50b2a02ac1188161002e1ccc3b34017821e098411f82292416005c127808884c3039439985a70aa505463fb8260807b171401e4007800e0542139c007094909c60038aa684db001c6d84265800e352a131c00712bd098600386b084af001c5e4424d800e31da125c00714f9091e0038c748487001c5464241800e185211ec0070c31086e003882c842f001c4154213800e186a108c0071749083e0038c0a8413001c6124205800e309a100c00718d507fe0038c4083f7001c64141f9800e321a0fbc007191d07d60038b2283cf001c58e41e1800e2cfa0edc00718a107560038c388377001c61841b9800e313a0d8c00716a106ae0038bec834b001c5ee41a3800e2ff20cfc00717fd06660038b5a832f001c5c94191800e2df20c7c007172106360038adc8317001c5844187800e2bb20bfc007159105ae0038b0482cf001c5194163800e2eb20aac007178d05360038c788297001c64c4145800e2eda0a1c00716e5050612e874b130d04fe3d586e082731cb41754133816a04fc6aa4131800e08cc6284117901620340ae4111850a0c82084c41112c9040e0038c9b1612309c6008493190d03fe03a84d881e7001c64c8c2707aa3002073c00702420024116816281bb1504064920a8113001c6298057800e08cc60080070466039c11080dd06aa05440448b09191e2d0463c8c871bea309c30183f100ae3192073c0070466054464d80dd0442001c2cf823306aa05440448c011612323c5a08c87115637d45ca8c2707e2212c00740dd81ba08cc0448007246631e433185df0986044206ec007011208cc0a880dd01ce326a074c2a3108d039e1108007100e37b41aa8c01191e2d040738c2705ea1edc5e540e7800e078c0d7878100fa2f2c1658b9501b2123401540dd800e08cc584408b800e05442b24089811208cc2b24089800e08cc0a84053800e08b454d822d00da0374335808b002610c40f380e7000e08741168ded011203740098431011600240658053083e10ac0614053800e164c1d2851b0cd608b4468894901de30046438c650f06194438a81db15e207ec074805301e3077440240ef800e326a06ec08b002610c40f380dd0cce039e521834b0ff103761168037000e0374044822d0012039c5b38bdd188230c46288c390f06034438d85e91e322b92073c0070112087411680130862022c0048b551bda032c199842b018611f44688949000e300464d8c79190e1e0c2f440e3800e2d0206ec08b002610c4265859914da077428940cb800e2e52061c00710a9022600984310ec2022a041c0830111022e1168044811316fc83787e52159020e3bb87d90b7e1fbc8384045808a159203cc007189e133c6204045808a074c00984310f1648dc03c86970d6a013c04440798b1e48dc366804508b219b40e980130862079c93188f30115014e0298ec709fa3b12029c50309fe428a026c007189e2f743bf8c40808b159402681d7010601142c792370d9a002433680130862079c08480f2809b014c06181cb246e020c47e804d0eb201e2061d2370e42163c36684590cda004c21881e703be063c931808b82ce0b340fa40798382007a029d2370e42042422c8013086201343ac8ced0a2e0be4029404d8012013414f407782563cea00ac015000e2132020c335025a04d474e4015800e29f4526832d14b5002611580130862030c22a81e70012005402082d9067e13840a181fd01ce0374364867d051a17ac40e4041802a00240098431018601040d8848d05190106009843100ee1bfc0654015802610c406180150f86002403c81e708aa08746ec847505e2010200fc00718c90056004821d1bb2004c21880c308aa079c0cc8077107a00540de81d30396) (ReplayFast.packedGroup 6 0x24224834f1a66088c01180630d560162031c4491a3e0552004c449069e34cc1028121044611241a78d330046052c2008449069e34cc179802700121964222822301c6018c0fb890910fa200c1a089491e7e1ddc40989730e2a12d2004c06b024200d4004818a80d708c401b405d806e009c40780350316088c03680c30206131c065805d165e016202ec18b006e01b426380cb06620174468887105720b9c0ea40658faa008c013880f04461592011c18b01c6081413682710faa00dc01a8027101e00ec2b280f300ce0d643be81f700ca05c43be861703f2111440380370faa00d40118073029a033c59682cb04b621bc43980cb0e2a363445a8449069e0a8403540738b5e0b4c0ab9190804701641a9874f15c600dc0a680cf04b61c5438d80cb004614ea035c2e9048a0df2032c43d06fd00460bb81730021018e79f880302c60522019c06500661e0c64e403380c607140198c8880cb300c031809f0389018e11a827280a306f43e283670d2a04fa026c04d034a10dc0bf404d886610f40c6402f8456014a013c0ef029e009c017821d03d2048402884c0807b016408a80ca805f053c09080ef004e3aa408c4027804e053c090802f07ee0ff42018088805f009c077814f023a0d4c1c98035005e1c0c0d3402f829e03bc013811d006a11341a9848508b60e4c115812100c603d4050802f1dba33e403287f502d6091c0d1818f0cae187a017c11d06a608ac03587090f9a028409080f5006a03141c980d1009a07440eb80a3015e3b54769825f0976059476b802f007a3494778406b8142048407a8035018a0e4c05380d11de601fc02681d100e63b5476d87dd074e0822026c3931d2a04d40948eed1d9a16642ae8563009a182c1ed806a81a30194197819903620f540c740a78142048407a80f31db9028609080d080c7053c0778027023a00d42268353090a10741c9822b1012048415a80a701421cc423d810705da18a4313862b067a349400e8f791b02080c8868063028640dc03f810b04f5050e01a8065028604140fa81e707aa07820a1cf2902a23d1a031d10d0336486c1a984770286018c13d415187421f7c1044065842205541ea82a880c70744085807f09b2061c0318f571e1a05447b5406380ca018c8109017205a1cfc35641879f763f3c0a88f708287050c085807f1f0a416c80790710dc6478a0a1c35304f50476090811d028600d404441438242178c11b411d82420b1c0098236804f053c09080ef044600141638013030e062c01a8223000a050c0fc8653035621bc45b8191006a048403d807f004e04741024191806a1c0c01d81910409050e1118265006a048433280fd0f1e06b40a181b100f6142c0a641ad8cca03f40a68205081606461e9826510e2234420f80ca830f088c03641678b3202bc24b851682c7094c3a2414f81de051600380368287069419981b081a30c7c0688190823300d407c411583c610cc06681f081f3014c11b40eb8d42053a06cc65f000d00a632e851b0051035600282c681a3034412180d502cd034606880cd030d02fe15a823f0c1d023661a807998d2208c633404f80da117c02c404d82860cbc0a24045900e03ba013c07b017d00161128004802b2fbc1e98c1a800b009c00a81d704460014110804d011a01140138015022a013c0db867f01b2074c0e1809d00f10136026802784460884002808d008a062c013808d04460014110807b129e06dc33f81e9006e052c05f88230b5e43b4077870f09aa05d2013cd5f04460884002808d008a06dc33f81e903a643b426a8026802b088c1108005011a011402781b70cfe00540ef804d01b20fb40e9404d802a01340468223000a088403d804f129e06dc33f88af017e036634a90ed005e176c7cd85630ae232ca026c2230442001404680450315005610c8119022a088c1108005011a01140ec8193002a03ac0e9401584460014046822100f6045408c81930aca03ec022894f036e03e40b181a5031a01340ff89c5162e03644378015114e0c0a07cc223000a0234110804501d7062c1118221000a023408a8119032622bc03d894f017f10dc02c803b03f20cc422f8d62811b001411082230119013e112867f044606dc00280eb035a02fc6af81c709aa03e4208804f03d206cc013c0270ac906ce2b28d311bf212dc36987090dfe207a0d6c343096216d42cc82af0e4502fe33f8223036e001405f81c70ae215ac2b181b3039e06b20eac18b081605320e9c1a5031a083c0ff86170371073e367875a835b19fc0db8005038e1354075804f022e12dc0d686ff1f6615542da81a8835b001411181ac838f43b42fd825d0e121bc42ba84b6817f0fb405f41b38e1a15920d5c437081607cc0d5817b040106b60e7856481d702fc00281b7035a045414585b704a2398c26a80eb03b2141a075c38d22b203aa0d6c005036e088c33f8d5f01f2104421081ad09960eac590913904b902fe00281b7039a02fc26583430bf618a431d85b50dde357c86c86de817f088c0028225036e073433f80bf1abe03e42088421035b06b434a82d30e1212ea0d6c2610ac903ae1c681ad0e1245c205fc223000a08940db81cd0cfe045414585b7071a0c2c7318571017e074c0dd85651012073a05fc1b7039a0a2c2db8e6309aa0e3400281d72002120c3e5405181d60142013c5af0d65)))) (q (q (ReplayFast.packedGroup 6 0x15340b0812f006e00ac33d81530b720c04212405b8cf61b5c02a8f65000216ec06e85050d15005e00086d700aa16ec14080dd0506010402d86fb02b601dc048825f002e3d9433d80bb03be033c2b481ea819f16ec37d815b03be19ec2b485d08177000436b80550b760a0406e826f00b6024412f80171eca089404080ba802f010400b409180021b5c02a85bb0df6056c14180dd008201dc140802904de016c18d83170a0a02043e8838103be033c11081610996159c2a58090819f16ec04080371eca089405dc4cb012315b42b48d97039101de114809080b714143af402980ee1b5c02a80010b76010418e80bb062a016c90d91eb0df6057414681130b7200a401b40bb80ee016c90d800100aa16ec14186d70df6056c2a49197051a02d60b680ce80ef016c00086d700aa16ec14080dd0506486c03b80b50df6056c04091970176043c01580cf82d2077a05dc00100aa16ec14080dd0082016c90d80b50ade14143458036816b14142a485710ebd01de02d921b000201542dd80dd0a0a0a0403b8571027615243af407780aa16ec02d85cf01ae0eec7c7921b0082000406e85050506020436b802b016a02ec280886b00ee15f42bf838b1002020c48180cf153901de05a80a511b21974087803680b7000402a85bb01ba01dc020850500b6460401b405b80aa020402d81130b9d01de020865b006e044c02a80410cb600dc04085cf00b706bc3fe4041800201542dd80dd0a0a0a0c36b86fb02b60a040908041024e016c25f807701ce03b406f918f232d03b603b808100aa016c36b84bf000216ec37d815b0506037428281210502010409380e701da173c0d7817d0b6217340ae857103be2684171850081db16ec18e85dd01be077c0c2828c81bf08548cb865b001208da03bc6d700aa00042dd80dd0a0a01da06bc3190782173a02dc00100aa16ec06e85050dae016c03bc57d006a3d948c0405b800201542dd80dd0dae0a0402085bb0df6056c28281270ae2270a020c12100aa16ec37d80810dae000402080b50056016c2a5807712da465c2dc8571090101de02a804100b614fc2a5854d010202d40158121000216ec37d86d701da037c2be82fb027600d40b7821f0ae216e42f886f480b704847bb80e71ebd010600086d700aa16ec37d815b01ba010402d82810a0a1d9202dc15f24f61b62020c28300aa16ec14080010dae1bec0ad80dd0a0a010426d805b00ee04a409a8f630fee072c78580d70b7a171490d86d91ece152c29f8707123a3dec11e85e10219035e06b8f6280ef016c14180550b760a0400086d70df6056c06e85050082136c03b82f70fee072c08b813f0a0a136c253854d0a9614fc383891d1ef6084c11e85c50bc23b14086c3bd0ada1d7a03bc28300aa16ec14080010dae1bec0ad80dd0a0a010426d812d1d421fdc383891b123a23d47bd82130b7a043490d405b850601542dd828100021b5c37d815b01ba141402084db00b63acc03b8eb480b70a0c02a85bb0502000436b86fb02b60374282804109b604ac17b8f410fee016c0e581231efd04ae14180550b760a0400086d70df6056c06e85050082136c0958f4300ef1fdc03b813f897e16f406bc21311fe485203bc5270e0e246c47a80d68083010419a80771d5d04ee0b69196823b07f407a411b96fe0ccc61d40bf817e2e0a08bcea31d4a04b474c41158382145c00f410b8a62227a083c00700f1036606c865f00f1005e00b803681e71cac0d481171b75034655080cf953e208c54040ad815a009a062c51504fa007a061c01922e1023613a8ee90a5a3bb2030c51100c2007a03cc035006d019e24c801f818a30d400f806700f1007e213801e80cf023400f859d004a31a400f80670cf2082c62e8a8b01862eec049868b18c21984573840b10ea228c23c8b770d7600946348067085609fc60a849317d1030e348801e811b08cc00f40898fd21fc43ee90ac80cf007c1128c63018a30d459880cf01862b9c00f82331516022463380d1182a019c04640d1818a30d459880cf003e08cc5458c6301862b9c0448c6707da03441ec808d97d22c3c04640d1986a10dc230801f007e2eec1a280d110f6233c20f808d23b22dda068c9011a3624a2044c43708c2317404481bf10de21ec3a789091252046c60a40cf818a30d4631801f0466004c5458ae71662033c230801f01a218f462e40d1804a31a433b801f165a21bc43d867b07ea24a4518862b01f6244c5dd40cf8b3a007a062c235003d030e116801e814f18a4318409f8cf21312012c80f004a109c0134069863e2ba40668b78804b0094390872909e90096012809f000e16ac3ad40258186027c01287350caa104c208841523d6029c0ae402580d20f1c3c98255004a0fac4014025a46e031487c865f00d2030c1e3879302ba095413b8025046d031603480c3078e1e4c0ae84130822029e12a83f104ee0f22034c09f0eb6031432f80cf1a521a7c25b862b0e26108c91b80a701a2007c1f782371abe0c242b1828900d103461a980a6819f027c3a840c5813e187487c40c38f0e0cdc3148816814f1d7404fc80f084e009c1f888051e7e1e4c15740899776102c43888d110ea217c437887b019e10dc230847702420cc408289f7027611f4163858100f60254046407f89763b7c25c4063a01a45d2011c44d1a650026035822b0242) (q (ReplayFast.packedGroup 6 0x1e0028107000e00dc0988353000e00dc0838005004604c200fc42b000a007c1f4802f011608da00fc04b19e61f1c0de85af0bea19f4876800503be064c0f6817500f6148c0f6802f03be00dc11b8353017a11a40048d332262105420c80c90ba203d400f85632481012e00281bd00da077c017818b010200dc027823700f20d4c2a780bd001209cc699804b019603347734081800e01ee118856480db0fa404580ba805f08a4017406580ca397c0408ccc80cb02fc03b8cd0809f02ec1a9807900461eaa026c5430245009e2cf859d004e00bc0c540278b3e16742c9804f009a009c4038037001200d405e81e50b0207bc22280a101ea179415c814901f60414437803b00b21d3c81782a100da09b403288c506b20822036d02f082a34ca013c027004603ba026c59d0099013e2ce8353009b081c2cf8096808b0fc42ff403d807a00b406f9046807b40ec03b903c804b088c0128565008a00dc063866501fa20e403d806d019604fc10e818b136a013c01e80d2808b089c04580258446009406381b5035e11c40724025818e088403c8717002601340c58037017a009402289b5009e036405080d5033e065c0ed825701d2093206cc0c707e207a43408593087209e43ad40d5817a0ae443888d110ea228c32c804f007601b402c80cb08fa0db4152403d807a00ea063c24b0242088c05dc079012e00dc029818b0176009c01d80c703fe036406a40c78176009c4078079006e014c08140bb812e02ec063813b01a9031e03c8037017a014c02680c7017600ec03d804f031611f44688871162e07e205dc07903f200ec03c803700a6062c21582c70ce216b458b887311ee05ec32980ba81b316b458b887311ee05ec3298783017717240b380ba818f26d404bc07901f100be1168079005d023690d829a80bf09d4085808c80af037406840198032196c0de86890cba0f8c0dd811500321a2406c865b037a18a431385f90f8619741f1835f03ae25bc208844f00be0a141ca8e3305121d9200cc079029a1a3c315859f09ae00643e7810f012e060c1344019829a135c2cf80d9037a1a3c0a586270ae2006434a866f018e191a00cc4d709aa167c347835501b21f14157801900ae19bc0ca8770829b06f429c414b8452198403c40f7818a000408a40ed81ee037c0764149829611dc3ea84011dba0524013821b07360e3c4ac414b8456062a0a4c12100f200ec11180e30012032c15c8875114619641158009022e100476e87d508ee33e41b6821712aa256489588c307be119415280590e861d3c7724113804a16640a483410b4a1d8c2a18533022505262cc840106821d942a1812316320dc20a1c0bd006d04fe0368333019503ce26a80f282733a5c0408efe825b3bec05c8efe824b04b409281299dee037c77f40bd827202f4094822b02570484032814a825304fc09c83e900b209bc19440bd827e048403c832b025202f402c4129825604e4004822b1d221ddc0c5826d004e201c09080790cb200ec0658205019a0d64094825a825704ac071413f865e04e400480ca817b0fc405e87551d2104ee0dc860503fd004e009843080530ff413d829f0b1600a209cc1210256046209ac1210263014c11b412f8cf604bc7b4900a825f19ec3d89009152904ae112822302560cc4036412b80b208940908079005e26d402ec20500ba00ea094c2b7072d007e00f80bf005a3ac200fceb3003e40ea03ac0751fba02e47f040759fc201d409584d90cfa178409480870ac23f9420480df1fb6214c1e28fe31fce1fac2c981590b7a090488d8490825704a404386f70df63f847f48fd301be07443f08fdb1f46214c7f186b900c207747ec412980ee3f82006c0a7001901c67088070824f2a3c527871b1539048e402880302261d8a08bc44508862afa089c76b06ad0436016908681ef40f4048904081db02e481c40e782f6035c0d1401f89f2007a06fc4f7003d03762c2801e81af184400f40cf8936007a05fc4ff003d02ee301801e817313ac00f40b589ca007a048c4df003d0206281801e80ef13f400f40638d9602fa030c6e300c5016e1a6813880a704840294055826229fa017c229005d010663e882318fd00b6278801e8053482c03040178f761b9a000c0550dae000404086fb0b760a0406e815b0a0a00a400b85cf00b6058403b84bf005a06bc0c0402d80ee010400080550b760374282828100521b5c37d815b00b6058400b85cf0afa00b4117857f056203da016c0170b9e15f436b805500ee12fc02d8283095e00b41198f8f0abe159203bc00100aa16ec06e8505050200a436b86fb02b6016c0b082830102031c2a6875f016a15b48a44041800201542dd80dd0a0a0a0401486d70df6056c02d8161002e173c040815d008201dc063854b0b72190c2b6854d0ebd01de14180550dae12fc03b857d06c63e3c93d40778dae015425f85b100020b4421482e1076a140407085a080831bec36b815d000201542dd80dd0a0a0a04014815b00b6058400b85cf010218e429f80b9005615a43af86d700aa12fc0af80411f1e0622020c3670dae015425f83b506c6038412f90010782029200bc6d700aa00042dd828101ba14140208029002e024437d815b00b605840af82e5099601dc28285bb0df6056c0b08221097e09bc2b3927a80b7010402d8036812316ec37d815b0102) (ReplayFast.packedGroup 6 0x16010907c8007000c01380030046011c01240038052075c05780a300fe025c00c809b03ba00bc01b803b0006003c00b800500720054347802b003e006c06b8c1707ae0044829401b803e02145778c6d0ca600f400d803302520a2404f403d851e093c08d803c80670a5c195801b027a42dc71f401b818221641e64015812e007c00a90531f06170c636807d0065005600d80148073075c05780a300fe025c00b8005001e00640ee802f006e00ec03e801f005a01dc01c803318362bbc6368c7b09262fba019c0d7006500e600180970e6e03d477c83cd01ae01a2019c82318dd006e1ec84e6802f003c0eb80af014601fc0ee802f006e00ec548801700fa2a440018097003200b401c87ab0dfa42247c690590066006a01cc0030e6e03d401c40178006075c04b80af0032026c0e881dd005e00dc01d801720a63e247db907f00662a4c51a8a7302f20e7c1d1901321060a241428f6f007a021c17980b28067035c53783d714f5006e5498a35024e05ec39b804c801f000c0eb80af014601fc04b81d103ba00bc01d80470faa01e40198a910eca0d3400d8289001e03d435b805f0072005c1b28fb700c2404a01cc02d00ee42142988ef88067011c03c81d7015e028c03f8097003200bc01b8005003630746388af3187a31fc2498bf28037000c3208e90802f0014057806701522a5a008c0df20c9001605780170a4e056400280190036004400180af01ba41fc2f090130dc600cc7f6829320a6075c0e88f891f863eda019c6b90522414c3fb806103a23eda00dc0af01bd00463a78b58800b00bc00180af0a4e056406e8017003602a4051836500e241f47b18d811aaa03d406780670162001459c801120460a24142803d013e021c047819d0472221c7cb81d100723f1a008c105020202bc83e8091211a0ad400c802f0bc208ec00880870132221c861869304ce09ac0d086ed1f8e17cc8524011847641f40518291049e41940ce8f9703a23f1c4b8839f00222b4200dc5270ae204cc0068364802f02bc2938159000600bc023801700350086048908c803702bc06e80a90136149c001802f1aaa04a41b280df063e001400d8f51024a00f414788e88037149c6aa811f107a0cec47481090221005e06e85270a4615ec0998129063e23a4147875e801b02e406f90768007019401b803b0e2a00bc023807d01420744001805300f6003437b801b015620143bb80171522155c51b805514a20c8c1a28a5c802f02840eb8003051e019400d8805009e025c03e81d1008e005c68780db0d1e1b343bb802500a600ec03d800d0dee02ac08e8645065600dc38a802f009631fc18f803310ba21c40108b0c8097045c409894d10be00cc579806304b500ce042831f027a04dc06e80fb0492027200dc047000602840e8807b00a60a3c0eb804f012e01f4032803700761c5401780a5072a012c026801b00662fbc60188891595006e7be80a717e2006c06e40a79046029a025c07d006e00ec068807d0142075c001828f00ca013c04b81d100f602941ca804700a6006c02580330efe3df43be80dd18dd029e5ec81c511122b1a026ca6714d2208c5304003809e0194026801b0005029636690fa809b2014366804c812f16bc04b40038032029c38a80030142074403e8065006a00dc023805300f6150c3b1874f08ea1c243e5873b0ee602945b840a7814207440538dc68097012c03b810c814f013c20380190142074402387bf0dee0502027c0a1008e0124367804f0049028608a8d7500da011c0298df880030a74000829e80cb07746ba81dd00da045403280c5008e37e4433853d01e5027e07a80b7217901c6842802d213d001e0388006801b00340034097a2de001a04ac12f000d024e19c8006811712840034081891e001a03fc07f000d01f604a800680f7027c00340798b82001a03ad177000d01ce24a800680db024c003406b8912001a02ec3f5000d01661ad800680a7082c00340518c7a001a027cf65000d011e33c8006808b196c003403b8466001a01bc235000d00d611280068053167400340278b22001a012c68b000d008e32e8006803f30ec06b8c368037001c265801a8013445c003c009000e01aa004c007028a1594003803706aa167c0048d5901ee48ca004c007015200da003c009006a007c1a98121004a001c01381430a861d8c215811300fa1d2c26c80450052028c06180ec800f008c023858d000d008e01d80470046007c00483530242083406583e7028e062c20a804f00b21034077404f8e9e1a6a01dc03b01c5011e017812a8077088c00f402787fe1d8c3b2874f0e96011a012c01f0446009c07140238a9e007a004c009003f00d400f8135004a02b200fc12101763a443ce80531482009402e4019800e167400c80a3003206f408a83ed0399006600380a7000e19f40de85f90f86008c11a801f0c7a1a2c25c865f00321eac08a81dd01a200ec02080dd0097428c06f90808083010461e403b81a21eac0e28033008203747be4023800e024c2ce8006803f08cc003c01f000e02a401140078462007c0ee89ef003e075c01b80bd009601e4115818b000e077401d87ab04e640d47c080e70fea07ea01dc007009601e433e8051003e075c01b80bd045600240ee8073007603d40508edd1da20dd41bc8075190a3b9a025c35506a6008e01b80050231))) (q (ReplayFast.packedGroup 4 0x60058007001e208c0008bcf0fea00fa000c0050b3202bc08a80090016003c4988345001a0fdc000400f806a0052006c00f185a0f74603400b800600dc01d82c6800f00ec006803701a200142cc80af022a00247488403006a200c000800b068a01ac0288747000e39e2008c0fb0e9e0162006c0930009002629080058052000c004800d0022077400283cf10050036001801301890026001800903ba0034009c11500a2017402285d2801b00240ee80c48013000c004800d0b1601442a0829b00920af407f400d80a2002406280490032000c01d8013001a12ec369805b002e0f3200cc00d025a02d403b8efc8013000c01d8013001a001401d8009022a03fc379801900c604a403b802d1df100661a68762802f03ac041400d80a20034021803b0006004c00e81330129003606280030076004c028803b003a136434e8725022a04cc02180948007011c029802f0b1a000c00d84b700de003400b80190e120222006c01b0006163425b9219002e00ec006805b079900362c68003002e01bc6fc80752432056401d8029006e003409c40038052000c08a401b805201b200bc08b0b1a01cc01480031d2201bc08a4015968a208c5a1401180a201240ac84bb0f3203c2007c6c51939003602b8040800b001403b800c800b001405a802d20f1) (q (ReplayFast.packedGroup 2 0x1c0008005006e002c302806b188d001e000803718ad00060028093001600bc254800100122f340078461000e21bc43d80111251001e64e8005000e00bc58585990e0a0ae445f808101821b1c5cb4009800a002c003802f0952000464e8b0b001e19dc2cc840d14622e5c43e88710e0a0ae404087330d81) (ReplayFast.packedGroup 0 0x140008599000601440578e910806045440180e103be00c4039808c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37059 : (runProg 6 (evenMask 217) (s37059,get4 s37059 0) p37059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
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
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h44 h63 h64 h76 h80 h84 h103 h108 h116 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37059 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3102 u108 108) u116 116),Z7543,(R u1 Z3 1)⟩,⟨Z714,Z4599,Z714,Z714⟩,⟨(R u76 Z1458 76),(R (R Z5646 u63 63) u127 127),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u44 Z2243 44),(R Z6470 u116 116),(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨(R u65 Z130 65),Z3464,Z7745,(R u65 Z130 65)⟩,⟨(R u84 Z1016 84),(R (R Z4858 u63 63) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u80 Z1640 80),(R (R Z5842 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6678,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z305,Z3732,Z305,Z305⟩,⟨Z1167,Z5180,Z1167,Z1167⟩,⟨Z1837,Z6059,Z1837,Z1837⟩,⟨(R (R Z2651 u20 20) u56 56),Z7029,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z483 u12 12),Z4130,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1341,Z5479,Z1341,Z1341⟩,⟨Z2030,Z6222,Z2030,Z2030⟩,⟨Z2964,Z7235,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 Z3276 64),Z7603,(R u65 Z26 65)⟩,⟨(R u80 (R u76 Z808 76) 80),(R (R Z4726 u63 63) u127 127),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1492 93),Z5695,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2304 45),Z6514,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3528,(R Z7804 u116 116),(R u84 Z179 84)⟩,⟨Z1042,(R (R Z4903 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1735,Z5935,Z1735,Z1735⟩,⟨(R u113 Z2508 113),(R Z6742 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z353,Z3800,Z353,Z353⟩,⟨Z1196,Z5252,Z1196,Z1196⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6091,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2762 120),Z7066,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z524,Z4194,Z524,Z524⟩,⟨Z1369,Z5522,Z1369,Z1369⟩,⟨Z2067,(R Z6272 u116 116),Z2067,Z2067⟩,⟨Z2990,Z7285,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3335,(R Z7654 u116 116),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4799,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),Z5733,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6560,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z247,Z3586,Z247,Z247⟩,⟨Z1114,Z5108,Z1114,Z1114⟩,⟨Z1765,Z5986,Z1765,Z1765⟩,⟨(R u49 Z2527 49),(R Z6850 u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3861,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u84 Z1232 84),(R (R Z5306 u63 63) u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1961,Z6132,Z1961,Z1961⟩,⟨(R (R Z2810 u39 39) u56 56),Z7110,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z551,(R (R Z4367 u63 63) u127 127),Z551,Z551⟩,⟨Z1403,(R (R Z5558 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u44 Z2150 44),Z6372,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3034,Z7365,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3413,Z7701,(R u1 Z92 1)⟩,⟨Z936,Z4827,Z936,Z936⟩,⟨(R u29 Z1556 29),(R (R Z5773 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),(R Z6608 u116 116),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z285,Z3641,Z285,Z285⟩,⟨Z1138,(R (R Z5147 u63 63) u127 127),Z1138,Z1138⟩,⟨Z1821,Z6022,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6974,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z402,Z3994,Z402,Z402⟩,⟨(R u93 Z1286 93),Z5454,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2009 103),Z6184,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R u120 Z2890 120) u128 128),Z7143,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨(R (R Z1439 u12 12) u20 20),Z5606,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2189,Z6430,Z2189,Z2189⟩,⟨(R u44 Z3060 44),(R Z7506 u116 116),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u109 (R u93 Z3141 93) 109),Z7570,(R u1 Z8 1)⟩,⟨Z741,(R (R Z4619 u63 63) u127 127),Z741,Z741⟩,⟨(R u29 Z1473 29),Z5653,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2248 44),Z6478,(R u44 Z2248 44),(R u44 Z2248 44)⟩⟩,⟨⟨Z154,Z3489,Z7760,Z154⟩,⟨(R u84 Z1021 84),Z4865,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5850,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2476 80),Z6692,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z321,Z3741,Z321,Z321⟩,⟨Z1175,(R (R Z5186 u63 63) u127 127),Z1175,Z1175⟩,⟨Z1851,Z6064,Z1851,Z1851⟩,⟨Z2681,Z7044,Z2681,Z2681⟩⟩,⟨⟨Z495,Z4138,Z495,Z495⟩,⟨Z1350,Z5491,Z1350,Z1350⟩,⟨Z2048,Z6242,Z2048,Z2048⟩,⟨Z2975,Z7249,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 (R (R Z3286 u56 56) u63 63) 64),Z7609,(R u65 Z30 65)⟩,⟨(R u80 (R u76 Z814 76) 80),(R (R Z4731 u63 63) u127 127),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1496 93),Z5705,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z6528,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3540,Z7813,(R u84 (R u76 Z184 76) 84)⟩,⟨(R u93 Z1076 93),Z5070,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1750,Z5956,Z1750,Z1750⟩,⟨(R u113 Z2512 113),Z6770,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z359,Z3816,Z359,Z359⟩,⟨Z1200,Z5262,Z1200,Z1200⟩,⟨Z1931,Z6102,Z1931,Z1931⟩,⟨(R u120 Z2771 120),Z7095,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z534 u12 12),Z4314,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1381,(R (R Z5531 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u120 Z2075 120),Z6280,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2994,Z7323,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,Z7662,(R u65 Z65 65)⟩,⟨(R Z904 u20 20),Z4804,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1528 93),Z5740,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6572,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z257,Z3594,Z257,Z257⟩,⟨Z1119,Z5122,Z1119,Z1119⟩,⟨Z1789,Z5994,Z1789,Z1789⟩,⟨(R u49 Z2531 49),Z6876,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z385,Z3874,Z385,Z385⟩,⟨(R u120 Z1237 120),Z5426,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1967,Z6140,Z1967,Z1967⟩,⟨(R u120 Z2817 120),Z7118,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z564,Z4388,Z564,Z564⟩,⟨Z1408,Z5579,Z1408,Z1408⟩,⟨Z2161,Z6390,Z2161,Z2161⟩,⟨(R Z3046 u127 127),Z7372,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3427,Z7708,(R u1 Z102 1)⟩,⟨(R Z958 u20 20),Z4836,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z5788 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),Z6620,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z291,Z3647,Z291,Z291⟩,⟨Z1143,Z5158,Z1143,Z1143⟩,⟨Z1825,Z6035,Z1825,Z1825⟩,⟨(R u49 Z2588 49),Z6982,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4008,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,Z5462,Z1304,Z1304⟩,⟨(R u103 Z2015 103),Z6194,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2895 49),Z7150,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4550 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u76 Z1445 76),(R (R Z5616 u63 63) u127 127),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2209,Z6438,Z2209,Z2209⟩,⟨(R u64 (R u44 Z3064 44) 64),Z7510,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3169 64),Z7588,(R u1 Z18 1)⟩,⟨(R Z747 u16 16),(R (R Z4671 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1484 93),Z5666,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2256 44),Z6486,(R u44 Z2256 44),(R u44 Z2256 44)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3496,Z7774,(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1029 84),(R (R Z4875 u63 63) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5860,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),Z6713,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3767,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1182,Z5213,Z1182,Z1182⟩,⟨(R Z1867 u116 116),Z6072,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2714 113),Z7055,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4150,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1355,Z5500,Z1355,Z1355⟩,⟨(R u103 Z2058 103),Z6252,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2982,(R Z7259 u116 116),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,Z7634,(R u1 Z37 1)⟩,⟨(R u80 (R u76 Z820 76) 80),Z4758,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1500,Z5712,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z6540,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z194,Z3547,Z7846,Z194⟩,⟨(R u93 Z1088 93),Z5092,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1754,Z5964,Z1754,Z1754⟩,⟨(R u113 Z2517 113),Z6819,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z366,Z3824,Z366,Z366⟩,⟨Z1209,(R (R Z5276 u63 63) u127 127),Z1209,Z1209⟩,⟨Z1940,Z6114,Z1940,Z1940⟩,⟨(R u120 Z2775 120),Z7099,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u76 Z542 76),Z4328,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1385,(R (R Z5541 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u109 Z2115 109),Z6350,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2998,Z7344,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,Z7688,(R u65 Z69 65)⟩,⟨(R u84 Z921 84),Z4811,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1532 93),Z5745,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2335 45),Z6584,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z263,Z3615,Z263,Z263⟩,⟨Z1127,Z5131,Z1127,Z1127⟩,⟨Z1799,(R Z6006 u116 116),Z1799,Z1799⟩,⟨(R u113 Z2555 113),Z6905,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3879,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u120 Z1243 120),Z5438,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1972,Z6154,Z1972,Z1972⟩,⟨(R u103 Z2829 103),Z7129,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4419 u63 63) u127 127),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1413,Z5588,Z1413,Z1413⟩,⟨Z2180,Z6410,Z2180,Z2180⟩,⟨(R Z3050 u127 127),Z7390,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3452,(R Z7721 u116 116),(R u65 Z116 65)⟩,⟨(R u84 Z968 84),Z4843,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1591 93),(R (R Z5801 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2382,(R Z6658 u116 116),Z2382,Z2382⟩⟩,⟨⟨Z295,Z3677,Z295,Z295⟩,⟨Z1147,Z5163,Z1147,Z1147⟩,⟨(R u44 Z1829 44),Z6046,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2612 113),Z6989,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,⟨Z1315,Z5467,Z1315,Z1315⟩,⟨(R u103 Z2022 103),Z6202,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2933 113),Z7186,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4554,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u76 Z1449 76),Z5623,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2233,Z6450,Z2233,Z2233⟩,⟨(R u64 (R u44 Z3069 44) 64),Z7523,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3206 u128 128),Z7597,(R u65 Z22 65)⟩,⟨(R u80 Z758 80),Z4700,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1488 93),Z5674,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6500,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩⟩,⟨⟨(R u84 Z173 84),Z3503,(R Z7785 u116 116),(R u84 Z173 84)⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R Z4893 u63 63) u127 127),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1723,(R (R Z5867 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u49 Z2498 49),Z6731,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3794,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1191,Z5230,Z1191,Z1191⟩,⟨Z1871,Z6082,Z1871,Z1871⟩,⟨Z2743,Z7060,Z2743,Z2743⟩⟩,⟨⟨Z503,Z4168,Z503,Z503⟩,⟨Z1359,(R (R Z5508 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6260,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨Z2986,Z7267,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3324,Z7643,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4767 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1504 29),Z5720,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z6552,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3575,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1101,Z5097,Z1101,Z1101⟩,⟨Z1760,Z5978,Z1760,Z1760⟩,⟨(R u49 Z2523 49),Z6839,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3850,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5297 u63 63) u127 127),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1949,Z6124,Z1949,Z1949⟩,⟨Z2780,Z7105,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z546 76),Z4336,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1396,Z5548,Z1396,Z1396⟩,⟨(R u109 Z2128 109),Z6362,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3023,(R Z7356 u116 116),Z3023,Z3023⟩⟩⟩,⟨⟨⟨Z88,Z3388,Z7694,Z88⟩,⟨(R u84 Z925 84),Z4820,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1536 93),(R (R Z5752 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2339 45),Z6592,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z276,Z3633,Z276,Z276⟩,⟨Z1133,(R (R Z5137 u63 63) u127 127),Z1133,Z1133⟩,⟨Z1815,Z6014,Z1815,Z1815⟩,⟨(R Z2574 u116 116),Z6951,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z395,Z3892,Z395,Z395⟩,⟨(R u29 Z1255 29),Z5448,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z6162,Z1976,Z1976⟩,⟨(R u120 Z2882 120),Z7137,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4467 u63 63) u127 127),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1426,Z5599,Z1426,Z1426⟩,⟨(R Z2185 u108 108),Z6418,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u44 Z3055 44),Z7501,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3458,(R Z7735 u116 116),(R u65 Z126 65)⟩,⟨(R u84 Z972 84),Z4850,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u64 Z1615 64),(R (R Z5810 u63 63) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u109 Z2409 109),(R Z6666 u116 116),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z299,Z3725,Z299,Z299⟩,⟨Z1155,Z5175,Z1155,Z1155⟩,⟨(R u44 Z1833 44),Z6055,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2616 113),(R Z6995 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z477,(R (R Z4046 u63 63) u127 127),Z477,Z477⟩,⟨Z1323,Z5474,Z1323,Z1323⟩,⟨(R u103 Z2026 103),Z6214,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2953,Z7219,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z708 80),Z4570,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u84 Z1454 84),(R (R Z5637 u63 63) u127 127),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2238 u108 108),Z6458,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3082,Z7537,Z3082,Z3082⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z3103 u108 108) u116 116) u128 128),Z7544,(R u1 Z4 1)⟩,⟨Z715,Z4600,Z715,Z715⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5650,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u44 Z2244 44),(R Z6472 u116 116),(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨Z139,Z3465,Z7746,Z139⟩,⟨(R u84 Z1017 84),Z4859,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u80 Z1646 80),Z5844,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2435,Z6680,Z2435,Z2435⟩⟩,⟨⟨Z306,Z3733,Z306,Z306⟩,⟨Z1169,(R (R Z5182 u63 63) u127 127),Z1169,Z1169⟩,⟨(R u44 Z1838 44),Z6060,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2652 u20 20),Z7040,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u76 Z488 76),Z4132,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1347,(R (R Z5480 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2041,Z6226,Z2041,Z2041⟩,⟨Z2965,Z7240,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3277 64),(R Z7606 u116 116),(R u65 Z27 65)⟩,⟨(R u80 (R u76 Z809 76) 80),(R (R Z4727 u63 63) u127 127),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1493 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6516,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3531,(R Z7805 u116 116),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u29 Z1044 29),Z5058,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1736,Z5939,Z1736,Z1736⟩,⟨(R u113 Z2509 113),Z6752,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z354,Z3810,Z354,Z354⟩,⟨Z1197,Z5253,Z1197,Z1197⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6092,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2763 120),Z7085,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z525,Z4214,Z525,Z525⟩,⟨Z1370,Z5526,Z1370,Z1370⟩,⟨(R u120 Z2068 120),Z6274,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2991,Z7308,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3337,Z7656,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4800,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),Z5735,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z6562,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z249,Z3587,Z249,Z249⟩,⟨Z1116,Z5110,Z1116,Z1116⟩,⟨(R Z1786 u39 39),Z5988,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2528 49),(R Z6857 u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z382,Z3866,Z382,Z382⟩,⟨(R u84 Z1233 84),(R (R Z5311 u63 63) u127 127),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1962,Z6134,Z1962,Z1962⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),(R Z7112 u116 116),(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z554,Z4382,Z554,Z554⟩,⟨Z1404,(R (R Z5571 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u44 Z2151 44),(R Z6378 u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3035,Z7366,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3417,Z7703,(R u1 Z99 1)⟩,⟨Z953,Z4828,Z953,Z953⟩,⟨(R u29 Z1564 29),(R (R Z5778 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6610,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z286,Z3642,Z286,Z286⟩,⟨Z1139,Z5148,Z1139,Z1139⟩,⟨Z1822,Z6024,Z1822,Z1822⟩,⟨(R u49 Z2579 49),(R Z6976 u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z406,Z3996,Z406,Z406⟩,⟨(R u93 Z1287 93),Z5457,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2010 103),Z6186,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R u120 (R Z2891 u116 116) 120) u128 128),(R Z7146 u116 116),(R (R u120 (R Z2891 u116 116) 120) u128 128),(R (R u120 (R Z2891 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4532,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u76 Z1442 76),(R (R Z5607 u63 63) u127 127),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2197 44),Z6432,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3061,Z7507,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 (R u93 Z3150 93) 109),Z7579,(R u1 Z9 1)⟩,⟨Z742,Z4652,Z742,Z742⟩,⟨(R u29 Z1474 29),Z5658,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2250 44),Z6480,(R u44 Z2250 44),(R u44 Z2250 44)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3491,Z7761,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1023 84),(R (R Z4867 u63 63) u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5851 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6694,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R Z323 u39 39),Z3756,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1177,(R (R Z5191 u63 63) u127 127),Z1177,Z1177⟩,⟨Z1857,Z6066,Z1857,Z1857⟩,⟨(R u49 Z2682 49),Z7045,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z496 76),Z4142,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1351,(R (R Z5493 u63 63) u127 127),Z1351,Z1351⟩,⟨(R (R Z2051 u39 39) u56 56),Z6244,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2976,(R Z7251 u116 116),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R (R Z3289 u56 56) u63 63) 64),Z7610,(R u65 Z34 65)⟩,⟨(R u80 (R u76 Z815 76) 80),Z4751,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1497 93),(R (R Z5706 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z6534,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u76 Z185 76),Z3542,(R Z7835 u116 116),(R u76 Z185 76)⟩,⟨(R u93 Z1077 93),Z5071,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1751,Z5958,Z1751,Z1751⟩,⟨(R u113 Z2513 113),Z6798,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z360,Z3818,Z360,Z360⟩,⟨Z1201,(R (R Z5267 u63 63) u127 127),Z1201,Z1201⟩,⟨Z1934,Z6104,Z1934,Z1934⟩,⟨(R u120 Z2772 120),Z7096,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z536 u12 12),Z4316,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1382,Z5536,Z1382,Z1382⟩,⟨(R u120 Z2076 120),Z6284,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2995,Z7324,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3355,Z7663,(R u65 Z66 65)⟩,⟨(R Z906 u20 20),Z4807,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1529 93),Z5741,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2332 45),(R Z6578 u116 116),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z258,Z3595,Z258,Z258⟩,⟨Z1120,Z5124,Z1120,Z1120⟩,⟨(R u103 Z1796 103),Z5996,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2532 49),Z6889,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z386,Z3875,Z386,Z386⟩,⟨(R u84 Z1238 84),(R (R Z5430 u63 63) u127 127),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1968,(R Z6146 u116 116),Z1968,Z1968⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7119,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4400,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1409,(R (R Z5580 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2170,Z6402,Z2170,Z2170⟩,⟨(R Z3047 u127 127),Z7373,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3428,Z7709,(R u1 Z103 1)⟩,⟨(R Z959 u20 20),(R (R Z4837 u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1581 93),Z5797,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),Z6624,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z292,Z3649,Z292,Z292⟩,⟨Z1144,Z5159,Z1144,Z1144⟩,⟨(R u44 Z1826 44),Z6036,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2589 49),Z6983,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4009,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R (R Z5463 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u103 Z2016 103),Z6196,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2921 113),(R Z7161 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4551 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1446,Z5618,Z1446,Z1446⟩,⟨Z2229,Z6440,Z2229,Z2229⟩,⟨(R u44 Z3066 44),Z7513,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3183,Z7589,(R u65 Z19 65)⟩,⟨(R Z748 u16 16),Z4676,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1485 93),Z5669,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2259 44),Z6488,(R u44 Z2259 44),(R u44 Z2259 44)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3498,(R Z7782 u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1032 84),Z4886,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5861 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2495 49),Z6719,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3773,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1184,Z5217,Z1184,Z1184⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6078 u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2731,Z7056,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z500 76),Z4152,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1356,Z5501,Z1356,Z1356⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6254,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨Z2983,Z7261,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,Z7635,(R u1 Z38 1)⟩,⟨(R u80 (R u76 Z821 76) 80),Z4763,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1501 29),Z5714,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),(R Z6546 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3550,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,Z5093,Z1091,Z1091⟩,⟨Z1755,Z5966,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6821,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z369,Z3825,Z369,Z369⟩,⟨Z1215,(R (R Z5284 u63 63) u127 127),Z1215,Z1215⟩,⟨Z1943,Z6118,Z1943,Z1943⟩,⟨(R u120 Z2776 120),(R Z7101 u116 116),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u76 Z543 76),Z4330,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1386,Z5544,Z1386,Z1386⟩,⟨(R u109 Z2116 109),Z6354,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,Z7345,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,Z7689,(R u65 Z70 65)⟩,⟨(R u84 Z922 84),(R (R Z4812 u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1533 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2336 45),Z6586,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z265,Z3617,Z265,Z265⟩,⟨Z1128,Z5132,Z1128,Z1128⟩,⟨Z1800,(R Z6008 u116 116),Z1800,Z1800⟩,⟨(R u113 Z2556 113),Z6906,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z391,Z3881,Z391,Z391⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5440,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨Z1973,Z6156,Z1973,Z1973⟩,⟨(R u120 Z2869 120),(R Z7131 u116 116),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4443,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1414,Z5589,Z1414,Z1414⟩,⟨Z2182,Z6412,Z2182,Z2182⟩,⟨(R Z3051 u127 127),Z7489,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3454,Z7725,(R u65 Z117 65)⟩,⟨(R u84 Z969 84),Z4846,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1593 93),(R (R Z5806 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),(R Z6660 u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z296,Z3689,Z296,Z296⟩,⟨Z1148,(R (R Z5164 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1830,Z6050,Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z6990,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z465,Z4016,Z465,Z465⟩,⟨Z1316,Z5468,Z1316,Z1316⟩,⟨(R u103 Z2023 103),Z6204,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2934 113),Z7206,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4555,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u76 Z1451 76),(R (R Z5624 u63 63) u127 127),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2235,Z6452,Z2235,Z2235⟩,⟨(R u64 Z3070 64),Z7531,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3207 u128 128),(R Z7599 u116 116),(R u65 Z23 65)⟩,⟨Z776,(R (R Z4706 u63 63) u127 127),Z776,Z776⟩,⟨(R u93 Z1489 93),Z5677,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6504,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3505,Z7789,(R u84 (R u76 Z175 76) 84)⟩,⟨(R (R u84 Z1039 84) u116 116),(R (R Z4897 u63 63) u127 127),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1725,(R (R Z5868 u63 63) u127 127),Z1725,Z1725⟩,⟨(R u49 Z2505 49),Z6736,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3795,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1192,(R (R Z5234 u63 63) u127 127),Z1192,Z1192⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6086,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2754,(R Z7062 u116 116),Z2754,Z2754⟩⟩,⟨⟨Z504,Z4170,Z504,Z504⟩,⟨Z1360,Z5512,Z1360,Z1360⟩,⟨(R u103 Z2063 103),Z6262,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2987,Z7268,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,Z7644,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4774,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),Z5722,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6554,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3581,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,Z5099,Z1107,Z1107⟩,⟨Z1761,Z5980,Z1761,Z1761⟩,⟨(R u49 Z2524 49),Z6840,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3854,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u84 Z1228 84),Z5300,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1950,Z6126,Z1950,Z1950⟩,⟨Z2785,Z7107,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z547 76),Z4343,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1400,(R (R Z5550 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2133,Z6366,Z2133,Z2133⟩,⟨Z3028,Z7360,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3392,Z7695,(R u1 Z89 1)⟩,⟨Z926,Z4821,Z926,Z926⟩,⟨Z1553,Z5754,Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z6594,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z277,Z3635,Z277,Z277⟩,⟨Z1134,Z5142,Z1134,Z1134⟩,⟨Z1818,Z6016,Z1818,Z1818⟩,⟨Z2575,Z6960,Z2575,Z2575⟩⟩,⟨⟨(R u80 Z397 80),Z3990,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u29 Z1260 29),Z5449,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2004 103),Z6164,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R u120 (R Z2887 u116 116) 120) u128 128),(R Z7139 u116 116),(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u76 Z605 76),Z4472,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5601,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R Z2186 u108 108),Z6420,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3056,Z7502,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3460,Z7737,(R u65 Z127 65)⟩,⟨Z979,Z4852,Z979,Z979⟩,⟨(R u64 Z1624 64),Z5814,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6668 u116 116),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z300,Z3726,Z300,Z300⟩,⟨Z1158,Z5176,Z1158,Z1158⟩,⟨Z1834,Z6056,Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z7001,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z478,(R (R Z4047 u63 63) u127 127),Z478,Z478⟩,⟨Z1327,Z5475,Z1327,Z1327⟩,⟨(R u103 Z2027 103),Z6216,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2958,Z7227,Z2958,Z2958⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4587 u63 63) u127 127),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u76 Z1455 76),(R (R Z5642 u63 63) u127 127),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R Z2239 u108 108),Z6460,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),(R Z7540 u116 116),(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3104 u108 108) u116 116) u128 128),Z7559,(R u1 Z5 1)⟩,⟨Z722,Z4602,Z722,Z722⟩,⟨(R u29 Z1469 29),(R (R Z5651 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2245 44),Z6474,(R u44 Z2245 44),(R u44 Z2245 44)⟩⟩,⟨⟨Z141,Z3467,(R Z7754 u116 116),Z141⟩,⟨(R u84 Z1018 84),Z4861,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1654 u128 128),Z5845,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6682,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩⟩,⟨⟨Z308,Z3735,Z308,Z308⟩,⟨Z1170,Z5184,Z1170,Z1170⟩,⟨Z1845,Z6062,Z1845,Z1845⟩,⟨(R (R Z2653 u20 20) u56 56),Z7041,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R u76 Z489 76),Z4134,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1348,Z5488,Z1348,Z1348⟩,⟨Z2043,Z6228,Z2043,Z2043⟩,⟨Z2970,Z7246,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3280 64),Z7607,(R u65 Z28 65)⟩,⟨(R u80 (R u76 Z810 76) 80),(R (R Z4729 u63 63) u127 127),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1494 93),Z5699,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),Z6520,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u76 Z182 76),Z3533,(R Z7806 u116 116),(R u76 Z182 76)⟩,⟨(R u29 Z1057 29),Z5064,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1737,Z5954,Z1737,Z1737⟩,⟨(R u113 Z2510 113),Z6756,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z356,Z3811,Z356,Z356⟩,⟨Z1198,(R (R Z5257 u63 63) u127 127),Z1198,Z1198⟩,⟨(R u109 Z1917 109),Z6094,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2764 120),Z7086,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z529,(R (R Z4250 u63 63) u127 127),Z529,Z529⟩,⟨Z1374,Z5527,Z1374,Z1374⟩,⟨(R u120 Z2070 120),Z6276,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2992,Z7311,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,Z7657,(R u65 Z63 65)⟩,⟨Z883,Z4802,Z883,Z883⟩,⟨(R u29 Z1510 29),Z5736,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,Z6564,Z2329,Z2329⟩⟩,⟨⟨Z250,Z3589,Z250,Z250⟩,⟨Z1117,(R (R Z5114 u63 63) u127 127),Z1117,Z1117⟩,⟨(R Z1787 u39 39),Z5990,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2529 49),Z6860,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z383,Z3868,Z383,Z383⟩,⟨(R u120 (R u84 Z1234 84) 120),(R (R Z5312 u63 63) u127 127),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z1963,Z6136,Z1963,Z1963⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),Z7114,(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z556,Z4384,Z556,Z556⟩,⟨Z1406,(R (R Z5576 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u44 Z2152 44),Z6382,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3041,Z7368,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3418,(R Z7706 u116 116),(R u1 Z100 1)⟩,⟨Z954,Z4831,Z954,Z954⟩,⟨(R u29 Z1565 29),(R (R Z5782 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),Z6614,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z289,Z3644,Z289,Z289⟩,⟨Z1140,Z5150,Z1140,Z1140⟩,⟨(R u44 Z1823 44),Z6030,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2586 49),Z6978,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4003,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),Z5458,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2012 103),Z6188,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R (R u120 (R Z2892 u116 116) 120) u128 128),Z7148,(R (R u120 (R Z2892 u116 116) 120) u128 128),(R (R u120 (R Z2892 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4534,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1443,Z5608,Z1443,Z1443⟩,⟨(R u44 Z2198 44),Z6434,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3062 44),Z7508,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u109 (R u93 Z3151 93) 109),Z7580,(R u1 Z10 1)⟩,⟨(R Z745 u16 16),Z4656,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2253 44),Z6482,(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨(R Z163 u12 12),Z3493,(R Z7770 u116 116),(R Z163 u12 12)⟩,⟨(R u84 Z1026 84),Z4871,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5852 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),Z6696,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3763,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1180,(R (R Z5192 u63 63) u127 127),Z1180,Z1180⟩,⟨(R (R Z1865 u108 108) u116 116),Z6068,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u113 Z2708 113),Z7051,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z497 76),Z4144,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1353,Z5496,Z1353,Z1353⟩,⟨(R (R Z2053 u39 39) u56 56),Z6246,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2978,Z7254,Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z35,(R u64 (R Z3290 u56 56) 64),(R Z7621 u116 116),Z35⟩,⟨(R u80 (R u76 Z816 76) 80),Z4754,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1498 93),(R (R Z5707 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6536,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3545,(R Z7840 u116 116),(R u84 Z186 84)⟩,⟨(R u93 Z1082 93),(R (R Z5072 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1752,Z5960,Z1752,Z1752⟩,⟨(R u113 Z2514 113),Z6809,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z363,Z3821,Z363,Z363⟩,⟨Z1203,Z5271,Z1203,Z1203⟩,⟨Z1936,Z6106,Z1936,Z1936⟩,⟨(R u120 Z2773 120),Z7097,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z539 76),Z4318,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1383,Z5537,Z1383,Z1383⟩,⟨(R u45 Z2084 45),Z6286,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2996,Z7334,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3357,Z7665,(R u65 Z67 65)⟩,⟨(R Z907 u20 20),Z4808,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1530 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2333 45),(R Z6580 u116 116),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z261,Z3613,Z261,Z261⟩,⟨Z1121,Z5125,Z1121,Z1121⟩,⟨(R u103 Z1797 103),Z5998,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2553 113),Z6890,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3877,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5432,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z1969,(R Z6148 u116 116),Z1969,Z1969⟩,⟨(R u120 Z2820 120),Z7120,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u76 Z593 76),Z4404,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1410,(R (R Z5585 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2171,Z6404,Z2171,Z2171⟩,⟨(R Z3048 u127 127),Z7374,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3430,Z7710,(R u1 Z104 1)⟩,⟨(R Z960 u20 20),Z4839,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1582 93),Z5799,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2365 109),(R Z6654 u116 116),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z293,Z3651,Z293,Z293⟩,⟨Z1145,Z5160,Z1145,Z1145⟩,⟨(R u44 Z1827 44),Z6038,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2590 49),Z6984,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4010,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1309,Z5464,Z1309,Z1309⟩,⟨(R u103 Z2020 103),Z6198,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2927 113),Z7165,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4552 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5620,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2230,Z6442,Z2230,Z2230⟩,⟨Z3067,Z7514,Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3202,(R Z7591 u116 116),(R u65 Z20 65)⟩,⟨(R u80 Z755 80),Z4684,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1486 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6494,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3500,(R Z7783 u116 116),(R (R Z167 u12 12) u20 20)⟩,⟨(R u84 Z1036 84),Z4887,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5862 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2496 49),Z6720,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3774,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1186,(R (R Z5221 u63 63) u127 127),Z1186,Z1186⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6079 u116 116),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2734,Z7057,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z501 76),Z4154,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1357,(R (R Z5502 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u103 Z2060 103),Z6256,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2984,Z7263,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,Z7640,(R u1 Z39 1)⟩,⟨(R u80 (R u76 Z822 76) 80),Z4765,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5716 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),(R Z6548 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3566,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,Z5095,Z1095,Z1095⟩,⟨Z1756,Z5968,Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R Z6823 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z372,Z3830,Z372,Z372⟩,⟨(R (R Z1223 u20 20) u56 56),Z5292,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1946,Z6120,Z1946,Z1946⟩,⟨Z2777,Z7103,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z544 76),Z4332,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1394,Z5545,Z1394,Z1394⟩,⟨(R u109 Z2121 109),Z6356,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3009,Z7353,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3382,(R Z7691 u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z923 84),Z4816,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1534 93),Z5750,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2337 45),Z6588,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z267,Z3620,Z267,Z267⟩,⟨Z1131,Z5133,Z1131,Z1131⟩,⟨(R u103 Z1808 103),Z6010,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2557 113),Z6921,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u80 Z393 80),Z3887,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u120 (R u84 Z1246 84) 120),Z5441,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨Z1974,Z6158,Z1974,Z1974⟩,⟨(R u120 Z2870 120),Z7133,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u76 Z599 76),Z4450,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1417,(R (R Z5597 u63 63) u127 127),Z1417,Z1417⟩,⟨(R Z2183 u108 108),Z6414,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3052,Z7492,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3455,Z7730,(R u65 Z118 65)⟩,⟨(R u84 Z970 84),Z4847,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1604 u127 127),Z5808,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2386 45),(R Z6662 u116 116),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z297,Z3691,Z297,Z297⟩,⟨Z1149,Z5172,Z1149,Z1149⟩,⟨Z1831,Z6052,Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6992,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z466,Z4023,Z466,Z466⟩,⟨Z1321,Z5470,Z1321,Z1321⟩,⟨(R u103 Z2024 103),(R Z6210 u116 116),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2942,Z7207,Z2942,Z2942⟩⟩,⟨⟨(R Z695 u16 16),Z4556,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1452,Z5633,Z1452,Z1452⟩,⟨(R Z2236 u108 108),Z6454,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 (R u44 Z3071 44) 64),(R Z7533 u116 116),(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3208 u128 128),Z7601,(R u65 Z24 65)⟩,⟨(R u80 (R u76 Z804 76) 80),(R (R Z4707 u63 63) u127 127),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1490 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),(R Z6510 u116 116),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u76 Z176 76),Z3506,Z7792,(R u76 Z176 76)⟩,⟨(R (R u84 Z1040 84) u116 116),Z4901,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1733,(R (R Z5872 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u113 Z2506 113),Z6737,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3797,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1193,Z5242,Z1193,Z1193⟩,⟨(R u109 Z1905 109),Z6088,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2755 u56 56),Z7063,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z510,(R (R Z4186 u63 63) u127 127),Z510,Z510⟩,⟨Z1362,Z5516,Z1362,Z1362⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6264,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2988,Z7269,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,(R Z7646 u116 116),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4782,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z5724 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6556,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3582,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,Z5100,Z1108,Z1108⟩,⟨Z1762,Z5982,Z1762,Z1762⟩,⟨(R u49 Z2525 49),(R Z6842 u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3855,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1229,(R (R Z5302 u63 63) u127 127),Z1229,Z1229⟩,⟨Z1956,Z6128,Z1956,Z1956⟩,⟨Z2787,Z7108,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z548 76),Z4352,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1401,Z5556,Z1401,Z1401⟩,⟨Z2136,Z6368,Z2136,Z2136⟩,⟨Z3029,Z7362,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3393,Z7697,(R u1 Z90 1)⟩,⟨Z927,Z4824,Z927,Z927⟩,⟨(R u29 Z1554 29),(R (R Z5760 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6596,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z281,Z3637,Z281,Z281⟩,⟨Z1135,Z5143,Z1135,Z1135⟩,⟨Z1819,Z6018,Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z6971,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z398,Z3991,Z398,Z398⟩,⟨(R u29 Z1266 29),Z5451,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2007 103),Z6178,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R u120 (R Z2888 u116 116) 120) u128 128),Z7140,(R (R u120 (R Z2888 u116 116) 120) u128 128),(R (R u120 (R Z2888 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4510 u63 63) u127 127),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5603,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2187,(R Z6426 u116 116),Z2187,Z2187⟩,⟨(R u64 (R u44 Z3058 44) 64),Z7503,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3462,(R Z7742 u116 116),(R u65 Z128 65)⟩,⟨Z980,Z4854,Z980,Z980⟩,⟨(R Z1627 u16 16),(R (R Z5815 u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6674,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z302,Z3729,Z302,Z302⟩,⟨Z1160,(R (R Z5177 u63 63) u127 127),Z1160,Z1160⟩,⟨(R u44 Z1835 44),Z6057,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2626 u116 116),(R Z7003 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4048 u63 63) u127 127),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1329,Z5476,Z1329,Z1329⟩,⟨(R u103 Z2028 103),Z6218,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2959,Z7229,Z2959,Z2959⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4588 u63 63) u127 127),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5644,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R Z2240 u108 108),Z6462,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3100 u116 116) u128 128),Z7541,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u45 (R u29 Z3115 29) 45),Z7569,(R u1 Z7 1)⟩,⟨Z724,(R (R Z4618 u63 63) u127 127),Z724,Z724⟩,⟨(R u29 Z1470 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2247 44),Z6476,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨Z148,Z3488,(R Z7756 u116 116),Z148⟩,⟨(R u84 Z1020 84),Z4862,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5846 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2470 80),Z6684,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z314,Z3739,Z314,Z314⟩,⟨Z1172,Z5185,Z1172,Z1172⟩,⟨Z1848,Z6063,Z1848,Z1848⟩,⟨(R (R Z2654 u20 20) u56 56),Z7043,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z491,Z4136,Z491,Z491⟩,⟨Z1349,Z5489,Z1349,Z1349⟩,⟨Z2045,Z6238,Z2045,Z2045⟩,⟨Z2973,Z7248,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3283 64),Z7608,(R u65 Z29 65)⟩,⟨(R u80 Z811 80),(R (R Z4730 u63 63) u127 127),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1495 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6524,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3536,Z7810,(R u84 Z183 84)⟩,⟨(R u93 Z1070 93),Z5068,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1749,Z5955,Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z6766,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z357,Z3813,Z357,Z357⟩,⟨Z1199,Z5258,Z1199,Z1199⟩,⟨Z1924,Z6096,Z1924,Z1924⟩,⟨Z2770,Z7087,Z2770,Z2770⟩⟩,⟨⟨Z531,(R (R Z4251 u63 63) u127 127),Z531,Z531⟩,⟨Z1380,Z5529,Z1380,Z1380⟩,⟨(R u120 Z2072 120),Z6278,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2993,Z7312,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,(R Z7661 u116 116),(R u65 Z64 65)⟩,⟨Z900,Z4803,Z900,Z900⟩,⟨(R u93 Z1527 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6570,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z255,Z3591,Z255,Z255⟩,⟨Z1118,Z5116,Z1118,Z1118⟩,⟨(R Z1788 u39 39),Z5992,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),(R Z6871 u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3873,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u120 Z1236 120),Z5422,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1966,Z6138,Z1966,Z1966⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7116,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z557,Z4386,Z557,Z557⟩,⟨Z1407,Z5578,Z1407,Z1407⟩,⟨Z2156,Z6386,Z2156,Z2156⟩,⟨Z3045,(R Z7371 u116 116),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3422,Z7707,(R u1 Z101 1)⟩,⟨(R Z957 u20 20),Z4835,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1567 29),(R (R Z5787 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z6616,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z290,Z3645,Z290,Z290⟩,⟨Z1142,(R (R Z5156 u63 63) u127 127),Z1142,Z1142⟩,⟨Z1824,Z6034,Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z6979,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4004,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),Z5459,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2013 103),Z6192,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2893,Z7149,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4536,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1444 84),Z5614,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 Z2199 44),Z6436,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u64 Z3063 64),Z7509,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3158,Z7586,(R u1 Z11 1)⟩,⟨(R Z746 u16 16),Z4664,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1483 29),Z5665,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 Z2254 44),Z6484,(R u44 Z2254 44),(R u44 Z2254 44)⟩⟩,⟨⟨(R Z164 u20 20),Z3495,Z7772,(R Z164 u20 20)⟩,⟨(R u84 Z1027 84),Z4873,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5856 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),Z6704,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3765,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1181,Z5212,Z1181,Z1181⟩,⟨(R Z1866 u108 108),Z6070,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2713 113),Z7054,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4146,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1354,(R (R Z5498 u63 63) u127 127),Z1354,Z1354⟩,⟨(R u103 Z2057 103),Z6248,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2979,Z7257,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,Z7625,(R u1 Z36 1)⟩,⟨(R u80 Z817 80),Z4757,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1499 93),Z5710,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6538,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3546,Z7844,(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1083 93),Z5088,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1753,Z5962,Z1753,Z1753⟩,⟨(R u113 Z2515 113),Z6818,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z365,Z3823,Z365,Z365⟩,⟨Z1204,Z5274,Z1204,Z1204⟩,⟨Z1937,Z6108,Z1937,Z1937⟩,⟨(R u120 Z2774 120),Z7098,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u76 Z541 76),Z4324,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1384,Z5540,Z1384,Z1384⟩,⟨(R u109 Z2110 109),Z6288,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2997,Z7335,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,Z7680,(R u65 Z68 65)⟩,⟨(R u84 Z920 84),Z4810,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1531 93),Z5744,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z6582,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z262,Z3614,Z262,Z262⟩,⟨Z1124,(R (R Z5126 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u103 Z1798 103),Z6000,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2554 113),Z6893,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3878,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u120 Z1242 120),Z5434,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1971,Z6150,Z1971,Z1971⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7128,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4418 u63 63) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1411,(R (R Z5586 u63 63) u127 127),Z1411,Z1411⟩,⟨Z2179,Z6408,Z2179,Z2179⟩,⟨Z3049,(R Z7386 u116 116),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3451,(R Z7720 u116 116),(R u65 Z115 65)⟩,⟨(R u84 Z967 84),Z4842,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1590 93),Z5800,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2381,(R Z6656 u116 116),Z2381,Z2381⟩⟩,⟨⟨Z294,Z3675,Z294,Z294⟩,⟨Z1146,Z5162,Z1146,Z1146⟩,⟨Z1828,Z6039,Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z6987,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,⟨Z1310,Z5466,Z1310,Z1310⟩,⟨(R u103 Z2021 103),Z6200,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2928 113),Z7180,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z671,Z4553,Z671,Z671⟩,⟨(R u84 Z1448 84),Z5622,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2232,Z6444,Z2232,Z2232⟩,⟨(R u44 Z3068 44),Z7522,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3205 u128 128),Z7595,(R u65 Z21 65)⟩,⟨(R u80 Z756 80),(R (R Z4691 u63 63) u127 127),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1487 93),Z5673,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6496,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩⟩,⟨⟨(R u76 Z172 76),Z3501,(R Z7784 u116 116),(R u76 Z172 76)⟩,⟨(R (R u84 Z1037 84) u116 116),(R (R Z4888 u63 63) u127 127),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1712,Z5866,Z1712,Z1712⟩,⟨(R u49 Z2497 49),Z6723,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3793,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1187,Z5225,Z1187,Z1187⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6080 u116 116),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2742,Z7059,Z2742,Z2742⟩⟩,⟨⟨Z502,Z4156,Z502,Z502⟩,⟨Z1358,(R (R Z5507 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u103 Z2061 103),Z6258,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2985,(R Z7266 u116 116),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3323,Z7641,(R u1 Z40 1)⟩,⟨(R u80 Z827 80),Z4766,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u29 Z1503 29),Z5718,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),Z6550,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3572,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1099,Z5096,Z1099,Z1099⟩,⟨Z1759,Z5974,Z1759,Z1759⟩,⟨Z2522,Z6831,Z2522,Z2522⟩⟩,⟨⟨(R Z374 u16 16),Z3843,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5295,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1947,Z6122,Z1947,Z1947⟩,⟨Z2778,Z7104,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z545 76),Z4334,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1395,Z5546,Z1395,Z1395⟩,⟨(R u109 Z2122 109),Z6358,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3021 u63 63),Z7354,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩,⟨⟨⟨Z87,Z3385,Z7692,Z87⟩,⟨(R u84 Z924 84),Z4817,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1535 93),(R (R Z5751 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2338 45),Z6590,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z270,Z3632,Z270,Z270⟩,⟨Z1132,Z5136,Z1132,Z1132⟩,⟨(R u103 Z1809 103),Z6012,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2558 113),Z6948,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3889,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1254,(R (R Z5442 u63 63) u127 127),Z1254,Z1254⟩,⟨Z1975,Z6160,Z1975,Z1975⟩,⟨(R u120 Z2876 120),Z7135,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4466 u63 63) u127 127),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1420,Z5598,Z1420,Z1420⟩,⟨(R Z2184 u108 108),Z6416,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3054,Z7493,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3456,Z7733,(R u65 Z125 65)⟩,⟨(R u84 Z971 84),(R (R Z4848 u63 63) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1606,Z5809,Z1606,Z1606⟩,⟨(R u45 Z2395 45),(R Z6664 u116 116),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z298,Z3710,Z298,Z298⟩,⟨Z1154,Z5173,Z1154,Z1154⟩,⟨(R u44 Z1832 44),Z6054,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2615 113),Z6993,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z476,Z4028,Z476,Z476⟩,⟨Z1322,(R (R Z5472 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u103 Z2025 103),(R Z6212 u116 116),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2946,Z7218,Z2946,Z2946⟩⟩,⟨⟨Z696,Z4568,Z696,Z696⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5635,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R Z2237 u108 108),Z6456,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3072 44),Z7535,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3209,Z7602,(R u65 Z25 65)⟩,⟨(R u80 Z807 80),(R (R Z4708 u63 63) u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1491 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2300 45),(R Z6512 u116 116),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u76 Z178 76),Z3527,(R Z7803 u116 116),(R u76 Z178 76)⟩,⟨(R (R u84 Z1041 84) u116 116),(R (R Z4902 u63 63) u127 127),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1734,Z5915,Z1734,Z1734⟩,⟨(R u113 Z2507 113),Z6740,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z347,Z3799,Z347,Z347⟩,⟨Z1195,(R (R Z5246 u63 63) u127 127),Z1195,Z1195⟩,⟨(R u109 Z1906 109),Z6090,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2757 u56 56),Z7064,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z512,(R (R Z4187 u63 63) u127 127),Z512,Z512⟩,⟨Z1368,(R (R Z5520 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z6270 u116 116),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨Z2989,Z7270,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,Z7652,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4783 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),Z5732,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z6558,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z244,Z3585,Z244,Z244⟩,⟨Z1111,(R (R Z5101 u63 63) u127 127),Z1111,Z1111⟩,⟨Z1763,Z5984,Z1763,Z1763⟩,⟨(R u49 Z2526 49),Z6848,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z380,Z3857,Z380,Z380⟩,⟨(R u120 Z1231 120),Z5304,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1957,Z6130,Z1957,Z1957⟩,⟨(R (R Z2809 u56 56) u63 63),Z7109,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z550,(R (R Z4366 u63 63) u127 127),Z550,Z550⟩,⟨Z1402,Z5557,Z1402,Z1402⟩,⟨(R u44 Z2138 44),Z6370,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3033,(R Z7364 u116 116),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3395,(R Z7699 u116 116),(R u1 Z91 1)⟩,⟨Z934,(R (R Z4825 u63 63) u127 127),Z934,Z934⟩,⟨(R u29 Z1555 29),Z5771,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),(R Z6606 u116 116),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z282,Z3639,Z282,Z282⟩,⟨Z1137,Z5146,Z1137,Z1137⟩,⟨(R u44 Z1820 44),Z6020,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2577 49),Z6972,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u80 Z399 80),Z3992,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1281 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2008 103),Z6182,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 (R Z2889 u116 116) 120),Z7141,(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4516,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5605,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R Z2188 u108 108),(R Z6428 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 Z3059 64),Z7504,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3463,Z7743,(R u65 Z129 65)⟩,⟨Z988,Z4857,Z988,Z988⟩,⟨(R u80 Z1638 80),(R (R Z5816 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2421 109),Z6676,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z303,Z3730,Z303,Z303⟩,⟨Z1165,Z5178,Z1165,Z1165⟩,⟨(R u44 Z1836 44),Z6058,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z7010 u116 116),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R Z481 u12 12),Z4122,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1330,Z5478,Z1330,Z1330⟩,⟨(R u103 Z2029 103),Z6220,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2962,Z7230,Z2962,Z2962⟩⟩,⟨⟨(R u80 Z713 80),Z4595,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u84 Z1457 84),Z5645,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2241,Z6464,Z2241,Z2241⟩,⟨(R (R Z3101 u108 108) u128 128),Z7542,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37059 ok37059)
