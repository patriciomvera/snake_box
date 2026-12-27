import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s15394 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144050653250650208) (lf 90117) (lf 90117)) (lf 11511308765289750364200) (lf 69826438324271) (lf 100066497314832)) (node (node (lf 9961448974183116652550) (lf 17181310996) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 40136939708425) (lf 16443547829) (lf 13087014976)) (node (node (lf 6715398561535624495238) (lf 1153049061244076102) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 16443416773) (lf 1153061708850118846) (lf 116553870213136)) (node (lf 8781505959783715651726) (lf 16443547845) (lf 3408193) (lf 810743596881182766))) (node (node (node (lf 7158066364012550996100) (lf 96768163627016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 532541) (lf 9372026984762366017710) (lf 136347495456784)) (node (node (lf 5704425491) (lf 140748494667812) (lf 5704425491) (lf 5704425491)) (lf 614411) (lf 136905775308983) (lf 1080981565829988419)) (node (lf 97318121824421) (lf 1745097) (lf 3547567) (lf 1080981565829988368)) (node (lf 12148170899) (lf 16577798375) (lf 3424597) (lf 900818886352961588))) (node (node (node (lf 2617434119) (lf 140750642249736) (lf 2617434119) (lf 2617434119)) (lf 21475369020) (lf 132507057856689) (lf 94568939257900)) (node (node (lf 319523) (lf 140748628885542) (lf 319523) (lf 319523)) (lf 130855844003982) (lf 66528306077753) (lf 1116985074618007568)) (node (lf 24741897609229) (lf 193520556818512) (lf 3293463) (lf 1080956277062369320)) (node (lf 134153036538034) (lf 108807751488355205487591464) (lf 3309923) (lf 963870381587300406))) (node (node (node (lf 1140957195) (lf 891809492638416908) (lf 1140957195) (lf 1140957195)) (lf 954873085387358340) (lf 16577880243) (lf 1116991674574110772)) (node (node (lf 125906229502117) (lf 1098992670099800144) (lf 125906229502117) (lf 125906229502117)) (lf 1728595) (lf 17248985325) (lf 1080959575597105168)) (node (lf 8707709974640019669132) (lf 1925283) (lf 3457325) (lf 819749694476828716)) (node (lf 104465887019174) (lf 16040960235) (lf 3539321) (lf 1080981565829988416)))) (node (node (node (node (lf 548871) (lf 11812167736) (lf 548871) (lf 548871)) (lf 417835) (lf 140203907735787) (lf 13086752784)) (node (node (lf 1171591) (lf 114361021104150) (lf 1171591) (lf 1171591)) (lf 57729796874309) (lf 69827109511255) (lf 136347495456832)) (node (node (lf 8486322024707295297670) (lf 1153056758496673872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 65427317907479) (lf 17249067257) (lf 136347495432208)) (node (lf 132503030849709) (lf 1892455) (lf 3522881) (lf 95663954591790))) (node (node (node (lf 2483101701) (lf 11811618824) (lf 2483101701) (lf 2483101701)) (lf 12685058221) (lf 1657386792662171728) (lf 774711505823563816)) (node (node (lf 1252030384766599174) (lf 8707800041680603316260) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 7315431437) (lf 140204310323415) (lf 131952334995552)) (node (lf 127554691580068) (lf 778323) (lf 3326217) (lf 139646433230864)) (node (lf 16308920467) (lf 16040911047) (lf 3359067) (lf 1080962874132135988))) (node (node (node (lf 13355835527) (lf 1044949469739221000) (lf 13355835527) (lf 13355835527)) (lf 614467) (lf 141303419314385) (lf 95668450885678)) (node (node (lf 1400995) (lf 127555160834104) (lf 1400995) (lf 1400995)) (lf 6510223433) (lf 136905775554793) (lf 94562295316496)) (node (lf 11068532865973856010252) (lf 23623114832) (lf 3440925) (lf 6641611587432091074604)) (node (lf 1499191) (lf 136905372803301) (lf 3285391) (lf 1144014369366474806))) (node (node (node (lf 139277) (lf 1107982274752593932) (lf 139277) (lf 139277)) (lf 12027664485213765386246) (lf 66528306044981) (lf 900827140072210486)) (node (node (lf 8412490009117514285188) (lf 936856480001851448) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16309215443) (lf 140753864851676) (lf 98960341893136)) (node (lf 61026049810447) (lf 1876069) (lf 3457327) (lf 963864884029161516)) (node (lf 135252682399910) (lf 7584194667) (lf 3359103) (lf 136347495694400)))) (node (node (node (node (lf 1106053) (lf 1044912086343319560) (lf 1106053) (lf 1106053)) (lf 1548459) (lf 16175194343) (lf 117653516083216)) (node (node (lf 44531361898505) (lf 7674593222366639472676) (lf 44531361898505) (lf 44531361898505)) (lf 12101532530700077023300) (lf 69826975031351) (lf 963880284506996808)) (node (lf 57727112241189) (lf 12618104422856248672278) (lf 141304291852528) (lf 1080973869248479248)) (node (lf 131953275027628) (lf 7047274535) (lf 3227975) (lf 954858784957300782))) (node (node (node (lf 13221601413) (lf 127555160834056) (lf 13221601413) (lf 13221601413)) (lf 1564855) (lf 132507192107185) (lf 900827139132686376)) (node (node (lf 1252047979033059334) (lf 1153035864822644772) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 14027415751) (lf 9372063017957968363702) (lf 1117024657037197379)) (node (lf 3154485291) (lf 1810643) (lf 3522833) (lf 774711501327269928)) (node (lf 29140480991253) (lf 15503777959) (lf 3408225) (lf 900818887963639860))) (node (node (node (lf 9740061023700435124228) (lf 96766418649100) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1663171) (lf 9445818464107210014928) (lf 98960341893155)) (node (node (lf 88253503491431971867082756) (lf 17181311032) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6510223377) (lf 16712130793) (lf 1116987273641295888)) (node (lf 130303739125925) (lf 1990885) (lf 3178789) (lf 8855220876281263800364)) (node (lf 65424767508519) (lf 132506789159081) (lf 3408241) (lf 1144014369366736950))) (node (node (node (lf 94567463469188) (lf 7674584203072756809742) (lf 94567463469188) (lf 94567463469188)) (lf 14430052551) (lf 16443662549) (lf 109955995164736)) (node (node (lf 30239724199943) (lf 7674737355146901635140) (lf 30239724199943) (lf 30239724199943)) (lf 1744981) (lf 134156258083004) (lf 1144013269854748688)) (node (lf 1360147563759878158) (lf 7852564549) (lf 3178809) (lf 1144008871808335916)) (node (lf 66524279136309) (lf 15906726061) (lf 3506559) (lf 1144050653250650176)))) (node (node (node (node (lf 1597573) (lf 90163711868936) (lf 1597573) (lf 1597573)) (lf 104466222563498) (lf 16175194287) (lf 13087014928)) (node (node (lf 1225023080250834952) (lf 936845490522816548) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 14027399365) (lf 140204444672231) (lf 963886874261880899)) (node (lf 31338833158153) (lf 14430150857) (lf 3293443) (lf 1080980466318344208)) (node (lf 3691421747) (lf 7986798663) (lf 3424585) (lf 9372026949020989390894))) (node (node (node (lf 1006706695) (lf 17180327944) (lf 1006706695) (lf 1006706695)) (lf 2089151) (lf 141303419363537) (lf 1144006675268616232)) (node (node (lf 156134677839884) (lf 891803990382542886) (lf 156134677839884) (lf 156134677839884)) (lf 13624729743) (lf 2039929) (lf 92363272028176)) (node (lf 15772000427) (lf 1810645) (lf 3326229) (lf 7822239234749645635624)) (node (lf 93091568025198314593337364) (lf 66528037642281) (lf 3514795) (lf 1080962874132398132))) (node (node (node (lf 9740205152083120300038) (lf 8560027917512914272268) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 6778691653) (lf 9445818463007429755056) (lf 98962489376803)) (node (node (lf 125905692598437) (lf 936857585956028486) (lf 125905692598437) (lf 125905692598437)) (lf 62127843385361) (lf 17249018089) (lf 95661806960656)) (node (lf 6936768500368374268044) (lf 1990887) (lf 3260711) (lf 810742497369554988)) (node (lf 11437512781245968695334) (lf 9150666052579047833768) (lf 3252619) (lf 116554675683392))) (node (node (node (lf 11543879812) (lf 936838887815544852) (lf 11543879812) (lf 11543879812)) (lf 8486466154191170060422) (lf 16712114389) (lf 117653516083264)) (node (node (lf 127005338443943) (lf 1153035866970128452) (lf 127005338443943) (lf 127005338443943)) (lf 1531287650685304852) (lf 1720444884832141406) (lf 100062001020944)) (node (lf 131403384971407) (lf 15638241445) (lf 3473723) (lf 9150548925446248644652)) (node (lf 35737953542185) (lf 15906676909) (lf 94568939094032) (lf 1080980466318442580))))) (node (node (node (node (node (lf 155653) (lf 96766419492876) (lf 155653) (lf 155653)) (lf 499763) (lf 69826438291503) (lf 100060054863888)) (node (node (lf 11745222795) (lf 140751447654420) (lf 11745222795) (lf 11745222795)) (lf 57729796874311) (lf 16443416757) (lf 131952334995520)) (node (node (lf 8486322024707362447522) (lf 1153049061915164752) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1098999269653364932) (lf 140754603131070) (lf 117653516058640)) (node (lf 8781505959783715618958) (lf 16443547813) (lf 3440961) (lf 819750793988456494))) (node (node (node (lf 1089541) (lf 91263223513096) (lf 1089541) (lf 1089541)) (lf 4094074925) (lf 1974385) (lf 139648916504592)) (node (node (lf 3556941829) (lf 7674728330355460833316) (lf 3556941829) (lf 3556941829)) (lf 1925323) (lf 140204310421719) (lf 1080981571400237142)) (node (lf 128104984289447) (lf 2040021) (lf 3178761) (lf 1144031961552699408)) (node (lf 16308936883) (lf 15638257863) (lf 3490133) (lf 954862082686713908))) (node (node (node (lf 4764917767) (lf 936857579513495560) (lf 4764917767) (lf 4764917767)) (lf 21475369016) (lf 141303419347153) (lf 963864884029186092)) (node (node (lf 417827) (lf 1153035864956862502) (lf 417827) (lf 417827)) (lf 130855843971214) (lf 1693419988264583272) (lf 1144006672784883728)) (node (lf 11068316684945203691532) (lf 193520556818512) (lf 3326231) (lf 1144006672785080360)) (node (lf 134152566751396) (lf 136905372803303) (lf 3178857) (lf 100062001102902))) (node (node (node (lf 3020005387) (lf 936845488912203788) (lf 3020005387) (lf 3020005387)) (lf 1026930679425286276) (lf 1108019665060905138) (lf 1144013272338382900)) (node (node (lf 125905692565637) (lf 1107999869354557520) (lf 125905692565637) (lf 125905692565637)) (lf 5839167571) (lf 17248985309) (lf 1116988373152940048)) (node (lf 8707709976289488437388) (lf 1990851) (lf 3506477) (lf 819749696624312364)) (node (lf 1107989974220161190) (lf 16040943787) (lf 3187075) (lf 1117010363385823296)))) (node (node (node (node (lf 286739) (lf 17181311099) (lf 286739) (lf 286739)) (lf 1414197357230571562) (lf 16175194347) (lf 109964249595920)) (node (node (lf 1433743) (lf 140751447654422) (lf 1433743) (lf 1433743)) (lf 44535120437257) (lf 69827109511223) (lf 139648916504640)) (node (lf 1384489) (lf 65426780905495) (lf 17249067249) (lf 139646432968720)) (node (lf 132503030849705) (lf 7449944167) (lf 3547567) (lf 1116988373153087534))) (node (node (node (lf 4630585349) (lf 107763951239176) (lf 4630585349) (lf 4630585349)) (lf 1548469) (lf 1657386792662138960) (lf 810740302842593320)) (node (node (lf 1252047976952643590) (lf 8781587017975575740452) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1495254455284219972) (lf 140204310323383) (lf 131954482479200)) (node (lf 127555161366694) (lf 778315) (lf 3244303) (lf 1117024657037197328)) (node (lf 1482805) (lf 16040911015) (lf 3391835) (lf 1116991671687970868))) (node (node (node (lf 13356032135) (lf 140751447654408) (lf 13356032135) (lf 13356032135)) (lf 680003) (lf 141303419314353) (lf 107214061174830)) (node (node (lf 1466531) (lf 129754184122424) (lf 1466531) (lf 1466531)) (lf 7583965257) (lf 16712130805) (lf 900814488306286608)) (node (lf 97318390292645) (lf 942181) (lf 3473693) (lf 6715398563727063498796)) (node (lf 31339772796967) (lf 132506789388457) (lf 3309935) (lf 9150485880549023481910))) (node (node (node (lf 3020038157) (lf 882782497342423052) (lf 3020038157) (lf 3020038157)) (lf 12027736542807803314182) (lf 66528305913909) (lf 963870381587324982)) (node (node (lf 8412526037914533249156) (lf 936857579513495608) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14430134419) (lf 140753864851644) (lf 900818886352863248)) (node (lf 61026049777679) (lf 7047258181) (lf 3424565) (lf 94564442964012)) (node (lf 1107989974220161190) (lf 7584194605) (lf 3383707) (lf 139646433230912)))) (node (node (node (node (lf 1138821) (lf 96766552817672) (lf 1138821) (lf 1138821)) (lf 1564851) (lf 132507192058031) (lf 117660831105040)) (node (node (lf 44531361882121) (lf 8560036937906308562980) (lf 44531361882121) (lf 44531361882121)) (lf 13490512069) (lf 113038991888536552793096246) (lf 1080973874818842696)) (node (lf 31338833174537) (lf 14430134471) (lf 3187075) (lf 1117002666804314128)) (node (lf 131953275027624) (lf 7986864231) (lf 3260743) (lf 9371900848231422787630))) (node (node (node (lf 13221798021) (lf 114354578456584) (lf 13221798021) (lf 13221798021)) (lf 17114325175) (lf 141303419363561) (lf 92369916264488)) (node (node (lf 156134677839884) (lf 96768163774502) (lf 156134677839884) (lf 156134677839884)) (lf 14027415695) (lf 9372063017957968232630) (lf 774711497837576208)) (node (lf 7181033515) (lf 1810635) (lf 3178773) (lf 783718700582027304)) (node (lf 31339638464533) (lf 9076870068535266164902) (lf 3440993) (lf 9150485879449511854132))) (node (node (node (lf 9740205138888510980100) (lf 792723703766220812) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1728707) (lf 9445818464107210014896) (lf 98966985769012)) (node (node (lf 88255274414891845003001860) (lf 891820490170613828) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 7583965201) (lf 141303956283625) (lf 1144008871808172048)) (node (lf 103915728511117) (lf 1876163) (lf 3195173) (lf 9150368781461153497132)) (node (lf 65424767508503) (lf 9150666052579048063176) (lf 3457393) (lf 109957605818432))) (node (node (node (lf 9463480452) (lf 747675607227482126) (lf 9463480452) (lf 9463480452)) (lf 15503794375) (lf 16443662517) (lf 109964249595968)) (node (node (lf 56628540203047) (lf 8560181070686570725444) (lf 56628540203047) (lf 56628540203047)) (lf 64327135043605) (lf 2089087) (lf 100059853537296)) (node (lf 1360147563759845390) (lf 15906709733) (lf 3309881) (lf 900814489917128748)) (node (lf 35737953558569) (lf 16175177957) (lf 3539327) (lf 954873078608461896)))) (node (node (node (node (lf 1138823) (lf 936838887815544840) (lf 1138823) (lf 1138823)) (lf 1548349) (lf 17114718443) (lf 131948912074768)) (node (node (lf 1543675923) (lf 1044931881579905060) (lf 1543675923) (lf 1543675923)) (lf 15638012101) (lf 140204444672215) (lf 116561319559252)) (node (lf 57728185999397) (lf 1761493) (lf 3449251) (lf 1117009263874179088)) (node (lf 3691405331) (lf 7986798631) (lf 3391821) (lf 819754092523339828))) (node (node (node (lf 1543577607) (lf 891820483057057800) (lf 1543577607) (lf 1543577607)) (lf 175926223011896) (lf 141303419363505) (lf 1144021519011135528)) (node (node (lf 1564815) (lf 1044926379994841126) (lf 1564815) (lf 1564815)) (lf 16040648847) (lf 66528440393833) (lf 900812289282998288)) (node (lf 15772016811) (lf 6510338135) (lf 3162391) (lf 819747497601056808)) (node (lf 134702322573477) (lf 66527500509225) (lf 3539297) (lf 1116991671688233012))) (node (node (node (lf 9597722763) (lf 792724803277864972) (lf 9597722763) (lf 9597722763)) (lf 5704818693) (lf 1990771) (lf 98966986031156)) (node (node (lf 99517145063557) (lf 1044943977013116998) (lf 99517145063557) (lf 99517145063557)) (lf 62128917192721) (lf 1153058410315284712) (lf 900815587817930768)) (node (lf 8707709976289488486564) (lf 1892547) (lf 3309863) (lf 8855247897879028072492)) (node (lf 11437512781245968695318) (lf 9150666052578913616040) (lf 3342711) (lf 1080980466318344256))) (node (node (node (lf 1171471) (lf 91263223513108) (lf 1171471) (lf 1171471)) (lf 1646665) (lf 16712114357) (lf 117660831105088)) (node (node (lf 100616656707719) (lf 1153049061109858372) (lf 100616656707719) (lf 100616656707719)) (lf 1531287650685190164) (lf 1720444884832075870) (lf 1116992771199516688)) (node (lf 131403384938639) (lf 16443613413) (lf 3506491) (lf 9371909854331165917228)) (node (lf 66524816023605) (lf 1957999) (lf 95668450738192) (lf 1117009263874277460))))) (node (node (node (node (node (lf 548869) (lf 76974068793356) (lf 548869) (lf 548869)) (lf 499755) (lf 13503521126143666995246) (lf 10939269136)) (node (node (lf 1171595) (lf 936838887815544854) (lf 1171595) (lf 1171595)) (lf 44535120453641) (lf 9150688575524852891828) (lf 131948912074816)) (node (node (lf 8486285992611741450374) (lf 1153051260938453072) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1761367) (lf 140754603065534) (lf 6442975248)) (node (lf 8781505959233624260750) (lf 15369543845) (lf 3473729) (lf 819750796135940142))) (node (node (node (lf 872488965) (lf 1044926379994693640) (lf 872488965) (lf 872488965)) (lf 499765) (lf 62129856946281) (lf 139646432993296)) (node (node (lf 5704687637) (lf 7674737337554715590692) (lf 5704687637) (lf 5704687637)) (lf 1663115) (lf 140204310421687) (lf 1144031961552699459)) (node (lf 96768366002340) (lf 2040009) (lf 3260681) (lf 131948912312336)) (node (lf 12282388627) (lf 15638257831) (lf 3539285) (lf 963869282075672628))) (node (node (node (lf 4765048839) (lf 1044943972181000200) (lf 4765048839) (lf 4765048839)) (lf 565315) (lf 141303419347121) (lf 94568939520044)) (node (node (lf 1351843) (lf 107763951239224) (lf 1351843) (lf 1351843)) (lf 130855441318030) (lf 1693419988264583224) (lf 783720896249823248)) (node (lf 11068532857727317475340) (lf 23623114846) (lf 3375389) (lf 900812290893873192)) (node (lf 1098981675319574692) (lf 132506789404873) (lf 3342697) (lf 1080963973643763766))) (node (node (node (lf 106507) (lf 1044931879969292300) (lf 106507) (lf 106507)) (lf 8412670170696942895236) (lf 2007157) (lf 100066497396790)) (node (node (lf 125906229436549) (lf 140751448440912) (lf 125906229436549) (lf 125906229436549)) (lf 16309199059) (lf 17248919773) (lf 1144009971319816208)) (node (lf 1433647) (lf 1990819) (lf 3359023) (lf 9371765739143089799212)) (node (lf 135252682399922) (lf 1071986469458493610) (lf 3219847) (lf 1144031961552699456)))) (node (node (node (node (lf 548883) (lf 140750776918086) (lf 548883) (lf 548883)) (lf 1564861) (lf 132507192090799) (lf 116553869975568)) (node (node (lf 9346855575561) (lf 792724804888477732) (lf 9346855575561) (lf 9346855575561)) (lf 57729259970569) (lf 66528440148023) (lf 139646432993344)) (node (lf 31338833174565) (lf 12618104422856248672326) (lf 141304358969585) (lf 954873077803057168)) (node (lf 132503030833321) (lf 7986815079) (lf 3260741) (lf 1144009971319963694))) (node (node (node (lf 2483200005) (lf 108863462883336) (lf 2483200005) (lf 2483200005)) (lf 1548461) (lf 132507192107241) (lf 819747502097350696)) (node (node (lf 1252047979033059346) (lf 9002947946860493013028) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 1495239061718728716) (lf 140204310192311) (lf 136350381572192)) (node (lf 127555161366692) (lf 1007711) (lf 3408145) (lf 1144050653250650128)) (node (lf 31339638579237) (lf 16577781959) (lf 3318163) (lf 1144013269854847028))) (node (node (node (lf 22541129293831) (lf 140753058463752) (lf 22541129293831) (lf 22541129293831)) (lf 1614019) (lf 132506789224625) (lf 95668451147822)) (node (node (lf 1351717) (lf 134152230699064) (lf 1351717) (lf 1351717)) (lf 5436416017) (lf 141303956300009) (lf 954857684640038928)) (node (lf 97318390292621) (lf 106994141370981130044981282) (lf 3490077) (lf 783720897457799212)) (node (lf 31339772796951) (lf 136905372803273) (lf 3342703) (lf 954863183003811894))) (node (node (node (lf 3020005381) (lf 936825693676175372) (lf 3020005381) (lf 3020005381)) (lf 98531217821732469624815622) (lf 16712114419) (lf 100066497658934)) (node (node (lf 1368103) (lf 1044949469739221048) (lf 1368103) (lf 1368103)) (lf 16309182611) (lf 140753864720572) (lf 98962489376784)) (node (lf 1360112928808026126) (lf 7315693637) (lf 3359031) (lf 1080958476085624876)) (node (lf 35737953558581) (lf 16175177963) (lf 3408255) (lf 1117024657037197376)))) (node (node (node (node (lf 1204357) (lf 747687700647411720) (lf 1204357) (lf 1204357)) (lf 1564843) (lf 17114734831) (lf 10939531280)) (node (node (lf 1224988445433233416) (lf 1153012775078117412) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 128106595147973) (lf 140204444672243) (lf 1117002671837872200)) (node (lf 57728185999399) (lf 16577650887) (lf 3195139) (lf 1144024264971190288)) (node (lf 131953275011240) (lf 7449927751) (lf 3293511) (lf 963865984212058158))) (node (node (node (lf 107763146522757) (lf 127550328602632) (lf 107763146522757) (lf 107763146522757)) (lf 1564847) (lf 132507192074449) (lf 1116985077504344104)) (node (node (lf 19059408916) (lf 936845490657034278) (lf 19059408916) (lf 19059408916)) (lf 14027382927) (lf 9150697582724241866934) (lf 783718697226534928)) (node (lf 11745468587) (lf 1728715) (lf 3195157) (lf 810740296198815784)) (node (lf 64325255864341) (lf 1908841) (lf 3473761) (lf 954862083492184116))) (node (node (node (lf 79791760605864921497911300) (lf 738667308461096972) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1613893) (lf 8892402629997261095088) (lf 107214463828020)) (node (node (lf 99517413531813) (lf 936856486444400708) (lf 99517413531813) (lf 99517413531813)) (lf 62128917192777) (lf 17249018101) (lf 810743593928343568)) (node (lf 130304007577741) (lf 1876131) (lf 3162407) (lf 9371729710346070769708)) (node (lf 65424633258023) (lf 9150666052579048063144) (lf 3482023) (lf 1117002666804314176))) (node (node (node (lf 94567463469188) (lf 96766553161742) (lf 94567463469188) (lf 94567463469188)) (lf 15503909063) (lf 134706483601589) (lf 116553870237760)) (node (node (lf 88859811120682653817520134) (lf 1153030369411907652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1531287650685304900) (lf 14093884496544902529118) (lf 900819985864507408)) (node (lf 97318524477583) (lf 16443580645) (lf 3359035) (lf 8855392013067104190508)) (node (lf 66524816023607) (lf 132507057823917) (lf 92369915805712) (lf 1144024264971386952)))) (node (node (node (node (lf 1597575) (lf 1044925280483049480) (lf 1597575) (lf 1597575)) (lf 4362575925) (lf 17114718439) (lf 131954482479120)) (node (node (lf 14094319763) (lf 936838887815708708) (lf 14094319763) (lf 14094319763)) (lf 1044949476249747652) (lf 140204444672183) (lf 1080980466318344259)) (node (lf 57727112224777) (lf 1761481) (lf 3482023) (lf 1144030862041055248)) (node (lf 7717969971) (lf 6912794663) (lf 3457357) (lf 7379517383576880857140))) (node (node (node (lf 2617319431) (lf 936856480001851400) (lf 2617319431) (lf 2617319431)) (lf 175926223011896) (lf 132507191877809) (lf 810742501865848876)) (node (node (lf 1556622) (lf 1071947978161717286) (lf 1556622) (lf 1556622)) (lf 130855844004038) (lf 66528440393785) (lf 963862685005709328)) (node (lf 8633859947400709554314) (lf 8523620447) (lf 3211543) (lf 9150404808059149271080)) (node (lf 103366241173668) (lf 108807456308923179341512744) (lf 3162467) (lf 1144013269855109172))) (node (node (node (lf 11476787339) (lf 96766418944012) (lf 11476787339) (lf 11476787339)) (lf 97926681115941660810297348) (lf 7986913395) (lf 98962489499700)) (node (node (lf 125905424130181) (lf 1044949474571255888) (lf 125905424130181) (lf 125905424130181)) (lf 16174948553) (lf 1040507) (lf 954858784151683088)) (node (lf 8707655931444491223180) (lf 1892515) (lf 3326247) (lf 9150395803058917769260)) (node (lf 135801968418983) (lf 7449976939) (lf 3424633) (lf 1144030862041055296))) (node (node (node (lf 25839664226315) (lf 11811618836) (lf 25839664226315) (lf 25839664226315)) (lf 44535120453701) (lf 136905641205941) (lf 10939531328)) (node (node (lf 127005875314855) (lf 8560226107782356140102) (lf 127005875314855) (lf 127005875314855)) (lf 16443416787) (lf 141304358953199) (lf 1144014369366392848)) (node (lf 8781505959783715651750) (lf 15906676933) (lf 3350935) (lf 9372062976718496792620)) (node (lf 66524279119913) (lf 62129856929839) (lf 98966985670672) (lf 1144030862041153620))))) (node (node (node (node (node (lf 155655) (lf 11812167700) (lf 155655) (lf 155655)) (lf 1007677) (lf 13503584176538450182190) (lf 4496818192)) (node (node (lf 11745222791) (lf 91263223513110) (lf 11745222791) (lf 11745222791)) (lf 57729259986953) (lf 2023543) (lf 131954482479168)) (node (node (lf 8486322021408760414342) (lf 1153055658985029712) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 65426781003799) (lf 140204243271870) (lf 131948912050192)) (node (lf 97318524526761) (lf 9003074085041038983332) (lf 3506497) (lf 963865983540789294))) (node (node (node (lf 1409359877) (lf 140748628738056) (lf 1409359877) (lf 1409359877)) (lf 499757) (lf 62129856946257) (lf 139651063988240)) (node (node (lf 10182981059645083369476) (lf 8560226089090658467876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 7315529797) (lf 135805995245751) (lf 1144031966183538774)) (node (lf 1044931881915957412) (lf 136353804878024) (lf 3293449) (lf 136347495694352)) (node (lf 16308953267) (lf 16577847527) (lf 3359063) (lf 98962489475124))) (node (node (node (lf 11208351879) (lf 140750776483848) (lf 11208351879) (lf 11208351879)) (lf 581699) (lf 132507057660081) (lf 1144008874291871788)) (node (node (lf 1368227) (lf 114361021104184) (lf 1368227) (lf 1368227)) (lf 1712209) (lf 1693419988264484920) (lf 810742494416699408)) (node (lf 11068532865973856059404) (lf 193520556818512) (lf 3391773) (lf 1116985074618466344)) (node (lf 134153036538020) (lf 132506789404841) (lf 3359083) (lf 1116992771199598646))) (node (node (node (lf 3020038157) (lf 1062946278478807052) (lf 3020038157) (lf 3020038157)) (lf 1026937276495052932) (lf 66528306159669) (lf 107214598045750)) (node (node (lf 8412526040113757855906) (lf 140753998577782) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14295916691) (lf 16443613405) (lf 819754091852234768)) (node (lf 61026049810471) (lf 8929278100447367282850) (lf 3408175) (lf 954857684640202796)) (node (lf 135252212596902) (lf 1941613) (lf 3416479) (lf 131948912312384)))) (node (node (node (node (lf 77978150488493595035746308) (lf 96766418583560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1548467) (lf 140203907735783) (lf 116553870237712)) (node (node (lf 44531361898509) (lf 747687701855387684) (lf 44531361898509) (lf 44531361898509)) (lf 57729796874249) (lf 69826975260759) (lf 139651063988288)) (node (lf 22542605918217) (lf 12617996332616565440534) (lf 17249018097) (lf 109957605818384)) (node (lf 97318457409704) (lf 7047274567) (lf 3162439) (lf 900815589428756526))) (node (node (node (lf 11074117765) (lf 114361021104136) (lf 11074117765) (lf 11074117765)) (lf 12819292335) (lf 141303419363565) (lf 92369916002344)) (node (node (lf 10256777044238822162438) (lf 9076734923155465437220) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1495254455284219916) (lf 9372063017957968363734) (lf 139648916504672)) (node (lf 1400875) (lf 1558312547588390986) (lf 3457297) (lf 774711499179786280)) (node (lf 31339638579221) (lf 16577781927) (lf 3375457) (lf 7896107282434980642868))) (node (node (node (lf 40134926016521) (lf 792711609138135052) (lf 40134926016521) (lf 40134926016521)) (lf 1630403) (lf 141303419117745) (lf 819754099167117364)) (node (node (lf 29140078370853) (lf 135251742343224) (lf 29140078370853) (lf 29140078370853)) (lf 7584096337) (lf 17249018103) (lf 94564442800144)) (node (lf 95119232770189) (lf 1892581) (lf 3522845) (lf 783720899605282860)) (node (lf 31339772698647) (lf 136905372803241) (lf 3375473) (lf 1116992771199860790))) (node (node (node (lf 368653) (lf 1153029266142167052) (lf 368653) (lf 368653)) (lf 12027736550504384708614) (lf 136905641320629) (lf 1144014371850010678)) (node (node (lf 30239724216359) (lf 140751447654456) (lf 30239724216359) (lf 30239724216359)) (lf 8929188018558074372242) (lf 140753327849660) (lf 1116991671687872528)) (node (lf 1360147563759878182) (lf 7315693605) (lf 3424567) (lf 1116987273641459756)) (node (lf 31339772813353) (lf 132507057873069) (lf 3473791) (lf 1144046255204073536)))) (node (node (node (node (lf 1335429) (lf 96768029392904) (lf 1335429) (lf 1335429)) (lf 1466539) (lf 140203907735727) (lf 6442999824)) (node (node (lf 1225023080250851340) (lf 96768029556772) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 15638012103) (lf 136905775538359) (lf 1144024269602144328)) (node (lf 57727112241161) (lf 135254360342726) (lf 3260675) (lf 116554675683344)) (node (lf 1466419) (lf 7449927719) (lf 3342663) (lf 1116988373153349678))) (node (node (node (lf 1105927) (lf 135247849521160) (lf 1105927) (lf 1105927)) (lf 17114325167) (lf 132507192074417) (lf 1116999921246863400)) (node (node (lf 19059408908) (lf 1044931881714122790) (lf 19059408908) (lf 19059408908)) (lf 16040730767) (lf 9372063017957162926262) (lf 819747494782369808)) (node (lf 11611234443) (lf 14765670602) (lf 3277077) (lf 810740298346299432)) (node (lf 93089501971846011145191444) (lf 66528037642313) (lf 3490145) (lf 963869282746941492))) (node (node (node (lf 9740205152082650513412) (lf 7674584201973245181964) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 5704851525) (lf 9445818464107209818288) (lf 963869282075697204)) (node (node (lf 95119098552453) (lf 1044942877501489220) (lf 95119098552453) (lf 95119098552453)) (lf 53331750363153) (lf 16712114409) (lf 819750793317302288)) (node (lf 103915460010125) (lf 1925351) (lf 3211559) (lf 810742495222071340)) (node (lf 65424633159703) (lf 9150634525732254580904) (lf 3211639) (lf 1144024264971190336))) (node (node (node (lf 11543879818) (lf 936845489046421518) (lf 11543879818) (lf 11543879818)) (lf 14430036103) (lf 16712114405) (lf 116561319460928)) (node (node (lf 100617059377319) (lf 8560226106682844512324) (lf 100617059377319) (lf 100617059377319)) (lf 1531270608053633044) (lf 1720444884832141422) (lf 954863182198259728)) (node (lf 131403519221927) (lf 15638241477) (lf 3391803) (lf 9371900847131911159852)) (node (lf 66524279136297) (lf 16175177901) (lf 107213658325008) (lf 963886874932985940)))) (node (node (node (node (lf 1335435) (lf 140748494503944) (lf 1335435) (lf 1335435)) (lf 4362575917) (lf 17114718383) (lf 136350381572112)) (node (node (lf 3556941843) (lf 1044925280483213348) (lf 3556941843) (lf 3556941843)) (lf 876619) (lf 136905775440055) (lf 117658683703382)) (node (lf 57728185999369) (lf 2040023) (lf 3514795) (lf 117654187327504)) (node (lf 12282405043) (lf 16040927463) (lf 3391829) (lf 819754094670823476))) (node (node (node (lf 4764803079) (lf 1044942872669356040) (lf 4764803079) (lf 4764803079)) (lf 175926223011896) (lf 141303419347177) (lf 810742495423397932)) (node (node (lf 303139) (lf 1107976775717552166) (lf 303139) (lf 303139)) (lf 114362766901390) (lf 66528440295481) (lf 92365419511824)) (node (lf 1417261) (lf 8523604055) (lf 3277079) (lf 92365419708456)) (node (lf 1098981675319574692) (lf 108807751456828358694338600) (lf 3195235) (lf 900819985864589366))) (node (node (node (lf 1155085) (lf 882802293383659532) (lf 1155085) (lf 1155085)) (lf 1026937276696404162) (lf 16577896691) (lf 107214464090164)) (node (node (lf 99517413499013) (lf 1062963873080770640) (lf 99517413499013) (lf 99517413499013)) (lf 16107839688) (lf 1007723) (lf 95663954444304)) (node (lf 8707709976289488486540) (lf 1925315) (lf 3391789) (lf 9371756731943835041836)) (node (lf 135802505322663) (lf 109412288176133265261412394) (lf 3449251) (lf 117654187327552))) (node (node (node (lf 25839664226311) (lf 114361021104148) (lf 25839664226311) (lf 25839664226311)) (lf 57729259987013) (lf 16443547861) (lf 6442999872)) (node (node (lf 127005875364007) (lf 1153035867104346182) (lf 127005875364007) (lf 127005875364007)) (lf 16443482325) (lf 140754603131118) (lf 109955995140112)) (node (lf 8781442908838841073806) (lf 15906676901) (lf 3375425) (lf 810743594733699118)) (node (lf 66524816023593) (lf 69826572574767) (lf 98960543219728) (lf 1144046255204073568))))))
set_option maxRecDepth 524288 in
private def p15394 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc443c8857013600e212ec8a7074a000413d889902460f5c1bb88a30502206a03cc5eb0aea082a005c3dd0926175c2ed85e50afa16fc2a1834d001602ba02bc53f0b92149202ac1d3060200dc456853908ba12f42be85db092500de178830110f222b404d897a8003229c0008055009622440248871103600dc008801b113a01e4089898509a2015c457852712fe054a03cc891113a221444c807907360e5c45788ab086e0e8c14b831507a60d444bc84ae80f3044c0e7889901820e8c4b180f5011a155442b85e30a46015c01588a306ee14ac14a83d3031a01c202ac001114e206c452888500aa227401b898505360c9418e832111460da44c2889d048e00dc1d28879013601e4457830b03a625ca03cc879113a097403c858d115a17240da82f30a6d097643c8079115a0dc4179825c80f30dd422f8485096a067c11581bc80ab221440d88a500aa227401b898500f20da6448811300ae25841354079913a0e942e188ad113221e40e181b500f2134418f88af06161eba02ac10b110a206c44e8037130a015c29385ad0ab60154135c1cf07390006000881a83d3054c22e84930b2215720efc4a103cd008e2f1853a8003229c011800082ab0e8c1b4812303be14ac0aa4175839e03d20aac8a906da228a011c0810045054e060896c80c300fc4c74059839e221201cc061001d008e011826b00460134085889900720a5c03c4039930622ac1d280c7021604140b288a500b225f41ca85cb1151008e011803d0072054c448407980a60f62011c985004601e445241539132009443840799312015a012c175127d008e0f481530046009444c815500f107a601f858f115e22a41cc8891110a091c0eb81e9073a25fc2ca41538b1e22bc01f815312d50e662c788af073200fc44c893f130605944be88ab0b9716541ee85ad0b96101c20284f308461444458496b873225a22c7c991131a224401e896b131d054e0a9858e931b26344c8c8a51283093c1d082971281263601f898d131f261402b498d807e14a42be8597113225f64c188ab072a25a22ecc49506cd077e091844107a907760ee81df043101564be88908003229c00080548b2315f42ed405986e6042c02c4107818e041a000c081000114ae1d1829506ee0f5a000c00102160a5c1ec8053113109ae44881131139020626c88b08003000444e4053889622c2000c8a5007e091c08581131122226406383a5020a260c0ba8165115621c41ca826b0b1e16442f185d90a4614ac040800100a525b61cd896c931722b40da887880b30f5421f88b080ab229c02a8885007601644c4c5230bc614ec1d1824f052e09e418a88af110a26240e9889c93130e8c127829704f2221401d8305015e026c43c4055914a0154453439d81820e7407a498792f222aa02ac985130e22bc1cc8054930f13444c38395115622c427e84330a21261e02a8985804e21e24b1c0c1039e258c02c496b8a5215f42cb896a930705dc49f4981839e13040da85710ac10076008801d07020c0413241538bc6148c02b414d82a6053410c497f8b5a156a4bec123113125ee0da80a692f313f44584269848e09a222dc38d023e124c100845b035612124bbc45f07020d9a4b9c1e912e602ba001c03b015e000c02b49758056015a1dfc27b05260efc1b588a2804b00a4012885684db091c13680ab12e7071c2c941e987320c2c13641e783ce084c0f445c386ea135c1eb4561818215821e0c0c103a2045407a85c3078115861c8804101e91566060809b039e03d40578559038f172429f41c3838e083c0e144b7882a13fa259c5d50ac10426098817080eb08c411a810880b7016c03a435989660d6425b456f8bbe15ba09bc15b02c604dc039497180b601ca172c2e508c512ee25d88dc92df032409b802080ab00fc02a496d83a203d24b5c39d12d3091c1354967833e08624b2c0c707560d9a4b1c0f512c317cc29145c38be6170a02ac24704d601542c785e30a4516862ef85a08977238425d88e292bf0a6c1e945dd844208fa28dc51b0bb915c610085550bc615c24aec48309d901de11c8504802701dc009807892b7254c1a24959895a140a4abc47f08e20d9a4aac34712a709044a8c5b70b72161a4a7c33908f213c24a6c2a30836141410a83e4929713b4277845f06f60d9a4a4c34709f6251e48f85ae928b0ddc12f4501846614024a1c44f0325250618a8278927f031c1d2812302090d2e249834b077d24f60cf81e286270c4c19b437d86fa097a131c3850066098a2a9c5e50aa524ee08483ab075e141a49cc0c7021124de2d883488303022c0c04935818e0ec408445378a6e029a499c443088a10fc46e49318b5e169e2f585a68bd3151c2d8455f8bce157a2e7c56b0bbe15221edc5cf085105f609a817c87b30f641a783da8ba70e9c25845cf8bd217ac2e7451d8a3a174a497c217030924b606480cb043124ae2c085478bce151a494c25104a60cda188c2e30621249e0cf8925826a08a410c492381aa064a0edc19903b517ce2f185548b7b017c04b45898be608f4290c5210b11144e28985bd069915a62ea85688acb17ac2b2492181b604a248fc5eb0bd12476120891b8bd217ac2bf49198442153612080670b0e02dc28fc51f0a99245e0338915816e244e04b89118a8e179c296490f80de01a4368490d844202d2485c2a30579) (q (ReplayFast.packedGroup 6 0xec02844d786ea135c1e9458d849e0b122c5c339045625722bec06f016d15be11f856f0b0515ee1f983ed06cd15e6239848106cd15de19e84610aeb251c1a2457386760cf43f245718aba15b62f483448ad71574183c5e9068d05261a48097060e16ea0a2c149040a05122b0c003058915761138067016d156611c85108aaf23dc424828111f9126e14582891099105e47c8841051e23ea0c1c49b0a0505fe0c1821502fd08de20b82368aab12b40f2454f8a9e1ecc0fa879c8a9f07ec0f687ca89870ed42614237846e141211ec23d12360d2a081c3af0205150e175809c8a83011c08043db859e0f6a29fc47b037d039e1bf80e68a7703bc0b6453987fe0d32230c33d08c1145e098814687eb074413043ef87ea0fbc1b3432b867e145a157c3db08520cac15785d08a6f03540d081bc8a6b03540de453187fe0c2a297c19f038103ee07d81e08a570ee426345298756040a293c91f06150b9e173809c8a47043c45b43098612169228cc5210bc1145e244834a8a2b03540df44fb84ea0d9a27cc0ef03b113de1ff83da89eb0fdc27744f385e20d021edc3db06150abe13382ae8927085c0ad42fd85fa0cda242c49106951186245834a88b7116c156445f844601bc22ec0a50171116e14a854a88830de4073417b808e05ea1c5c047071502fe0d980be884b00c40ba4385870a00cc0b543e387c604f2203c37509a60f4a202c19f03c90f7e14b83d687bb0ec408243c1870603aa083c107020a03ac00e80e8877f0e1407543bd842a057a0bdc17b075624e21c5c17b07150e7611881e485db0bb4230809c840312cc100425d868a09742d84399833e06f21cbc3af02090b960d382e4872b01d405e43938a8e24321c8c23101790dc625f8370871b0cd415f438b875604121bec3b102c50dde19982be84db010c136437187220f021b6c227122d054e01e815286d7031c49d4369849a25da068c37712bd02fe05f80d081a702fc06941db83da076a1a6c4dd09ed0d2e26e84f8865f137427a426f848e09ba185c4dd09f50c262c5854e860f162c29842f18b7216da177c5b90b4507462d681d0853716b42a042958baa167213dc5d50a5d09e62ef859884d7177c2b5425d8bce09720f4c5e703d1099e2f3859a84c717ac131425f8bd6097a132c5eb0ad9098e2e383de84c317041a6425f8b520cba12ec5ab065d082e2bd820a840315e410541e98aee082a007c517001d074628c800e80eb031c03a41cf849a0df20e4c24d128904f6064813c820b031c0824103818e040a075c0c501d5039e06280e681d303140744101818e04020bac24d04c105ae126826682c7093c13c415d84a60bba0aac24d04bd0096023802481eb08cc4ac4081809624d202ac24d04c5014e0ae821102c500e619982c0803b08bc4934003866a0c5a000c0011036000c08f889c8007206c040889d103621e4013800304f6000414688a3050e229400e8885013600e41828315115e0e340e98055015e150c2a0857d0b5a176c2b9849308ba22b41c088b109aa116a01cc00304f6000440d8287114a227443c828d1146221401c824d076a09e41c483ad076222bc0f388910252074c132855900a60c1c18483230e761ce41a182f500b316c401fc5e70b3d00761268001098212fc45688af003a0c541d68278806f24ac11d40039036000401f8037060a0c544578885113a12fc0e98003071a016201bc0370102206a01bc89d006e263c40d4037903600dc040c03b1109018606080f4806f149c2d6855b0a5215f42e2803f049e0004442808100c2224402583b1006e09e4457838d077d0186060839102e900de01f83ad110a020429385ad0ae614a42be85c5049e2264000804b04f20efc1c588ab02ee24d40e48201006e01844c540818a4e16b42ad85290afa17141278001098212fc45688af11620eb40aa8081039222ac2b0838b1122012c13c829311460dac1de842509c222a201fc03f1149020600084b9098222b4030c8b108be13f4257403f903600fc040857d0a5201820aac0010972130425a845f115902062cb8001071e25a202cc5c50bb60d2a001c57d0a52150c0014053913a093c0008885007209e41d683b1115e079c25f81d30e7900e6000804b003a22444c088ac806f133c458400b894e0d9a000c8a70102002c448889d103600f401b88a700a601240008375115a00e4457826510f100e6453837311520d4444e8885001622440e78871022600f401b83a3062a12bc279898701820e5c0b583dd01ea00e42034001913a206c01b8053110a002c44881cf009221c4089803d0182229c1d1800104f60f5c1e98125084610dc22088ab11520e5c0b583dd04ba03d2029c00b1122227440d88a7006e0e8c127800104f609e4182805900a622b40aa8941115d0556089803d073612f40f44053806e000413d88a70746002c1ba83d707a6014c0924123867a2522005c1d11036229c01b804b113a0e8c000827b049e09e41828941115e22140e9803b1132055409189830a560f642e188ab1146110445682451152117425e8393001509960da84bd02a500de01b81d18102229a0a9c11303a215c40a94037806e206a12ec405007315742be85cc806f229412e8891110a229c000828111460ddc126889d0226261402280c1048e09ec13585570aaa17942f185150a6a148c01b805104ca) (ReplayFast.packedGroup 6 0x3cc07883f481a7247c132834d00f1007600e80d300ce089c4ac87890fce15742a584b307d6145a00ec01d0857142c2e2403d92b21e2200ec01d007a034c0988067044e08ac4ac87eb09ba15742a2854b00f212cc45740d3803a030e4ac876a807b1e2448c874e8053137409885450a96151c28f856500f209ec259858102e205b40618095028e050c2018401007a043c1b7802901a615442f98061033a16a433f8512876b115c4918450873f11f4237858e855f12b420241878a3e17c20bec19f09bd049e0768124823722b40a140f981de07dc43a40399046205408d8824803b00e406a81c312b219f4340803901aa08a43e587e700d200741f383f109c2139c2bc83b90fd60abc3c4818701f208d40be839f024d0abe16983ff055d00764ac80390f961f9c29187e901aa08a40de806905a6256433e86810072035410b819f0b861f0c0c387890f5e16dc10283b50fd6007429c842b025114e620d89a8885721e41d088a30af10ed629c83ff0bde15a428e816f085603b41da47af8a8a152c48f827b0a72025c45587ea8a4700e406a847b038509b6136889b0a4620c2294c2c7075b02f41d2c07b012d09b640b8117023a223201cc3a512b200e4136819f0b92249443b426d8bb225641d280390cfa1a0413688b1135a068448b426d92b2120c3ec848108e60e940c98985007219f434089ad042e09b428585cb0a0a0e9c204857884db1f0c39f87e903ee1e24077867d0d021fac24589950a5222fc43d88bd07de0d641d683a10142100c18288b91176221c1dd826c807308c411a819307ee08a405d87af09d613c421d894300711ebe0c9898508e612043f4873f0f8607dc3c480ef0326085433e8681047202ec3f5848b0a520fbc3d7804f0fa60b744d245298a52174c45f47af906e040c41143a58bb20e920ddc2170376056a1dcc5cb00ee0e9c4a543a5874a256439f8789116e1ebc3e180ef116607dc3f489850fce0b4c45a832505bd0e9611883a512b20ee42ac8213045211ec0e043b98e7e1f0c3c480ef130a142c3f487eb03ee261a1d2c2151042269c10989590e7e1e243e187e701de229c23d87e9077207dc46483a51165208611483f7130a056c0af80df12b201cc39f87890f861fa400d80ef03ee04044594817902e044441049ad845208640a581bc93571414281841b094926a620e8578934f08a424083f909d50e961d283d4934b09cc16143ef87de228c1b349a3883e0612421c27f1085265e48f8484916f265443bc997109f067c4d18104902722dc08f88208127204c427809310ed268e1d781e4811f204c407808f105d268607781f71165267e1d780470209267603d83909337057419b45b9893216e42824999914a068410c4895833e26642e448279182209c08c8894933307941d78105132f011c05e49958a8202f200ec18d003a0daa1dac3b50251264e0cf81e0893b12742e54991867e14c24c7c2351249060611a818092bf08cc4af498d826610040b7450d847214344af498b895a141a0c0c4190301262624584c4930f22cc2458103119d26161fb850f0b8d260e2c08547016914e62458538921b0fdc486434d91ee0d324c0c2430b02151c11080b692ff07441638029013122be0cb88ae92fb03540c6805292f7087c1204979833e25de23d8973845607024b6c2a308360f924b5c4e3125215e24a5c929129522be457814292d3036c0de436b84720daa4b1c22902c2258610b81bc92bf1054282495d81ee17222efc2210bbd2566110885790ae09023e5c0d5031a08a41fb87ca9293090c2c08547128b08842db494183420b9a49fc0cb113924ee03d80bc926b04e410c41d583aa05ba493c213041a0702491c3cf031d245e05e88a581122292486c18d0b8523de104816703b1021e0d089248107021c04148b181be070a43ac8750a8222ca457c0cd037922b6259854a915701ec2d5415982c211140ac48a98b02090a453c22903812296042802086d70dac02385aa89a313442e54083810600822c6c2510b191aae0d184628d531aa4355836691470a8c1f2489d83420082252c4ab094922660d182188e731ce40e24891843224b409c83668b3309442cc4885841205ba09ec05d027921e611c8506894b12941b34871847e215e2c088498a8e16da40dc23104311f2e2e181bc8f6704e41f247af833e17223cec3fb02dd1cf607f81e28e73085c0b045eb892e127c1b345e7832e07022f2c5650afd163e205841106cd0e760cf839c8aab063428ac0d5025904d609a815a881b103420983668247137409144df84661552013c0270b1d02fe1148514805b00b405f426389be098a2f1c2270af9171e11585c686fb012c1be45e1859e0d1a2efc23f125615f2242c33f0909176e10f823a8bb308d404580bc8baf0cf41a245d586760d1200ec19f0452007449181bc83ab247c1a681d500f117461a285cd928e0d2a2e5c2390a05172611881e08b8f11ec27545c5882a01da2e1c217041e03540ad45c18452124c0df4499883a126427f45bf85a6025a2dcc41b06cd16de03480b68b5b12642ec45ab847202f22d4c1310476082c0e5816c8b3b0e842ce45a388f213b22cfc4ad062d167626883d68b3715e40e0429987020a621eec04b07b9166612782bc894312840f245978a1213b22cac46d08c50a6614c830102a916461f089648b1f))) (q (ReplayFast.packedGroup 6 0xc5a39dc0a5102e208a0dcc46b0371173e2e7873b0e6e07b439f437f878203ac1bf84ea8b5322cc2d488968f6f07e40fe87e88f2f22ec08788348f2b085c0f045e587f211dc27545a9821e20a22d1c0db02491176112845c8afb033c39f451781de07dc44284f8835f145c0d780b8877307e42f2400b801600742d4400b8bb2002c1dc801d032620542d1857c8b8706640dc43b98216002a0f4c21d043e1d62069c4dd01a505fe12b88e881ef03dc0c5817e83b704c411181e88397170c160403d845a11b42764029845a0862005c03d005208b400540ad83da076a005c959003a1e9c11285b700d202b400580290772142c0e587e6877300743d383b906721f640528880837308940dc8822815b007405685a88cbb123426240ad92b202b232cc3f107f212921dcc239125a0ee427740ad844a16dc00588ab0a9609ec014818d015a1f9a0e5c2d303950ee61f883b884030d9c252841d0a0d07560ea87a704021e7a0eac6590402075232cc7e903e21f0a2a6c1ed1151002e2ec800a884f151c0cd43e3844209020cdc2250b6d02c619f83e2815b01a42df400b801600f64ac873e8017007401e800b0336007405685a30f3e08841008870815b00743c487a70f861fa4112819903e20ed42a285b6801700f42a6851112b2002a003c0b1000e02b2005c231005208b449683f7031a00743d386810fd61fa411285b70a8a247c19587df084e035c2b7815b078e0f2c10b813900160792213c231122e04dc0d280d90b92079449a84268a9b00f400e854d03371ef43f5819b0bcb0894438454d805200f400e854d0b5325643d3454d844a215c11282310fd216dc2a28549123e168419587df017a0c6c3ec846b014a15f40c683f703be0f443e984a184ae0bea0efc459056e114a01ec03d003a077c3e887bd0fd608840f684a10475077e01e81df003a0884120857f0b02247c2a6881b0f3d15362a38823123e0c8c3e68485063e1fda294c5471045077e01e801d0f4e1f0c11285b70a8a247c2428824807b00a4118803d0fd6088403485b703be152c3ff827b031a0fdc28783cf0a5211621d6c2411256208a0efc7eb044208c41d6403d807a08c400e854d0a1e15f432c80bd03be01ec18d80ed0b521ee411083ff048217940b945a9843a09042bf85810aca151c0b983ff10461fe22a6c65d046200a42d483f7079e153232ec029031a15f418f8659803a168c3dc87b7044224744c845a992b215f22d1c21d10ad15f6118801d0f4e1f9c11283ad80d216dc169854b04f60eb22b7c0d70259153622c84530a470adc05e44a18b02151c2b744798672168a0dcc0a50371115e0d281e4884f03f400543b589ba122c069436f83f608fa100c1ed03ea1eea0eac1fb0f9d072e2a5819d84f620820cdc7eb03f62002014c5d9005105be11280690b6e0b4c48941478466262a061c0fd03cd02ce1f58456805300a4061407d858e0f9c1da402980521e2400e878100b607ec0f687970f0a1574118893b00f901fe10781e480fb019c2a5827b012e02542a485a1003a1e041918791014a0c9418f878f0f2a0a2c17182f680b715f42ed402980b60074059802908561ef2014c01d0f4e197432c813100ce089c26e85df03aa1e7c0fa87bb0a1e15742a2854b0052159403c827b096601f403f81cb033a066c0a1814702de26341b783e707f6100c130897f0769075603382270462157449d8028824f11e427440b380b610ac48c81310fd602cc09387c28167137411381990165049e26e81310a46159c1138231017a01ec0b680ed0b92065c059c20b0a3e16da02dc1d50322007402d87370f7200743c087a7115602cc4a2405b83aa064402d8789024e019c2d4412783f607b43cb8785019b142424e405b83aa064402d40b38262019c11385450a96159413d84b3012e050c0a38427019a049c0b9405b8262019c113805b0aba152c25981430366201a02dc131044e202442e80b30ace1604120873f0b5601ec02d816d005e049a0eac01d03aa24643d341d584021444111854d044604c42ae85450a8e247c2c082410fce1fac1ff84dd1322075403c87df0f86065c2504201844608042a6c54d0f1115f6291858084030644098857d0ab906be0d981af0402050a2bec0670af9201e43e88070a2d15f640588d10a2f088c41b41b18a2e22b42be40b3844e151c2af81e9016606c40a14875831606020bcc13102da07a407681970b9101760bc805c906f15142a58079096606b610481ad02850b9e0d282e68adf208c2b7432f867e0cba2b7c3230ff90de61bc805283b715bc0ed4825863e1f7a411c225014a02d2410c8ab012d206e242831f0f6d0efe01983be902f152413581b6902b23442e7c5cf0f3e07e43e145cf83de07cc3d341b98b9e06e23d7c15f02b600bc1e0479d803e005c03945f3805e06f211bc50b046d170e162827105bd166e11580190b3516a6009885c8b2f08ac241833909e100762ec801c8aa30de41ba81c282ff022c20c817e8617162418540e9837a137c07443e389220cba0c3c1870615024e0cf895c812300bc0e1408f845611ec2cb405d80ba0f8a046c08f0126023404888628a47151c2ae451381da1e7227dc2c105860a8c27d44a18462128226fc1bd0706070207dc23101f511be0cf881a88af089c033813107eb15741a6c8ad028d07562b281d481e7) (q (ReplayFast.packedGroup 6 0xc2ec80e9058a0c9c19982a3020e0ebc2b040e987220202046c04b089210e416e82c70006142c1158327072202f42ec8213042a228c1a481bd01d216ec06280110b361484080827510260ecc24383e300621d0a025c003011a049409084330822102c095810706ee012c1ca4121811a049400182c10586115419982a30746041e1158106811b04842058411083210cc001850b01b60ddc00983dd011a204c35c87cf0d65036e115892909e21204239896b12ca0324409846f01b5048600182c10586115419983a3045613c424083de820f25ac278405f867a255202ec7ff0691000e001842f0b2e017c001843b0866017428a838b102610bc114811d07f6142c0428089064a04841cf88b1020d04862fb863105ae048c31d405f8a16000c217841108160174114843b023a10cc28a838b10260aec21c80bb12d6264c458805f038a0ae410c84b5097618da08ec0c502b5045e2178596820f24fc0e040db8c6a18b42bb863880bb143c02e405f853a0e14090816a80bb142c115800300ba10ec21c8433017611bc44c817b0ba604ac03d81ab027a0c741774047808e0472001c0030646000c08b80bb0112022c00180db020e166402f811d1026052c15c83490b5e247c285807b063620940a9414b8642000a09bc0c50192056208bc4430b2d041e222859680bf049402f812c81b7000c21f8596812301cc06f84930be5017e06d87f8804f0b2438987150aee1bd200ac3f70b2d000e05d8003004e005422782970b32052a00ac003004e08a400a84431052021411480df00e6057c10b84d50381005605d8003004e136422a82970b32022404280c5022d000e013800303120634227844b0a160fdc114807b011202ec2cc814b037a04744b18039033e017c40a80908007009c28583f704520054042808901760c9c0018455056a06ec0e28073026e0d4c1ad821912fa041c4c941bb8452037c45881bb03790866129836306b612c418b4003864e015c11480bb125a0fdc22483750b32000c48b890d12d1056e064815a82a71b04361832b0d79009e2878026827b054c40982b880930b2438a40278456005402480550026009c2278599106e0712013c04901760224045822b002a009c224812b025a036c0e2835b06be24e409e8966838b02ec4968917064e015e1758820804f012400a8055021601ec1938305038a0864417888910fe026c01d802700ae02aa10cc21905921b2a10cc2c90f9e1bfa0e2c01305a2231c431881b121e138449984c111c101260248449089e0b1c0458089017601ec1a485b10a8e209408e881310690476427854081cb147c2f140498092005402a807b0026022c04481c5006a0394001845509ca138408e8973072e065c40982b9104a202a001c00307ae0e8c25f411d864e047410c4003864e04742a882bd0b3a000a15cc2c905a21aea02ac05502aa04861c081c2802b00541e88555064a0482138c48b09221f8a090c2dd002a0f44090831d0a1608ac14e84bf00f60ae44b4819f05dd0686034870a82430c9413880150342142c03d812105df0bbc19e83450b5e16c42dd891f0a8e14842e88577090a0c4c4bd87788ba30cf440383c58442256a177c2ef0ba20f140fa877d12321cb22e8c70b0ae615c43b843c58486161c178834506761f3c3bd42ef8f921bf448c8764824308ac0cf81bd02421722139c2ef0b0d068616e801507a2068414e84551102036c096414d80661ce200ac2730452053416e8015097e0fdc2788481078a05ac14e43c584520fdc16e84bf09e211cc240844b078a06ec4b8822902be08544948818837708a40dd42b984562204278848102d509ce0a682dd038b08ac042808901d2166449f414d802a0b740e2822901be053440e829c838b005416e814d053a00cc04581c3031e138422a414d802a0b7421f83c5097e242c00cc017003208ac2bc84f08093022c0c7401583421114138827300920ae4127801481231b0436185770d6d00c619e85d0802b02ec0458085045624b40c7814b002a205c49f81390af2071200ac22b125a00540188035029a0244271887a806308ac018873902c204e42bc429789aa070a0d0c27105720b74115829708aa139427081c1034221ea440c3f302d521ee0d1899a90171ad435c880b0d6521de06280c702510496062812490af01540e1483781b600d241ac5e30d6520a6029815b026e085c2f942ff8b6e1b6217ec2ff05f920960348148903b00c44b08158903308a44484797807e0bd2189c5e30edd0ac611989928433000c15e4125818e04920a8c5470bc5047615c8313064d045e114815101be086208ac2b1062504463b085710de500e63cb8115022e044408e8038822b1e5c08f81150071045e40c8117111d1e5e40e8797021a046401c481d913e224c089881c829708a4496814b01be266239cc22900621ce21bac0e106ea1702409c825102622ca412c825106204544144825822e044c46448218342027240dc2d1102a237c15488d4902f24b410cc89d043112fe19982bc82a7238c41788b511ba231c25f8152902b0b440a448078de6201c3b0480b843e04c44bd895b0afe0cb403c480785a2200603581488fff16ec29082428ff3250445247f785e20d22186c33b061912d61b1835b09691f3e2f1892b12f516262c4832a824f0ce409341b180de0fac0d847b984ea) (ReplayFast.packedGroup 6 0x31c062885b101e043c4294445899a078a221c663087608ea21fc0c7018a16a221ec1ed048510ee34581ed0cdd07be0f781f90cc904d60c4813488730fb4282820d042a13bc21ac33307c910ce1c98500885f07b42e143f58e4e1ca424586f880e70074387401b8036004403943438952128c15e42f980ce0fd202cc2e30686016417c441f8442260c2ee4295852a0aaa0f0c0a503c1106620e841b05791046281892d070d00f6116803d023a13bc1f882bc87530f841d482bc8243025448880b681230484048440d82421962100c1210401102e090853887df04842c743df824216e21ebc121122d0f4e09089aa87a3048445240838242020a1c9c12109490e1e09085ac86ef04842c84367824210321b1c1210bd50d6e090857a86a704842bc4335824225ba193c12112ad0af6090836680430484010425385b62552127c217042206f20a2c0cf0289081619d83c48377161c17885d482a707fc1214121837604841028153057a006600c85d6840b1a9c0a98205027b17a42ea41218376054c1278253062e121c09085af0b62247c2a3813d040b0af41108205016d06ee0a982bd06b60d4c2158387072606ec18e833507a60b7c1a483770b7619a434a8521062506ee0a982bd003206ea177c48900610af63048153057a1a3c19e82d1068e16c42a385af123e0d6c1b183270cf60bbc24283250642199c2578677046210144118654864f054c347824f04a60c5c181c48700610bbe0a982bd0d1e0cf430482d1068e16bc48f867b090a199c177832712f20c0a15ec60902a610ac343825185b60ebc2d5405d85b601720a6c2db02990486090824f04a20d2416382bc85bb0b6c1a442bf867a14c2147c2db02f509fe19e82c0829301ec0a4424d85060a3a090c12102a50816034862682430fec08b820502420afc219843b0856093c126827f053a1a5a13fc24f049a0b2446e88d504fe236215fc205085604841278251049a0afc03d862705a223e44728431120a0aa40a44121840a10ac127824d086a10f41e882dd02421a5a1e8c2c707f6048a181c3030ca90ef6067885286bf21041af8846840b08141c9815286bf09fc426420586be107c1fd8153069216ec290820507c61822102c153069216ec29083e302a60d242d885470b5e159432585b7040a22ac0b843af80f620921cfc49b082d0d7e1ad835f08420ebc1cf42ef84a2093412982fd05dd0ebe1ad835f084208d429143a3860e178a0d8c22703610e7e127825101160afa1c9c2cf05a218720ddc1bb06910e1e2158325073e0c7c2d5838707460adc1bb869106760e4a1d1c077099e21e21cfc39f0c3a0b5c349439f85b60b543054163859e058a1c9c3430b62151c1bb860b128a19ca1bbc24f049a0ddc2ab827f071b0a1c41e438789b213421bbc24f049a23c415c88fc852b0a542da437592a208fa0a8c1510b610d2e285895e866b093c129859e862707d412141838472060a181c3430b62151c41183230ced0c0611683f709d50bde11684f483c3208c18482f882a71a0411081e102a504d61fb813485df0ce418141e183c2094412980a50d360ce419b42cb8a22002a161c1f304750b06168834685730a34421428f851e20ea152c19f045214d214bc06908b50a4e2a38936843315242d082f6837706ec1a241e18c32007432f41bb867a0cec163824f04a21a9c15e84150d460b6c3094121824206ea0e2c4830a5d070600e86be82ff00ec0bf41a38a9e1efc3d081f10fa905fe146897482f70ffc091410d904e044c086881e82eb0b2c0bf416b841a083c1be81e082c70b44164871082b70cf40ad414d8fee161a0a5c50f024d04de10e81fb0b1104ae11280b481d3267c074412182420a3414388d2823b08b42f24117867a052c1a24107844e02da06dc20d03c9023606f81bc80970c9418f8162803316ec00ac52107c5000e0258015011a006421d804b045210bc08e840b082210e421980030a1614540958377071a0afc02a825101b6135426781070d56163a046c019087610e4219842f0096000c09b8117057e0a7412883010119045e114811d049e045c070858f034611d40e04137803210cc21d804b087210bc095829d070a045a095c43b045210bc08e840b0822093c2bc808d845204742e081c101c2023200cc00302560062090c8d70502236a083c47d020d04560a68174820f03841c3409186ce04e41f7401980061634025822900320244222844f05820ccc00a816b064e120423984fb0f3a04da048c107058a0b0c1528443045202f404883bc820f00541fb8107064e115408a84e30241045e114882882070cf4081410787ee08a4224844b07460b0408e83330546041a00cc00300960b744d282c106660a8c152822907ee041c00c8073026d012e025811702f506ee418882b04fe20b20bdc00302f6012c2cb84830672110c160833510ae0c0a0bdc04b00060b742cb8483067210bc16082c3066a0a4c181404b8006012c27081208097000c0958003009610ec22782c105460ccc2c6844b045605ac240847302f625ac27d89a5064d05ee43b892d046a063a0b5c22b09e1012e001812b0095057e27985f082b717341a341598442054e12083930b01052e29385ae827b0cf41a5412b89aa048649380bc820708844aa40e98722040a046c1a30b1d012e046804b089204ac092843905ba)))) (q (q (ReplayFast.packedGroup 6 0xd242dd852106260a54308400d852221e2004c18308561a141cf82cf069216c413382ad0c0d0016232839f0496091400a83450b6200fc17a824904ba081c2a380b50b7614842d785a7001a0024002824704f20c4c1b780a70a66008c054830f055d09e60c1842b08ca0e7c1258245002a0d142d8803f05ea16bc2d382470cea1a1423f847104f20c9c33888790632121c1868678802b11940c1839f048a092c19d80150cf210ac34282790ce20c6433a82f5007e16c415dc2cf069100561cf833b002a0abe1108183073e10ac157869d0c1e254c16e42af88ca060c23f8471064e21e4243831b06ea116a00ac465048a092c17a80150b490a560c182390c060abc2ff418387aa1a344ac8624826b07ec09a408f863e0f54047868d07a608844ad839e811f0c7c1cf80cd0576121c0c1808f05f619e20c1c39f05f619aa047c2210576121c0c1839f047607b417d82d5073e195c28485c7011e0f9c14a86a085ab0e7c19d867912b2184215dc5090b95060e2c085470afe0e7c125824704920c8c284807703060cec12f880d05230aec2d541838a12060c03b82390d32208c32b847b0b8e08ac0e183e1082203841b14279873e091412383b705aa09e414843d7845a05540e7838109d50f561cf824b0492137419e825c87a70e7c19d833d0d490f4619c807109d10eb60d38594811f023c2e3822b08f60cc41f983ed08220494109846309fe103c06343a984960d921cfc67f12b2185a1c9c21111450e1e0cc81f10371071620481c4852b091412482cf052a1782139c21d08d609cc11f437583ea07ec33581af0cad09e61a482790b650da628584b686cf0cec122824b068a0bec09a85b1097a1e5a09ac24b04920d1409a85af040e097a17dc24b048e0c3449885d4855b09141248069055909ce13982fa824711b4091429785a60a5a1b2c46b03c10a5e1228249052e25121b1c5e30c850d860cf84df01961012041c08301790d7600e8704851b0a3447d828112010a36146828711e90d6e13f83558bd2066a039c0730f610d4e109892e802f005c2194343802e0ea2193c01708310c2e00b8342807b005c01e4091802e024215ec0170819080600b820084db005c205420b802e0fba0f7c01707bd06fe00b83d6830b005c1054169802e0f42041c0170105059e00b8392824b005c1c34123802e0d9a065c01706c5031e00b835a818b005c1a940bb802e0da2038c017064d00e600b82bc8043008400bc0bb002e08ac01c4017802e10fc09140398176083401c8017018e048c062826d00e2032c0ff81f903de111433040bb818a032c0de8039002e048c09280bb087d0496038850f00e200e400b80c702460314136810b06ba0d5406583d5087e133426981f903e606fc0f3864e807300e4302407180e2048a02fc21d00bd048e00b8125007217d2087c2cf02f5043620b839f12060a3442540bb83f207fc3304071818e031408688c11142043c41c401f8482161c17885d6802f00e400b8605003e187c11882390c02188c30a846112360c4a00fc0170072185430280c7044208d411880bb047217ec30086230246137419e85fd00e2090c0cc830b0afe01e40b4816710e5005e00b892d045a17640c84017802e00e40c685f9003e10a4038c605018e032c2fe81ed0b92180200fc0390bbe181200bc017003e064c11a892c803f005c0c2892c802f00e42fa8017018a007c116822b0c0a17e403885fd03f2033c0378854830b08d40c2818e857306942a141dd892e069c0f2415782ae053c0ee40af8136074c057417f83f604d208fc11f02fd0a2614482b8824708ac09141c58a1610e20d7c22b038903ce11381ae8183030407940f9821603e208ac1cf022902461f78090815b08740564201846608020d6c2030359082e11983d283970d240d9c947065504d61ba83448247032c062853e81a708841d640c9845a04d201cc039045a24b40918039045a03240628235046202ec06981b305a21e740b083e712b21a2c3248683067a13da0d9c039030b08b406480c50309034e01c822d01920314069818587ee1e740b040d38cda048c357801d0cb6066433e821d0c9a07b411d857f01a6122c356891f090a1a7c01c822d06c20d74210800b06ca0ccc0e54123807208b422a4039802e007c038812308aa01a41158239007211240d980c7019221dc21382d1012e01ec0c289a30321061628584370a09048e01c8449036610a4065820b12ba062c11a82d1125a086c225805f0c8e031c064855d1002151c03d8581030a0fec09184428897190434586830aba0cf421dc5470b621782105c44b044e0b44225843b0d16194c324855d10021374098851f00f6082c0cc83910cc910ee06380cb00be198c2ef85c90875112e4ac8640807311240d98195031e08d411b892d045601a40ca82d10896031c06580c50b9200e40f7844d10d9112600e86450cb619f406380cb0bbe07b42e4866c884f14b42a384270aba18f2213c4270a5907be0f7865303e6193a0d9c125018a01a44288853089218cc317862905a211bc115862b0366177a237c455089718cc31786290c72087c02f44298456112a1b2c36106ba0d541b2867d0d521abc00e83ff0cb6087412085850a3a0b4c21483e709aa13c20a0c57f0b0201e42a38141020d116e26285190485115611c892c8897032c06281bc8893) (q (ReplayFast.packedGroup 6 0x5e28581c5002e01c20d4c1f70a5502a605481a90f75061627684ef06f60612038c1c50a160f4403883f3036e031a01bc221006d0056284801481f30ce40e340e3867213c40aa813912d902a63db81fb0e8d005608e822d093202a400a821301c6253407c84ea81c70cc41f881ef09ce038c2314133853e0ff41f4813304c5071e0aa84f0836f059c17241ad85c60d920d4c1ff0e6d068e12b886e830f0f0c229404f8776013c4084037904607e401b417b82621374055411b80de046c2f140ab80de03cc2ef400f801e02aa0bcc22d09e2165c3d74161870a058200bc34f002d059611985070a2607aa0aac47108fe080200bc40f002d02fe116819f126a02fa028c2290a12171c08e83f100a1053623285e6818b142c18081c50b9601dc1d380c4817f067c11980be81c303541148233033e24d4070816710f209742d540bf817e031425580fd127905061fc84e107e20af41728200825308240db4125835a076a08fc4910061045613884890f8d043616782d10dc1042e16482d10d95040e15c81be81f311b401c405986760162071c5090249037e114853681a3001c05a40bb892e0eb204dc50b0939023610f81788103089c0a040518a121042024c16501f1010e11382f880830884053403b845a0fdc278402b84b609640a6402786e60de2008c4fd062d001e18d802700760c7c38480070056004404085c50de615dc385403b800e00ac2e2801101020c7c18e803b05a20c040208473090e12c41d0827904ea0922003c5d9004e001c36c80270e0e00ac00882cf02f61c2c4d380770b96128c193400780560b44003402b8022000c18f80bb0021009e18d802b063e02340088027058e0d242158081000616ec29080510062121c020c9a706020bdc23983310f720242013c31d00560c7c0468011004e121c18a803100861c54024872d008207fc3e586c2808710ac0154027863a004402a802b063e0234215839d004e0d242dd8521008601440188003111623bc47c81d304cd014639683130df900ee0aa8381022900ae103831f011a0044182831d02c6015405d884b11de220c44588f9007600ac04d80ab038e149408f80511206042c1ec40bb8a22156402b81bf01be22c4127848104da1384451830b10f102761948344811b0f8c2c382f105a20d22040c229033e08c42a1808d037d00b618e8162800f001c016406187f6061a020c8eb10660a1c14088ed039223a2008c31b00220c7c2158041063a018438086e90dfe0b24149882280c301842eb85b10a8e027404040af90461c6a04ec2c902050186396871d0de21c540fd8257014a09ca020c01108560c7c4ac82d1069216c42a3804103360b4412383af072101060cd87ac806b0fdc0a5401186360c742ec801100c2058c16f802d04ea0c542e58883006a01041eb88f9021a0bcc26b890680c30c7c288801102c60b7c1a485b10a8e020404e84ad00c102761168879001a107418b833105d20c9c0f784f1080e0e0412540818e1a208c37540618b6216ec2a385210086018403ac8230dd1018641186ef06261b9a021c7010e360c4c37b40418e3a1c640bd86dc806b1b6c38a817b0e21004618e8163069216d413d831d05be0c7c003802d0a2200442d5822d12e205a4175809d03520c5c10b84a909fa07bc25f890b09e205841c18038805b0c7416f831f060a222c47f80431106212c04d80ab038e164c137826907120e3c140890301a223e2008c0110bb20c7c18e85110b5608b403d802d09fa12b425184a9097e242c49c81ef007213c407184d7017604a412581930346231a016c22d10f20c5c20d841d06620ba401c81ef01c613c41c085bd0069001e2ec831d05be0c7c09f830504ea09dc18a800d0a22222c48480071106212c47788c3007602bc040839500ea0f7429e81e5010a042c2a981a5004200b406b8000800f01041cd81d7000e0a6c2ad80610216098213cc15b12b21f5a133c2570de909860c988e484bb0e2c49e424b8aae0a241c688f0810708d40414249851a0d7a02ec1f500b9091e3d585770f3509160fb84f8840f0c7416f419d845a11e205ac0b50339049608e8124830725142f4827e816b060c05a808f05a2081c3f2857304fe0d6c2b585af0f4a1da448f898504561f8c23087c1033e06f406a8047833e263c1c88231008e1722103c42b016b02d40cec08f12b21f7a05ac08f12b2067404785d90169067604782d1033905260a485aa833b0d240478069033a16d2007c1c7001d0056284801483df0fe41f8803883b3089405b41d18bd225120c1c959011d001600281d8829b05340c140c18452067c118893506c1001600280c0801f00140074183800a09820a6c00503a104d61db84c6816b1f943c3828f0fc1023e04787030e3e088421587210482161c17882ba8153142408e8503092a07ba047c08f0e460cf438f40a7923a14c2047c71f078a1c0a01ec56d1045008e2ba82be802b126401e40098a160bda002c005011e0024358868904420e7c120814d0c4100262158182800b00140c1842b0012256430d400580460054004839f048a092414b82cf069216c42a382670bc60aac1f3860f001200141cf83390b2e13c411683630c7e0cec09a4023802a00241cf802303f6017418d860e804700241cf8297059e0d242dd852106260a5200ac009073e0ea41b38297059e) (ReplayFast.packedGroup 6 0xc3c0405985a20c1a024c5d50a5216c2021c129028500fe19d817e803f0b4401f40198876066a007c01f0856003c05980190026003c00f85d90322000c190831b05be02d44638863067621fc48781b503f607c4470811105fa0a8c0aa401f801e007c018c31b0169007e00f803102160c84007401f803e0cec0248043003201641ad86d1026e1b2202cc1cb0eb9010e02486d30ebe00fe1aa8346803f0cec1d140198646003e00c801f001e1c042d5876700f6010c21587da801f176400f8019007e01644ac85ab00f60c1400186cd0c1a1c6c36e81fb12f604c44c081590afe01b4031809f0aca05c40b683fb10f2051c24386f7015a03c400740598bb202d419d800300a301441a2403f863e1764001821d003e006405a833b0f9e1b34129850d0ee9007e00c801f0b5601ec02c803f00ba0c7c215806080bb208c2a385b1013a0d92028c21d12a500f60fd87fe803f007c05a833b0baa16c42a3882300a1007e00f8019009202d419d85d50b62151c4118221000608dc12980b6803f012404785d50b62151c03a808f0baa16ec29085b10a8e0124411897b0d8d006601e85d90006089400c805d067a007c2b8876680bb01743ee4019807a1c7400c870080bb24643bb403d80b2017419e803d00ba0cf4028c04900a21ba202ec04900ae152c2a3827b0b6217542ec805d016a0e44385877100f6019c070809680bb012402b85470b621eb411285450f1a1c2c3b887c90262066403c832d058101662ec80d30005015e41186f10aba1d7a026c485123610f2024c1ab007f1764001403182a21752016c08b0b5500ae227844709d5008e113834d020d000e001802d0efe1b6416880230f1a00c40158007018202d40ad87828063008c3c6833d0db20b443c5802b000e02d40d983408057008c3c6833d0db20b442b5874c80471b6403482d10291000e001802d0dd2015c001802d00460344015833b00921ea2015c42b0047015c0038003005a008c3d487ad0ae60b6c0af82be8047015c0038003005a1eb43d2857300460fdc11684dd0ca200d428784eb0f460474232846d0baa0b8c1688069022e00c402c85af0b6216d412f84030802121c2478491014200fc13d82a101221e6c17a809903ce03f4015804d0e69015e001802d0dd2000c016805700ba01f205bc33b0ae21d6a03ec7570f520b6c455836c80bb10ac02bc003005a1eb419e80518ae21d5a011c2ef0f55000e03e802d0006015c011404985b601a41a385b504f622ac2df404784520172011c0490472075c0238051009202d405b86f3091a0dac11c85b30a3612e406f8193004502de11c80470092014405a823906d616ac03d85d50b66146c2d780b705b60eba05bc7c5091a02dc06f8740808f02fc02340df81aa037c0e181bf08ca130c490405180a21c2412887ec816f123408f40b38642058a03ec003005a015c02480b500fa1c1c0d886c880fb0cec2b882510ed9015e21580028093001c2158191063e05f41b585ab00f6015c0b485a300c201f405980490086015c2d581690b4605f4011404980921d82059c6b900861cba03ec7c500921d02030c7090ede1fb4021c2db1001008e37986b913421c22001c02d0006008c021870b0e1201f4030870a8087008c02187ef05b602cc003822901a217542da827b016e08c40cf839d132614d407440b784521fc428883590f921234473819301aa06f410980bd03420e92059c7ef01661dc2021c28f0fda0bbc068804280fb001c05b4023804601f438540b785de02d203ec709006215dc243839d0de5008e01187f1022a03442ea85af0b62151c3e58743016e01f43e440b7891a09941228203034202da08fc2650aca07dc28b88f70a75045601187710aba151c2d885d5016a0d24070c2d7063a1f5a011c023000e03440188487073a0452011c02306060e72011c33d00460cf42b885770edd01f61188894804715c43b04003805a000c011870b0fde0b6c0d88771000e15cc1a385b504f6068404b807b12ee084c05e402380fa001c05a80c1067a0384011870681c30a3c08f87c480fb010c030c6c901c21c1a021c33d051e15c43b64003805a000c4c287710e1615742a385b103b5000e4c2802d0086000c364858b0b8e0c940098701039e1bfc03781a28087000c18f80b500860cf42ba8031090a121c1ce876080870cf42ae8061026215ac03e804281c30cf41ff83eb07b501760708398805b00b402e86d502a6060c3a44153805a017448c86d480bb00b40f5805d0dc6071411c81c701a217542dd85210626054c36b80bf0d69071e3e786c4838b1b8c37280310aee071a02ec02d03d601740c1c0d101df07442ea405d81de060c21589190ea2088402e80b50baa21242d8405d82fa01743a541839232060c3aa40ef92321d4a016c959005a0884120858705e2175406887cf0d8d00b64ac81eb038a08040c883c5067a0cec05a805701de07bc11c817d037e0dac2d1802d069216ec290897b02a61aca077c0570da21cb4098897b047205f42d5857f037e0dac37d807b0aca168c0b680ef0d81080621583c5067a07be3e786d282b712440ad41eb844209042c382f103b70c7c0ebc5d50169074e18f80b4838f121c1ce86d6838b081406841bb86461c620dbc1bb0481014611c805082c3073c0b04179842a1e5201dc33908e200ea038c33902f1))) (q (q (ReplayFast.packedGroup 6 0x18e284800a80b7054c4ac8110809f003c0cd8102801b000c05a4001800e000402d81028003001c02d813f0026001c03580d7007a00340528129000211041908323022a013c0874001800203942b14001827e004c01e806b10a6001c00680a50252018c06b814507ce052c0878321022a00041dd844d10b10036111800d0171018e09f80d700d6065408880bf07d6039c43340078bb204fc007801302be01ac0c7806310062674003406381be01840fc80a8800f01ac098800701c2040c10f806d02320482003c13100d6001c2968567012a05b408980ab01ad012609781310302018201dc50f0075000e2ec831f000a0124007815102ae02bc110822b00e615fc2c1851b0006027c0318159076a05344c4406380921764115823107220e740cf899300c602244b4839680070124007831f000a0c6c099831d0356000c215815305be01540ba407382a2001411f4049863e0c7418d80730092019e0a8813300ce0294085404980ee043c0948103044a01242db4077800a2522039c1150272034c0014067800a107a01bc1510266034401b810a808724ac059403f800600dc09c403b87ee0474180846d0122082c0c340278bb206c405440218042092c144824c8043092c010828b04fa2112010c83f050a23ca00ec1ed0332025c040843c8033115c0104011801e03ba006c54b0a9212cc13580428013046c245811e800b001400c803b000a003c05781ff0f9e019c0b340058bb2003400280270012040c2d5807b02a201dc285816f0221001601384fd082a0012006c03b004e002400e823303ca069c1078879021e002408185ab001a045c0d6812905ce05a420a841b064e026407c80dd03220dcc096400d81ea051c256803f05c20034008403f82060c6c01f81e1025100ee0ad800902b601cc049815a804f00ec0ad80270127003c0574027804e00ec0ad807383ea003c0ac403b804e00ec00cc959003100ee0078027015e07fc068809f0126055c01d8067854a03ba01dc4dd12f615fc2c08565133a0232013c151004e003c00e402782a2009c007815a804f05440b080f702a2028c007810300ce08c408181610076063401383c70796024201dc10f034e07942538117035a00ec0944067815213740a880e300ce04c40794003800601ca0b3c0030381058e00183f482c3000c165400b8006002a0afc0030b9d056e00181d482b3000c37c415780061b7a0aac0030e9d054e001872482a3000c382414980061e120a1c0030f3d050600187c2827b000c3e8413980061fca099c0030e2d04ae00187cc8253000c3ec412580061e4208fc0030ff5046e00187fc822f000c3ef411580061f4a088c0030fcd043e00187e8821b000c3ac410b80061bb2083c0030f69040e00187a681f7000c3dd40f180061ef2077c0030d9d03a6001876281c7000c3b540e180061cda06fc0030e650366001873081af000c39f40d180061afa067c0030e8902be00187268153000c3c440a380061faa04fc0030e51027600187f480eb000c387406580061ec202fc0030f1d00a60018772804f0e440428089046215bc01081a508ae172401381570259009e1c88089010a15bc01081a5046200a40bc80fd042e03ec11881e50272009c1fb805301ae036419a82ed0071009e10b823103ca04e4152805f01b2009c096405f8006059c06582cb0031017600187050df207b437640598196079a028c3cf031a143c0ef40498612027201fc0030fd21e9c23587d8807b000c3b5857d0f4d007e00181e8803b000c05487e90f4e07f439f400180061dac38287a70e7e033c16680008033000c376870503f61c9a007c00300390026001835c800f157c09240058006002c38240038bb2037c004800306b6001c00280ef0f1900260078009000e000c002803f0079003e06f800f003e001c001800500921e4a004c00900320cf40038003021a0d1c2d88547128a017200cc009000e000c36c810d00bd003e003800300921b72004c007000a1e6400280070006003c06886e506760062003c009000d007e1ad80028013000c1ad8058800f001c00780d100b2000c177800900a200d43844009801e0344004801f0a1e0fdc08e830108da082c04883c308a20b1c02f401f801e03440248700800f016400780d105de0cf40018007003e0874053804903750166001800f01a20384002800f01a20cec001870b000a068402c81d8807f00d4007403d8dca1b8c09b86d8803f0014396810f0e55001e002870b0e0e043c36c40058bb2000c0078015000a007c10e8007036e02d200fc007016a0cec00f8708801304f40574005800e02d401f803d06720014004800e800b001416883550691017611282fe800b001c05a803d0e0e175400785af0b6216cc2a3851b01321bcc24681f1098a11a40ec80650256027c0518225000e02d400285d905fd0016132813301c60664246800508ce131201ec0df0baa00f407480df035617542d8854700ea0b6c215805d0fb503a60d583490b62151c0cd8074800f001c007407580ea1c02071c0990de5038610e81b681bf034400740db81961cf205fc067077902de48981d88167087411d40ad841e036a050c2e3014a086422f4051867a014201fc225007d0276052846b094102661168339030a050411680e2812f089439d407d884a0582036c2270235018e118810280c3) (ReplayFast.packedGroup 6 0xc014400d8062001e1918007003a004400f8161001a133c056400d800e004400f8161003a003426781e6801b001c008801f001a0e440448161009600342ec800700220e440448105003a007c0b08231002606440128325099e0b7c0f2801b042e01f2009c0070022007c1c88089010a058402d801d00220c9426784d9025a004c16f801900660082006c00700b6007400185d900220e4400f8161046207741a78357093e016422b80fd07560ec40ae8193064a1354009800d05be12fa006c33709e20acc0e78020800f005c004842b000e008c016802b001900b64ac801080470014011800c80432354417802111b1007e016801f006301dc008402d803e005c0818005021e00b408b84ad063604a441181b90a8a08240cb856502ca00be2ec80a8805b007c1a5805b002e040c0158099004f009c071401f803e0042015c10f035a04a2014c10f022e0cac0514023820603ec2c480f080270b6400940218502004a00cc2310031007e0038062803b002c008401b853a0084009c11512b201d2003c423000225e400983f707da0fcc118805903ba031c07e80ff01ce063c0034013803a143c00d811d00460bdc19987b300720f0c2288301002606340938299063e0c9402c837d0492045401f80ce8037143c0148023005611dc01c801d003e1144009802d005e006c07f82b506a500be06580c3031d00b601c82310196036c0f180fd031d00ae00e850f003e11441638013005613a41998325002201a410d831f02d60b1403d891480530074287801f08a2004c014802b09d2084421a4029803a00a419983e5042e085426581e480530074287839309dd007e2878023002600741e483c3079e007c01c402388da02ec19884e8803f063c117813b07ca0ccc27484ef099201fa009c50f12f2007422983cf00761104003c013002201a44298023007a21740fc800701b10076287801f003a0f342168437024e00ec00881c9002601a442f8863054e219a00ec50f003e00bc22c801d031a062c211800112f2026c1fd802d063e02d4192812709d6136c107820d090e05ac2e480bd01da01ec014802104aa00c401a817302a900d6084806101420492018c5670ad2151c2f7832f00ad00a6032809d022a00a40bd805e803b108c000802f0a1e007c22c8031031e00740bb84eb041e1722018c4230002143c18084cb0462079c1c580bc805f108c000843107e60fb406583f7003e143c26d846d0022004c034834306ee2184434886510b6218c42e804505060dc2016c46d08ee082a00fc42300020adc1c8401d88ee048a00dc3c3093e104c07f83b2802f003c00840158646046a008c151002e03bc0088221002a001411d857f0b02247c2a3801b003a0264099401d9046011c085401b815e006c04f4017802e00440a88221002a001400e809f00ce01b41ce84870479007600b81330022005400281510b5601ec01681570262176c2bf85810aca151c0b6882301da0ac40854017827e00440a88015000a005c00f8243003a15fc2c085ab0aca01ec04581570322202404640178022007c00b801c803f06bc008c01108460002008c1510022016c0a88015015e056418985830a36001400f800d091a197423281a903860354068401f802a0544057815902160e1c09983130b06146c002801f026a0c8403a401f891a00c200ec09f0216054400a80af00ce04dc018401b865601aa00ac01f02b2006c0a88015013e0074017810b00060134047402f805e055c11a847b010e22c4041402f82a2016c04f806d0081007600d801f02a2056400e805d03e603441e78554803b006c00f8015013e05640a88221047e15fc48f801c803f0544110802f0bb2016c066809f00da007a017c01b018208c41fb8035017a014401b401f814e055a00ec48503a5006e0a880118f9e03ba000c011001e0004004c2250442040a000c011003a003c00d80010286040c4a2892b0585000602d8011003a0004007801b001206240af801f0772050200fc1990b6e15142a382650b020b0c05484f9090e007c1b480a2803f1244006401b82be038406b80430b6d002600e805b0022003c0af800107ee0024029885d077e232c15488c48013057c00d8009019204042d4400982be0fdc11683bf005e053c1e080eb06fe01c41a8834f0a1e142c258887d119e231446682f300110006007801f02be000443880e2804700040864009801204aa00fc01f044a040a00ec01100b60074001807300de01544a2807700d2151c2c085450b4e247c05a82210856003c1e78081009e04340a180f10476137419f849101620fec011818b00c204c403c81cd0621008e024845307ce008a027c04f027a03a426e80ab025e04c443a814880ab003c0838055025502060c6803a80e7143c03b406f864601da02ac945009f151c2a6401d8022016c00180b508560504051804f132e1512008c05b02a20044002801d0a160884039401d80b6007402a82f7067204cc0578159018a0e1c085405582a208840028072803b03bc0a880050bbd00460ac850f002201744c2858b01de0c940998055002601bc0d1807480230544287801102160074180819d08ca10bc099401d81de004c0378805003a0c8c09940118a1e2614008858b064a04cc009806f00aa01d412b886a80e7054404f8163047a01b619f806b8006023a02bc0570235)) (q (ReplayFast.packedGroup 2 0xcfc2f684f70a8e0f9c4a7812900d21172006c05b001201a416988ab016d0026002800f0205001600b800b00120034284800510e100360058003016a005c00482410b02151c288800d01e2208c00a400d848215fc48f8485000e016c09e89910bb20524003c01f001a001c00b8103044a00442db8545123e) (ReplayFast.packedGroup 1 0x440018423000e0002001c005005e016c00682d300b60014013822d0016144405180070282002400180b5090a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15394 : (runProg 6 (evenMask 217) (s15394,get4 s15394 0) p15394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h38 h64 h76 h79 h80 h102 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s15394 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5867 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1437 u12 12),Z2802,(R Z4002 u72 72)⟩,⟨⟨(R Z323 u39 39),(R (R (R Z7237 u24 24) u64 64) u74 74),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1822,(R u126 Z2990 126),(R (R Z4536 u96 96) u112 112)⟩,⟨⟨Z983,(R Z7786 u64 64),Z983,Z983⟩,(R u108 Z2176 108),(R Z3259 u125 125),(R (R Z4852 u72 72) u96 96)⟩,⟨Z1198,(R u113 Z2556 113),Z3615,(R Z5516 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6806 u24 24) u68 68),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u29 (R u14 Z1503 14) 29),Z2835,(R Z4039 u72 72)⟩,⟨⟨(R u14 Z466 14),(R (R Z7521 u64 64) u92 92),(R u14 Z466 14),(R u14 Z466 14)⟩,(R u45 (R u38 Z1880 38) 45),Z3035,Z4679⟩,⟨Z1016,(R u108 (R u76 Z2283 76) 108),Z3339,(R Z4890 u72 72)⟩,⟨(R u93 Z1286 93),(R u113 Z2603 113),Z3710,(R Z5598 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6847 u64 64) u68 68),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2879,(R Z4326 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7587 u64 64) u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R u103 Z2027 103) u111 111),Z3067,(R Z4796 u72 72)⟩,⟨Z1101,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3428,(R Z5369 u96 96)⟩,⟨(R (R Z1356 u74 74) u92 92),Z2653,Z3773,(R Z5657 u96 96)⟩⟩,⟨⟨⟨(R u14 Z249 14),(R Z6973 u24 24),(R u14 Z249 14),(R u14 Z249 14)⟩,(R Z1760 u102 102),(R u113 Z2934 113),Z4458⟩,⟨⟨Z927,(R Z7664 u24 24),Z927,Z927⟩,Z2083,(R u126 Z3195 126),(R Z4822 u72 72)⟩,⟨Z1146,(R u113 Z2517 113),Z3531,(R Z5443 u96 96)⟩,⟨(R (R Z1407 u75 75) u92 92),(R u113 Z2708 113),Z3864,(R Z5739 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6451 u24 24) u92 92),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u29 Z1477 29),Z2815,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z7335 u24 24) u75 75),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,Z1830,Z3005,(R Z4543 u96 96)⟩,⟨⟨Z988,(R Z7817 u64 64),Z988,Z988⟩,Z2208,(R u126 Z3291 126),(R (R Z4856 u72 72) u96 96)⟩,⟨Z1231,Z2575,Z3619,(R (R Z5537 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z6818 u24 24) u68 68) u92 92),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u93 Z1531 93),(R (R Z2864 u24 24) u64 64),Z4254⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z7541,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u38 Z1943 38),Z3042,(R Z4694 u112 112)⟩,⟨(R (R Z1039 u68 68) u92 92),(R u45 Z2302 45),Z3359,(R (R Z4897 u72 72) u112 112)⟩,⟨(R u93 Z1299 93),(R u113 Z2613 113),Z3733,(R Z5604 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6857 u68 68),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u49 (R u1 Z1678 1) 49),Z2883,(R Z4378 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7637 u24 24) u92 92),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u38 Z2041 38),Z3080,(R (R Z4802 u72 72) u96 96)⟩,⟨(R Z1121 u24 24),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3454,Z5418⟩,⟨Z1360,Z2665,Z3823,(R Z5662 u96 96)⟩⟩,⟨⟨⟨(R u38 (R u14 Z262 14) 38),(R Z6980 u24 24),(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,(R Z1787 u39 39),Z2961,Z4476⟩,⟨⟨Z932,(R Z7689 u92 92),Z932,Z932⟩,(R u109 Z2121 109),(R u126 (R Z3205 u125 125) 126),(R (R Z4827 u72 72) u96 96)⟩,⟨Z1164,Z2522,Z3540,(R Z5458 u96 96)⟩,⟨(R (R Z1411 u75 75) u92 92),(R u38 Z2737 38),Z3880,(R (R Z5744 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6725 u68 68),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1486 93),(R u103 Z2819 103),(R Z4027 u72 72)⟩,⟨⟨Z360,Z7493,Z360,Z360⟩,(R Z1839 u44 44),Z3018,Z4568⟩,⟨Z993,(R Z2212 u44 44),(R (R Z3315 u96 96) u112 112),(R Z4864 u72 72)⟩,⟨(R (R Z1251 u72 72) u96 96),(R u49 Z2579 49),Z3645,(R Z5567 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6823 u24 24) u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 (R u79 Z1591 79) 93),Z2870,Z4276⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R Z7545 u64 64),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,(R u103 Z2004 103),Z3047,Z4711⟩,⟨(R u29 Z1044 29),(R u109 Z2314 109),Z3399,(R Z5322 u112 112)⟩,⟨Z1315,(R u113 Z2617 113),Z3759,(R Z5612 u112 112)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z6905 u24 24) u74 74),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u113 (R u65 Z1704 65) 113),Z2887,(R Z4425 u96 96)⟩,⟨⟨Z904,(R (R (R Z7642 u24 24) u64 64) u92 92),Z904,Z904⟩,(R u38 Z2045 38),(R u108 Z3086 108),(R Z4810 u72 72)⟩,⟨Z1128,(R u113 Z2508 113),Z3488,Z5427⟩,⟨Z1369,Z2673,Z3827,(R Z5701 u112 112)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z7087,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R u103 Z1796 103),(R u126 Z2978 126),(R Z4515 u96 96)⟩,⟨⟨Z953,Z7733,Z953,Z953⟩,Z2136,(R u126 (R Z3209 u125 125) 126),(R Z4837 u72 72)⟩,⟨(R (R Z1172 u24 24) u31 31),(R u49 Z2530 49),Z3581,(R Z5463 u96 96)⟩,⟨Z1417,(R u126 Z2769 126),Z3885,(R Z5751 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6795 u68 68) u92 92),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u103 Z2823 103),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z7504 u24 24),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u108 Z1855 108),Z3030,Z4651⟩,⟨Z1003,(R u108 Z2270 108),Z3325,(R Z4885 u72 72)⟩,⟨(R u29 Z1255 29),(R u49 Z2589 49),Z3654,Z5583⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u93 (R u79 Z1595 79) 93),Z2874,Z4310⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R Z7579 u92 92),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,(R u103 Z2016 103),Z3052,(R (R Z4788 u72 72) u96 96)⟩,⟨(R u93 Z1077 93),(R u126 (R u109 Z2361 109) 126),Z3420,Z5356⟩,⟨Z1330,Z2646,Z3763,(R Z5643 u112 112)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z6953,(R Z166 u12 12),(R Z166 u12 12)⟩,(R u38 Z1729 38),Z2892,(R Z4449 u112 112)⟩,⟨⟨Z922,(R Z7652 u24 24),Z922,Z922⟩,Z2049,(R u108 Z3095 108),(R (R Z4815 u72 72) u96 96)⟩,⟨Z1142,(R u113 Z2512 113),Z3503,(R Z5438 u112 112)⟩,⟨(R Z1382 u31 31),Z2679,Z3854,(R (R Z5733 u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z7207 u74 74),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,Z1815,(R u126 Z2984 126),(R Z4531 u96 96)⟩,⟨⟨Z969,(R Z7747 u64 64),Z969,Z969⟩,(R (R Z2159 u44 44) u46 46),(R (R Z3234 u31 31) u64 64),(R (R Z4844 u72 72) u112 112)⟩,⟨Z1190,(R u113 Z2552 113),Z3594,Z5496⟩,⟨Z1424,(R u126 Z2778 126),(R Z3990 u72 72),(R Z5843 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6055 u24 24),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u29 Z1469 29),Z2805,(R Z4003 u72 72)⟩,⟨⟨(R u79 Z340 79),(R (R Z7271 u64 64) u74 74),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1824,(R u126 Z2991 126),(R Z4538 u96 96)⟩,⟨⟨Z984,(R Z7807 u64 64),Z984,Z984⟩,(R Z2187 u74 74),(R (R Z3260 u111 111) u125 125),(R (R Z4853 u72 72) u96 96)⟩,⟨Z1199,(R u113 Z2557 113),Z3616,(R Z5521 u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z6807 u68 68) u92 92),Z35,Z35⟩,(R u29 Z1505 29),Z2840,(R Z4046 u72 72)⟩,⟨⟨(R u14 Z476 14),Z7523,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u109 (R u103 Z1911 103) 109),Z3037,Z4680⟩,⟨Z1022,(R u108 (R u76 Z2284 76) 108),Z3351,(R Z4893 u72 72)⟩,⟨(R u93 Z1287 93),(R u113 Z2604 113),Z3713,(R Z5601 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6848 u68 68),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2880,Z4347⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7611 u64 64),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R u103 Z2028 103) u111 111),(R (R Z3073 u44 44) u64 64),(R Z4798 u72 72)⟩,⟨(R Z1116 u24 24),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3430,(R Z5372 u96 96)⟩,⟨(R (R Z1357 u74 74) u92 92),Z2659,Z3793,(R (R Z5658 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u14 Z255 14),(R Z6974 u24 24),(R u14 Z255 14),(R u14 Z255 14)⟩,(R Z1761 u102 102),(R Z2942 u125 125),Z4466⟩,⟨⟨Z928,(R Z7665 u24 24),Z928,Z928⟩,(R u45 Z2084 45),(R u126 Z3196 126),(R Z4823 u72 72)⟩,⟨Z1147,(R u113 Z2518 113),Z3533,(R Z5449 u112 112)⟩,⟨(R Z1408 u92 92),(R u113 Z2720 113),Z3866,(R Z5740 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6491 u24 24) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R u29 (R Z1483 u13 13) 29) u31 31),(R u103 Z2816 103),(R Z4012 u72 72)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z7376 u64 64) u75 75),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,Z1831,Z3006,(R Z4550 u96 96)⟩,⟨Z989,Z2209,(R u126 Z3292 126),(R (R Z4858 u72 72) u96 96)⟩,⟨Z1234,(R u49 Z2576 49),Z3620,(R Z5539 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6819 u24 24) u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u126 (R u93 Z1533 93) 126),(R (R Z2865 u24 24) u64 64),Z4262⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z7542,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R (R u38 Z1945 38) u46 46),Z3043,(R Z4696 u112 112)⟩,⟨(R (R Z1040 u68 68) u92 92),(R u45 Z2303 45),Z3385,(R Z4898 u72 72)⟩,⟨Z1307,(R u113 Z2614 113),Z3735,(R Z5605 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6862 u64 64) u68 68),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u49 (R u1 Z1679 1) 49),Z2884,(R Z4380 u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7638 u24 24) u92 92),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u38 Z2042 38),(R u108 Z3081 108),(R Z4803 u72 72)⟩,⟨Z1122,(R u49 Z2492 49),Z3455,Z5419⟩,⟨Z1362,Z2667,Z3824,Z5669⟩⟩,⟨⟨⟨(R u38 Z263 38),(R Z6982 u92 92),(R u38 Z263 38),(R u38 Z263 38)⟩,(R Z1788 u39 39),Z2962,Z4491⟩,⟨⟨Z933,(R Z7697 u92 92),Z933,Z933⟩,(R u109 Z2122 109),(R u126 (R Z3206 u125 125) 126),(R Z4828 u72 72)⟩,⟨Z1167,(R u49 Z2525 49),Z3566,(R (R Z5459 u96 96) u112 112)⟩,⟨(R Z1412 u75 75),(R u38 Z2750 38),Z3881,(R (R Z5746 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6736 u24 24) u68 68),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u93 Z1489 93),Z2820,(R Z4028 u72 72)⟩,⟨⟨Z366,Z7495,Z366,Z366⟩,(R u108 Z1846 108),Z3023,Z4576⟩,⟨Z997,(R u108 Z2217 108),Z3318,(R Z4865 u72 72)⟩,⟨(R (R Z1252 u72 72) u96 96),(R u49 Z2586 49),Z3647,Z5571⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6831 u68 68) u92 92),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1592 93),Z2871,(R Z4294 u112 112)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z7567 u24 24) u92 92),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,(R u103 Z2007 103),Z3048,(R Z4784 u72 72)⟩,⟨(R u29 Z1057 29),(R u109 Z2315 109),Z3412,(R Z5335 u112 112)⟩,⟨Z1321,Z2626,Z3760,Z5614⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6947 u24 24),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u113 (R u65 Z1705 65) 113),Z2888,(R Z4426 u96 96)⟩,⟨⟨Z907,(R Z7643 u24 24),Z907,Z907⟩,(R u38 Z2046 38),Z3089,(R Z4812 u72 72)⟩,⟨Z1135,(R u113 Z2509 113),Z3489,Z5428⟩,⟨Z1370,Z2675,Z3829,(R (R Z5712 u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z7096 u92 92),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,(R u103 Z1797 103),(R u126 Z2979 126),(R Z4516 u96 96)⟩,⟨⟨Z954,Z7735,Z954,Z954⟩,Z2156,Z3211,(R (R Z4838 u72 72) u96 96)⟩,⟨(R (R Z1173 u24 24) u31 31),(R u113 Z2549 113),Z3586,(R Z5468 u112 112)⟩,⟨Z1418,(R u126 Z2771 126),Z3886,(R Z5769 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6798 u68 68),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1500,(R u103 Z2827 103),(R Z4035 u72 72)⟩,⟨⟨(R u1 Z408 1),(R Z7506 u24 24),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u108 Z1858 108),Z3031,(R Z4656 u112 112)⟩,⟨Z1004,(R u108 (R u76 Z2272 76) 108),Z3333,(R Z4886 u72 72)⟩,⟨(R u29 Z1266 29),(R u49 Z2590 49),Z3672,(R Z5587 u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6839 u68 68),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1627 u16 16) u24 24) u31 31),Z2875,Z4312⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z7582 u92 92),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,(R u103 Z2022 103),Z3054,(R Z4789 u72 72)⟩,⟨(R u93 Z1083 93),(R u45 Z2383 45),Z3422,(R Z5358 u112 112)⟩,⟨Z1342,Z2648,Z3764,(R Z5644 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6959 u24 24),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u38 Z1730 38),Z2893,(R Z4450 u112 112)⟩,⟨⟨Z923,(R Z7654 u24 24),Z923,Z923⟩,Z2050,(R Z3100 u92 92),(R Z4816 u72 72)⟩,⟨Z1143,(R u113 Z2513 113),Z3505,Z5439⟩,⟨(R Z1383 u31 31),Z2680,Z3857,(R Z5734 u96 96)⟩⟩,⟨⟨⟨Z300,(R (R Z7216 u74 74) u92 92),Z300,Z300⟩,Z1818,(R u126 Z2985 126),(R Z4532 u96 96)⟩,⟨⟨Z970,(R Z7758 u64 64),Z970,Z970⟩,(R (R Z2162 u44 44) u46 46),(R (R Z3235 u31 31) u64 64),(R Z4846 u72 72)⟩,⟨Z1193,(R u113 Z2553 113),Z3595,Z5498⟩,⟨Z1426,Z2787,(R Z3994 u72 72),(R Z5844 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6059 u92 92),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u29 Z1470 29),(R Z2810 u39 39),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z7312 u75 75),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,Z1825,Z2996,(R Z4539 u96 96)⟩,⟨⟨Z985,(R Z7811 u64 64),Z985,Z985⟩,Z2189,(R (R Z3261 u111 111) u125 125),(R (R (R Z4854 u72 72) u96 96) u112 112)⟩,⟨Z1200,(R u113 Z2558 113),Z3617,(R Z5527 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6812 u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u29 (R u14 Z1506 14) 29),Z2841,(R Z4047 u72 72)⟩,⟨⟨(R u14 Z478 14),Z7531,(R u14 Z478 14),(R u14 Z478 14)⟩,(R u109 (R u103 Z1912 103) 109),Z3038,Z4691⟩,⟨(R (R Z1036 u68 68) u92 92),(R u108 (R u76 Z2288 76) 108),Z3355,(R (R Z4894 u72 72) u112 112)⟩,⟨(R u93 Z1292 93),(R u113 Z2605 113),Z3715,(R Z5602 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6850 u68 68),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u49 (R u1 Z1669 1) 49),Z2881,(R Z4350 u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7633 u24 24) u92 92),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R u103 Z2029 103) u111 111),(R (R Z3075 u44 44) u64 64),(R Z4799 u72 72)⟩,⟨(R Z1118 u24 24),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3451,(R Z5377 u112 112)⟩,⟨(R Z1358 u74 74),Z2660,Z3800,(R Z5659 u96 96)⟩⟩,⟨⟨⟨(R u38 (R u14 Z256 14) 38),(R Z6976 u24 24),(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,Z1762,Z2946,(R Z4470 u96 96)⟩,⟨⟨Z929,(R (R Z7666 u24 24) u64 64),Z929,Z929⟩,(R u109 Z2115 109),(R u126 Z3198 126),(R Z4825 u72 72)⟩,⟨Z1148,(R u113 Z2519 113),Z3536,Z5453⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z2731 u125 125),Z3868,(R Z5742 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6599 u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u93 Z1484 93),Z2817,(R Z4021 u72 72)⟩,⟨⟨Z354,(R Z7489 u24 24),Z354,Z354⟩,Z1834,Z3009,(R Z4551 u96 96)⟩,⟨Z991,(R Z2210 u44 44),Z3295,(R Z4861 u72 72)⟩,⟨Z1240,(R u49 Z2577 49),Z3637,(R Z5541 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6820 u24 24) u68 68),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u126 (R u93 Z1535 93) 126),Z2867,Z4266⟩,⟨⟨(R (R Z535 u12 12) u15 15),Z7543,(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,(R (R u38 Z1946 38) u46 46),Z3044,(R Z4698 u112 112)⟩,⟨(R (R Z1041 u68 68) u92 92),(R u45 Z2304 45),Z3393,(R Z4902 u72 72)⟩,⟨Z1309,(R u113 Z2615 113),Z3756,(R Z5607 u96 96)⟩⟩,⟨⟨⟨Z147,(R (R Z6873 u64 64) u68 68),Z147,Z147⟩,(R u113 (R u65 Z1695 65) 113),Z2885,(R Z4402 u112 112)⟩,⟨⟨Z883,(R (R Z7640 u24 24) u92 92),Z883,Z883⟩,(R u38 Z2043 38),Z3083,(R Z4806 u72 72)⟩,⟨Z1124,(R u49 Z2505 49),Z3456,(R Z5420 u96 96)⟩,⟨Z1363,Z2671,Z3825,(R Z5688 u112 112)⟩⟩,⟨⟨⟨(R u14 Z264 14),(R Z6984 u92 92),(R u14 Z264 14),(R u14 Z264 14)⟩,Z1789,(R u126 Z2973 126),(R Z4494 u112 112)⟩,⟨⟨Z936,(R Z7706 u92 92),Z936,Z936⟩,(R u109 Z2128 109),(R u126 (R Z3207 u125 125) 126),(R (R Z4833 u72 72) u112 112)⟩,⟨(R (R Z1169 u24 24) u31 31),(R u49 Z2528 49),Z3572,(R Z5460 u96 96)⟩,⟨Z1414,(R u126 Z2762 126),Z3882,(R Z5747 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6793 u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1490 93),(R u103 Z2821 103),(R (R Z4030 u72 72) u112 112)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z7500 u64 64),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1847,Z3026,Z4580⟩,⟨Z998,(R u108 Z2223 108),Z3319,(R Z4867 u72 72)⟩,⟨(R (R Z1253 u72 72) u96 96),(R u49 Z2587 49),Z3649,(R Z5572 u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z6833 u68 68) u92 92),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,(R u93 (R u79 Z1593 79) 93),Z2872,Z4302⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R Z7570 u24 24),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,(R u103 Z2010 103),Z3049,(R Z4785 u72 72)⟩,⟨(R u93 Z1070 93),(R u109 Z2322 109),Z3413,(R Z5341 u96 96)⟩,⟨Z1323,Z2628,Z3761,(R Z5633 u112 112)⟩⟩,⟨⟨⟨Z164,(R Z6948 u92 92),Z164,Z164⟩,Z1712,Z2889,(R Z4428 u96 96)⟩,⟨⟨Z920,(R Z7644 u24 24),Z920,Z920⟩,Z2047,(R u108 Z3090 108),(R Z4813 u72 72)⟩,⟨Z1137,(R u113 Z2510 113),Z3498,Z5430⟩,⟨Z1375,Z2676,Z3830,(R Z5714 u96 96)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z7107 u24 24) u92 92),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u103 Z1808 103),Z2982,(R Z4527 u96 96)⟩,⟨⟨Z960,(R Z7740 u64 64),Z960,Z960⟩,(R (R Z2157 u44 44) u46 46),(R Z3232 u64 64),(R Z4839 u72 72)⟩,⟨Z1180,(R u113 Z2550 113),Z3589,Z5490⟩,⟨Z1420,Z2773,(R Z3986 u72 72),(R Z5782 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6800 u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u29 Z1501 29),(R u103 Z2830 103),(R Z4036 u72 72)⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u77 77),(R Z7514 u92 92),(R (R (R Z455 u74 74) u75 75) u77 77),(R (R (R Z455 u74 74) u75 75) u77 77)⟩,(R Z1867 u68 68),Z3032,Z4659⟩,⟨Z1005,(R u108 (R u76 Z2277 76) 108),Z3335,(R Z4888 u72 72)⟩,⟨(R u29 Z1267 29),(R u49 Z2591 49),Z3675,Z5588⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6840 u68 68),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2876,Z4318⟩,⟨⟨(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111),(R Z7584 u92 92),(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111)⟩,(R (R u103 Z2024 103) u111 111),Z3056,(R Z4793 u72 72)⟩,⟨Z1091,(R u45 Z2385 45),Z3424,Z5360⟩,⟨(R (R Z1354 u74 74) u92 92),Z2651,Z3765,(R Z5646 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6971 u24 24) u92 92),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1736,(R u49 Z2895 49),(R Z4451 u112 112)⟩,⟨⟨Z925,(R Z7661 u24 24),Z925,Z925⟩,(R u103 Z2062 103),(R u45 (R u29 Z3121 29) 45),(R Z4819 u72 72)⟩,⟨Z1144,(R u113 Z2514 113),Z3506,Z5440⟩,⟨Z1401,(R u49 Z2682 49),Z3860,(R Z5737 u96 96)⟩⟩,⟨⟨⟨Z303,(R (R (R Z7227 u24 24) u74 74) u92 92),Z303,Z303⟩,Z1819,Z2987,(R (R Z4534 u96 96) u112 112)⟩,⟨⟨Z971,Z7770,Z971,Z971⟩,(R u108 Z2165 108),Z3242,(R Z4848 u72 72)⟩,⟨Z1196,(R u113 Z2554 113),Z3613,Z5507⟩,⟨Z1428,Z2791,(R Z3998 u72 72),(R Z5846 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6187 u24 24) u74 74),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u29 Z1472 29),(R Z2813 u39 39),(R (R Z4007 u72 72) u96 96)⟩,⟨⟨(R u79 Z343 79),(R (R Z7321 u75 75) u92 92),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1828,Z2999,(R Z4540 u96 96)⟩,⟨⟨Z986,(R Z7816 u64 64),Z986,Z986⟩,Z2205,(R (R Z3263 u111 111) u125 125),(R (R Z4855 u72 72) u96 96)⟩,⟨Z1228,Z2574,Z3618,(R Z5536 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6817 u64 64) u68 68),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u29 (R u14 Z1508 14) 29),Z2843,(R Z4048 u72 72)⟩,⟨⟨(R Z483 u12 12),Z7540,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u38 Z1936 38),Z3041,Z4692⟩,⟨(R Z1037 u92 92),(R (R u108 Z2289 108) u112 112),Z3357,(R (R Z4895 u72 72) u112 112)⟩,⟨(R u93 Z1293 93),(R u113 Z2612 113),Z3716,(R (R Z5603 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6855 u64 64) u68 68),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u49 (R u1 Z1675 1) 49),Z2882,Z4366⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7635 u24 24) u92 92),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2030,(R (R Z3077 u44 44) u64 64),(R Z4800 u72 72)⟩,⟨(R Z1119 u24 24),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3452,(R Z5409 u112 112)⟩,⟨(R (R Z1359 u74 74) u92 92),Z2661,Z3801,(R Z5660 u96 96)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z6977 u24 24),(R u14 Z261 14),(R u14 Z261 14)⟩,(R Z1763 u102 102),Z2950,(R Z4472 u96 96)⟩,⟨⟨Z931,(R (R Z7687 u24 24) u64 64),Z931,Z931⟩,(R u109 Z2116 109),(R u126 Z3201 126),(R Z4826 u72 72)⟩,⟨Z1161,(R u113 Z2521 113),Z3538,(R Z5457 u96 96)⟩,⟨(R (R Z1410 u75 75) u92 92),Z2734,Z3875,(R (R Z5743 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6719 u24 24) u68 68),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u93 Z1485 93),Z2818,(R Z4023 u72 72)⟩,⟨⟨Z357,(R Z7490 u92 92),Z357,Z357⟩,Z1837,Z3011,(R Z4552 u96 96)⟩,⟨Z992,(R Z2211 u44 44),(R u126 Z3301 126),(R (R Z4863 u72 72) u112 112)⟩,⟨(R (R Z1248 u72 72) u96 96),(R u49 Z2578 49),Z3642,(R Z5546 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6821 u24 24) u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 Z1590 93),Z2868,(R Z4270 u96 96)⟩,⟨⟨(R Z536 u12 12),Z7544,(R Z536 u12 12),(R Z536 u12 12)⟩,(R (R u38 Z1948 38) u46 46),Z3046,(R Z4706 u112 112)⟩,⟨Z1042,(R (R u45 (R Z2312 u13 13) 45) u46 46),Z3395,(R Z5316 u96 96)⟩,⟨Z1310,(R u113 Z2616 113),Z3758,Z5611⟩⟩,⟨⟨⟨Z160,(R Z6889 u24 24),Z160,Z160⟩,(R u113 (R u65 Z1701 65) 113),Z2886,Z4422⟩,⟨⟨Z894,(R (R Z7641 u24 24) u92 92),Z894,Z894⟩,(R u38 Z2044 38),(R u108 Z3084 108),(R (R Z4808 u72 72) u112 112)⟩,⟨Z1127,(R u113 Z2506 113),Z3458,(R Z5426 u112 112)⟩,⟨Z1368,Z2672,Z3826,(R Z5699 u112 112)⟩⟩,⟨⟨⟨(R u38 (R u14 Z267 14) 38),(R Z7000 u64 64),(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,(R Z1791 u39 39),Z2976,Z4510⟩,⟨⟨Z941,(R (R Z7711 u64 64) u92 92),Z941,Z941⟩,Z2133,(R u126 (R Z3208 u125 125) 126),(R Z4835 u72 72)⟩,⟨(R (R Z1170 u24 24) u31 31),(R u49 Z2529 49),Z3575,(R Z5461 u96 96)⟩,⟨Z1415,Z2764,Z3884,(R Z5749 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6794 u24 24) u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1493 93),Z2822,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z7501 u24 24) u92 92),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u108 Z1852 108),Z3029,Z4588⟩,⟨Z999,(R (R Z2241 u75 75) u111 111),Z3323,(R (R Z4884 u72 72) u112 112)⟩,⟨Z1254,(R u49 Z2588 49),Z3651,(R Z5578 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z6837 u68 68) u92 92),Z88,Z88⟩,(R u93 Z1594 93),Z2873,Z4304⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z7572 u24 24),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,(R u103 Z2013 103),Z3050,(R Z4787 u72 72)⟩,⟨(R u93 Z1076 93),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3417,(R Z5347 u112 112)⟩,⟨Z1328,Z2645,Z3762,(R Z5638 u112 112)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z6951,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u38 Z1723 38),Z2890,Z4447⟩,⟨⟨Z921,(R Z7646 u24 24),Z921,Z921⟩,Z2048,(R u108 Z3092 108),(R Z4814 u72 72)⟩,⟨Z1138,(R u113 Z2511 113),Z3500,(R Z5432 u96 96)⟩,⟨Z1380,Z2678,Z3852,(R Z5716 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z7110 u24 24),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,(R u103 Z1809 103),(R u126 Z2983 126),(R Z4528 u96 96)⟩,⟨⟨Z967,Z7742,Z967,Z967⟩,(R (R Z2158 u44 44) u46 46),(R (R Z3233 u31 31) u64 64),(R Z4842 u72 72)⟩,⟨Z1181,(R u113 Z2551 113),Z3591,Z5493⟩,⟨Z1422,(R u126 Z2775 126),(R Z3988 u72 72),(R Z5838 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6805 u64 64) u68 68),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u29 Z1502 29),(R u103 Z2833 103),(R Z4038 u72 72)⟩,⟨⟨(R u14 Z465 14),(R Z7516 u92 92),(R u14 Z465 14),(R u14 Z465 14)⟩,(R u45 (R u38 Z1879 38) 45),Z3034,(R Z4674 u112 112)⟩,⟨Z1009,(R u108 (R u76 Z2278 76) 108),Z3337,(R (R Z4889 u72 72) u112 112)⟩,⟨(R u93 Z1281 93),(R u113 Z2602 113),Z3708,(R Z5593 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6842 u68 68),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2877,Z4319⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7586 u92 92),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R u103 Z2025 103) u111 111),Z3061,(R (R Z4794 u72 72) u112 112)⟩,⟨Z1095,(R u45 Z2394 45),Z3427,(R (R Z5368 u96 96) u112 112)⟩,⟨(R Z1355 u92 92),Z2652,Z3767,(R Z5653 u96 96)⟩⟩,⟨⟨⟨Z247,(R Z6972 u24 24),Z247,Z247⟩,(R Z1759 u102 102),(R u113 Z2921 113),(R Z4452 u112 112)⟩,⟨⟨Z926,(R Z7662 u24 24),Z926,Z926⟩,(R (R (R Z2082 u72 72) u102 102) u112 112),(R u45 (R u29 Z3125 29) 45),(R (R Z4821 u72 72) u112 112)⟩,⟨Z1145,(R u113 Z2516 113),Z3528,Z5442⟩,⟨Z1404,Z2705,Z3861,(R (R Z5738 u96 96) u112 112)⟩⟩,⟨⟨⟨Z306,(R (R Z7230 u24 24) u74 74),Z306,Z306⟩,Z1821,(R u126 Z2989 126),(R (R Z4535 u96 96) u112 112)⟩,⟨⟨Z980,(R Z7775 u64 64),Z980,Z980⟩,(R u108 Z2174 108),(R (R Z3258 u111 111) u125 125),(R (R Z4849 u72 72) u96 96)⟩,⟨Z1197,(R u113 Z2555 113),Z3614,(R Z5510 u96 96)⟩,⟨Z1431,Z2796,(R Z3999 u72 72),(R Z5865 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15394 ok15394)
