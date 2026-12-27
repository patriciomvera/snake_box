import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s33159 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178857) (lf 7674728318260832927758) (lf 90117)) (node (lf 7046897673) (lf 774702704026288152) (lf 7046897673) (lf 7046897673)) (node (lf 5302231115) (lf 9298239972726016966702) (lf 5302231115) (lf 5302231115)) (node (lf 8855504637150434525356) (lf 747682760361295894) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1188963496369373188) (lf 783713199668355102) (lf 7231952421693516349462) (lf 1188963496369373188)) (node (lf 12282388627) (lf 9371909843336049639448) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 117659958689846) (lf 65426915254295) (lf 65426915254295)) (node (lf 1675403390463279156) (lf 1062950677531951160) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 30238247673875) (lf 1080959579020197934) (lf 7305793449980110340134) (lf 30238247673875)) (node (lf 35737953558553) (lf 1008893184392675358) (lf 35737953558553) (lf 35737953558553)) (node (lf 8523620447) (lf 16912449614) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443547838) (lf 6051171642093026263048) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 34636696838159) (lf 1135019267223158860) (lf 9076861061328427384936) (lf 34636696838159)) (node (lf 12953575583) (lf 117659287601196) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 1130484879725854732) (lf 15906676901) (lf 15906676901)) (node (lf 3326247) (lf 6789140486433576091660) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3309941) (lf 7674521155976508391444) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 9297942723055982067736) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 9298023803242437673012) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 1130494776941264932) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13758472325) (lf 963857187447791646) (lf 8560262110191096102934) (lf 13758472325)) (node (lf 134702591025331) (lf 8855211861385427648542) (lf 134702591025331) (lf 134702591025331)) (node (lf 8191327264458147414166) (lf 112163071557696) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113039213249465437307715638) (lf 1130534361507938372) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 6715326495144419672198) (lf 1080971125033140276) (lf 9076861025044543668262) (lf 6715326495144419672198)) (node (lf 417835) (lf 9298239963929923944478) (lf 417835) (lf 417835)) (node (lf 6510338129) (lf 131956428636256) (lf 6510338129) (lf 6510338129)) (node (lf 3187075) (lf 9076473698983914684424) (lf 3187075) (lf 3187075))) (node (node (lf 1843393) (lf 14362001475) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 7084360467899201519662) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1044920335097200652) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 7231952416195958210572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 7969822183543728963604) (lf 9463472261)) (node (lf 7449468967) (lf 8855256894083166552088) (lf 7449468967) (lf 7449468967)) (node (lf 61028197523471) (lf 131953475846196) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584211025) (lf 1130534359360454692) (lf 7584211025) (lf 7584211025))) (node (node (lf 96217938911371) (lf 918828892922937388) (lf 8781478931584518651940) (lf 96217938911371)) (node (lf 1499191) (lf 810734799580200990) (lf 1499191) (lf 1499191)) (node (lf 1843417) (lf 139650862661696) (lf 1843417) (lf 1843417)) (node (lf 16577798329) (lf 1130522267685158992) (lf 16577798329) (lf 16577798329))) (node (node (lf 48932092846089) (lf 1135007172595253302) (lf 8707908139066776682552) (lf 48932092846089)) (node (lf 2056347) (lf 7896017206044386557996) (lf 2056347) (lf 2056347)) (node (lf 942115) (lf 698134917183275016) (lf 942115) (lf 942115)) (node (lf 3195149) (lf 7969822176946659196936) (lf 3195149) (lf 3195149))) (node (node (lf 810742502000967812) (lf 1144031964036055126) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736546106338197510) (lf 7527136368864564609070) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974505) (lf 882790748645785614) (lf 1974505) (lf 1974505)) (node (lf 3457357) (lf 9076734909961325903884) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617368583) (lf 878307490654584856) (lf 6125057705276382412822) (lf 2617368583)) (node (lf 4362461229) (lf 9298077831044803428376) (lf 4362461229) (lf 4362461229)) (node (lf 1712333) (lf 7896071254737473241142) (lf 1712333) (lf 1712333)) (node (lf 132507057856721) (lf 1062940781927301158) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 819750800632234030) (lf 8707800041680603316260) (lf 10134659219)) (node (lf 100617327796375) (lf 7527136360068471586846) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 123158993305676) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 1062977065811017832) (lf 2056435) (lf 2056435))) (node (node (lf 119307280490633) (lf 1080969474624847936) (lf 8707800060372300988486) (lf 119307280490633)) (node (lf 16980091061) (lf 8265006130714777223212) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 936833943771676680) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 7305550241306580729868) (lf 3473693) (lf 3473693))) (node (node (lf 319525) (lf 6420178589958019465240) (lf 319525) (lf 319525)) (node (lf 14564335813) (lf 1008901980485697582) (lf 14564335813) (lf 14564335813)) (node (lf 132507057873069) (lf 1130494775867523092) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211609) (lf 6789140487533087719438) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 286727) (lf 3309929) (lf 8781532962685419290638) (lf 286727)) (node (lf 11611234443) (lf 8855211858086892765208) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 7527091336166825705524) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 1130511268676403222) (lf 1957999) (lf 1957999))) (node (node (lf 1122437) (lf 810737553727979550) (lf 8560117995003019984918) (lf 1122437)) (node (lf 1482805) (lf 9298239960631389061144) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 139650191573046) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 1130538758749208632) (lf 16980549861) (lf 16980549861))) (node (node (lf 30238650327059) (lf 1144009973803499566) (lf 8707745999584586399782) (lf 30238650327059)) (node (lf 4362543129) (lf 117658348077086) (lf 4362543129) (lf 4362543129)) (node (lf 6376054815) (lf 1135024762163740750) (lf 6376054815) (lf 6376054815)) (node (lf 8523849825) (lf 6051198663690790535176) (lf 8523849825) (lf 8523849825))) (node (node (lf 1288081174635470862) (lf 1597518) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 17114325175) (lf 139649520484396) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 747682759690207244) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 7969732107153134878732) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3277175) (lf 6789140490831622602772) (lf 1597587)) (node (lf 130304812884133) (lf 7527082313574408159256) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 8265060178308352278580) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796782) (lf 1130511269615927332) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1171471) (lf 1080971123556745246) (lf 7231871364596804927524) (lf 1171471)) (node (lf 101716973625493) (lf 7084333437505344225310) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 9298077853035035983936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 1130517868967493702) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026205551489900678) (lf 864791194952532022) (lf 8707746009480191049784) (lf 7896026205551489900678)) (node (lf 1548459) (lf 7084333445201925619756) (lf 1548459) (lf 1548459)) (node (lf 15101321425) (lf 139654083887216) (lf 15101321425) (lf 15101321425)) (node (lf 3293443) (lf 7674584199774221926408) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 16107462768) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 8264952088618760306734) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 1071941932861472780) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 8707691942095406694412) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 9076626827968315326484) (lf 10000375941)) (node (lf 91277957943849737030778894) (lf 864774696573861912) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644899552838074382) (lf 8855401024664405458996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695761) (lf 1130504672680280102) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171597) (lf 11544059948) (lf 7969876235535350530084) (lf 1171597)) (node (lf 93696104730989123407855654) (lf 8855247890182446678046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 9371909865326282195008) (lf 1810643) (lf 1810643)) (node (lf 16443449529) (lf 1130533262801600592) (lf 16443449529) (lf 16443449529))) (node (node (lf 10330573028832560971784) (lf 918839888039215168) (lf 7969885260326791331908) (lf 10330573028832560971784)) (node (lf 532541) (lf 9371756731943835041836) (lf 532541) (lf 532541)) (node (lf 1990885) (lf 698139315229851656) (lf 1990885) (lf 1990885)) (node (lf 3244303) (lf 7674737322161552801800) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113556504708) (lf 1135030262339436640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 8265006131814288850990) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 936833944174329870) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 9076861010750892507148) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597689991) (lf 10201096216) (lf 7674584207470803320854) (lf 9597689991)) (node (lf 7583834159) (lf 1008889885857792024) (lf 7583834159) (lf 7583834159)) (node (lf 16175079633) (lf 9371810780636921724982) (lf 16175079633) (lf 16175079633)) (node (lf 132507124990160) (lf 1130537658029604902) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14161207443) (lf 864786790463569966) (lf 8560262117887677497380) (lf 14161207443)) (node (lf 135801968320663) (lf 8265006123018195828766) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 8855401037858544992332) (lf 8389402717) (lf 8389402717)) (node (lf 114852565098911132447113276) (lf 1099005862830047336) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7969822186296669536392) (lf 1135014321366990912) (lf 9076861042636729712710) (lf 7969822186296669536392)) (node (lf 4362592311) (lf 918828887218683948) (lf 4362592311) (lf 4362592311)) (node (lf 7852630117) (lf 1130531058946473992) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 8781289767206029213708) (lf 3408159) (lf 3408159))) (node (node (lf 319497) (lf 711652309242986520) (lf 319497) (lf 319497)) (node (lf 14564237449) (lf 117659421818926) (lf 14564237449) (lf 14564237449)) (node (lf 139104396091621) (lf 882790749048438804) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359067) (lf 7969732108252646506510) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 8560226076996030562318) (lf 1138821)) (node (lf 1417261) (lf 6715398552731947221016) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 8855256909476329340980) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438094895) (lf 1130522263792844822) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1155085) (lf 864780749256523806) (lf 7674728322658879438870) (lf 1155085)) (node (lf 64325255864341) (lf 6641602572536254922782) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038389123694614) (lf 9371909859828724056118) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041812513980596) (lf 936856485035114564) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84023517546408279781031942) (lf 918833290969448500) (lf 7674737338654227218470) (lf 84023517546408279781031942)) (node (lf 12416639129) (lf 139648580960286) (lf 12416639129) (lf 12416639129)) (node (lf 15101321431) (lf 1144037459110920270) (lf 15101321431) (lf 15101321431)) (node (lf 8523620417) (lf 7969660047360073564168) (lf 8523620417) (lf 8523620417))) (node (node (lf 8191210140077751713934) (lf 131948912164899) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 9371909854331165917228) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 882790748511567884) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 9076536751577721241612) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 7969732111551181389844) (lf 1409359877)) (node (lf 1062944631225090188) (lf 8855247886883911794712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 12080234548) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 936838892849070116) (lf 1974385) (lf 1974385))) (node (node (lf 9961593097067773902854) (lf 1144003926154002462) (lf 8560036937906308562980) (lf 9961593097067773902854)) (node (lf 134702859460757) (lf 7895990176750040891422) (lf 134702859460757) (lf 134702859460757)) (node (lf 189121973370904) (lf 1008911876090347584) (lf 189121973370904) (lf 189121973370904)) (node (lf 16577781943) (lf 1130531063107223622) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301653) (lf 12215148598) (lf 8560226100085774745656) (lf 31337759301653)) (node (lf 1564843) (lf 7895990184446622285868) (lf 1564843) (lf 1564843)) (node (lf 1013431976714764496) (lf 9298239994716249522262) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3482023) (lf 9076536749378697986056) (lf 3482023) (lf 3482023))) (node (node (lf 1400995) (lf 16912449603) (lf 1400995) (lf 1400995)) (node (lf 11953940561512599404548) (lf 7084369475098456277038) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 698140415144149006) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 8781532961585907662860) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 711652308504789016) (lf 7969930269934786052116) (lf 13221666949)) (node (lf 131403384938639) (lf 8855301930079440338968) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 9298167918430513791028) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194641) (lf 891803993939427366) (lf 7584194641) (lf 7584194641))) (node (node (lf 1155209) (lf 1008900885470511148) (lf 7674737337554715590692) (lf 1155209)) (node (lf 93696104730988573316399126) (lf 7527091324072197799966) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827027) (lf 9298239982621621616704) (lf 1827027) (lf 1827027)) (node (lf 135256306548920) (lf 1130538760359821392) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 12416393367) (lf 107215269249088) (lf 8560226106682844512324) (lf 12416393367)) (node (lf 8389107765) (lf 8264961094718503436332) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 747682759421771784) (lf 1990887) (lf 1990887)) (node (lf 3162391) (lf 9076734907762302648328) (lf 3162391) (lf 3162391))) (node (node (lf 100617059360903) (lf 1135039055815114819) (lf 100617059360903) (lf 100617059360903)) (node (lf 15637995717) (lf 918829986730311726) (lf 15637995717) (lf 15637995717)) (node (lf 68726792478797) (lf 1062934733740933134) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244369) (lf 7674512145478718750734) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134610055) (lf 1008895936929988632) (lf 9076536757075279380502) (lf 10134610055)) (node (lf 925761) (lf 117657945423896) (lf 925761) (lf 925761)) (node (lf 1728595) (lf 9298077847537477845046) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 891813891691561016) (lf 7986913395) (lf 7986913395))) (node (node (lf 3556974613) (lf 107214061289518) (lf 8781695104366632828964) (lf 3556974613)) (node (lf 9076626847213796245654) (lf 918821190637289502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1024093) (lf 9298167931624653324364) (lf 1024093) (lf 1024093)) (node (lf 1139548161054572732) (lf 1071986464089030764) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 4093812749) (lf 112163272900684) (lf 8707908152260916215888) (lf 4093812749)) (node (lf 4228309039) (lf 8855355984270085161004) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 1130534357481406472) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 7305577262904345001996) (lf 3522847) (lf 3522847))) (node (node (lf 7046750217) (lf 8855148807692109463576) (lf 7046750217) (lf 7046750217)) (node (lf 15638077577) (lf 139649654702126) (lf 15638077577) (lf 15638077577)) (node (lf 139104396091565) (lf 1130522263658627092) (lf 139104396091565) (lf 139104396091565)) (node (lf 3318163) (lf 9076536752677232869390) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 6051207677487115059220) (lf 1138823)) (node (lf 59926403964941) (lf 95667712540696) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 105565196386356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192090799) (lf 1071941933532561430) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11610988683) (lf 10940039198) (lf 8560226081394077073430) (lf 11610988683)) (node (lf 93091568025198314593337364) (lf 774706002561171486) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 9298239977124063477814) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086116386390102) (lf 1130531062973005892) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 100615985488007) (lf 13087703092) (lf 8781587019075087368230) (lf 100615985488007)) (node (lf 864792845495992472) (lf 9371909846634584522782) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14967038111) (lf 123159664394326) (lf 14967038111) (lf 14967038111)) (node (lf 7584096321) (lf 6789077433839769534472) (lf 7584096321) (lf 7584096321))) (node (node (lf 1843359) (lf 138551552344142) (lf 1843359) (lf 1843359)) (node (lf 106115624304824) (lf 9298239971626505338924) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986798631) (lf 936833944040112140) (lf 7986798631) (lf 7986798631)) (node (lf 3359035) (lf 7674593209172499939340) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 7674593213570546450452) (lf 2483134469)) (node (lf 1433647) (lf 7527091320773662916632) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 1135006070466002996) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211053) (lf 1130531060825522212) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671480971) (lf 878297596391964716) (lf 7674674287159932289060) (lf 10671480971)) (node (lf 9002857885867424759956) (lf 9371729702649489375262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272279) (lf 117660629778496) (lf 15101272279) (lf 15101272279)) (node (lf 16577896681) (lf 1130534361642156102) (lf 16577896681) (lf 16577896681))) (node (node (lf 48932092846103) (lf 963877534855512118) (lf 9076734934150581715000) (lf 48932092846103)) (node (lf 1466523) (lf 6715425585324827770924) (lf 1466523) (lf 1466523)) (node (lf 827427) (lf 9372026976508780085344) (lf 827427) (lf 827427)) (node (lf 3227913) (lf 7969741112153366380552) (lf 3227913) (lf 3227913))) (node (node (lf 88255274414894044026257412) (lf 17047249022) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026932878448541828) (lf 8264961095818015064110) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908967) (lf 747682759824424974) (lf 1908967) (lf 1908967)) (node (lf 3293511) (lf 8781541968785162420236) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 810737553325326360) (lf 8560262109091584475156) (lf 1543577607)) (node (lf 1071952929991475342) (lf 112160387203096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513271053890756686) (lf 9372080995515052818484) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 925777) (lf 972868789379727398) (lf 925777) (lf 925777))) (node (node (lf 114358739894408) (lf 1135014320024813612) (lf 8781541981979301953572) (lf 114358739894408)) (node (lf 105015777091735) (lf 8264961087021922041886) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728715) (lf 1008918473160114252) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 1130533263338471512) (lf 1024123) (lf 1024123))) (node (node (lf 10268876937) (lf 963875884313002048) (lf 8781695121958818873412) (lf 10268876937)) (node (lf 12953559221) (lf 7527136367765052981292) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 882790748243132424) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 6051171644292049518604) (lf 3424537) (lf 3424537))) (node (node (lf 1035927981531652258) (lf 1144046259834699888) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14027382921) (lf 8855355985369596788782) (lf 14027382921) (lf 14027382921)) (node (lf 68726792233005) (lf 1130537656418992142) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408215) (lf 7231799294908138962958) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355901063) (lf 1144003925751349272) (lf 7969741119849947774998) (lf 13355901063)) (node (lf 7717953587) (lf 139648178307096) (lf 7717953587) (lf 7717953587)) (node (lf 1089988771729391762) (lf 1008906378532208694) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 972878684984377400) (lf 16577880243) (lf 16577880243))) (node (node (lf 810731505810817156) (lf 963865988708352046) (lf 7231952430489609371686) (lf 810731505810817156)) (node (lf 35737953558581) (lf 9298077834343338311710) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553499295948) (lf 9372081008709192351820) (lf 138553499295948) (lf 138553499295948)) (node (lf 8523800687) (lf 1108015261108060268) (lf 8523800687) (lf 8523800687))) (node (node (lf 156136825651220) (lf 13691805772) (lf 9076870055333542608976) (lf 156136825651220)) (node (lf 8523341871) (lf 1008900880974069804) (lf 8523341871) (lf 8523341871)) (node (lf 15638241477) (lf 1130538755527983112) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 6789077436038792790028) (lf 3162407) (lf 3162407))) (node (node (lf 7046733833) (lf 6641602569237720039448) (lf 7046733833) (lf 7046733833)) (node (lf 1044949476048404616) (lf 9371909855430677545006) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 130307497500845) (lf 1130533258775068692) (lf 130307497500845) (lf 130307497500845)) (node (lf 3514795) (lf 7231952417295469838350) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 7969876223440722624526) (lf 155653)) (node (lf 1400875) (lf 94568200896536) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 9372026949020989390894) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368015970476) (lf 828747553654112278) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1122439) (lf 783715955963707422) (lf 7305739397988488773654) (lf 1122439)) (node (lf 16308953267) (lf 8855446045267516456984) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003847) (lf 123157516910646) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549875) (lf 1071957876786708536) (lf 16980549875) (lf 16980549875))) (node (node (lf 30238650343447) (lf 1080959575597277230) (lf 7674728331454972461094) (lf 30238650343447)) (node (lf 3825655833) (lf 1080950779504345118) (lf 3825655833) (lf 3825655833)) (node (lf 6510338079) (lf 17046683726) (lf 6510338079) (lf 6510338079)) (node (lf 1148555359906676926) (lf 6124958618387998687240) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1288063580368977934) (lf 1144026466477916236) (lf 9076870070726705397868) (lf 1288063580368977934)) (node (lf 17114341567) (lf 123156845821996) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 698140415009931276) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 7231862344203410636812) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3162487) (lf 7969669061156398088212) (lf 1335435)) (node (lf 95119232770189) (lf 9371729699350954491928) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 9371810779537410097204) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 828752501791981604) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13758734477) (lf 963877533244899358) (lf 9076843001849941131286) (lf 13758734477)) (node (lf 99517816152213) (lf 9297933719155262193694) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 7896125303430559924288) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783987) (lf 1130537660042870852) (lf 17114783987) (lf 17114783987))) (node (node (lf 7895918115861830975622) (lf 1135006073083625524) (lf 7305793459875714990136) (lf 7895918115861830975622)) (node (lf 11585104751533025017898) (lf 9372026940224896368670) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510288977) (lf 138553498501216) (lf 6510288977) (lf 6510288977)) (node (lf 3195139) (lf 6125057697579801018376) (lf 3195139) (lf 3195139))) (node (node (lf 123158188507288) (lf 14362894422) (lf 123158188507288) (lf 123158188507288)) (node (lf 1614019) (lf 810743595673223214) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1130531059214909452) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 7305739392490930634764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 8560117993903508357140) (lf 10000343173)) (node (lf 7449468943) (lf 9297978751853001097240) (lf 7449468943) (lf 7449468943)) (node (lf 100949364644900102929465414) (lf 138550545711156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 925807) (lf 1107975678689460260) (lf 925807) (lf 925807))) (node (node (lf 96217938911367) (lf 918841537910636588) (lf 9076626836764408348708) (lf 96217938911367)) (node (lf 31339772698647) (lf 98966650126366) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777817) (lf 8265105220901695832128) (lf 1777817) (lf 1777817)) (node (lf 16577667257) (lf 1044949473161969744) (lf 16577667257) (lf 16577667257))) (node (node (lf 10330428896601853558792) (lf 1135014320695902262) (lf 8781695115361749106744) (lf 10330428896601853558792)) (node (lf 9224227824150015983770) (lf 8264952087519248678956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 1130480481410842632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 8560117987306438590472) (lf 3244301) (lf 3244301))) (node (node (lf 1026919682631049378) (lf 1144031966183538774) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736550504384708614) (lf 864786791201767470) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 1130511268139532302) (lf 1925227) (lf 1925227)) (node (lf 3539277) (lf 8560262104693537964044) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4764852231) (lf 83568118751256) (lf 6789140491931134230550) (lf 4764852231)) (node (lf 7583686701) (lf 9371864807339775852568) (lf 7583686701) (lf 7583686701)) (node (lf 132506252353741) (lf 8265006136212335362102) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 1130533259983028262) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 819750794189783086) (lf 8781587017975575740452) (lf 12013707411)) (node (lf 135801968418983) (lf 864777995108745246) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956932425629850) (lf 131955086458956) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 1130533264412213352) (lf 2056427) (lf 2056427))) (node (node (lf 12416393353) (lf 1080969471201927232) (lf 9076734941847163109446) (lf 12416393353)) (node (lf 16980091053) (lf 8855301941074556616748) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 1130517864806744072) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 7674485122781442850828) (lf 3490077) (lf 3490077))) (node (node (lf 2617548809) (lf 6715326495137909162008) (lf 2617548809) (lf 2617548809)) (node (lf 15638077637) (lf 1080959575597367342) (lf 15638077637) (lf 15638077637)) (node (lf 139104127639757) (lf 828747553519894548) (lf 139104127639757) (lf 139104127639757)) (node (lf 3277145) (lf 7231862345302922264590) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3178861) (lf 9076680867865308987406) (lf 155659)) (node (lf 15772000427) (lf 9297933715856727310360) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 819754093462863924) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 891797948437413910) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1253513) (lf 878300893987373086) (lf 8707691947592964833302) (lf 1253513)) (node (lf 31339638579221) (lf 9372026936926361485336) (lf 31339638579221) (lf 31339638579221)) (node (lf 103366625961301253300994070) (lf 8265105215404137693238) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549813) (lf 891820488761327684) (lf 16980549813) (lf 16980549813))) (node (node (lf 47832447049751) (lf 819754099167117364) (lf 8781532975879558823974) (lf 47832447049751)) (node (lf 106115288719541) (lf 123155906297886) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523604047) (lf 1144031961552699470) (lf 8523604047) (lf 8523604047)) (node (lf 8523849793) (lf 6124985639985762959368) (lf 8523849793) (lf 8523849793))) (node (node (lf 10551960982613777367054) (lf 117658683621454) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819226783) (lf 8265105209906579554348) (lf 12819226783) (lf 12819226783)) (node (lf 7449944167) (lf 1130494775330652172) (lf 7449944167) (lf 7449944167)) (node (lf 3309873) (lf 8560027917512914272268) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3309943) (lf 7231862348601457147924) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 810731501045317656) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 8855355988668131672116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144046262788374702) (lf 891802896575283236) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 43432789794827) (lf 1134996726899245086) (lf 7305658340891777351716) (lf 43432789794827)) (node (lf 134702591025317) (lf 7527055295275178770462) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 9371864829330008408128) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 1130522267014070342) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026205551422750854) (lf 878307492667850806) (lf 8781532985775163473976) (lf 7896026205551422750854)) (node (lf 1548443) (lf 7527055302971760164908) (lf 1548443) (lf 1548443)) (node (lf 15101305049) (lf 139654889193596) (lf 15101305049) (lf 15101305049)) (node (lf 3318163) (lf 7969732104954111623176) (lf 3318163) (lf 3318163))) (node (node (lf 417827) (lf 16107044931) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 8855247898978539700270) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 1130534357749841932) (lf 16577781959) (lf 16577781959)) (node (lf 3260741) (lf 7305793435686459179020) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074117765) (lf 3178881) (lf 7305793440084505690132) (lf 11074117765)) (node (lf 131403384971431) (lf 105563317338136) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 9298122882434240004148) (lf 1712209) (lf 1712209)) (node (lf 7584194665) (lf 882796796832153638) (lf 7584194665) (lf 7584194665))) (node (node (lf 1171593) (lf 11543273516) (lf 8560172045895129923620) (lf 1171593)) (node (lf 93696104730989123407855638) (lf 9297969747952281223198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 8855446067257749012544) (lf 1810635) (lf 1810635)) (node (lf 15638143161) (lf 1071971070926241872) (lf 15638143161) (lf 15638143161))) (node (node (lf 10268893333) (lf 918841539252813888) (lf 9002902928456405270596) (lf 10268893333)) (node (lf 8389140541) (lf 7084369473998944649260) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 698140414741495816) (lf 1876163) (lf 1876163)) (node (lf 3260687) (lf 7969930263337716285448) (lf 3260687) (lf 3260687))) (node (node (lf 1368103) (lf 1135030259721961539) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 8855301942174068244526) (lf 15503777927) (lf 15503777927)) (node (lf 16040943819) (lf 1130517865209397262) (lf 16040943819) (lf 16040943819)) (node (lf 3539279) (lf 6051198666989325418510) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10134560903) (lf 13087473688) (lf 7969732112650693017622) (lf 10134560903)) (node (lf 532525) (lf 1080947480969461784) (lf 532525) (lf 532525)) (node (lf 1843409) (lf 112162400469046) (lf 1843409) (lf 1843409)) (node (lf 132507124957392) (lf 1130538757541249062) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7748434236364146507923) (lf 878307492130979886) (lf 8781623046772594769956) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 8855301933377975222302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794717) (lf 9298122895628379537484) (lf 794717) (lf 794717)) (node (lf 139104664527069) (lf 1130537662458789992) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1302683) (lf 1144019869408149568) (lf 8560262142076933308496) (lf 1302683)) (node (lf 4362592303) (lf 112161729380396) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 1062934733338279944) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 6051198665889813790732) (lf 3440927) (lf 3440927))) (node (node (lf 860199) (lf 86871619387416) (lf 860199) (lf 860199)) (node (lf 15637979273) (lf 123156980039726) (lf 15637979273) (lf 15637979273)) (node (lf 132507057823949) (lf 891797948303196180) (lf 132507057823949) (lf 132507057823949)) (node (lf 3391835) (lf 8560027918612425900046) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 8781587005880947834894) (lf 1204357)) (node (lf 3020251173) (lf 7084333434206809341976) (lf 3020251173) (lf 3020251173)) (node (lf 59928551661581) (lf 9297978767246163886132) (lf 59928551661581) (lf 59928551661581)) (node (lf 110621361578709332567834670) (lf 1044920335768289302) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3020005387) (lf 864777994370547742) (lf 7674737329858134196246) (lf 3020005387)) (node (lf 64324987297813) (lf 6715389548831227346974) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 8855446061760190873654) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 1130517868833275972) (lf 2023543) (lf 2023543))) (node (node (lf 118209782161559) (lf 107214463942708) (lf 8560181054193896308774) (lf 118209782161559)) (node (lf 12953526453) (lf 8265105202209998159902) (lf 12953526453) (lf 12953526453)) (node (lf 17114603743) (lf 1135039055815114830) (lf 17114603743) (lf 17114603743)) (node (lf 8389533793) (lf 8781316786604770230280) (lf 8389533793) (lf 8389533793))) (node (node (lf 1302681) (lf 131948912164931) (lf 1302681) (lf 1302681)) (node (lf 532537) (lf 8855446056262632734764) (lf 532537) (lf 532537)) (node (lf 7986864231) (lf 1130511268005314572) (lf 7986864231) (lf 7986864231)) (node (lf 3359031) (lf 6789149493632830849036) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 8560027921910960783380) (lf 2483101701)) (node (lf 1062952877763674252) (lf 9297969744653746339864) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854107422429315212) (lf 963869282075787316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 1130517866685792292) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9961593105863866925062) (lf 1144021518340046878) (lf 8781397866791225835556) (lf 9961593105863866925062)) (node (lf 134702322458773) (lf 8264925058224903012382) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549291054346977304) (lf 1080969471202017344) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16577650871) (lf 1062958374113345606) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346069) (lf 12214362166) (lf 8707800052675719594040) (lf 48929945346069)) (node (lf 1564827) (lf 8264925065921484406828) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 9372026971011221946454) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 6789149491433807593480) (lf 3514795) (lf 3514795))) (node (node (lf 1466531) (lf 16913031292) (lf 1466531) (lf 1466531)) (node (lf 1459221259480481796) (lf 819750794927980590) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621357445551800420) (lf 1130485979371716622) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3211591) (lf 7674737324360576057356) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 774708756306296856) (lf 8560226080294565445652) (lf 13221798021)) (node (lf 131404458745999) (lf 9298023787849274884120) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192781) (lf 9371954894725486215220) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584161873) (lf 1130512369261789222) (lf 7584161873) (lf 7584161873))) (node (node (lf 14026907785) (lf 1080958479508570156) (lf 7969885242734605287460) (lf 14026907785)) (node (lf 101717107957927) (lf 819741998834958366) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827019) (lf 9372026958916594040896) (lf 1827019) (lf 1827019)) (node (lf 1108019664322756792) (lf 1044953871208480856) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14563877015) (lf 12886237248) (lf 8781587035567761784900) (lf 14563877015)) (node (lf 499757) (lf 8855256905078282829868) (lf 499757) (lf 499757)) (node (lf 1892547) (lf 1130494775062216712) (lf 1892547) (lf 1892547)) (node (lf 3277079) (lf 8560262102494514708488) (lf 3277079) (lf 3277079))) (node (node (lf 127005875364007) (lf 1135039060579942512) (lf 127005875364007) (lf 127005875364007)) (node (lf 13356277897) (lf 112161863598126) (lf 13356277897) (lf 13356277897)) (node (lf 68727060930637) (lf 1130533258372415502) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260753) (lf 6051207674188580175886) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11208351879) (lf 1080947480969371672) (lf 6789149499130388987926) (lf 11208351879)) (node (lf 1369155863667130412) (lf 123155503644696) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 16309215443) (lf 9371864823832450269238) (lf 16309215443) (lf 16309215443)) (node (lf 7852679251) (lf 1130512370469748792) (lf 7852679251) (lf 7852679251))) (node (node (lf 810731505810817156) (lf 11678277678) (lf 9076843009546522525732) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 7896125284738862252062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 9371954907919625748556) (lf 15101305037) (lf 15101305037)) (node (lf 1139548160517701820) (lf 1130534364192292972) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 6241296397) (lf 13690830883) (lf 9003056057440805912656) (lf 6241296397)) (node (lf 4228309023) (lf 9371864818334892130348) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 1098963530357309448) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 7674512144379207122956) (lf 3178789) (lf 3178789))) (node (node (lf 466981) (lf 9297870665461944008728) (lf 466981) (lf 466981)) (node (lf 15638143113) (lf 8265105211006091182126) (lf 15638143113) (lf 15638143113)) (node (lf 132507057627309) (lf 1044920335634071572) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375457) (lf 7674593210272011567118) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 6124994653782087483412) (lf 1204359)) (node (lf 3020201997) (lf 7895990173451506008088) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939107644646129676) (lf 7896071253637961613364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203907735783) (lf 1130534358420930582) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13758472331) (lf 10603749406) (lf 8707800033984021921814) (lf 13758472331)) (node (lf 93091568025198314593222676) (lf 94568603549726) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976533143) (lf 9372026953419035902006) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798732086116386258998) (lf 1062957274601717828) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118208171532423) (lf 963869282075697204) (lf 9076734924254977064998) (lf 118208171532423)) (node (lf 499763) (lf 8855446048566051340318) (lf 499763) (lf 499763)) (node (lf 17114587295) (lf 131955757547606) (lf 17114587295) (lf 17114587295)) (node (lf 1729451534465237056) (lf 7305586267904576503816) (lf 1729451534465237056) (lf 1729451534465237056))) (node (node (lf 1581209) (lf 139646433083459) (lf 1581209) (lf 1581209)) (node (lf 565315) (lf 9372026947921477763116) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1130517865075179532) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 7969741114352389636108) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 8560036929110215540756) (lf 4630618117)) (node (lf 3154468903) (lf 819738700300075032) (lf 3154468903) (lf 3154468903)) (node (lf 61028331806735) (lf 1144013269854961716) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584211049) (lf 1062939682415673380) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745222795) (lf 810742501865848876) (lf 7969822192339821985828) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 6715425577628246376478) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777879) (lf 123158187999296) (lf 1777879) (lf 1777879)) (node (lf 16577896665) (lf 1098987171132375110) (lf 16577896665) (lf 16577896665))) (node (node (lf 31337759285257) (lf 1008906383028650038) (lf 8560262128882793775160) (lf 31337759285257)) (node (lf 2056371) (lf 7084360466799689891884) (lf 2056371) (lf 2056371)) (node (lf 942183) (lf 9372081019704308629600) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 8560036922513145774088) (lf 3260681) (lf 3260681))) (node (node (lf 99517413499013) (lf 1080981571400237142) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 8855256906177794457646) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 1130494775464869902) (lf 16175145189) (lf 16175145189)) (node (lf 3342663) (lf 7969930265536739541004) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 819744752580083736) (lf 8707836061681529323540) (lf 2617319431)) (node (lf 1071961176664260750) (lf 7896125281440327368728) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513271053890756684) (lf 7527136373262611120182) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192107241) (lf 1130522264866586662) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 1144008874291871788) (lf 9076689887159191650340) (lf 1204243)) (node (lf 101717107859607) (lf 8855256897381701435422) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 1080976068271784012) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 1130534362850115672) (lf 1040507) (lf 1040507))) (node (node (lf 12416393365) (lf 963875879145463872) (lf 9076861041537218084932) (lf 12416393365)) (node (lf 12953559213) (lf 864785691690139692) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 1130511267736879112) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 6124958620587021942796) (lf 3375389) (lf 3375389))) (node (node (lf 1035923583015338118) (lf 1144052854756982908) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143175) (lf 9298077843139431333934) (lf 15638143175) (lf 15638143175)) (node (lf 110016382146554406048989228) (lf 1130538755930636302) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424599) (lf 7674521152677973508110) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 1144021517937393688) (lf 8560036930209727168534) (lf 13356032135)) (node (lf 12282405043) (lf 8265105198911463276568) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1080963973643878454) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 1130522266074546232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 98966248267908) (lf 963877534318641198) (lf 7305739406784581795878) (lf 98966248267908)) (node (lf 3825655861) (lf 9371864810638310735902) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 14362001486) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 1130538762238869612) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 156136825651212) (lf 1080976071694614604) (lf 9076843038133824847960) (lf 156136825651212)) (node (lf 8523341855) (lf 1080958476085739564) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 698136016963354636) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 7305586270103599759372) (lf 3211559) (lf 3211559))) (node (node (lf 466953) (lf 6715389545532692463640) (lf 466953) (lf 466953)) (node (lf 1044953874094915720) (lf 8855446057362144362542) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 139104127393965) (lf 1071941933398343700) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162467) (lf 7674674275065304383502) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 286725) (lf 3228009) (lf 8560172033800502018062) (lf 286725)) (node (lf 3154485291) (lf 7895981166252251250712) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 9372080992216517935150) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 1130504671606538262) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268778631) (lf 783713201077731358) (lf 7674674279463350894614) (lf 10268778631)) (node (lf 16308920467) (lf 9298167903037351002136) (lf 16308920467) (lf 16308920467)) (node (lf 47834326425623) (lf 131953610063926) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662517) (lf 1130534360702631992) (lf 16443662517) (lf 16443662517))) (node (node (lf 47830836387863) (lf 1135002774548742190) (lf 7969876236634862157862) (lf 47830836387863)) (node (lf 35737953542169) (lf 1134993975838097438) (lf 35737953542169) (lf 35737953542169)) (node (lf 6376054863) (lf 1008923970718318670) (lf 6376054863) (lf 6376054863)) (node (lf 9408965512754617893054) (lf 8559928836122088685576) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1288081172555022350) (lf 1144026468625399884) (lf 9076897092324469669996) (lf 1288081172555022350)) (node (lf 12819292335) (lf 131952938975276) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 738675560435449868) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 7305649320498383061004) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3211639) (lf 8559964871516177481748) (lf 1597579)) (node (lf 130303739125925) (lf 6715425574329711493144) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 112162266251316) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144046262788374758) (lf 1130504672546062372) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112711552835717) (lf 1008895937332641822) (lf 9076861016248450646038) (lf 112711552835717)) (node (lf 103916265447589) (lf 9371720695450234617886) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 8265060184905422045248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880279) (lf 1130538759554515012) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026205551489900690) (lf 1135014320561684532) (lf 7674728341350577111096) (lf 7896026205551489900690)) (node (lf 1564861) (lf 9372080983420424912926) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517712) (lf 139653010145376) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3219847) (lf 6789140484234552836104) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 15033172035) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 98967723868206) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 1062934733606715404) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 7674674273965792755724) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 8707691946493453205524) (lf 11074084997)) (node (lf 25841409253391) (lf 9371765728147973521432) (lf 25841409253391) (lf 25841409253391)) (node (lf 100948774286038799349235726) (lf 139650057355316) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211025) (lf 1130538757407031332) (lf 7584211025) (lf 7584211025))) (node (node (lf 783713206178758790) (lf 94568939372588) (lf 7305793448880598712356) (lf 783713206178758790)) (node (lf 65424633159703) (lf 7896017198347805163550) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844770111562) (lf 8855401031261475225664) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16443580633) (lf 1130531063778312272) (lf 16443580633) (lf 16443580633))) (node (node (lf 10330573028832560988180) (lf 1144014371850010678) (lf 9076861034940148318264) (lf 10330573028832560988180)) (node (lf 1548349) (lf 8855247897879028072492) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 698136016694919176) (lf 1892581) (lf 1892581)) (node (lf 3162383) (lf 8707691939896383438856) (lf 3162383) (lf 3162383))) (node (node (lf 1026915284114751620) (lf 1080987066810892384) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768159698950) (lf 105564793733166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 891797947900542990) (lf 7449976939) (lf 7449976939)) (node (lf 3359055) (lf 8707908114877520871436) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764917767) (lf 107212584894488) (lf 7231862349700968775702) (lf 4764917767)) (node (lf 532527) (lf 10201186328) (lf 532527) (lf 532527)) (node (lf 15101206733) (lf 8855301946572114755638) (lf 15101206733) (lf 15101206733)) (node (lf 132507124990184) (lf 1071947981182058534) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161191059) (lf 878301994572759086) (lf 9002947946860493013028) (lf 14161191059)) (node (lf 135801968418967) (lf 105563719991326) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 138552156323916) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 1071984265065775208) (lf 2072701) (lf 2072701))) (node (node (lf 14564139161) (lf 1080971125838446656) (lf 8560262136579375169606) (lf 14564139161)) (node (lf 1135012671898681516) (lf 9298023798844391161900) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7852597349) (lf 972862740790706184) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 7969633027961332547596) (lf 3522845) (lf 3522845))) (node (node (lf 7046750245) (lf 7084261376612771282968) (lf 7046750245) (lf 7046750245)) (node (lf 14027366537) (lf 1135002771931119662) (lf 14027366537) (lf 14027366537)) (node (lf 139104127639725) (lf 828743703551475732) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293529) (lf 7305649321597894688782) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 7674737325460087685134) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 9371720692151699734552) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 100067638165556) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574767) (lf 1130512368188047382) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1006739467) (lf 819741998096760862) (lf 8781478923887937257494) (lf 1006739467)) (node (lf 64324987412517) (lf 9372080980121890029592) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151126) (lf 8855401025763917086774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 891820486613844036) (lf 16443547829) (lf 16443547829))) (node (node (lf 84023517438318590189256710) (lf 878301994975412276) (lf 9002893904764476096550) (lf 84023517438318590189256710)) (node (lf 12416639157) (lf 131951999451166) (lf 12416639157) (lf 12416639157)) (node (lf 6375989279) (lf 1080987063388209230) (lf 6375989279) (lf 6375989279)) (node (lf 8523751521) (lf 6789068426640514777096) (lf 8523751521) (lf 8523751521))) (node (node (lf 14966579351) (lf 117653516173379) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 8855401020266358947884) (lf 17114325167) (lf 17114325167)) (node (lf 7986815079) (lf 828747552983023628) (lf 7986815079) (lf 7986815079)) (node (lf 3375413) (lf 8781388846397831544844) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3342711) (lf 7305649324896429572116) (lf 1089541)) (node (lf 846771849111306380) (lf 98966247473176) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8117504253868195217548) (lf 9298077846437966217268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788341934) (lf 891802894427799588) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 43433863667727) (lf 1134993975838007326) (lf 7674593222366639472676) (lf 43433863667727)) (node (lf 134702591025301) (lf 783713201815928862) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348761) (lf 12885540928) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783927) (lf 1044943975603830854) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 100066497511478) (lf 7674737348549831868472) (lf 1253401)) (node (lf 2056381) (lf 783720898397323308) (lf 2056381) (lf 2056381)) (node (lf 15101305041) (lf 8855446079352376918102) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 8560027915313891016712) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 16107724912) (lf 1351843) (lf 1351843)) (node (lf 1459221259950268482) (lf 9297969756748374245422) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16577781927) (lf 1130537656284774412) (lf 16577781927) (lf 16577781927)) (node (lf 3293509) (lf 7674728317161321299980) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 3277185) (lf 7674728321559367811092) (lf 13221601413)) (node (lf 131403384971407) (lf 7896071238244798824472) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412365) (lf 9371909858729212428340) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194641) (lf 1130511269750145062) (lf 7584194641) (lf 7584194641))) (node (node (lf 14026924169) (lf 13087637548) (lf 8781532974780047196196) (lf 14026924169)) (node (lf 93696104703966975552176150) (lf 9371756724247253647390) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056413) (lf 9298167925027583557696) (lf 2056413) (lf 2056413)) (node (lf 135256306680024) (lf 1130534362313244752) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 84122774184073) (lf 105564055650368) (lf 9076689904751377694788) (lf 84122774184073)) (node (lf 4094074925) (lf 100067101294636) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 738675560167014408) (lf 1876131) (lf 1876131)) (node (lf 3293455) (lf 8560226073697495678984) (lf 3293455) (lf 3293455))) (node (node (lf 3691372583) (lf 1144037461594194016) (lf 3691372583) (lf 3691372583)) (node (lf 1035945575395639430) (lf 9298023799943902789678) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 1044920335231418382) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178833) (lf 6789068429939049660430) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208302727) (lf 963853888912646168) (lf 8560027923010472411158) (lf 11208302727)) (node (lf 925741) (lf 1134990677303214104) (lf 925741) (lf 925741)) (node (lf 1974481) (lf 7896125297933001785398) (lf 1974481) (lf 1974481)) (node (lf 132506990739664) (lf 882806692436803640) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1220629) (lf 918829992434565166) (lf 9076770951952484466724) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9298023791147809767454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369933) (lf 9371909871923351961676) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054703836) (lf 1108013062084804712) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269907) (lf 1144021520621748288) (lf 8707836094666878156880) (lf 1269907)) (node (lf 4362592287) (lf 7896125292435443646508) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 1130533257969762312) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 6124985642184786214924) (lf 3473695) (lf 3473695))) (node (node (lf 3825524745) (lf 7895918115857467949080) (lf 3825524745) (lf 3825524745)) (node (lf 15638143185) (lf 131953073193006) (lf 15638143185) (lf 15638143185)) (node (lf 132507057823917) (lf 1130512368053829652) (lf 132507057823917) (lf 132507057823917)) (node (lf 3473755) (lf 8781388847497343172622) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 9076734911060837531662) (lf 1335429)) (node (lf 3020251149) (lf 7527055291976643887128) (lf 3020251149) (lf 3020251149)) (node (lf 100344827939109294114947140) (lf 9371765743541136310324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110620845065368920025317422) (lf 1130531059885998102) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5167751181) (lf 878307491057238046) (lf 8560181045397803286550) (lf 5167751181)) (node (lf 93089501971846011145191444) (lf 7084324430306089467934) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441649815) (lf 9298167919530025418806) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975260759) (lf 1130522266879852612) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100615985488019) (lf 12080930868) (lf 7969930279830390702118) (lf 100615985488019)) (node (lf 12416622745) (lf 8855401012569777553438) (lf 12416622745) (lf 12416622745)) (node (lf 15101321375) (lf 1144046255204073550) (lf 15101321375) (lf 15101321375)) (node (lf 8389533761) (lf 6051207670890045292552) (lf 8389533761) (lf 8389533761))) (node (node (lf 12953313433) (lf 131954482479182) (lf 12953313433) (lf 12953313433)) (node (lf 12953575609) (lf 9298167914032467279916) (lf 12953575609) (lf 12953575609)) (node (lf 7449927751) (lf 891797947766325260) (lf 7449927751) (lf 7449927751)) (node (lf 3408183) (lf 7231871351402665394188) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 6789149498030877360148) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 9371756720948718764056) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 1008905279020580916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211053) (lf 972867689868099620) (lf 7584211053) (lf 7584211053))) (node (node (lf 9961593105864873598986) (lf 783720896249823267) (lf 7231952429390097743908) (lf 9961593105864873598986)) (node (lf 6936804533563976614036) (lf 8855220868584682405918) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 189122443157528) (lf 1135012667535769664) (lf 189122443157528) (lf 189122443157528)) (node (lf 140204310192311) (lf 1130533262130511942) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31337759301641) (lf 13087719478) (lf 8781587028970692018232) (lf 31337759301641)) (node (lf 2056383) (lf 8855220876281263800364) (lf 2056383) (lf 2056383)) (node (lf 876645) (lf 9372081014206750490710) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 7231871349203642138632) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 17046986878) (lf 1351717) (lf 1351717)) (node (lf 15369609413) (lf 100067235512366) (lf 15369609413) (lf 15369609413)) (node (lf 16175145191) (lf 738675560569667598) (lf 16175145191) (lf 16175145191)) (node (lf 3227975) (lf 7969885229540465754124) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 774702703288090648) (lf 8707800032884510294036) (lf 1105927)) (node (lf 855780147877691534) (lf 9371810764144247308312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271052884099148) (lf 9298239976024551850036) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 925801) (lf 936839992360697894) (lf 925801) (lf 925801))) (node (node (lf 1712269) (lf 1080971124496269356) (lf 8560181053094384680996) (lf 1712269)) (node (lf 101717107957911) (lf 100066161770526) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056415) (lf 9372081002112122585152) (lf 2056415) (lf 2056415)) (node (lf 135255501242552) (lf 1130531064315183192) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 101715094462601) (lf 12885450816) (lf 8781623064364780814404) (lf 101715094462601)) (node (lf 8389107757) (lf 9297978762848117375020) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 828747552714588168) (lf 1892515) (lf 1892515)) (node (lf 3326231) (lf 8781623031379431981064) (lf 3326231) (lf 3326231))) (node (node (lf 127005338427527) (lf 1144046255204073507) (lf 127005338427527) (lf 127005338427527)) (node (lf 14564335815) (lf 7896125293534955274286) (lf 14564335815) (lf 14564335815)) (node (lf 68727060930605) (lf 1071941932995690510) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342673) (lf 6124994650483552600078) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355835527) (lf 1134996726496591896) (lf 7231871356900223533078) (lf 13355835527)) (node (lf 1466419) (lf 131951596797976) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 12214452278) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 936849887965347896) (lf 16577896691) (lf 16577896691))) (node (node (lf 83572884127876) (lf 11677491246) (lf 9076861023945032040484) (lf 83572884127876)) (node (lf 9076653868811560468630) (lf 8265060166213724373022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 9298239989218691383372) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 1099008061853302892) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 156134677839884) (lf 13691543628) (lf 9076843033735778336848) (lf 156134677839884)) (node (lf 8523341879) (lf 11543363628) (lf 8523341879) (lf 8523341879)) (node (lf 15906709733) (lf 1130537656016338952) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 6051207673089068548108) (lf 3309861) (lf 3309861))) (node (node (lf 303113) (lf 9371657641756916432920) (lf 303113) (lf 303113)) (node (lf 1044953874766020804) (lf 8855401021365870575662) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 139104127590605) (lf 1130531059751780372) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408225) (lf 8560036925811680657422) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 6789077440436839301140) (lf 1335431)) (node (lf 7315234853) (lf 8264925054926368129048) (lf 7315234853) (lf 7315234853)) (node (lf 130305886871749) (lf 8265006135112823734324) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192058031) (lf 1130537656955863062) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552835723) (lf 13087522846) (lf 8781587010278994346006) (lf 112711552835723)) (node (lf 101716973740197) (lf 7895981169550786134046) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 9372080996614564446262) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798700558169410289718) (lf 1130533261996294212) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782210711) (lf 963877534721294388) (lf 8560262118987189125158) (lf 118209782210711)) (node (lf 516147) (lf 9298167906335885885470) (lf 516147) (lf 516147)) (node (lf 1144037465621446814) (lf 138552827412566) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1729450434148171840) (lf 7674521149379438624776) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 1843353) (lf 139651063988302) (lf 1843353) (lf 1843353)) (node (lf 581699) (lf 9372080991117006307372) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 972862741059141644) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 8560036924712169029644) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 7305739396888977145876) (lf 4630683653)) (node (lf 3154468879) (lf 100065759117336) (lf 3154468879) (lf 3154468879)) (node (lf 43435743043599) (lf 117659824472116) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856913489) (lf 1130533259848810532) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745222791) (lf 864785697394393132) (lf 8560118002699601379364) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 7084360459103108497438) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 131954281152576) (lf 14564384921) (lf 14564384921)) (node (lf 16577896633) (lf 1130537660177088582) (lf 16577896633) (lf 16577896633))) (node (node (lf 48929945329673) (lf 1080963973643681827) (lf 8707836081472738623544) (lf 48929945329673)) (node (lf 1400987) (lf 810742496161595436) (lf 1400987) (lf 1400987)) (node (lf 843811) (lf 9372081028500401651824) (lf 843811) (lf 843811)) (node (lf 3326217) (lf 7231952413996934955016) (lf 3326217) (lf 3326217))) (node (node (lf 125906229502117) (lf 1135024764781297750) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504854511682) (lf 9297978763947629002798) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145189) (lf 828747553117241358) (lf 16175145189) (lf 16175145189)) (node (lf 3375437) (lf 8560226075896518934540) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4764803079) (lf 864780748853870616) (lf 8781623037976501747732) (lf 4764803079)) (node (lf 1071961176664227982) (lf 8265060162915189489688) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206733) (lf 864791189248278582) (lf 15101206733) (lf 15101206733)) (node (lf 132507192107217) (lf 1044926383417786406) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1543675923) (lf 1144021519279570988) (lf 7969930278730879074340) (lf 1543675923)) (node (lf 135802102669479) (lf 9297978755151535980574) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 1144026463994495052) (lf 1728667) (lf 1728667)) (node (lf 2072827) (lf 1130537661385048152) (lf 2072827) (lf 2072827))) (node (node (lf 14563877013) (lf 963877535526600768) (lf 7969930297422576746566) (lf 14563877013)) (node (lf 16980123837) (lf 105564659515436) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 891797947497889800) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 6789041407241773760524) (lf 3391773) (lf 3391773))) (node (node (lf 1035927981061849222) (lf 1144052856904466556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564253833) (lf 11677581358) (lf 14564253833) (lf 14564253833)) (node (lf 139104396091627) (lf 738675560972320788) (lf 139104396091627) (lf 139104396091627)) (node (lf 3539287) (lf 8781325797102559870990) (lf 3539287) (lf 3539287)))) (node (node (node (lf 7305658333200028598407) (lf 774708756708950046) (lf 8781397859094644441110) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 8855401009271242670104) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 1135007169977630774) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 1044936279022436408) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 1008901980485435427) (lf 7674674288259443916838) (lf 1237015)) (node (lf 31339772813337) (lf 10603839518) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338135) (lf 15033172046) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443678942) (lf 1099009161364930670) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1279072875734794252) (lf 1080976068271767619) (lf 9076861052532334362712) (lf 1279072875734794252)) (node (lf 12953575607) (lf 1135001672419491884) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 1130481581190922252) (lf 16443613413) (lf 16443613413)) (node (lf 3227943) (lf 7674521151578461880332) (lf 3227943) (lf 3227943))) (node (node (lf 860217) (lf 7084324427007554584600) (lf 860217) (lf 860217)) (node (lf 1044953874766020744) (lf 9298167915131978907694) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 9298240007368016167116) (lf 1130534358286712852) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3195235) (lf 8560117990604973473806) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90119) (lf 3260777) (lf 8707745986390446866446) (lf 90119)) (node (lf 11745468587) (lf 8264916047727113371672) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 7084369478396991160372) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007367613317292) (lf 882790749182656534) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268778629) (lf 878297595452440606) (lf 7969822184643240591382) (lf 10268778629)) (node (lf 8929043885775664726162) (lf 9371954879332323426328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 138550679928886) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 1130537659237564472) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832447000599) (lf 1135002771931029550) (lf 8560172046994641551398) (lf 47832447000599)) (node (lf 3825639449) (lf 1144001175227056158) (lf 3825639449) (lf 3825639449)) (node (lf 8523604055) (lf 1080981565829988430) (lf 8523604055) (lf 8523604055)) (node (lf 8523849841) (lf 5534689829625983565832) (lf 8523849841) (lf 8523849841))) (node (node (lf 1288081174635470870) (lf 639043) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12819292319) (lf 138550008840236) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 1130493675819008012) (lf 15369543845) (lf 15369543845)) (node (lf 3211569) (lf 7674584201973245181964) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3252619) (lf 6125057704176870785044) (lf 1335443)) (node (lf 103915460010125) (lf 7084360455804573614104) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 7896125296833490157620) (lf 121509793800333) (lf 121509793800333)) (node (lf 9372026984762366017710) (lf 882795697320525860) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 918828891447050372) (lf 1080950779504255006) (lf 6789149506826970382372) (lf 918828891447050372)) (node (lf 103916265447573) (lf 6715398556030482104350) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 8855355995265201438784) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 936857584546742342) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026202252887867526) (lf 1144013272338382900) (lf 8560172056890246201400) (lf 7896026202252887867526)) (node (lf 1548467) (lf 6715398563727063498796) (lf 1548467) (lf 1548467)) (node (lf 15101321433) (lf 138554572243056) (lf 15101321433) (lf 15101321433)) (node (lf 3260675) (lf 7305649318299359805448) (lf 3260675) (lf 3260675))) (node (node (lf 319523) (lf 15033983072) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 7896017207143898185774) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 1130533258238197772) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 8560117989505461846028) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 8781478922788425629716) (lf 13221568645)) (node (lf 61026049810471) (lf 7527136356769936703512) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 8265105214304626065460) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194665) (lf 828753601303609382) (lf 7584194665) (lf 7584194665))) (node (node (lf 9597722761) (lf 107213927071788) (lf 7674728330355460833316) (lf 9597722761)) (node (lf 93694038668630720082395158) (lf 8264952079822667284510) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 9298122889031309770816) (lf 1827037) (lf 1827037)) (node (lf 16443580601) (lf 1062963871671484496) (lf 16443580601) (lf 16443580601))) (node (node (lf 10330573028832560988168) (lf 1144021519950659638) (lf 7674737355146901635140) (lf 10330573028832560988168)) (node (lf 4362575925) (lf 9297969755648862617644) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 1130481580922486792) (lf 1925349) (lf 1925349)) (node (lf 3211535) (lf 8781478916191355863048) (lf 3211535) (lf 3211535))) (node (node (lf 1026919682161262724) (lf 1080987068958376032) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503909063) (lf 7896071250339426730030) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 1130512367651176462) (lf 16040960235) (lf 16040960235)) (node (lf 3408207) (lf 8781695091172493295628) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4765048839) (lf 10939990040) (lf 7305649325995941199894) (lf 4765048839)) (node (lf 925743) (lf 963853888912998424) (lf 925743) (lf 925743)) (node (lf 16174948557) (lf 9298023804341949300790) (lf 16174948557) (lf 16174948557)) (node (lf 1085498367919587536) (lf 1130534359494672422) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013723795) (lf 864786796906020910) (lf 9076734923155465437220) (lf 12013723795)) (node (lf 135802505322663) (lf 7896071241543333707806) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321741) (lf 139651667968076) (lf 6510321741) (lf 6510321741)) (node (lf 8389566573) (lf 1130534363923857512) (lf 8389566573) (lf 8389566573))) (node (node (lf 119309428007049) (lf 1135012670153392192) (lf 9076843028238220197958) (lf 119309428007049)) (node (lf 1564735) (lf 9371810775139363586092) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 1044920334828765192) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 8559928838321111941132) (lf 3359007) (lf 3359007))) (node (node (lf 466983) (lf 7526983234382605828120) (lf 466983) (lf 466983)) (node (lf 15638143173) (lf 1144009971320078382) (lf 15638143173) (lf 15638143173)) (node (lf 130307900154029) (lf 1130504671472320532) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342681) (lf 7674584203072756809742) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 7969930266636251168782) (lf 1106053)) (node (lf 15772016811) (lf 6641611576436974796824) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 8264961099116549947444) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856700463) (lf 1130517865746268182) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7453250302387237781643) (lf 878301993499017246) (lf 7305793441184017317910) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 6420241643651337650206) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215052822) (lf 9298122883533751631926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461493) (lf 1130512371275055172) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84023517546404981246148614) (lf 864790095440904244) (lf 9076680881059448520742) (lf 84023517546404981246148614)) (node (lf 12953526455) (lf 138549069316126) (lf 12953526455) (lf 12953526455)) (node (lf 8523603999) (lf 1135030259721961550) (lf 8523603999) (lf 8523603999)) (node (lf 8523751489) (lf 7674512142180183867400) (lf 8523751489) (lf 8523751489))) (node (node (lf 12819095695) (lf 117660831105102) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 9298122878036193493036) (lf 17114325151) (lf 17114325151)) (node (lf 7047274567) (lf 1130504670935449612) (lf 7047274567) (lf 7047274567)) (node (lf 3391797) (lf 9002749775282748817420) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3449251) (lf 7674584206371291693076) (lf 872488965)) (node (lf 1062952877763674276) (lf 8264952076524132401176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707800064226900869260) (lf 9371864822732938641460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983726) (lf 1130512369127571492) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9961448981879698046982) (lf 1135014319085289502) (lf 7969741127546529169444) (lf 9961448981879698046982)) (node (lf 103915996881045) (lf 95668115193886) (lf 103915996881045) (lf 103915996881045)) (node (lf 189122443157590) (lf 963875879145553984) (lf 189122443157590) (lf 189122443157590)) (node (lf 16577781975) (lf 1044943973456347206) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 107214598160438) (lf 7969930289725995352120) (lf 13745439023113)) (node (lf 1564851) (lf 95669054717996) (lf 1564851) (lf 1564851)) (node (lf 15101272273) (lf 9371954913417183887446) (lf 15101272273) (lf 15101272273)) (node (lf 3449251) (lf 8707601867903835865096) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 16912769148) (lf 1368227) (lf 1368227)) (node (lf 1459208065340948484) (lf 9371756733043346669614) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 15503777959) (lf 1130538755796418572) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 8560172032700990390284) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 131954482479139) (lf 7674737328758622568468) (lf 11074183301)) (node (lf 131404458746023) (lf 8265006119719660945432) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843434573) (lf 8855446060660679245876) (lf 62127843434573) (lf 62127843434573)) (node (lf 925805) (lf 891803996086911014) (lf 925805) (lf 925805))) (node (node (lf 1712271) (lf 963877534184423468) (lf 9076680879959936892964) (lf 1712271)) (node (lf 93696104730989123407757334) (lf 7084369466302363254814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810587) (lf 9371954901322555981888) (lf 1810587) (lf 1810587)) (node (lf 135256306679992) (lf 1130537660848177232) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 101715094462613) (lf 105558351306816) (lf 7969930296323065118788) (lf 101715094462613)) (node (lf 499765) (lf 7896026213243641315372) (lf 499765) (lf 499765)) (node (lf 1925351) (lf 1130493675550572552) (lf 1925351) (lf 1925351)) (node (lf 3326223) (lf 9002947931467330224136) (lf 3326223) (lf 3326223))) (node (node (lf 88859811120685952352403462) (lf 1135039058432458864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564253893) (lf 9371810776238875213870) (lf 14564253893) (lf 14564253893)) (node (lf 1941613) (lf 1130531059349127182) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 7231790287708884205582) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355786375) (lf 963853888912908312) (lf 8781388851895389683734) (lf 13355786375)) (node (lf 7583834157) (lf 1143997876692172824) (lf 7583834157) (lf 7583834157)) (node (lf 16175079633) (lf 8265060179407863906358) (lf 16175079633) (lf 16175079633)) (node (lf 1990771) (lf 1130511270958104632) (lf 1990771) (lf 1990771))) (node (node (lf 1677893651) (lf 918841538044854318) (lf 8707908128071660404772) (lf 1677893651)) (node (lf 9076653869361651925142) (lf 9371810767442782191646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761933) (lf 8855446073854818779212) (lf 761933) (lf 761933)) (node (lf 1139548161054703804) (lf 1130538761970434152) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1269899) (lf 112161125417036) (lf 9076770976141740277840) (lf 1269899)) (node (lf 8523358271) (lf 8265060173910305767468) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 1071941932593037320) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 6789068428839538032652) (lf 3490079) (lf 3490079))) (node (node (lf 7046897703) (lf 8264852997332330070040) (lf 7046897703) (lf 7046897703)) (node (lf 14564335753) (lf 138550143057966) (lf 14564335753) (lf 14564335753)) (node (lf 139104396091597) (lf 1130517865612050452) (lf 139104396091597) (lf 139104396091597)) (node (lf 3539291) (lf 9002749776382260445198) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 9076861011850404134926) (lf 1597573)) (node (lf 24741897609229) (lf 783709903281045528) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 864790089736650804) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735787) (lf 1062934734277804054) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887797121270128132100) (lf 107212987547678) (lf 7969930271034297679894) (lf 9887797121270128132100)) (node (lf 93091568025198314593337380) (lf 7527046288075924013086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 9371954895824997842998) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975031351) (lf 1044942876092203076) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171532435) (lf 12080144436) (lf 8560226090190170095654) (lf 118208171532435)) (node (lf 12953526425) (lf 9298122870339612098590) (lf 12953526425) (lf 12953526425)) (node (lf 17114587351) (lf 1144052852273938510) (lf 17114587351) (lf 17114587351)) (node (lf 8389402689) (lf 6124994647185017716744) (lf 8389402689) (lf 8389402689))) (node (node (lf 1581215) (lf 138546787237955) (lf 1581215) (lf 1581215)) (node (lf 12953559225) (lf 9371954890327439704108) (lf 12953559225) (lf 12953559225)) (node (lf 7986798663) (lf 1130512367516958732) (lf 7986798663) (lf 7986798663)) (node (lf 3424567) (lf 7305658327697637818380) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 7231871355800711905300) (lf 1409392645)) (node (lf 1062952877763625100) (lf 7084369463003828371480) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028331806791) (lf 1080962874132250676) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856946257) (lf 1044925283906158628) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9961593105864873598982) (lf 783720904101576748) (lf 7305739405685070168100) (lf 9961593105864873598982)) (node (lf 9002857885867424759972) (lf 9297942726354516951070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272279) (lf 1144019866924728384) (lf 15101272279) (lf 15101272279)) (node (lf 9372058511608756486326) (lf 1071965573368102982) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 48929945346057) (lf 963870386754863158) (lf 9002947957855609290808) (lf 48929945346057)) (node (lf 1466539) (lf 9297942734051098345516) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 9298240000213807661152) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 7674593206973476683784) (lf 3211529) (lf 3211529))) (node (node (lf 3557138469) (lf 17046683715) (lf 3557138469) (lf 3557138469)) (node (lf 13758931077) (lf 7896026214343152943150) (lf 13758931077) (lf 13758931077)) (node (lf 16175145191) (lf 1130493675953225742) (lf 16175145191) (lf 16175145191)) (node (lf 3260743) (lf 8560181039900245147660) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006706695) (lf 783715955561054232) (lf 9076734914359372414996) (lf 1006706695)) (node (lf 1071961176664260774) (lf 918817892102406168) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716473473078771788) (lf 9372026952319524274228) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584161873) (lf 1130517866820010022) (lf 7584161873) (lf 7584161873))) (node (node (lf 1712265) (lf 1135001675037114412) (lf 8707755005684329529380) (lf 1712265)) (node (lf 105015777091751) (lf 7896026205547059920926) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826971) (lf 963882476215320652) (lf 1826971) (lf 1826971)) (node (lf 134155989614776) (lf 1062968269717995608) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 119307280507017) (lf 13087801408) (lf 8707908145663846449220) (lf 119307280507017)) (node (lf 1024061) (lf 9371765739143089799212) (lf 1024061) (lf 1024061)) (node (lf 1990891) (lf 1130504670667014152) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 9076861008551869251592) (lf 3408153) (lf 3408153))) (node (node (lf 819750800901554310) (lf 1144046257687216240) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638077639) (lf 8265060175009817395246) (lf 15638077639) (lf 15638077639)) (node (lf 62129722466349) (lf 1130534357884059662) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359063) (lf 6789077437138304417806) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208417415) (lf 1135014318682636312) (lf 7674593214670058078230) (lf 11208417415)) (node (lf 3691421747) (lf 138548666662936) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 963870381587415094) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 1130517868027969592) (lf 16443662547) (lf 16443662547))) (node (node (lf 98966248267922) (lf 13087653934) (lf 9076870031144286797860) (lf 98966248267922)) (node (lf 1515577) (lf 8855355976573503766558) (lf 1515577) (lf 1515577)) (node (lf 16980353229) (lf 9372026965513663807564) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 1130537662727225452) (lf 2089087) (lf 2089087))) (node (node (lf 156136825323532) (lf 13690830915) (lf 9076861048134287851600) (lf 156136825323532)) (node (lf 4228243487) (lf 963864884029276204) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 1107970729612066824) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 6124994649384040972300) (lf 3326245) (lf 3326245))) (node (node (lf 860197) (lf 6420241640352802766872) (lf 860197) (lf 860197)) (node (lf 972891882010476680) (lf 9298122879135705120814) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 139104127590573) (lf 1062934734143586324) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440993) (lf 8781397854696597929998) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3195253) (lf 7231799298206673846292) (lf 1597575)) (node (lf 7315234829) (lf 8855220865286147522584) (lf 7315234829) (lf 7315234829)) (node (lf 112713566560397) (lf 8855301945472603127860) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735727) (lf 747687708499165220) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11610988677) (lf 963859941058854942) (lf 9076734915458884042774) (lf 11610988677)) (node (lf 101716973740181) (lf 8264916051025648255006) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 918839882334961728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798732086115580952630) (lf 1071964473856475204) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118209782145159) (lf 1008905283517022260) (lf 9076843010646034153510) (lf 118209782145159)) (node (lf 516139) (lf 9371954882630858309662) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 139652339056726) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 7969669054559328321544) (lf 3162371) (lf 3162371))) (node (node (lf 15101075609) (lf 14362632278) (lf 15101075609) (lf 15101075609)) (node (lf 614467) (lf 6715425586424339398702) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1130522263121756172) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 9076545758776975998988) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 7674674278363839266836) (lf 4630814725)) (node (lf 3154436111) (lf 8264961083723387158552) (lf 3154436111) (lf 3154436111)) (node (lf 52232104501263) (lf 123157382692916) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211049) (lf 1071946881670430756) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745353871) (lf 918828887084204067) (lf 8707691955289546227748) (lf 11745353871)) (node (lf 9002857885867424645268) (lf 7527082316872943042590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384921) (lf 138551351017536) (lf 14564384921) (lf 14564384921)) (node (lf 16577798361) (lf 1130538759688732742) (lf 16577798361) (lf 16577798361))) (node (node (lf 48932092846101) (lf 1080963973643788342) (lf 8781623057767711047736) (lf 48932092846101)) (node (lf 2056363) (lf 98967589650476) (lf 2056363) (lf 2056363)) (node (lf 876611) (lf 85221278965768) (lf 876611) (lf 876611)) (node (lf 3178765) (lf 7674674271766769500168) (lf 3178765) (lf 3178765))) (node (node (lf 125905692565637) (lf 1135024766928781398) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027664488512300269574) (lf 9371765740242601426990) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908965) (lf 1130504671069667342) (lf 1908965) (lf 1908965)) (node (lf 3391821) (lf 8781587004781436207116) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1543626759) (lf 864774695835664408) (lf 9076861015148939018260) (lf 1543626759)) (node (lf 385069) (lf 8855355973274968883224) (lf 385069) (lf 385069)) (node (lf 16174948557) (lf 105565330604086) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074449) (lf 1130531060959739942) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570207763) (lf 810743601377476654) (lf 8560226089090658467876) (lf 5570207763)) (node (lf 135802102669463) (lf 9371765731446508404766) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 117661435084876) (lf 2056395) (lf 2056395)) (node (lf 2089211) (lf 1130538760896692312) (lf 2089211) (lf 2089211))) (node (node (lf 101715094446217) (lf 1008911880586788928) (lf 8560226107782356140102) (lf 101715094446217)) (node (lf 12685058221) (lf 7896071249239915102252) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 1130512367248523272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 7231763265011608305676) (lf 3440925) (lf 3440925))) (node (node (lf 8486322024707295297670) (lf 6346391613663047041048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15637995657) (lf 963865983540903982) (lf 15637995657) (lf 15637995657)) (node (lf 132507057873101) (lf 747682760227078164) (lf 132507057873101) (lf 132507057873101)) (node (lf 3178841) (lf 6125057700878335901710) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1122313) (lf 878296495940796446) (lf 9076545764274534137878) (lf 1122313)) (node (lf 16308936883) (lf 9298122867041077215256) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 1144014369366589494) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675407238955417700) (lf 1130531062167699512) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 17044108140563) (lf 1008901984982138926) (lf 8560118003799113007142) (lf 17044108140563)) (node (lf 4362543159) (lf 963857187447881758) (lf 4362543159) (lf 4362543159)) (node (lf 6510338127) (lf 16107044942) (lf 6510338127) (lf 6510338127)) (node (lf 1148555360443678910) (lf 1130538762373087342) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1302559) (lf 1080976073842098252) (lf 8781713156148537688168) (lf 1302559)) (node (lf 12953575599) (lf 1144008871808450604) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 698139315498287116) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 6125057699778824273932) (lf 3309863) (lf 3309863))) (node (node (lf 860169) (lf 7527046284777389129752) (lf 860169) (lf 860169)) (node (lf 1044953874766004360) (lf 9371954891426951331886) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 9298240007368016167084) (lf 738675561106538518) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309923) (lf 7305793436785970806798) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p33159 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56c817410d8062037408680808fcb42e43f2806d104147c62ba85c70cb618023a8c59508820f02086c73510621d4439e87a10f761cdc4198723073a0f0c08683bf0a7a02ac00650e1a15a07b485c47e5a4d23ca234fc39b027e1f920acc69f1e52437c1ef8158903f06bc8db477d8efa02ca1d8c6b305e1056634f8f2921be43440ac86cb0d821b1c86e90e721ca165c23e8671076241a492790ad00ce49343d987b90f6220cc3f88831103e20ac3ef869907d6431c2b7867f0e1212ba1d8c597073a019417987b90fe220ac34e82c1058a42b40d791f082b343440ac85b907e60fac86e90c7076242b40f390b887630e740d781dd05820ba4873859708fa03447c3803b01963f9c031924d0f661ee441987f10f4e20ac34d869d0a6e0ec4209925721c11f9601e84b10fc21f9441987f10f4e20ac1d985370d39056685c81591043079c856415982b2434483483f321ba11fc85c81390b7217040d781dd03b64a2453e80d104e209b4526882114090b0e1ad822c82b3434483483f321ba11fc85c813900ca4a3485682c302b14a36868906907e6437423f90b9027216e403281af03ba0b040acc159251703743f3c10f09621d543d087e6a5131acc2525287a496129a942c3c1250702cc940c7490f6949fe19b8254a4fb032c7f3527b8652095293cc03d01ba0ecc08787a524ef20c43a8526f8f7249bc34e527585be0492939c5c50bb549c62a985550055109e213841f09c5498e312921f8d46157a173c05d24990b8e17182e706851a7e86f927103f642e493286c721ca1b2c86e90e7035e168c0ee91f9058241a493190d1243e04dc02c869ea4c704dc2cb9262a4e31b0493447fd90661ff42a146a18b2e0e7417984870f721a84937c7f1105549b60d781dc8f5b00d4253867f0e571cac3d6526b9062208a34fc035094e1a7c040526983f642e2933c7b90c2a1fc440d526583d242b2931c05d073a11fc1e187b10f6e20c440c87350ea6000e0408003021d49862e38600a4bf090430a525d85ba077292dc39b006a0eca8f6c5c70c51053e0a791eca4b3196c2ce8628a4af1bdc37c90e30cb6477292ac75d0ed1494e1078342a43f0f44863469fa43e1e9a34dc69f0a761a6a928c035094d493e2d191f8a49b0e742cb847d0785492e8dc87b2a48b1ee492285b2a493134c21552478aae18ba922c7f11011129e1cd856f0765129625284d1094d05660ac902e85e7165c24383c285e30bc419782f2a4871c043175241815e1df63be8749904e1d2291fc013001e048291ec00f02450afe40c875285770afc19382baa36f01ec8db4129899a131c1c48700824b04a400d8124a3eb1ab48fa523b835a012c0e0460781c203ca301c6070a8e180a91cc45d09e610d23c1c81d0f0548de2c381c8a46b038409152338b8e18120efc5ad03bd48c61bf91ce90930e8c27983b88f3f212419187a30f3d21164228797905e1e5a917c7b3245b20cc40f429f853e03ca915c1b1041200aa914c01d0abd489e2cd83c1873a0f02912c05101e9488e0d785a90abd48862d4806d03b5487e41987368f13209c3c4521da42e1f3290dc20704a920861ad8820a4330e6c1d843bd873a0ef290bc8310f61485626784e10859483e370920ea4270e6c2b383b0a42318a41038342a41f19dc271520d81c203d220bc40109ce105a381c51b071e1c0a35ac6df0a2e1ad4380520b86e6040c0c3520986ee02b40c452078b82117c33652058e5e1daa667d205199e332c3838ccca40b481469c870b1a6d481638787151a75480e5418a850e2a293a379c4f70de5480636e86f10de619d42be855e81ef03dc00980faa3ff06b402285850556071a392c00d0e4a1c8a1e6c079079947f636f86a30e02134433d4759905e1d621e6c3a5093a16ac1e651fb871a1c128fcc1af05b607728fbc3110da947d61c486fea3e71be430951f18b4607728f7c283068547b607081268e0b1b7c38251eb874606b4029802a9bab15fc21283b89043081c116481590622052395c72b10411f8e6eb8dd509c51dde3f887ac8e5b1cb43bb408f82de023a3edc8190fc51d9e3ed8766a3d3169c2d78256a3cf140c2868b78a3cb0dfc1cc51d1a3a21d9a8f1c44523c31cc43b651df8dbe1c0a8eec5c70c49476e3898aeca3b31b7c0ef85a90b5a1c128ebc5ad03b947560d781dea3a7039c09051d190821fca8e7c20704b5473654587131519472e2d591c9874a0f328e3c3a50b5e0f328e2c1af0b5e077a8e1c4f308ba10b28e0c7a90e87209c3a147c590821f12407c827101d46fe279842ca37b0d848ddc6dd0de546e641987a6a36f16bc0ee51b5901e209c3d451b38fe61f5e42087d68f931d743fa47318e621f223edc84110691cbe39787da8eeb1eb43f88774a3630d6c8cd51af896246b63d388330fc146ae3c8882f0ebd1bfe36f86fea3531e9c4198802a34f171c2ff51a5840e095a8d1c5510aae18928d0c5450a8e18928cfc733107546760d881b30685466e10382328ebb20e43ae519986be08b23c7c8390f1d465e1d383a909c5465614e87faa32709ec3fdc20706be0d0a3bcc4f102f118b641887788c5718ac2a7862c8e431c843fd85428f0b20743c24837907220da8c8c8410ecd463e423876f8ff21dba41fc841107d463619382eca3170d7c11747338e661d8a8c4c4030855461e2e6833d09c5) (ReplayFast.packedGroup 6 0x52c90640fb82b603ea0acc63902b10a7e1ce82f281c7038c14f4417889a105a374c6d90dd106e60d281b8875b0e6c1d643af87360eba0e7c1a7039d0f0e1ce83c28df71b6c37d43bf873a0efa1e2c39d07891dc63d187708ecb1e8c3b2474f8f421d3a39ec7a10e791ca63f887288f731fc43dc474d8fe21d323e0c81d0f811e4641787908f3720e43cd472790721c9a3dfc8390f7d1e76420879c8f2721043c947ed903221323f5c81910511f4641387d08e8320cc3a0471f90621c7a2a1c7ff0a8513163f784c48fd31fb4262479d8fd213123cdc7eb09890c8e3ce83228e4f1e6c191400d8e4e003238fc71f00191ca6394800ca0d3166c033843907811d460318750a05f06b491b4fe7835e48827c3c067244d1bce36e86f29e5314349044dd587463752075c16d01d519ee370867a8dfb1b7c37e47018dbe1c020edc1af03b507660d781d888130e9c20441c9835a07220e3c1ad038d070e0d681c2838b06b40e241d7835e075a1dcc3a30771173637185cc8de31b7437846ef8dba1bba376c6dd0dd90a1e0d9828688f30ea423c41c1835a07020c8c16b03211bd636e86f49c6701dc8eb4e3180ee493a35ac3890d691c0e36f8702904701ec8e247f980c6019c7ef40f9866e0cc417640038006434407c80630ff1059e0d78125017e075a001c16700064a9493490b8904318c431242b18562181a3fcd29d1fcd1f9e29a8614817302e401542378582207a0b3c167253d08c61188329046d0ece35986d282cf3ca40b390dd0ff23ca40b390dd20d201941ee90d082cf3ca4834816700be49f20b3cf29254a03e41d983d302cd0ece9528f29035e01b407c85af03b646dc16b82d305820e943d890e720d21204001858d1c6238cc1d983d3218e0e6c2b3928b205e010c4108fe701a21f9c7c381610686023401d90e3041a18fc01585b301b61c8a410c0f9074a3ca4952806d035e41a400182510176438c015863f01b616cc94d810e87674a9479481af01f246dc16087b121ce41a4240800302be40bc1d990de8f4f18cc2d943b38736159c93c41678006431c2b3839b01f206bc794929f236e0b0441090dd20d21ec487384810b1a03447c380cb00763f9c04683b301fe059c391c803100220cc4188723104600342a0869c87673ca407c806f01a23e1c0658fe7011a00ec0018567073606bc2d781db047202bc3a388330f4e0eca86fc3d3218d42e60fe90b8a15b0234059482b807a4a3a410cf290ff30f7407c47638b8e17f234cd24b078103e695180f8849f0e148c941dd8ec60c8c3fc879c81f342b494f80f90f721fc4404882b03ba3ca400190d10f62439c86e847d0b1e3ca403681af0006195434c85b321c614dc2d490e10d39077607c87b90fe2202400190d10b1e07720b0c06d035e48842d4824b049e05820eec82102cd03e679487b121ce01b40d780f9025a000c868858f073a0f0c179847b20d20b6c0ee81d70b524a8487147b180da49723c0c7a10f0103e69518f29215a01b486880f921ba4a7c92e90e70ea711f492687b110621f7c25840f98ea603e48684167a1be16ca0b0c1dd029f0b4c1a140f99e5205840218167215a079c85c925720d201ac07084bb029e0c3407c416790423ca40b080030b1e0e74036929f24ba059c36490e720d2439425d84c1090e0bcc3388a7b0f721fc4404882b2519208679480030ace20823a9c753254b42b4951c1eb0005495e001858f073a1b0c36490e721ca19c4243925705e51d4e94f902f000643442c78f2900da497487392a321ba11f492687b90f6e1fc440c880910561d4c95282c105b6205c83452a59e5201b492e90e7035e000c0ee85a921c61a6631d86f90b6614dc34c52a3a53e40bc8688f2900da497487381af0006163c1ce816720d2037424382f30f721edc3f8881910121d4c08782c103ba16a495190e282cf3ca40b3806d035e000c2c7839d05b6075c0ee85a921c64a8423d83c30f721fc440492a38d9243942b2863b0b654a8611c812502fe02fc7f3875108821ed43a480b6a3f7145c8fd51d7835e0ba48eb529fa17207f4001529d81963ca294dd27710011f9e15380f301b61f9a94cc69d0a6e16ca94bc13d01014a5611c812502fe02da946d28d0b654a4e0d782dd0b5a076207dc2a701f54a463d888310e6a020292ec1af24b94a3e1cd856707654a363868698a4df0e74937520fa41e138c0748478a5130e6c1d941df80ee06bc17481de9e533ca40ff8002a4d306bc934526f88fe0f0a934c2db236d499603a91c8a4bb16b492e50e18582077286fc655000520b603d91c6902f0374099810e901b20cc40647e58ade1a023ccc17f02451d1641887448eab209c40b4159843e15ac2099272821b21043cc83228007437c0ac8055021a01ec03c806f215a41a479487e50d961b0436390dd21ce439409b82c50b321204338869d105220b440c87a10e761d5400147e580de01ec8708f28821b056402a90df21a21f94086806b00da41a4856859b0d961b0436390dd21ce439423f924d0ce2495e162926e90430fa4863410da1be0564794810d24c912ce1af82bc821b3ca43f290d100aa01dc0399069021a208486e813708fe1b0436390e7094a439417385970ce21ee43d885c10fe220c453e882b0fbe1a6438684b290431b2c3f2410da1a241a47948fe702ca437423f812d021a)) (q (ReplayFast.packedGroup 6 0xb8485b8343011212d40a586d0896b00ec20788310a4612d229ac06d01a23e14001840f011a168c0ed823921b214d4833805f01661d143e6864508a914d60688f850076103c71990db0b26191422a87cf0f9a46e440a882f243103ee864847f20c902c608480030e9610e403187e10f62034405890f31f16165c04683c10f6a1d2405982391fce090c87840b180061d2c21c80630b1e0f0490b88010f6a1d543a487b30fc2058c084806d01a20eec94a80b107d2489c32b85b30b1e034421c85350a72159c9468e291c4e40ac8668161008603ea058c0030872034432b80630b1e0f0490b88010f6e1fac3da87550e921ec403685b30a6a14dc94680b10b523f9c9368239058202cc0468f9124121a72058c06307821edc3f587db0f6a1d2487b8f8d21d641bc23e808d0d3a12c408180b08fe3102c2fe47e180061d2c3f083e90fe2432c031843910da41b485550b386fa0e62836c03b081e40b622a87cf0f9a46e490b90e490db196400147f180c610e43f8482f8a6a4a323f8c58f0782485c40086570b66159c0fe90b48fc31d2c03180030872042403687e121d203447c5808d0fde43c42d481db24da08e405987490f6a0efc926847f21e60ba483647ef80c61d4412192828fc31d2c3f087ef00051f860fe90ba8e970424001874b09560f743f087f90ace20bc3d880d121b63e142c688392372200c3f885b2905f1d2c1ee882e8e970424036800325661ec40b180d1011243447158e2f21aa434c3f88f85011a1d2c8eb85a902c249b416082db20ce017c910886d01f640b2403c5b30d3a1fac403486d806e0374099881710da21bc8c3474b821203447c2808d00061d2c86c824321661f523a5c7b121b6163403685a91fce49b411c82c105b6419c02f922101661d2c3a287eb10024a62959d0d1105d42b68328f8300be42b2958c20f0abd4abe8598454816f15f436b40b5816e001c05a51d7a38e475a956c8030b654a5616d929503ad4a7692283c0a51b090c30a50dd8a9e17f2868c10900da471a859c58b0f9a1f4440a88050c2a14d42d94fefa442419a3fcc7f921aa0fcc86947f987ba0f7c874478190561a668d485b2821304247ef87811fd20fcc34c478182123f7c00187811fca1fe432c81eb1fd6148c1f58fe301a23d6401d840f08b61f3c3e691b9242e129c9268fef0d723fc23c0c3df0d3307ac7f5453d81a23d62084c003021210e403187810a7a42bc1f983e92162163c1e087b30f6a1d043a487d1216514f600187810212018c21c808b0a7a418423f83bf0f661ed43a087490fa21a641f590b381a242a47bf90d1011a00ec22a809704c602ca34cc10900061e04045853d20c211fc21c8063077e1ed43e890b10cae1f5229ec06b01a214f41f587ef216114f67bf8063087242a4868803b253a0ebc29e86988fdf018c21c858f0cae0f043da87d10fab148c22c47818212018c00190690f761e042cd823f039e10e43da8749016e022c3ea810b0206299a3eac10900c6000c83487bb0f02166c11f84390f6a1d24059808d01161fbc3ea50ab81a23e2a3f7c7ef016d0426001810921560f7c03783d3216642c406890a90cae43447bf8455241e20e23ccc56b011a00ec10f862d812e470490c41098006022c041928d21ba0fac862839b07e6434c11f8061034e03447c2808d0076103c3cc90670cb2148c22d87cf0f9a46e439287450c5a486405785330212073a3cccf85081e00ec046839b075e1e943a2871f0f3202ba946c3df07a6034403781eb047e018494690cb1f164aae046803b081e02cc3a387450e821f3404b826d08a94a6e0bf90e38a3e068a3f7c17f0fde073a815d1b900c60e748158f8301ba023495587248fc31f841ee929a8fc3434c1e990c8896b12d48d683ae8fbf00f425a87e10fbe46e490b90e325114aae41c803720554aa68d186b6a54f13d437652a58ac6192492252a38a46000a950c5630c9216ca94fc5a723914a761cd808d081e4a743d283aea53b1d1438f80b10f33036c3cc529b87d24312947c4f3085542ce21d91c90b4e42ca946c43b2392169c878528ba0ce41947ba843900c6023420790e7a1ce02ca41cc03b10711f560688f748efb166c11f877c8e9f0c9417a44578166115c3a787d4a4fb121c8765279a0d611f48385257a0c207ac836524f89a214c240cc819217a07ac853524b8a66486291bc03b0b1e20e492583c2a44f3dd4836906720ca163c21c806300761a6441c522188fe120486d520f8fa21ea2904cf7508fe3e228ecc8010b65475e21d843921b1471628d8190a36f144c2985193880a023a8c6ce2b1c5e138a8c3c2bf0019437e21c806321be461c71985a303b608e405b87470e9246e43da83c10a66165c8678f91081e48628c3c06308723dfc85490d1011a02c4873c7470e9246e43da90e5a432438e29983c0a1c31ea43e8865708a920be41790b6a1bf018c83487b50e9208fc05b50dda1aa07ac85550d19efe103c85450c7a322061a85cc58f078121362c786570782487422c4841a31a0e6241cc40f242520ce36b86750da920c6869813f205920be0fe90d4905316748ee4827887210dc7f6481d88762f8a40cc1fd03ce42c23ffc5a903b51df63be81ce8fe3195c86a47ef858204923d1d197241d059e03b81668d43019435047a1835e4762158c6e3230d052e0a582b085e7) (ReplayFast.packedGroup 6 0xeac20a47578eba1d5a82fc22d041617f2816c5570bf940ae8d5829aa02f013c0e04f8f8af6070a7c4cb7b012a336a7abc13f007a46bc9444efb8af620c602281c4822301cc0884825871e146c38047e18a261c02113c8250fc2089c084c0730211209639d8227a242089c0f48f568e77089c7ab901700ae3bec8c08825228a3e3c71886c7214a4614418905f025e1b2c040917d0e6e1cec8dc87db0962129c23f8f8890633bec8c08825228a089c7ab88311f1b013c7c64f899f12456a7f8c58700a61f527f6c07723f10ace02785850566071a7f4c7d909113f9e24d91c89fcb161c02983b882b7056c07b4fcb809603627e4c2110ac207123f4c4190f821fa27c8c10f08f647227c7c2271eae00b4019803121ea417c7c6c57b1f170aa40e34f8987a245a27c2c57324313e0e20185cc9eeb09ec17747e1a306089c7ab87e11eea3f2402588309eeb3bec8c0802d001e089c7ab81e903f607d4890914521ea168c7188053009e49b4852915b20be0b0402c812f01ba020439b8735237249dc0878f7522ee0f5c8b4847f0d9645f27bac2271eae21b48b483d722ee103c25a4f6b80ee1f7a77dc22703fe3d5a717c5af03b50b4e01782d290db165402e802f086e4a441e042d380ae0b4a3f0c2271eae1f84418c1f521e91f861138f57104a45143f081e92241209611381fb1ead1f868c182271eae3bec77c81ff230215ec3ef8e31038e015403d8073214a0aa48b4901720be00c409782d3a5221d42113c0d10fc2089c1f48fc905a642948ad803b081e089c1ee83f322d24604032865703d640b48908437087201b48c18109202d0b4e7e482d3228a089c03583e922b60f741f783f322d245dc8c0840f1072195c3d487d103d61154890843708720b6c8c18111202d18b623d83c485a70b4c0fe9180886b16140e342d387e6089e77d8ef90c5a43d4022882500de21b44189121103e089c2d781db049e07142c286d3104a089c4189121061a207a113c831224221b48c0882507b245dc1e9915b00de18b487a80451df63be40e0821105a6199c084901703fa45140b08227086a3f22169c86d0c5a43d402281c70b0a20c489082d30da520c643681eb23010b4e412806f0c5a43d402281c70a8a0f4c8ad83d9038220c4436918122ee195c77d8ef9103e076c16982d7040e0d0c1138fc9081e338a714c4c7094536de1af919a90db0f7c4124831814610ba417c04500da1f7a413c57b038920963f09169104a020c31690f5008a3bec77c844b07ea1f7c2bd9121038e209c0f39144904f20948ad862d21ea47fc154918520be15bc01e92890f4a485c83480cb202d209631690f5008a3bec77c858707d60f940e381c5230245dc1af80cb202e10e40688fc903fa07ac046914522421fbc0b091828ff3034421847eb88722132316c62d07d607dc8c0462da2b600fc2b980cb01ae034480b91771f92086c207808d0c591f8606b91768eeb1dd494447df8b4615ec3ead26d03b6071c12781c48e97161c0e3469b8b0e071229ec045038110d601d808d081e20e48e08096885f10bc2658434896b00f41d742a78be6199a088c2510b52475205cc0e1017248d2084c2510ffd03ee93c847f24f902c6032926e80171a0c2af40018002042400190d11fca022c0058fd300ca02c47f4847f01f61ec47f8829f0f6a1edc3e882bf0fb604447f688270c8a1f52088cdb71b6a01b42d4816124da0b0440b8fcb008604420a5c0db01e50446153839701e612bc06d851f022205fc0d140fb800243447f2800b1fa602c47f4847f0006022c7f081391fc207f47f585c10cb229f2058c003021200048688fe500163f4c03283f307d23fac7f180b11fc21ec47f88487246e14f2058c00107e607f47f5400b800243447f2810900da000c7198ff10b2e002c7f4847d0162168c1f58e3124da3f8c7f082c10d3e12d47e540b58ce2129c34e87eb0f5502c600081091c663fc48688fe50006002c7f4847d00da3fac32b80b1104e19ac68340b181623faa005c06d07e60fa47f58fe30016209c058c5a924da0b6c0fe8fe0801703447ac840f21c220e2000c109016201b406885a303b608e41f583df07e6000c0a5843900c602d407d80011f120234207803b21cd000603685a303b608e4068843901f6018c93682c10e9648247ba83bf0f661ed43db91b90e920afc05980010016129c087869b1f1d1d2e0318439011a00ec059928b0e9211fc3da83be81f7018c07d90ad25020efa34dc1390d8e3e0205ac14b00c6000c21c8109016201b404580d10b46076c11c83eb07e638c471980b51f1243b40468597250902d603184390d361d2c91a817f016a437c3a4803b0f6a49347c8474b80c610e43a58f811ed604fc29187de8e97018c21c92aa8d37018c7c190cf011a4a0c92644b580860bca0a5c109016201b404580d10b4649b416081db07d60f7c1f985b100061fe48628f85081e00ec0a591d704961e6486b865b0b8e189437b86ad21b612d483392210d36209429ad1b9075d12d62ba806d01a23e147178e2b0b46076c93683851c620b8485b8343096a010c303824f06c217fa0a5c3eb07be431403680d11f0a000c207808d0b46076c11c85350496052c833805f01661d143e685378cb211520a5c06d01a20f7c7c283eb218a38bc71585b10ff2168c0ed926d070a0fcc0018e311c66))) (q (q (ReplayFast.packedGroup 6 0x1e6474b8053102307d471b480ba3d60fe2158c1f5056201fc964821f06560cf411984e102da133c0b791eb086607a4725841316d50ac60fd80430b3a087c195833d046605b40b7810924da0ac48f58f8f061a36f4736879988261e62158c59d24da0cac19e823309ae13747118e3124ba37fc72186cb1c6a128c2408137062228120acc33909ba49746ee4043819a005400b832b067a08cc27084d70666133c19c84dd0562010c12b88b903ea07fc0fd881102b238fc772880b1d05204619c84dd1b0a36846c6880b8af6168c92e8ef082b3133c27080cd09ae1374158833d0666010c12b88b903ea07fc0fd8b2b086618e412d802d002a005c1958233043e056440588110826231c1eb8e8a9023135c26e88111cda3a2c934925d238e1b2c251480b9d2e104c5b880cf0ccd05660ac887f1d2d05662ca839d043e17142d18b691c4639b42bd856b02b2104c2af880b117e19bc3904b698b460ce426e8e3124ba2da42bd8ef18abe377695e867a96d3135c1dd84dd0952389c6ff8e430826121c5b64b2b802a005c19c84dd00a638dc5b48e2291730cf4199804304ae133c26b84e109ba0ac40668015002e0ce459588b90756204c0fb81f31ace35545b4c5a30af249742af86c70cf522e65958d41067a0334199804304b622e4016887f1ab12cae19e83330086230e065825a9173032c6b748139026014c0238d4c902735640228e26810f05b40b5812d027604bc7118dff05b60482021c8b90086021c2b6472d80a237722b6cd4d259207fc0ed85a31c6d021e02188b9259207d40fb81db0b46359a021c8b9008636140fb81e11b4223146c44043899e1384066804708660cac19e823311722da496080470086389c2098b2b0482230c70f4043808e07dc0f0804308263a5c4628e4a808707842b680430c72171401685db10261cb404388c3037227fc0788dde96d338fc0fb81e116d13a4620992189173033402288b91ade07a40ff8b699cca3b94462c5a303b522e626784e102de05b48f58433019a0114195833d046622e46a081e91b12076c2d181ff1b4122e60b7816b043e22e42098b2b1186031496648c39656135c19981db0b5a1c145b9861116d122e66ac81e91c96076c2d181ff1d2d21fe20988118ad61dde0ac88110eee4862066c32b067a08cc46a88c506560cf4119816d066605bc74892c1118221fc12d8257035e00ac1d188c30746369471d8e9b081e3b1c06681f51ad521fe960816d02de22e443f8ef1048239840d7802b0aa6076a43fc8b902de05ac062816d02de4b340d7802b074621fa960d2cf25823692748c8c506560cf411984e102da0ccc267816f08660e8c01581af04ae4b1496688b9259e3a446d252cf8436087c71d52cda59a090c11f8e64a59b138426b84cf09ba36e412087e2a58b05bc0b580c49d2336246bd8d85047e087445c48d582da05bc46a48c5a58a0cac19e823302da05bc462821d043e361446ac1c5035a152c01548c586560cf411988d5258a4b3426784e10866231446088c3819e231a460c16d02de2304461802a918f231c208840d1b21231e6cc84131d21231619e816d066605bc0b58255117221fc01588c510fa4b3c460487f82d6231c461887f259f02b46e084131af54b36195833d046623540b6816f23d64b2e96383eb25934b240f081f51aa14b2670f81e91a994b1e96381f703d6387a963ce3703c23972962c32b067a08cc46a816d02de3984962802b035a4b1a962c32b067a08cc46a8e61258a4b1e0f08e3aa58b152c0e248d589c205b4267816f035e00ac1d1854b086623546d292c5038a38ea962c3a31d36086c461840f1d8e4b0e0fb8ee103ea0fc46b548d5899e13841d184332586087446192c511aa07dc6d048d5899e13841d18433043a230c9628d91081a23546cc52c5843a0e8c20984111d2207dc74b88d58cbe193c46a52c38a960e8c961821f1186104c0e28e26a58707146c248b982da05bc45c88b700554b0610e8d84a57f04140c252bd8556070a95dc09502f54ae62ef85eb0abd4ade1d483a509414ad622684e7012a05ec837928aa5671b8c2e584e2a55306c40d78254a53313ac8565295822e046c0155291841a096a946c3a3074e10aa945c4e722d14a0e2f485dd0abd1a1e343868f0abd4a0627e8501199149f61ff83f70b42472293cc65d24c149be1c6825d8d56145c380425984ba0cc412c52378bde10aa91ac61f23f1489e3498700a44303e412b52098a2647e61c691dea3af16b40ec51d586ba46ea8e0c1b7052946be26484a2a30b143c1bd86972309463e2c081c4a30f211437d518582161bec8c7818aa3071a2c15b51818b02070a8bec6ad0e010a5e2ec84ed0dd1084e1908213052d45de30f91f4a2d3100420c515b8d161bc28a2c5ed0bc2157a873c36321cd448604f8099005543de35984a2a1eb09ec15c50f389a610c2878c207018943b61b184f50de110562008414a1d71e5c3b550e789ea4332872c5a903b1438630f838d04ae437e039825aa1b71ff43d950d983a2435e05e8254a1a308b4867c581038d111e2008446a05b152481650cd8be246ea865c5f3014608ca864d1e1088d43162d292a88f3f1b6c34b82770f3d42b607881788f3f1e7c37d50ab86fe096a146c28d0441429605f825a8eaf1d5c0a1506f8f821d82834c5850385419e3e08418a0cb) (ReplayFast.packedGroup 6 0x1c7a11bcd6702da05bc0fa880b1c6d02d641584b51ace05bc0b683a5016a06bc015802d0b5e07d471b804f1be6366470982371cfb016406e812f01021cd493b8f909b3349a40ac44b5816a015c0218d9909693996341867a9b3315d41d285c72446196c27084cf0672137440f83d10d4e10b433d86830bf92cae0d78816896b02d402b84d709ba0f4425a92690d964974251927c896b170402b84b507b6138426783d1085a0cac26b8333073214c459581fb1cea3a0c7368e79081e19142918cee999704b40d14b2b899e135c2988d991b5236346ce86450726148c66544b589c2015c26783d1085a35046b08d6f1ab2191420785c11aaa0cac19983990726329a05ac4b51aa2015c6b08d41016a168402183a509c20cf40b68333099e05bc0f392c91aaa06b48f5842d1ab2103c40b82571ade22e61208bd2902f15d419c84dd0b8e157c36386c10cf512d605a805709c205b4267816f03d207ec9648d891caa391c8f5802f1f1a1b2c2168e4b1bbe3964207813d096a29643d781510e7a380402c80808d3f1a0c37840b5905622e46b3405780ae20ac05a8d6709ae13741ea81e903f64b6c72e8e7d0b5e49a45954057905602d402b8eac82b307ec73e4057905602d402b8ee51b421fbc0678dcc816b015c021833d065619840ac822d1cca350440b83d71aba35bc2ca816f02da47ac6ac803b067a0cac19983ed0fde35946a292c504ae49b416080b51aee38cc36086b31a960e646aa847f0c860e4c66240b588fa02d46b986c70566355434f8d48902f35bc19e83330b4616842cf8d5104ae090476986cb102d3b4e6bb8d5d09ae13746b2849f08fa2fa2732c0cf00ae39942d185a11b213996067833d00ae0ccc12d83d703b636460f48d891cca393c3f78db891ab00bc01a8d9082b3118402186610656133c30186f1019e0562343c1f503f6388a0acc0430cc215d4300854f02b2015c19e833304b607a40fd81db0d8e391a0acc057008619840ac84610c0505666b78661067a0ccc0ac86871aa2095c1208b2f04da2fb240bcd5506560ccc1cc864307262f2a343c32b0672168c7c788d524da1a2c027830d0571056619584cf1a9a07cc6aa86c70de1015e02185c70cba015c3438158806700cc0178d848d4345f431246878aea17fc2ce832b09ae0ccc26786250de21ae438041598086015c41581591acd150634386f082b3171c0f481f503f6397471b8e7d035e16a42c088d502b2005c2af4057808620ac19e816d065605bc11691eb259e4b446d08e97005e150476981e903f64b6c72e8e7d1dda16a4084926d1fda37341608e1300ae04dc24080810e6e1cd48dc9277094e205c77482b31be515060b7816d23d63a5c2a085a9117115061ea8ead00ba0e6c017865d0b8e4b6c77681e903f6397473e810903b649b47f68dcd04720b04709808d053e1ecc3da87bb0e921cf431280af01021bdc07f86a10a821c9296dc1e903f6397492e8e7ca5af19748f652d1a5ae4b4402152d98b3a1892968c4d70b3a19742e3833325a14b5e02185c70cba0cac19e822d0b02133c35c86f125a711842fe52cf9056010c2e3832b067a08b42c0816f02da06b46b3859d07ae35741f692d30056157c02781bb1a924b646a88067259e35946ae84d709ba35dc24f92d6a5b335946ae84d709ba49b408486a71a8a35dc24f806325af11f43a992d581e230f2969c3d70b3a16041958333002e4b4c6a8926d038e0c346aa83990726255a969c01707da35946ae85810cba135c26e81c7259e35dc24f847d137609c40f3895d06263552967c6c12583079c6aa482b83fe20aa938c57f24e1155e2ab860490574b4c9608d59105635946a083d5259e3582969d2d31ade4b046a085b11aba1fbc6a280cf07f11fbe04684410fdd4b4e02185c71a824b046ac882b1aca4b3c6b0865d09ae0ccc0f581fd1aa235542d4925d25a31c0431252cf8caa159c41c91b9100616cc2c4858d0b1e35dc6ae849323914b060b6816f258120ae0b6816f105607fc6ac92c1a3d649e60fb8d4ca4e3108493c51c780ba0f0a415c1ff10553bc60b6804f01e920ae0fe85671a82355401d81f703d635346a88ef11056129c6a482b31ae53bc692e8d770b1a12ac26b84dd0f4a46e490b88030b6618fc6b785a91fda352c25180b1239235726eec5c724452da606b83f49657128c8e448c7837608b245fc16d02ba03d23d6c16d02de49c21d5c56f0f5903362a786048087033402183ab011235aa1d5c04306560cf411983ab102707fc77043ab83ea38ec2bd81e903f6070c7308e810b460c349364043819a022402142b1811a025a021c0cd00860cac19e8233056222fc46384e1099e204c1d5841308662da2409c8131ab20f8c5954b69819a010c195833d04660ac410f8b6a918f359410f832b067a08cc27084d7099e10c46b084110a62148c5b748bf86560cf411980cd00860ac427084cf011222fc21888c71ac12cae0fb8d66918f087c2088b6a917f010c195833d0466033404482b1117e033c3cc8d44917f0334021808907c23562158c4e1099e3504023804508664b046c281f71b420fc44638b6a80870ac402181ff1b4216746d0832b067a08cc0f481f503f636246c28d8d24da15ec18681c290ff05bc0b580c504a207a46c442b180860334158887f03fe37349628251117307a472e487f83fe)) (q (ReplayFast.packedGroup 6 0x8dc019832b09ae0ccc26e816b081e20e43d4808b03ee1e243e8845b0a3e068c1c8839904e649747f6830b042212a40e480008d430224019456d80b600cc0d7816d02de0e942b644b58086016c27084cf006606bc043842d012616a493683af021208dc19e816d065605bc74b840f096a0e940158045045a38dc10d8b6a896b37340b6816f1d5a10e44b8856c875f16a42e384d706660eba11bc05b012616a402185c709ae0ccc93682371b420ebe32d86a0846f016c04981091af616a49368033035e010c0b6816f02d608dc2c08045038e00ac1d28d950872018c426851f03fa022c0d1830b1b1908de0fb8d84812700cc02d833d066608dc02287ad012508de019805b046e138426781af010e10b4021833d065608b4044816d02de00ac2a585590cd6180211bc03300b60cf419985a30127230c0ed4007881e001a02dc093067a12d4021833304aa016c96692c70b8e496202dc3af06660cf412a8237065612d4116803300b622dc10d80951c5623b41e9921480b700cc02d808782da05bc1d180470055016e02d8237006613840b684cf02de10b4043856d811200aa1d7c4b5075d08de25a8237075f36240f08d84846f0ccc19e809304aa138411b832b096a08b402d8033099e4b2c21683af081e02240b6816f005623044b7821b087236d21d7ce271b82392c10d8439047e2cb211bc09306560cf425a822d0086138426783a3085a016c1998255046e0ebc96691f1258d12d602d80330086138419e816d0666133c0b781ad23d6011421687ad0056021c0498255046e0ebc96691ed0c62196c25a8db91c9614ce21c806320d912d611f81eb1b990ebe47788f1081e10e46e042379b1235ec05ac439047e23c2049c0cb0065021e1d280331b2a3a2c20780cb074a393c19e833304aa371411f88ee80b73954019816d02de016c0f08003035a011401588f7047e032c6e4405b867a0ccc065825480af031406c403380ae00cc6b0882b016a08dc0b6816f03ea07ec00187351ce900ce1d7803300b620ac02b80b5046e010c29984b50ada103c6ca8087012515b6745843708723a7c6e085c70cb61674314825103d2392a25ac05b075e00cc2998057081620ac05a82370086138419e816d0656135c26784dd02de47ac11691f1096a07d48c644b5886e12d2049c0931b2900ce0b6816f006647ac46a4533875e02d42998d9500ae20ac11b856d0b2a36a443f80d88adb01741e081e903ea07ec3dd8d891b0a363439e8f8d1c6202046bf812f1b0514ce1d7805b081620ac02b80b5046e010c20785331d1615b48f881e903ea07ec725872d1c4d15b64158057016a08dc02d840f0a6619641d78e8b00860cf4195822d0ada196c0f481fb1c961cb67368f8d1c6225ca2b6c32b067a08b40d68057016a05b40b7899500560fdc02781bb1bd230dc26180f114d514ce1d7805700b6102c41580b5046e010c19e816d065605bc8f5822d23e217047c48645096b07d471f43af80b6102c4158057016a08dc021833d02da0cac26b833302de05ac6a08d5d081e35648f5822d1a9a47c410d8d6f086e03648ef80c516fe095c37c8d7703e649746aa405b808620ac02b80b5046e13840b684cf02de016c6a083af1a9a47ac2168d590a6612d2003c03b08aa41b43e780070e82025a299c59d0cb6171c0d68d5d0c5214cc21c8d4504a2354432c897f102e4b02299c65b0cb2336a25acd5d007605bc0b58d6f0c8a10dc2ca87ef0ada35143e787cd018a46e440a82390fce48621d7c05b1a8202d46ae882b00ae08dc021833d0656135c26e81b5043608b40f992c91aaa06bc2d18e3124ba352c2548d77090e233c40b8b77086e35ba02dc057105602d411b816d02de016c0fa81fb1b0a1cd46c64093886e36a2043c43910fe35ea02dc1f500b600bc02b882b016a08dc270833d02da0cac26b84cf09ba05bc1d7822d231a01740fd92c90d0e024c0d78e3124ba1eec6ff84a91c861cf42438081119e2db4043802b0e5a48521d7c057105602d411b83af02de05b48f581fb0a6639c21d7c16f02da47ac02d802f096a1ecc3da91b90e821f4415881e90a6e10dc1d7880b9d3e202c6e044b580ae016c41580b5046e07ec25a480b8212392a25ac80b096925ce74f8de91c0e04bc436480b82de05b439ad1eb0a671b2c1fb44b580ba05bc0b691eb005e39b40f48e47096a1f3c29987a90e860ac46de81091d0615b6322843708a914ce0b7816d23d60ebc73644b5a3721d0490c82b10a6636f41e08109086e3a0a02dc02f00ae010c41580b5046e15d4270816d099e05bc108821b00b61cdc39a87392372485c3e881fb012647ac21691f102de05b48f584b50c8a115421b8e711d164af42538eba896b3a7c74184a7257a3bf2049c4e109ae133c26e918d1c4601749648e3124ba37fc14f8e4280b7015c41580b5046e024c02e805b00b2393c7058e3103f639c2049c21b005e015c41580b5046e02040f481fb0126393c7158e711c623e34705812f1bd5024e13681fb03d2086c02b882b016a08dc021816d02de0e7425a84550f9a485c1e085890b2a024c1d191eb1c3e38fc5958e22896b0e740fd81e9043605b40b784370872024c8f58e1f1c7e15b41288db48127086c108882b00ae02d411b804309c2133c21691f11d3e024c71f8e831f1a37ea049c02f012603bc1d787a512e6) (q (ReplayFast.packedGroup 6 0x1741f28e9b006a0fb476b8ef524a21ebc39e8087252e37da043c0b51d8e0fb476b83d71d660fc46b583e51d363bd492887a5242e0b9c77c87ab0fb63e347788e81025a07b42588e6108fe10f2042c1ad016a3b1c0b684d702de07fc6b583ef07b23b5c75980b11de202140a6802b1c2e4adc04340b1816a3b1c0ff8d6b07de3b5c21f83e51d360f64759858f0ace06b40b6832b067205bc0b58df7007a4a243d292170162385c035802b0a96071c15c8155061a048221fc0b51d8e07fc6b583d91d660fbc76b83e51d36159c8ff8e81056637dc7ab81ef08fa11fc7308ef9087b38cc70b43e5816a3b1c1f28d6b07c6204a15fc0d5006502d605a82bf01a2369205acd6b016a07d471d43c582da05bc0d7807b005502d615f8da5087a398405a80c7087d02d615f8da502de012c0b683c5035a00ac1d28eb3087a398419e83331ba2095405a43c5878a150470b43c5890a10f407e83c5092e37422a0c43d1cc201ac21f44978152020c03e448580de35ac21e81e91cc110f621e807300da01ec03b8dd11ad63acc21c8485092e385c75984d709ba1b2c76b84a108fe33ea24bc1fb1d0112164098d6a887b0f140b7816d035a0afc6d2804b00560e942258eb31ba210e48f580d11ad607ec740925d0e7610f471883f8887b0e9475984d709ba12a470b8487131d0f1615f80c91b490afe04883c51ba210f415f843f83d235aa21ece6100e600ca15fc3c51ba2024415f43c581220f146b5843d08723acc0378042887b10f473080a908961384267809108620cf419583330466095411f8bd1012a2cb221ec3c51ad602440368042878b02a4225809100fe03621d7c50f03110afe034804284e7483c90c42378b6646a441c41d58b8219aa0d5c33323bd06a60b2843b08723ada0c0c07b1c5d05ce260853082e34974251416589c2135c26784dd1b921f8c21b8dc4821f07a40ff8e5c81bf1b2437840dd83f6391a006c033001e00346a28073021e0cac19e80dd021e00cc0068d4500ea01cc0388d51067a0ccc0f38d5502a635bc12b82410d82037a0a9c01d003e167440b410f806600346a280730a82354206fcd4b1aa2357426b8333067213746bb82f50952121c1628bb6801b00cc0068d5d00f615b46a840dd8466209c9644093884208ca006c0a901b2054c00682431ade16a411c81d51aca35041f08d59012608da006c0df03aa35946a083e11ab200ec0198d4103aa35940a980771a9600340e8833d01520ccc12d80df00aa03740498d59011a0fb46b38567021e1e941d7410f8b1e0e7490b87450e3e0f0c057810b0caa24f2049cd590cba024a06ec00f01ba1a8206fc0a901b1003605480d9089600cc0a980771a9607546b2839d1a82023469f80550a5e037c096816502ba35546a480dd006e05c40068725057e1d1c059843f087a11046b7817309d6149408787f282e7066c1c98bc8821f16a43ce8485021e0b040ec417182d606a40d588fd110205c40b985030a4a060408687f281bf07546b2852f0066054c03b8d4b1a82023402a816b03460e4406f80b30e921ed41398d6f0b2a285c5568105078909ce01980551a820234059874d0f16054c2d4827323da350419e832b046635ac10f8b2c81bf07546b2852f02d6068c1c8803302a601dc6a5839d1a82023402a833d065610fc21e84411ade16a424b8d490c5a197413982331ad61e1c10f88b501bd18b66a0833d065605ac8f682331ad6087c54789f7020604c4593830f1aa9125e00788be84e718c432e8273043e35aa1d7d2891ab1054e0ea8d6507760e746a0808d015200cc02a800f067a0ccc0b58d5104aa01f40d3859b047e054c06c852f075e10fc21e84411ade18b43158497024a0b040e7877b01be1a8645f8d4881bf112c69f80370e4a037c0b980ef0f3a28743f98524892f135c19984970e0118b632f854183d6359a1d7c23f0b361df405982c10e9204943da862c83ab02a406c80330ada354403b8d4b08fe12ac26b84dd077612846a0833d065605ac0ea8239048635bc1d782331ad6087c54e80ad16ed0ebe2d492d683ab00cc2b68d5100ee352c25584d709ba0eec25083af03a2075423f8d41067a0cac0b582331ad6087c5a78a9d020628140cd8b5f04e211b45c641d5867a02a4199825b006601dc6a08055001e07542a0821b231e35322a0d2711a9611fc25583bb0d4247c41fd41d5867a02a4199825b0cba171c01981d500ee352c23f8d4100aa0074007801f0656133c108822d0b02071c35085410bf91a8620584211ab200ec158873f0e86485c3d4924b07850ebe01980771a9611fc25584d709ba0eec25083af1ade11045ef43af806601dc6a5847f0956135c26e83bb094216a41d78d6708da2fd48f6864b1ad50ebe2d483af1a8115b60548033001e0cf41958333039608fc12a92c903d6079c6b38d55104e15ec11981c701b219845f6827106262f1225ac6ab093d0ebe1f1865f1ab208de8f680938f3235aa043c47f134500ce02d80d70065016e021805b012616a404382371d860ebc93642378066016c04380930b52010c93682370b0201140e381fd061a39d211bc08703ee000a043c56d096a016c04985a903b608e411b8609006606bc04381cb0d423a2c405858f00c6023421c92848d4305bc0b6805b035e1a84015854b0ada12d432b80930b52076c11c926d0212) (ReplayFast.packedGroup 6 0x1d6a6dac27b0d5a0bb2035c06b024d36c687291d70dfd36a612d82550b523696036926c92df0e344b74da18d5a20923ddc5ed0f75367e359811d05dd3676287920a9b331c848ec4d95a3ae208c0eb8077094935fe13d8d55049e1b846bf4d91820e1a5c1664d8d86120bfc51f41118a360e3c0884d89866e0af26c2c3611acd360e2f8856c9aff09ec12783850dc61f926bdc5df1f0535de2d286b69ae71a4c30486fa92df188c310896e9adf1ab409486f09ad717cc11844218e06185c21047a1a32e4802088c7a10222202a6b3c5ef0de535960d989a29ac3081c1c6861f090a23c42d691a49abb104c8924d59898e43ca6aac35f037a1a3415b47fb8cba08ba3b3c7670dd1091e19082470591030e0b6827d0ff5030606180c09aa3117c1534d4d8ce210f211ac35f0bda06f411a4d4b80ee076a4b9d1b50bb502c61c4827b0b822cac8fa86ad12e61b5435a86170c36209417682ef098602c4911802902451e860ef87a100e61072088c1110f4201dc0c84d49866e0ca419e88ee9a8b29ec08589ee9a830cdc19482b6818303040154d3f947e322c0828ad8964f09fc33d443d887a129a4e3c2b70572013c0e249c5938a271c2af493d927a2c9c2af4bd18baa2dba595c27f0d0a47f2593c71513892ab635591fa934709f401549738d1a1b3a4b7c35f0ff6467413f855e927b1c544e348fd8c3e19aa47bc84d001e011c8e483fc91e3095c46a825a91df4674958834291db012c41348d580e649b2467c27f0685230e1d183a507e923060858182917f0d0c8ce820b0abd204e1af8812916b06f41184881809a0ee243fc021024d21361ff83f500de4722415c06d03ad205e103835f008646541164813845e204614e83429017146c1c787048fe3188c2af47ef8c3e19923f3c10b0a12061a3f2c55f0fc6074c17647e38d4e1ac42af47bb86be06f43d6c207045d1eae30c861d0abd1df6033877c8f4f0d4c95a4213869a084a19cc58b067106a622581a88f17113494547898a124afa3c3c34f21591d4e1a987348adb0d842b6454186ae15023a6c03f1f09129e01e84a68e93169c7f3429786aa0a5a39fc57b038d1cee032829e8c2b110431c85950486171430a47398b060f5a1e2c3a507891a6e029869a8e6f014c817473589de4aea396c6a70d624ae2395c51307121c02350c4f308c614c2343c61f0e0518b66cf8d9d09c5184e2848105030d15b634586ee8a8313c40bd44e186620c942f9823289631aac36844978bf61bca242c38d0c3e1bfa21fc50d0e021bf41b3860921920622212c6a9243d10861c7851b0e061c0430d921e883b0e3c8e242cf883a109427142cd859e0c7416643ed8b8a184a1f1c50d23c606121ebc05107710ce62b187a680b305b40b7805885a7171c2d3862482b312ec36a4153884217f20a6c04d07fd043e1c9896481bb110475340b1803e48a204bc0c9006501f609084a280b306b4025802a80ab15fc1fc40438086003602c800d021e0374173803300f600be02c800d01ba16041738033001e0714108807d038e0aac154810f00e601dc02a833d09ae0ccc26e81ff1d5a37cc6d08e131b9a00c40978097005e0fb412d8ee509523bb412180b0812f023475685810656133c22084391dca3b0c04085c70cba1cdc3a086f10fe2025a06ec1ff1021003602c814d001a359c1739278805f171c02c833909ba043c2d4807d1fda07fc0fa8ead1b9a384c71b805d0b020b9c0198da1003e003c017808d2446071c15482ab1be619ec0979293047202cc3a48739010101f60ff815880b315d402c81ad05ce00cc00f807d0b3e03742e3865b24c5037602c82e7029a00341eb80dd03f63a0a06ec05905ce00cc0a6800d07ae0374039807b00fa054c35f81fb05a50f5e360807d80fa054e0a6805905ce0034019807700f201c406e81531b21021e1868315024901f60a6805905ce0034019807d1b0607ec0f48e031c02054c03d80731c32382c3f78db080fb16e402c82e70066003c2ba81c7029a00341f1843f1f1a054c1868315090a01f403a81e9010d01f6019807d07ae0362242c33d066601cc12d81d8887f15d402c82e70066003c0e3801f029a00340d6833d06660ce426e82ef01ba01cc0ec825b0b8e157c342867a81bb07a406e43e380b20b9c019800f0aea071c365832b06721b1415c84c31de10b9e02582e680b3053496480591a9a07cc6aa8e31029a07cc6aa8d4b09ae0ccc26784dd0d961b1c36084a31aca35cc6bb870109020f8c330865b1ac214c46b785230df234ba1f1c14d1aca120426b84cf07c610fc6b043e387ae0f8c6ae8d5900ca0a7c01f928680b3053496484e109ae133c26e81f50d0e38c46ff80590d961b042518e351c8604dc24085c1090a0f5c3a9918c890b38d426b84cf000610fe29886590a4634b21f6c33d06664a4c86f925c85a7380c6de8e711cf2363409b82d287cb0fb41f28d66887b1cac3f243ed87da39740f18e3687db07c40fc8e1e87cb35440f28d4c85cf160411581c4829b020c02d40b581ea0af202dc0d701a2016a058c48717bd021e26e84d701fa128472c8e4f1bbe021623f813314e1010e05a8ec700864b0c71d4043810a003c0258042810b021c15980851dc202d476383ed1dae0f5c75983f11ad601740438df7027a1ae43a98226810f02d476380851dc20fc46b583d71d66))))) (q (q (q (ReplayFast.packedGroup 6 0x4cee3848d28a5cb4b94627533981a210ba036c06d03b53bc600d8ef0a66f0d6415b8398a66b13cc9248530a3e70d7437745938b2647ca999c77924aa061a998c78724aa184a997c35d1acd4cb61c686fe9f07178c7c1532b815a432296bc34f02f1062e1bd818aa53307040e1800f0a8a49b26dac30d1b6902c618680b08fd7018c3f54e7d86c64b5a460c373118111de1a79298850b0a1423b474980f21d2219ec33d0086173c1958232806300c473e479f86ea1e7a05cc07101712ec61ba8bb0a6534c7c3b4532783ee078488b53258d66127a991d2ef0fe54c861a9817aa63f1d749864f3d864a0bba6f5cdeb21f207a479e4deb83f637aa98ec5010a0613f458c531b8b060ee298cc36d0c254c5e2d7855e910310a444053159c66127a989c1f903c6445a15bc32f064a0ada072c0e501e94c460f081f51e6d4c2e0d6930aa61f130c1fe4dc59b8a07ec0ff8e7ea61b0d240bd530b836208ba984c5810c093d4e98481fb03fa3d4a984cf4103fe44ea983ca4b095a32e2982ca77095a3472981c377177d37ce6f9930303d607f479953039be63cec0f38f428aaf15242ab53018bd217bc1dc4f39a6023ce40f08f2aa60307d40f490aea5ff028401552fd8a9a156c30252fb8b0220c2066c545019922fe1af88be9abb3574899473586aa1cd2440c57f11014be613e82bca5db2a3c97652f7a3a2061a408c2a510214bd697a92f703ca07e479c52f79e5607c485752f5a1d23d4c0f1911c9ba30cdc19482bc80e701c40398dd0a5e715fc30252f1978e1f9c5d852efa322482a4d1d19d13460d0a976caa904be2a52164c36905912a3e132826b151d122627e848890ff006443f52eba4aa1f9a970c37725c11e861c787a0a183430437c90c2a5d30ddc30942e582d60b940c852e78d36460491d842ea5cb0c1c54151d9899e476402152e384ee03c47c292e303c64b027c2c277069e03c46ce8f8505294b8e1bd81031d4e3672970d1910f2604340c18245058d4a1e13b92869d6f15d42be86ce9a7f351469f42e585ca0d0a6a2ceb71a894b361c78da104ba049a172c2e525994b7e0e3801b0a920a1a96ed0352086079481452db8366009c00e812305e94b5e2fb92d18d121bba967d06923021bb23d0c16b0dbe46743d052cd81ce19e414352cb84ee3e261b98f88a58f15f43485195820646528e9c07723a53d360f28f4c9d370dd474d52c5836e2e4a961d06923021bba960c3750a1e040c71bce37030d4afe3598122a57b0d7490ac37d24294aee1a38298a56f19f425586930d994a5e3529296a56b19f436652b18d4a1abc8a252978d5e4ae2945c23b058d4a1e102834d0e4d491e1a886e89da715449234cf185fa0a625e8cbd119e22e542eb8d3697a33b4c2e98bd09da73b4c5c9528599261f9c696469f86c61a7a93cc363068549de11685c724e316042fe5263a4aa1e1a165c2fd05954966048822ca4a746ac3c34f91869e03c47c88786a4a30a0c176447788ee19ea8c3c375230e0b4274dc5071d35091e12386faa497173c914c67d0dd1487e00783b8892f0d8c24b4eb39d66272290ac30f073148062f786eca3f704140a251c589ee47128f5c5091a5d47662e791d4a3af080c0e58254a38b17d48dac6890dd9002e27b86f30de2178c2fa800aa35316842af4e17864e0bba1c3c3871c2d077613b81dd0e6921061be86ad108146561b9879323220b1c0c181cb0152095272ace550ebd463633e86cea2fb16046ef50df83a20952856c281068541b6103919b205f08bc025873e9bbf01140e343b18b9e19b2089c6b302260ec40c08dde8fcf0dcc3f34fe780a61d2a7c8c75f0f220a527c4c10b0a120b2c87581869f0b1e443b54f5790761ccc3c34dcd89e20d5c6e685409e6b08cc1178efd809610d2024c04b00920ad277cd2550ea51fc631087f09deb16a43124ef1801e03d2725d20d1c953bb615c804f056d3ba671d86ee9dcb143c1bd8186875f0dec1d74ee1808e10ba76bc4c307fd36366c68c630606293a769c5d919dd3b1e1e383fc9d8715ec2bb82ba9d7715f43024eb7820e040c5894eb392be1c2c4e64ead836206bc12b47058a2e1c12753d0eb058d392e15a8e4b03893a7e8d081c49d371a5c37d47e584f61a3434287e49d2f1b8c9294e8b8a9e17fa741c119022a00aa740ce7100ee095273cc35923c9233e37088ce9ce3096c12a8e6d8b5249b2730c36122b51e8627b86f30bc61e8272ec47509c539663b58e558eb205126cfc3871b3d393e1c4917c9c970ad42c282b89c870e1c1764e3f80f2049a191c76f0645086610c87269c770adc2c089c69c6f1dac3ac81429c6b1824717c8470df535ce6b986ce9c5714640c84e278d5a0bba70fc4c31c33170436b4e178a3204740c84dcd8eca3732709c3830731382e1bb8379163d381e30d86fe9af7185c6bd4e01901e2012409c06900da09523d0c6dd104a1c0c28d85a50f411bd636e835f102608bc26782ab0de937261af829d1b9137fe1dc8fe5009a08b26fdc5530ab218926fbc017005203d2347c35f0d1e17dc3774df383f607fc0f490fe9bd7079c79a477986ae1de26f4c4730d4a1a145934ddf897e12926e8c27b05d5373641e86e89b9308941a14dc59aae07f46b44dc1866e08b2422c8451b2136f62d6807303b511e623c84e28eaf0d5c3ab877885470a8c1a14db98f26) (ReplayFast.packedGroup 6 0x7ec0f480811d0a399c7c68e311bfa04bc70d49719dce163c950469980d210342e783bd000e034c21586670c621b8c19f86e1065a06b42bd8efb0eaa10e434c8dd6877b001c069806908561b8c37081ad08aa3bcc20683bd1dce15ec328897f26b90ef6034800701a610ac22a8ef3081a0eec2d8864919b610e41fc8dd7008a0ef42a281c5067e0cb434cc0c704650ef62d880d3077610ac1fc84d509b607f40f58e851cce3fb43d884a91c363bfc2438ce8800f034c2158069077a10dc003881b08aa3b8c31e8cfe88ab1b8c36e9270800f034c2158069077a10dc37186e10dba06b431889710b02181400389892289001e034843705ce034c21586e30dba16043028211000e154c22a840f03fa07fc0f58d8f1a86362c26f91ff008a16b434c8dad038e36bc4cac2891a991156034843705ce034c21586e30dba16043028211000e159c4ca921923721152003c0071b4526562c082e7007a00ec6c08df109be07f46c74455886e1f3c22a497181a610ac0348663077b10dc37186e1035a15ec1de855f0b8219144ca43bd8af610dc37186dd0b4616d42fe881b067e0cd412b83bc9037103431b8cda877b398c322824117c501a6069842b0dc61b740348e990af638740348e9901a63a4c37186df077a18c431b92d91d410ef60698e931c9a3a8421b8e4d1d42165406983bd00d23a642bd8e9308561b8c37081ad0eaa25c4208881b1b261ee41e0805d1b8539361de85cf00d23a642bd86e3067e1b8419681ad0b3a157c00b81c50466042472681e91b87031c6ad497180d23a642bd81ad12e216242ce85a31d4239342e2925e92e31b8c370855f0b8226523aaccdb12e216dc2af43bd80d23a642bd80d31d2606b46e184390eaa0ef43da475580c61b8c36f83c10ea2162475086158b8218921dec4390dc61b8436e86df0fa21d5422c86151d4216742af815793321c244ce406981a63a4c2c780691b8639a43dc880903fa07fc32b8e6f1ab647fc9a485b280d33a1c2c780d31d2607f40ff81eb0cae39bc6ad8e4d00d247fc92e93491d4a16cc4009217077a1cec23d847d1c123a540ab82db02cd3a1e0698e93086e10e47508dc3021239ee0f58e4c9cd3018c21c90b89c3b37e474e4e1181a619b26fcc5c10bf937c637186e10dba06b417385811b46157c2db85fc9bb3159c2b78eea9b33034411949d580763a42461c0d11b4d1a66206840f1bf20b9c6c046618b82230a069c0d3095619841dd80d707f519fe155869087df07fc6b641db88fa39aa069c66101a6076c1f7867d0dad0fbe1f780d30cc2371231dd1b30a49076e0ed86610c763b5477586bb1ddd18ee069863b03fa39ea31dc0d30c76034c0ed867f0d763a2233fc20107de1aec6bc463b83fa3a1a069c0d30d92076c330863b1dde3a942c7934901ae35e432a85b3100646e492d463b8d86034e0ed866107763b5476f858f0d7a3b7474a8ed50ace034c6f884a72372200c32a85b281a7137c15490170b02034c1fd41db88da076a002c5670ce216cc40191b9245a4d4c94483ad0cfe00146b6462da48a1cea0edc1db0cc218b476a8ee70cc21b8c36f863b1dea397a31dc6610c751a563738eea8c7707a41f78d688c5b076c3168edb07de07fc6b846359ba63a740318567253918b637186df0c4a16a40f58e5b07de07fc6a941db83b618ec36f86f91a51137e0278f8a87db47fc36a41db8cc2076c2a28ed50dc61b7426f8eeb07da4b4c77143ed8df218d41f644df8df21b2473f832d066a1b7c1cc86430726334a0edc66109be076c31686c90d3118b60d686e10dc6157c33086950c591a661f78dc48d2b1b7c31f86f913b118b600b81c705121a4c74c8eeb0ce210f46fa82a90d9d076e2c081db0c6a198431d8ee283b719842c085610b2e076c77185b31002485c3a880cf1ba5076e2c2856109be19840ed8eeb0df20fb636e86df0dce34f20edc5c50b2e0e7436f85b31002485c40a873b0ea218b439086711c3a376403886990d2a0fb41f782391aea076c0f88e688d33471c1f78d748c5b1be44ea44df8b2e1a4c33083bb073a135426d8ed51d2a127c2b384df0b02161476c8edd0c66171433885b3100620043fe9217034e1cec72d86d31fda384226fc5670dc6137c37084d5099a1b7436f84db035a157c6cc8ed905ce17f4316840b007618fc34c92189b3318cc2e2884f13b226ec34a8d988cc315ec236846108d619842dc81ad0dc21b8c2bd855f0dbe189436e936726ca4d8c3058988a6cf1b747798979135a174c4d9536593a6276438489c4a6c71b7c4dc536188c219829afcefb01a70cfc19680d2a6bb16e42af46618dc61b7433085fc8857137c266842d05ce10aa9adc3e11d89034e0698232a6b30cfc19681c1038e16041195357a35206b42c385d126ab07a472f45db8b8a18cc2ed531783d6354a8d4c1ad0af646a22e8c6e30dc20e9498b40058ba200143fe41538dc61b7431886570c96358c0a98d6ca6a7159c92d51a98dc61b841d291a8a6a3032c6df534f9cae019c754534d8dc61b840d683a30b0e157a9a5c569081a0eb29a4c5670aca3a8a139c40d0ad609cc22d5347862647929a2c50f06f23ca4308876f1c5d4d0e23385f30cd125be36f896ea2b70d8427a915aa683040c90582fd1cb13bf61558efca67f100c2184777882600ec3bb533d807e06e2962d2c5189d)) (q (ReplayFast.packedGroup 6 0xac46e383ef02123ae42c585b2800b06b4002808102ae35b42c0815f8ba24c5a0abc15f02ae230c0af81ef07ba055c3718ef30b4e159c05c86df107246e4401882100de16cc2c881711cc5055e1d286e30dc206b42c085d10abe169c0ab41ef874a1b8c37081ad1d3a3a842c085a70abd057e0d6815f1d3a16042e88e7a82bf162c05c863d0ace16cc40191b9107206b446182e70b0217442994081800a0e9405c844b08561b8c19f86e1066a06b47718e9905ce16046d185d10abe103c72f85a71dce095c45c4005800a02040af8e990196373c06887991b45057e0af8ea107ba39ec0d686e10dc60e942d3855f0b0a3a5475180b90c92158c037881f058207bc934925d1c123a942c686710902201a0f7c1fd1cdd05c60d685d10b0a207c2d791c90766135426d926902e1057e05c840d0c92173c225842b0cda338a0abc1eb1ccd020605c8d691ab6158c20680812542200c8dc83ac810335a42c8858d1aa635e403d925d1b89001605c81571ab610341cd8d690b1618dc30485cf089610ac19f833503de199c5ec808104ae371403a925d082635e40028d7482af02e431b86090b9e112c21581570ac6199c1ea840d0eee0204063815f0b0a0ce46d640818c120cfc19a825b03022f64121808087ab18dc304833f066a0f54063825b030239ea1eac5cf067e0cb41198d930822087c5b8433987b24d2a11bc40d19c5057e02281c50422158c05c815f1b26104419c8e010bb5057e02281c50422162c2b180b9081a176c40688032541055e05c86370b9e3a6420686090172112c215866719c502e600380b902be173c0ab823707aa035c6b443d5a3524d7c6af423782ae02e40af80070dc61b8436e81ad07aa3a3c758839b0ad615ec29d8f8d082637b475e84a70f4a185411b855e8c2b16242ce859f0b463ae475f8e530b8a19c40d387208a77001c0fd8e7287ab02e40ab91a900fe37140f483d51cbd055e05c81ff0b62055c06b8dc482af14ec1ea81568a77001c06b8d5e88271b8436e85850cfd0f668dc880306710f5626a84db0b5e207c03d926905ba47241ea84a283df08e412081811aa5057e003815f1d1e3ad42c081ef1d620f646af8045038e0a242098eb90c7e07f473991ff05523af40048dec88270f646af92fb04220b9c6cb803b03de3ac432e84550816484c3d487430562371c08483ef83d6394a1ecc1ef03fe3ac20f7c58126c1057e0d691a902be3b8c2c085d11cbe07a41ec8d6882bf06b40ab85d10b020f641f7415783d607fc06b8d528173001c0d68ea923523b1405c8ec90b021744069c1eb1cad02e60038ea923523b1420980071d5246a476280b91d9e3a4c2b380d31cae207c93482c105ba383c76886710b1a192c2d9880124d61a742408ec107ba043e0ff8d6281a7001c75491a903d63b1205cc0071d5246a476286e10dba06b42c285d10cfe395c0f78e7680d31b8c36e93088013159c253843d237214ec956400781a601a4003810f1d8a163c2b381571d9e02e4764800902be366c91d8413055237bc25391b91006192c2d9415f81a610ac0348007021e3b140ab8ecf01720024764858f02bd104e0fe8e7682bf159c4ea91b91006104c36e8b6b19ca17542d940b985ce16040ff81fd03d6358c73b8e57008a1ec426f93591da226546f74009842201a40698007021e3b142b38ec90c2a3b342e286330012366c209897313a9002600380d31d92043c76286151d9a18cc2e2806902ae3b3c2b3858f073a06b4025866703fe07f40f58d631cee395c3d88ed10ce20ce4401880123721ff490b84a70012213c1e1873b0ea237bc23d8e0f1b96057c05c4615800e034c7648069021e3b142b3858f03fe07f40f5864b1ac639dc72b87b10b523b447f6862d1c1d08061008d6282af07fc0fe8d6323fe39da087c0d3085615ec08786e30dba37e2087c57b000e01a406983bb0dc60cfc3708335035a3b240ab8ecd0b2a1714087855f0b3e168c7688e57269e18546cd8257048207a46b180c71b9611045ee4615834e15ac1ce89d50f4a485c390924d0ce23b043628ece821f001c0698ec902ae3b3431c8017104e0cfc1968233066a18543348e770732043a0abc5c102ad185600380d30dba3bf476782378dce26ca0abc6e30b3a1b7c31240078dc61b7c00381570b3a18520abc069046e103420781571dc60b9c6d14157800e01a411b840f0dc61b8436e86df0d3218d417385810a6635f491187eb0872055a31ac00700d208dc20786990b1e103434a86310e7a10e431a469581a610ac22a8ee30d320ef211bc00701a610ac1dd86dd046e11543d78ee3077a04243288e5f19ea079c1fc8e7f23fe1a523d7c0d3085608dc22a800707760cfc19686df077a1a64048823307f2011474f43bd8dc60cfc19a86df0c4a18ac2d48254846f001c0348631046e38441738da3077a1a646be473d8b1e374c04085a903fe07f46a38dbf0f623fb46ed8db3254a1cea34cc1090a6607ac0ff80c71aa514ce0f58d8a877b159c2c792451cd108de03486310a6600ec0038237077a373c0848e5e877b01a4069842b0dba1b7c0f481e71ad239fc8ff8dd924321ea46738ce50fa21c2422d40819b9e07ac6dd400780d2001c1de863101023bcc1738dab0b823b9c11bc58f0ace08da040c00700d215ac20686991ae2017401a92190f5e46e439e880312e2) (ReplayFast.packedGroup 6 0x26e41ec83bd13761c3c4ae43d991521c3c44a43bd86f625e448c886b057f13bc998414f803e01ac27a814f044f135c15f853082cf13d436e83a70752089a0a7c6dd02cd02160428441086e3fca042d11908723fda035c3e10dbe007c1ec819d03420f84289853109e626b41d2802907460fdc727814f00d602141388968810b37dc2ac854b0bfa26b41de80850e2a2542042c3a50ba6113c8b0916d20aa021484d43e187c20f9c4ee8715034225b21f3c7070e1e06844b443e193a6276438581a112c90f6615f816687ab0e941d18b6907f50ef64a5871512fd0ece288849e875b13d48db422782d6089a19dc1f703c2447219cc51109410cd63848968854f0dfc90d42278a2a138a100c103020e228a0f7c35b23c907b64d689a70e1a26e20a7c517029d059e1d383a902cd076e1d283a30b82130c04583fa82e313cc94641678a5a14a4271415f91ca221c3f3825d11f5054e1ac9346829f0e941d484b4829b13fc27e898e821f14ac084c6df0a26465a069d19f0ef1031e28986a0808301040a640b98b1a024e2b3878080d30b5c0a740678a8a153c300403582aa01aa003c1f3226100160038067000a39dc03481fd1d89001601a800700ce3b040028fe705124d3434d82ab1d9e3f940348ec50aca024c766863f054e1b7436f83131a52349c3858cbc8127169c2d485a51d524d3c0638ed080d300142dc934c80cf001434d833f065a3f942118092806b00141f08067000e00d4762406787ce001201ac035000e39dc00283e9040100d6003800500ce00d41f4810e80cf0f840024035800a4d3401a85a3000e4d6a01ac007000a0f8401a86cb1d8900d6003800507c2034a003c4d5000a161c01a83d307d2136c9a680070b5a127c34d80690b623f9437183a30dc2488c6a8865700ce346c26a84db093e07f405c8437087639cc7558ebf1b8e120470682db02aa059a033c4d5000a161c01a83d307d2136c9a680070b5a127c34d80690b623f9437183a30dc2488c6a886571a0e019c05cceb91dfe11f476d406780d200142c380351fca001c37183a30dc2488c32b869b0b6235440fe840b1fce019c11c92ae80cf20ac5f18265048632cc1859350800f001434d80690b623f940038d510cae00d41e981eb1ca6399c21b8cfe800f001401a83e900d2001c0f58e5a800f1354002803507a60fa426d934d0b4a127c7f280690b62001c2c4869b07da019c77b85f30171019e2b28657017216cc2f988011d6a398c113921700ce4932063c671249a48bc34040b98cae346c0f581db1ca501a601a8007000a4d342c3869b074601a41f583e91dc63f942f980b9018e032c1de40c79cbe0cfc19a82571dce19141208bec81733b5475886e30dc2135426d92230b5a3b9c777849f086e11f467d406987a6001201ac005006a01a405c9357000a4d3475885a303d2394a05cc1ff00d3001401a8587035a357c8d4815e806b01a422586e3000a0e8c3708587006a488c9a685ad0b461b7c33581ff1dce3bbc322810880d3112c371800507461b842c3803524464d342d685a31ad235c46bc8657086e19ac36f80c6806b00149a6858700d200d40a986451ad216746b8403580d2195c3228035000a07b49a64069800a4d3403480b902e207b62ce935482e3001c00281e91cbe398c73382e703f6362c724886d1f1a378409e83e71cb502e619f83351aa635a42ce82571ae210dc12085b717c501a60ff9316800f00142c381ad000e01a405c815f02e2357a0afc15f1ad105c60038069017235a498b8069000e02e46b48649000a173c225934d0b0e0e8c37186e10dbe488c2d686671ae235e4084c437018f1be468a40b9800a1a6c2e7833f065a3662034c005000e4d342c491a90b3a168c32883eb00d1020621c84371bad01a66af8d711aa6171421b824124ce3e1a003c5cf000e00149a685b70061001e003807f089600149a681ff26ae19441fe859d0b3e168c01a81e909aa136c24f8e531cb610dc0ed8d06806b07a47334007800a001c01a869b0b9e0cfc196823301920ef201ac00507ce173c018c44b0cd9001e00283cf08960f9c03f85cf269a162434d833f065a08cc333865103fe07a472f85ad1b8a3bf47588eeb1dce3bbc1ce805d0ad210dc2e286710782264486d4005800e00d440f82c100f616bc8d4800500fe02e42258335067601a48e483ff092a124c25e8e1505de00c46fa82a901ed01a60ff8004806b001400391a903fe4d52003c00500fe02e422583f9000a001c74780350172112c21581ad0af6020475a856b081a48643d4880f00d208440638eb90c9a0422063c63724e501a60038e8f0172020475a840d000a00d42b592190f4a15ec1cd86e30dc206b47c78827002e157c2d186151ca63af40f682ab1ce5001605c844b0856001c371833f0dc20cb40d680050af646a47478d5f1df601a40408eb5046610340848eb90eaa031c0ab41098dc61b842ce855f0b8225fa040c0b9089610ac2e0845480d3001c00291a90172112c21586310ca2115475a4005800e00146af80071d620fbc00380b91d1e3ac40348eb50102365c225842b02123ae433380c71036055e21d8dc68213001c05c8eb100d2112c084866d077902062b387770f320fbc75c81091b8d01a60038e8f0ace02e4225842b05ce11540348d970c62084401d840f10721ea48dc87431006))) (q (q (ReplayFast.packedGroup 6 0x87c6c3407383c207d46a9404980120e14103827b049e030c0b7833d009200ac03990de83570e0c382415780a61a6c6db874a829b180c2bf842c8213002404d92fe81bb4c1c65d4081801216046ee405980120164019406b802648f2012c0bf0345007e05f838b239d002600489a70356053431c8711137100260d580090ab2152c1d383a300d614ac29785270212007c8cb86dd01ba02040648669004a10b430240818012020206ec15712a2176c4ce401f80d614bc00f809701ba26222edc70b1331042600481088357002432485db00d614ac2938109835604222edc5db0c9318e44dc870f135918e60ab89568c5b0e2c85245b18a261bf21d4c37d0751154e1c18634892b0dfc8d241ed88da07520abc15708da06844d38553034207b21d4c30b1ee90e961d290bf03f63cba1d2c1f303ea3d12100c37b0c2506a640c81f303ee078487f41718b821b520b2c3830dfd055e0d089a702ae154c0f641578b820024335414f867e18e2040c14f01023b342208dca829f00241d28eb902ae3aa206ec009074a06a40b280dd1d95043e051842c802f4c4400140098012269c0ce810f0c5a005c00489a708c605c40a784f30b9e010c084820113660e8c1d384f3085a024403585410eb646441d4896d10f622cc98c84b913850ea6035870b112a21841bd86130972257219ac1f503c207dc79d4017802e043e0048648802f255c087801713721c2c4d9402580d614ac0648024840300240cc89a6804b007c0199197065a0cfc002822c802f00244d3806b0a4e14ac316801f002e009436e90e7232e029c019410f8c5a00244d3851308de01ac087833300861c042e781db8d7e19b2014d0a703d23c92004c0090e22255c0cb862d0c9a0024280802903b61c444ab84eb0e120534100867f115e0cd429285b10fe624948c8842b2416250a100c62d0c9a0024280802903b61c444ab84eb06ba48546fb833504020c4c24a433589561982100c5250fe61fd48c8875d10d611dc445920b1219076e0ed862c8053192c4bc80090c961c441d48029032e2272014c00906f6066c38485010c9a18b433084bb0b8219b4014886a82c30c4c3459336805300a40c387690eba1d4c4d985f1119900a60bf810504024af44df40098c9a18b41f0862d029a192c4c285cf00120cd42f888dd029a1e9c4ce40098c5a053432589850d3218b40a6864b0cb6173c4c284e70c9a18c4014801f0746058404a88dd06b6065c2f888b313ba140c1ab819b242a21ec09089472416040c1b987692666424484c883701e2002437441618c5a192c0a68017004a0584053835b032e17c445989dd0a0615040cd92150eb621ec977894682c318b42e780430cb619341d283a31b363ef41fc81fd03d63e947cc839702c11a66226899c88570d6421546958d264ad2326c46d0c59192e31684670c9618b40a6814f066a170433685f30c9a005c2a581c5000623640db80070626249233fc8770e1221ea19ac33513ba1c5c4b643358e220cd2325c62d029a192c326c7091371192e225814f136518b66fd85db098218b2324c1a1134d18f6054809101b118e6002822e8c6f0d4c10f817a8c6b0d741cc46338bae1e9a316c06b134e154c6fd45db8aa6269a2c4c13b2045154e2c4838f04ba16246d0814d0b120e3c28d85db0ab2154c014801f024e064438180bf0c51185625684510c0313ac2d845c58ed21d7423b4201840224e4082888e8b13176c87183830ad20e0c2c4839906ba05344d98713135916261c1814d0bb600a400f825d0246167c00b80f30aa60bdc936886b126a08042e284eb0c022484445891d1226482c25684510b11180607882771f22078480d458b861e162a2edc14d135a066c38c8956829b076c1d28029003e0e8c2e0846d07f2053428d838f259a032c0c8414d83b6147c0a68391034512d61c684b4829b11b40a641c98c12110a0b3c38f04b905364ab814d0aa6152c00f801703920c3c189926d038e000c0b386cb264d07264ab814d0a96005c709835b06b2072400185c1000f07dc00345d18d7219b22e2c4ff0a06225a2d8c5250f9211da2c4d1d10a490536014801f029a16240cd86b5032e048c2cfc389061e1ab42c5ce17242916260a6858909d60e248fa825d03b6187c6d0895d10c223ac44a815f86ee4cc20a6c5890512154c2a58029003e005c0a6892b0b1604b407882fd01e649b40e383190b824b720a6c15f125e0e0c12e819b029a263c43284ad01e24d040cb889682bf112c0cd886b08ee03c43ad875f23221d640cb8383074a0e8c2e081d507f20fd430f807f0956057c0a48f2905fa223a2c5c1db10c116264ab89190b0b0d642b5c3830ac515a61ac85628acf0c0c0db82771f21158e1898398828b03c40a243a98752252a29dc091264114ce7948401015a1134864452d800a1f52294c3630be21bba26dc3632199053e27b814e89ab45dc6b044bd889e45a225ac61f04b5129e2f887ac892b104c197839889270e0c12e445582064072215c30b2165108e27b8e6088271a2c1f7c36105710fb613d83891c4d0f9e1be82ea87c3170433643d9a32206121eac5d90f4d0ef61c48db4875311344a84167874a0e8c2e0846d07e901ae1ea85c100d5053e1d383a3246d01ae00f83a707460ea403586dd09ea059c8ad82270212138c288814f0342067493e80d12386) (ReplayFast.packedGroup 6 0x1f41f882170d820e5c36e86df035a0c5c4ed89c912461c3437c81b70a4e273a18bc05b07ce01f41f8830f042e1b041cb83170dbe14ac493894510f2273427485668a57156c2aa854d0aba06b438487070df2247c4e281b70a4f38f432d8e4087e3016c196839887cf016c1968562872f06bc0d68e4503c239aa10bc1af035a14ac2938e3880b700540d8801d0366008c02d835d0686010c01985cf0de6029a02dc3e7042e06c400e81b3072e016a1f3c21707ce0fc42ea88d311ae0d6403e871311a117562e081af035a06a21f8c2170bfe06bc0d681a90b9e03441f583f10b8210bc2ea89cf0bae26022eac5d90baa25ea1f3c1b1003a06cc02dc05b0685085e2ff88c3072e0d6410b88b31175085e1ac81af03620074013821f119a03240cb819b116609541f388591216222446f81210606085a466c1af035a087401481e71efd230e0d781b1036606b496483428bff010c2ff919c917f02fc12a48b9a15e07ac8744853835e06b481381eb20651e3685f821b1f5117fe1ac81af035a0e5c0d485ff1172066c0cb80d7019603441f583df0f1a0c1c17d83e710b51e36013801501e606bc45f81b710a61e3245fc1af035a000c7f090b7214e3e0485a8439047e018495548b986b20e5c2ff88b3872e0d640cd81af035a22cc01481e703f63c8a459c027002a03cc0d781b703c207d44298f0a8bff066c0cb81ad035e06a444488590ab6153400e802707ce170448581210bfe0c0c081908a801b06c40d9835b261600341a148a58bf60d8c9854895835e007401381b30246390c09342478ab6155438082470df90f9e0d7801d004e06cc1be889507cd227e34b8f8891330da41b588e08f1b078481a41d588d207521f3c1af03660f9a22ac6970595091e1c6862880fb067443381a1048e24544a98199113226bc1b68199033a1c2c278933108d6267c00e80270a2212e429884c9136a1cac355807c848f130448a819d08aa0d3c43380f10342254c123809102ea1d6c8c8931901aa1e3244bc30725c5091e433846b06da13d429883ad0a22267c998824509de091c4ba478d89ea14c41d684fb0a222704905893713160ebc79480a911f20e14954445583322262162c45d0a610a662348530848f13d435084630bde43ca07dc0fb1fde434a122c9b50e1e26a211dc2f71216063c1ae88b8831f22bc0c78914842f040c0e69072831f06c444b81b3004e005445780f31166219c0788de7068606bc81a801d042e063c090901d0206041c16288b1117e227a0c7c1af206a0e2c1c7818f121208fc7e6421790ce03c40138015115e03cc45981b1112e06cc6f3834306ce06bc81a81ad205237941a78277042e091c11d87790eb646440868d9d113206bc1229034848f22cc4338027002a22bc07980f11bca06b481481af206a06c444b81b31bce0d0c10b8367069e09dc14c867d0de2139427a87870eb6464441f8793021a3674123824587020e2c0c788e7048a3f32123c367035e40d400e802702422244452901d06fe1404162824711050a661a780f104ee0a643c6895323220e046ce88988477007401389670702048422a88aa842f0d3c0788277036206b438587110e1e085c3ad878d0f0e05d495d84e5012219f410d86f1045a235a10bc70b07220d9c1a780f104ee46440868d9d042e1d7c3c892bb0cfa08ec46186f109ea068c1c588fe918722ac1c58904842f0d3c078878702ea13942778217135e46ec4ba88c90be626a245fc6ab209122e645c82fd05f2217245cc8590602243a459c2fb115e0c0c42c4897915e225c013801d02d6048400a80f31166216c485830701e2378a459c16b1166216444483030206380a459c1af035a0bec72381e11c45225e199816b035e007401381b3112d22be00a8027036606b407a82b4915306cc0d691831215214e45d80f110a5228e2899234913b140c287850d1a21225e1758895a57e0bb2165c2770595223e17c92ca9117177444591df098e134c8dd83290b99222e19283312376132c2e64887889e111a0b7c5a124c9025e0b6816f0056025c954487b84b61c8412a48778abe1f542ce83f490db096c75680c090d739543bc481990321d6a432c20f1f05218635486232659213e3858c9a8103081c0404827840e473c040c2552336020411648219cb2061a40dc3610de120668c88f28901f4cac794480d9c6249a41fa422985b620aa112c22504520d0a403ca7714961c2c53c48018de2131c2678701233a10923fec3610fe31a2c77447e58d364bec21747e386c61a7c73e91bb0bca157a395c6ad0e551f562e385a70abd1f2626085c10d991ebe35691f68f5b140c97b85248013002445f47ab801235923d4c00913451e660048e828f03002494b477780124ac2005c00900151d5600487e48ea300243f840c1801203023a5c00912dd1d0e00488ee8e7b00246a444218012108239dc0091afd109600484248e5b0024396472180123772382c00922891a7600487aa8d3300243f1467f80124a52330c0092505193600492b88c9700248904649801248aa31cc0092445157e004855e8057002401545db8a2e1aac37e4559967e0254612454b800a152c6ab81f31a9d152e00281f503f63892297c5a31b4914ae00281f703d63882293c1f703c2397a1d3c0051a9e08746b643a3800a0e9c1d18e3c874f087410d8da68747)) (q (ReplayFast.packedGroup 6 0x6b42ea802392a6008c0638397053201ca011c02304ca241438b88a88047259c473819f025a0c440ce854d072e064c494827712be156c27883570362239c0d6825f117a1b6400e802700462244281823d0eb620d496b8541012208b411883250b9e09743748959025625340628293021602b47e9423da322043411e8188833f097c45e896710ba1ff41cb895f048e21f449483190eb60d7c8c8819f0a5622423fec85d036206b412f88bd035e0074013807d061a0d7c494822d039a066406888910242040c83081f51e2d17560d485c100e5153642e8315121d0e8e2a683a28abb14448e4455b91321752123c389048d0b0e0d881ad0586016a2aac3150ff9153600e8027121a068a123c6b50d5a368412343a38ab615542a6855d0746257c4e6870f1389084e485855b0aaa15342ae89cd04262722039c55b0aaa15342ae807312be24f44e4491392c2257c22989489223144425c86a0921b4b3420e4073921a1c5c039490d92ce1c644e74397872e3aca485c90b13b61c344e7490b8e261c244eb490989821a82457c8af00f90e9e1c58882872f0e5c1d3896a91ff207c98a48fb86ba002a47cc66b0b8e19b2479c1bb0f5523be03d87de91d7161c26f48e58d4e0a0c17748e189da100426245778aee15d43764435855610d2009c013001e049a46fc16d0c960cf246ec7110e12294a46ccfe7085d001e0038002904f0e14103825503a21b741b188270c9605b4856482786c61b741c28207067a47bc41348d7a08204bc7a04755861a1d52112c0050449089e2678226919b00147b547df800a1f7a438c36110e10fb618683ec919315cc99e418b8a1e062a39ec3310e7920be002882e918715ec6ef414f865a053a3aac3850ea91e7e283879e91770bf47c248b3800a372239dc30d0e7522c69a68ff0902300144084841861e210239ec33f0e7922ae141867a848f06cc0d782469153031c47f465d86c6197244ac0a31ad522260d881b30dbe0e0c1a148838dba49e243ac875054d21f627881b1035a15043c380912332243a43cc38d068521d6064822c90e306cc0d6918290cf06bc0d68859805207840fa8f32801b003402d46f98d26223a32ec5f126150a660d781b10531129e1b184a687470e8c4b5870d12c11756494837111cd174632e82588ac7456c03e41138622044a1f8c34909de05e2175c0f110d50a661c683f0848f4b6c18882ec818f031c25c8247033a031c2888015035a008c03e88af064a0d7c14c82eb11ae09744ed870f139e1a844c080a725fa02542b1894106023ea410e8f808ac706bc0d986b305d90bae03e8247033a22bc1af8325018e0974175870b11b50bae14c807d048e0674457835f064a031c288801500461c2c38a825d13ae1a844c180a725fa176404a83091f510a6603e8247033a22bc19280c710ea1c2c12e8878848f0bac0ce80c7135e01f4186870b136a144400e802702ce048425184c90532091a259d1af0a610bae0ce80c700fa1aac35e84b3033a005401385d501ea0baa259c015004e1c2c07a826b11b60bae0d981ad0965031e2b180c70e2a26a2063c2eb0a2601f400a8027035a067442c832506be1c0406380f50df1031e2aa846f033a144c2a68015004e06b4063853125fa212407a85d105761b04426485988de067403e85130aaa153400a8027036606b445788590a62212407a82bd0d8e213242cc8af002a009c0d981ad0d9202d242bc2bd0d920ad237cc6c30d760aea2b1c07d137a0bac0d785d506be067c45585630df21d6c8c887e7077a250237cc98109de0d240d881ad0bff49640bd45638baa0d7c0d881ad014608b2175c19d00fa15540d7801d004e15740d985630d6e0c34457832505d60664091456380fa009c00e8563024e06bc0d685ff128226f44ed88750d2e041c83881e120fd17fe38589b48bab09ac46b4563835e0c3444a82f082e7144c0b9452b8a06482a0cfc16b033d149e3ad875289d313dc90043f18c3e095a1f3c1af03620e2c45f43a78e12259a1d1c7190e22275a1cbc7170e22276a0cfc6df071e4672039c71312c1016e0cd80730626067c02d832506fa063a0cfc05b00e60df41c1894505120c9418988a912821c2449d819f115d0c5e4a287091275084e38389c480e7016c1c0807306fe220c12f887c80e7016c1bf838300e6236c12f890880e701cc02d837f062e22dc0cd837d06fe238446f86db10ae040c10987691dc9084e1be837f11c20bf413b834d06ce1e3c1098726862f0c5c02d837d12621b6c02d836711924a1c48a431780b60df43b48f29125a1da40cd8d9d10cd077630880ad230901ce02d837f06fa0e0c1c0836700e6077446b89db124622ac4a08905040a1b6c1a682770e4e1da46ce819b10e907760ee805b06fe0df41c183670db20c5c2818397124e236c4a2890906a2081413b87270ed2066c9058878872f1c240ee431783ba016c1c183810e1222c20eec07300fa016c1bf837d07060d9c46889cd127623fc48f89c9040a09dc1a886db021a1d6c2788787033621c2039c67d00b60c9437884f709ca0dfc1be838307020d9c46489b500e622244858911012a4c843ad91910336367442c4073869a1b6c479893112ea08140ee405b87ce016c36e86df00fa01cc46b88db0e122342039c05b035e06b418b85cf0746034403983a703d2388218bc05b07ce) (q (ReplayFast.packedGroup 6 0x1f1c3ec817b012217541c48963114e264c7948827089a240c225897d03de35640a691a68713393c27d84d309a21ab409491f50712121430d86170b0517562938311061e217c4ad8893095a17522c1c52709d60d5c1cf83a10db21e743ad817b106a1fcc331867d0dd2160c44280268b07173c048852709d616ec2c186d5086612ac292841112ed22164728d4b24a1198e36785bb1156009a224c933073a0e7c3568e4f1b4247d427d86090cc622144e88997090a241c79480ad089122164d587e38d5a393c268873b025247d430d861700fa46d4013473b85063992331c893257a22b21b5c5270e221c64331836906da26dc1b5893f1b42229a1b5c36906d60db439d888d0d0e238a39dcda10d5a121439d46638a4e1c6438887170fc6198a441c4bf1bd215b4345831500fa1fbe35786d08cc7149c38b89b10a4e1c644d585270e2226dc33188830a46232c2e085f11cfa1fbc0d888f5113619744c348839342149c27e88cb09b639f426381b11c9e226c325893290a71b74730856d06c21a2c26484c70bd2177440081ad065e19ec37e861b00f9198e4d083490a4e214c25588670b821ebc49986630eb646443f3889b04c21a1c47a46638b821d4c4bb84610116359c27491c50bde4c3c19486830cc6169c6bd802690a7149c27e84eb10a61d6c3f9817b0ea6149404889770896359c8e285ef064a0ca46ac8d7b035a1c02429c52707420e748c887d709121a4c4128485113623d479489868fc7149c4db825d02ce0c941c688531356226c47a8d67130e1f8c4bb485390a6274243ec6af0d4a009a43bc30b1cf1149e29389a480cf019c8f648738c2e222a224d1e1089121c628c80970321124608587e7240a1242112c5c10daa0894903486790d212b44d04863931a12b4431485d90a212b4450485b871e09744c648559e5223a2429c6ab0a2e149c4e5839d073e48d42ed8825132e241c39d8609115a13fc056844923c20622413c39d073e13fc22147fd8c36176a3f1c44d0ea91f761ce839f08a2110a3eac9b10e1226da3ccc451129d0a5610d829487df0c341f74781839a0b323bbc0fd1c2d1cb61d0839d0e591d561bb865c89170e841ce848a8ea319a4341812a8e770dac1b688848e5b15347f4465d815a1972293c1990a4d1c162f792068a4f149c44d464d89ea14c2245c54d0fb2122a293c64d0982149c34cc46b075919761ce839f0a1a478c0c44527936e11ac2938977034219344aa870f135617042f7866c8a4f193427a84c108d614c428885270a1e1b6c1ce839f0cba182c22784430f8e13bc2a645278982193423584f50a62144428786db0a4e398434c4527833a149a34cc50f06f61b6c1d0839f09de1e7434c875b020a1e1c48d452787420e7c43984ef21ce1e7429388548cbb19740ce88628cbb2634287837b0db6041427786988c9b11ac32e864d0e0a26c44d086d90a1204144db84f10d320dcc39589328e0b193432e8705020a2682382c50f06f626c436c84f10d311a76123866a8c9b1304288853109ca132428889b10db2197426083a1073e1a7432684c50ee2482c49986b3094603f477289b68d3b14444d886d9098209743558367094603f434c850d130d1a661d0839f098a19fe3b881868cc3143c37d465d833a21a2162c4f305891936286850f1335192e1d0839d0216122c3ee87710fcd17561d0839d020a122a2b1c3610d1635ba19dc33b1171088e1118810818303040c8455f840e0c9c140822f2336012c01143ef84f60fba2adc2071e69155610384b5090a032435486a3031e08ca165c7871b720b2a2a6c39f07421e6a212c5e3004d10862f991b087cf17c433443a38d821c021cbc48108fa420a1cac20d011d013e027873e862f028c6ac42c3817e0962006c00d11f50a6600688268527003446f4247801a1f52122c00d10ed08f600687e2809300340244109801a042211dc00d0f3108960068780842f00343bb400b801a002a109c00d0ea906ce00687508183003406041b1801a10820d7c00d0e7506b60068424833f0034396418f801a1c12095c00d0d3902d60068698812f003433f407d801a198202dc00d0c9900ae006864a804f00342af4023801a00aa00ec225038900560298434801b00340138245004600540d8801d036609ac13282711202234c1c68097110500360138023016a003402d80cb0ac60e8a02dc027016a00344b080230ac601f2006c0230dba016c161835b001a0df41ca80d110ce21c411d818f060e216a05ac19b004e25840ce808b00fb01f413688bc80fb008c01381af036206b41b188a5045a244c06a8016804f009c011865d00b6067c45e807d0116170405a885d121e06dc0788852804f01f400a8027011603cc05ac023002a009c0d981ad0d160d8405a407d8256008c32e805b0ac601f40cf825f11ce0f9c0d1419f804619742b1826b00f904ae011865d033a01f413580230cba016c0d981ad0aaa243c0db812b03d207ac2e08f2c825706bc0d68f2303fe1704858407d80b622f446882650e2222dc14c88da8047008c0cd807c818f07dc81d407d8046016c1ad930b0b9e010c444812b242a031c109818f0b82085c03e412b8342008a063c317128101f61ca800c80e7079c0f98f228047008c03980c7025606bc0d681a900fa22f413685c112c101f603e835f115d04ae0ce8073835e) (ReplayFast.packedGroup 6 0x25de2268cac92eb25d4653844d196525d62288453193d25ce30481ec92e3498c905496f98d21c24633496d996e1c2465a496b8ea62d9a4a8c95121c525a63c38abc92cf13fc2818ae292cb098450449618ea61e1c59d495192a225840b389638e221c5c695496192a2059c3888bf112a2059c388895f04c22e224afc7190e222534694495d8ea627da4accbcd0e122f3a4a8c95112b1256e3898ca692b3059c4abccc10e1232fa4a8c951194125565e7870d179525464a8894d195a2d744a9c7a7076311b42e083b092a3059c4a7ccbd0e1a33024a6c5f107c311b41f0494b89761b32306c60d19650ade15b89499bd21a340134283840e0a0a4a3d2df1ce1251625d83889287060494982db094925069938002927f011c1dc444789fe111a49ec649045924ee2be82bc9273169c496452786e20b2a141c1d1050601641a142838506074c2934937826a425a472c4c7249118a66f9818107f912868f688e50c51077e0ef84a08bfb08cc48f85fc8a8f40bc11941e78a8e07ec0f3493592621b5a499cd130e123452498c3f507fa011c98d485590aa4cec693492f840e0d6c86891b09027151486e47fba0be08c21fdc37f040e0d6c7389231001e204c1e483fd07f61fea496c66b11f218ba495cab90e122ada494cbef0e122fc2493ca430e122912492ca230e1228820f3c1e71e6d2156389870d1a5518e61bf835b24620a9c42a91a323423a5c31c485586fe081c738923100362152097d0511e9604bc84b49238e1a27c2490c87d0da9247e11985810459247641388ca923727c438989f29233482c5d9491784ee03c4678491599521c24655491398461c24610490f8ffa21cc013443f880202b421f490d921a1c6438887171a79243648687090e1a3342486ccd30e263352482c68b120a104a485c3f5120f011c1fe49059dda4832481c20b004d240642e856c91f70dbc1b48ade846b362411a43a7840e0e9a47ac6910d9923a60b68e5c915f0c94116409d915e027401148e787fa0fdc2bc83b891cb082c11948798dbe081c43c48e382a21b522a3cf3f03d243f2143c5450a92151c143921091bf1c5c67a48db8a062bc2469c55124d923462648e28919717e42f38026915f22bc01143fb8e7e3f9c1fd42b5857a1af415a48bd8d9a0ab436a42a3800a0a8a45cc36f06f22ec245bc5b90b7e009a060c38b018122be3249192915b11cc33d48ab8be2466a454c4e719cd229e0e682c6914b2bbc3848aec9143187c556489b93ea1c244f948939126226659187131649224e384870d164122468e687090e1a2a22034c069104e04ac12b488d835a186c0b2488b9a361c3468f4889825619a2443c0e704a922163968ae690df098c5af455b86c617c42ad852890db187c4459235098e121435486a310ce01f48da48699cfa06b2433c1ad2659218e73e823d0d3e06cc354932c90bf1a8c0d9485d8bee1794013485b90b61c643888d3290b733143868cc890ab468c1434851869e05ea425cf29195d20ce28184ff15fd209e37091ee8e531c3c68f471f8e162e42088c1110e3d150e08885428e4b0444394472382221c92234c1110e4505ce2348172902b1c543858d328fbb46447948a66889319b42e7819f08911f6608193328fab19ac2da88f08f8f130470c479d86b648520a7c46907c102961c5816b0be60d7c10387bb1b6e233c0a780a50256030c436479989e611740b9475587ea16ac426472d875232ba38dc4f10f0d198e38b8a4c8cbb1c4c38b8cc48c971c24540463b88ee31222eac7090e2e33222deccc70e2234d22c9c70d1a69160e58a870d163115362a68d348abf1434682454d8e2634ca29fc70d0e1234c2293c18f0abd131605482a689231aa42d8448b8ed21dac393879725150ea628683a88913016c3364449a31a1ba21d4c60f015a3ca48f0888687430c1c0db90c0873f140422684011e5202b430890c8873b02a444340e781ce049e03b8126873716948f6856c871305c42e0866d106619ac2d2818e86d716ac22441958d660ea20a6c5bd0cd90446088814d0faa149a0a6c111029a1d944db852709d60e841cf86db0a0213120a6c14d0222149c27589b70e1a26ac99789770ea6232c6c189170f0e066c434414d86d62552088c36b02220534249825d032a0d9c1c6839b11d219744a7414d93420dac088852712aa05340cd8866829b149c0a68451130d05364aa814d0a4e13ac1c485250d261fcc0b287c50c121f744c3439b8f32149a1c4c52709d60e841ce863b091105360a68526832b124c0b3889282230dac2938111029b13f428184ff10b6224c24988a0822304441b5849312a904461b586f7029a26ac1608111032a1b6438d884b102a261c4d0889b0a4e14fc32587e70712148c3b687550e62164c41341958a4e13ac1d0839f098a1dc40ca849304ba224c4a7838d10a9065629384eb073e0e842628771032a1f9c449819b0a4e13ac428885d020e122a0cac8a112b6482c0cd886e8223059c412868703621aa408885bf08920e6c0ca819712b5065629384eb0a9a1f1c3818609104a1a4c3968523104e218c0ca894e87370e6c1ce8e8d1d5e161c72881e51c5911268e483cd00ea10721c4c52709fa0e841ce8490829b0dac29384eb07420e7c22486d90dca0d5c49986ad1c9e368435a91f50252134c27d86090f3a13142a6875b0ee2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3402442798ea62e220a1c1950832124c0a1827907f72c441d5c70d161909e61bf85690926139c13c92bd13521c34620850308ee1d6c8c8920b190909e61bf84931a56140c2b4870d18aa11dc3ad919124163b943bb8c9882870fec0ca837f0ad210640a192bd158606542ad84e715aa159c54d414386fe15a42498b25159614040a18add06ea2c142268601095625cc34a414386fe15a456584770ebe1e443ac87610f8203c41a784e70f3a1acc187921515460c9c04a82ef01fa2c1420b8307036e050c7c8829b04f20eaa1fdc19508320fec281837f0ad2124c27389b10ab64af44c4875b2322482c64449b18a060dfc2b4849318b211dc3ad91912416251464e43fb832a0dfc2b483fb06ba156c95e92c3136230346ce87690eba1d4c59f49b18a0611dc3ad9191241626bc2268c74935f140c23b875b2322482c5a681b708da000a4d6c4bb2061269e3f987f523221d7490587870ea62ce21fdc503032a0dfc2b4841909ce269c1fd89a10eb646449058b5512a631f21fdc4e7083206541bf85690a06269c4d58991089a149425583fb0ed21d743c38c4287f70ebc05485c107f526ae3f987f523221d7490587871825269e3ce86b3061e485419382ef01fa3b943b4875d13431e1c3a98b46932f1d744ca499198fa225c61c449f8fe61fd48c8875d2416127a40bc5030c0214949918c108deb0d748f2837f040e14a42f889911e6917de06186f50b9e17dc0218817119e00ac05e887a932b1e1c3a98a90932317c437a4971885631623c5c299019222aa20cc49308321c243898d2888330654384849312e2106455286e78bb21e9c583441982a6124c3848971159a11dc3af87910ec21f04273835b040e1e740f7878b15be0bdc18e8b07055e3e44200844d0dce06d492c841892e3054c24984e70a0625c44c4875b0eba46443fa899124162d5c2ec87a718fd2646281849309ce340c22686af0a4926263c38753169125c628181530926139c3ce8970930331fc61d895182060dcc4bc492b8fe61fd48c8875d24161e1c60a490788a62c0a44cc8e9004506564a88493032a22645f8870d17d922664838195113224964928c050e26300a492c7090e1a300244cc195124a25444c08995180a065c3ce892b177e140c1b98103266603c423684bb11322eba4c0c951032a24944ca8709032e1e744958bbd1b3a1da43ae847708da12ec5d6889986260e220cac4eb03291abe2558996832b254424981951302339a254c45119b906564a88493130225440ca89a0851b398426384c9062637a4345835d120215a4357832f0d9e24142d084a8832b25441468899130226ac4d38989032a26b24c4cde9095634a44c482630d5e24045c4419586ee140c3d6852501fa040c3f991911e5206544c849ab91320a344c08951135626b654583a914dd26ae95e89a98a0625c664489711889269e22684531a2922664a88493120e0a3220accf70e2633e2146c28d130225442498ce6851b26044a88493082a0a340cb8898851b25442498415112226044d3828d1a7a098c5ce428d86ee140c3898b9b040a1d4c146875b18ae4644215920b19350a361aa85d90db21d4c04a875b0ec2373408687830519269e1bb84931122269c69e83a91a2d269e1ad92150a061c4c64d920b02061da43ae8837134e0c4c2b4832f066226924d3c78718ad105620a89511302124c4d0c19716211e2e3ce819706b6124c566835115be09dc17e86d908ee3e443ad87610ebe06d408687c10f22080c157822d0dce02443c58b06882b25444c0841512a2260424989a314dd10562498415042226524a2c4bb132d1056249841503da18242998d16882b0ddc28184931342265420a831308da25124d2c3572666150407680910572492c11949a392e614ca20ac4931346140c9058769106e1efc3ae837702061dc41ab933308ee30ec226846d0829268e60a87870eb646447948c7e9343124c1be879d0d660c3c90a842b064e2d2417780f101fa4cca339c44d0c0114ce2818532882b1004470880f0c1219a42e786e9082a10f6339843c933b2afc2b38ad0930326043868ce30dee241c384898119c9162e07e810318e20df4359858a930325444c081970e1a26724cfc44d19fd2676586839f19fd26064c086f7120f12ec483499588da26524c0c9810e122c3c1cf8d008d2b140423b875b0ebe20fc3c886fb055e170434a478186061e021bcc3790db64a1a4cdc5cf0f4d265e35989968eef0c3c90a86b30eed26660cb8afa932f0c3c0b849958b820f84066892c932711dc5d549199232285a4c8cc7f0e1a31ea4c7cac108ee27a245ac5ed1169260e4c1824304823fca4c6c5a91a95262e1ae868b0ada360c2b48313065e38ea4c4c68b06261b4224fc75316a506fe015885d046608c41058649037e009a0efc1df093d16de2db866a930f1d4c55249858ea62a82483c5c108da0f840f685e91da6091412389070771260e88c823f202526060cb8950928729d41318a0291bf1c6446f48e18db2238200ec5810039245e4a18d94888f113422342af869e245a151c2af054522362a7888c88ab0dd422a497f921a333a170c2e123a523ee1b688fa91570d8c455455b9b06156a39dc6a70e7523be1e288ee848b171c1224455820e1152024c35f00910da61b48c8492fb252418c497b8e22339a4bcc0f12665) (ReplayFast.packedGroup 6 0x25a4292844d15c6305c0af8bc292d31fcc3fa91910eba25a430983770f0e2e824adcae7195e14cc5e341af9066269c4df852482ef06bc0a18177032e4a044ad84ad09ce25cc4c0c75d0ea62d724bbcf8f0cd925ce3fa89770a49256e0a181af02ee065c5af87530eba1fd4940895b09ce147c06e85248dcf06dc183902882ef06bc0bb90e2836b0d84345856d061a09ec71d417782864c740bb81b5257a262c68f8b11095a139c4c041b582864af44c581b50dce139c4ca875b0f262b0c22a8ad48dcf08043b4875d0ea60dec2739331167d06d695e812509ce03dc0da8a9d15ae159c56241b5a5aa4af44e28b81036a148c640846d020640820dac4e70a4a113495e87530eb646442958c7682ef050c0da931d09ce25cc3738153062615a4215832f06ce26245528b251572176404a82051b9a19f40bb4989895a139c08289d30f5a1da4226875d0ea62dfa373c989154a1b9c5924989895a139c4c48981925611344da89810ed126d63f38c7e931312b42739215068a26d42268b7f020a26243ad876123221e0c309831f1876345c147c0950bb2373411080f1051e21aa4dac4ad09ce14943fa89818eba26224b9cd35172217644da41b58e124c744b989d5085626020bbc35306b24cdc15c81b501da05dc3b087830441275625684e70e122764292844b13aa276c2e083e111f23aea4eac9d50eb626824edc4ad09ce1c244ec8525089a0c3c582837b04021dbc42385c11ae607b24ecc7f30fea46443ae820113af1d4c5514973971e2c5c3a9837b0eb6464441f8ee50a5603f4647830f242a0df419382ef0d2625cc37d41af929a06bc4c8c19712ad0e7e08382ea835f25340d781430a3e0e7c0d18143263a1e744b88981895a139c4c0815313aa1fcc292844d13222c124ead1910f26080456e8455159525c625684e7164a345c082844d12e1260625684e713021fcc292844d160a31f40f682010c1226963b788471d3526068c8883f04022adc56e8b050c223a6a1cfd31d09ce331c69a8b170f3a323c90587690eba1e1c625815317ee0e7c68441af82861c2498e81af1a3d0bae17e82ea835f12b438484e7134a260420c896d020a11343d6860106e6308c0d78c68930312b43ce815313022c1c3398acc930312b4273892b089a2602495c92b0a492696256870909ce269420c8bcf12da04141bb844d0f59269625684e706b61e744ea8525089a2c1c5f38981020a274c1bb856906261da419783310eba20dc4d249d58f3a1fcc8c88b1113a7482c981861292e31eb4300837b06e625c464e49d1871e221c20e4127871e05ac36f8207018602fc127841d024e09524e7c6830dfa186c01348b5836217b42dd866d01aa22d24e6c39121c5270622689c093972d943898b629393210435691f50b3e16a42428d4a938b139c28049bf8fe61fd48c8875d137d229e1b888a690030d7c36f868b0ada39f42f2880093871b7c1c680c3040e0d7c25a90e101760a4c01588c70f5127062298d068aab0d6c2aa49bf93723ca44cb49bd8f0e2b224ddc0f1174526e63c38c32936f1e1c62549b58f4e342a1f7c68b07dd229e18188a6892b074c24a49af895a47ea495c7f50eba1e1c4958acc935b323c3898c8c934f18045d3499d9a121c4c68349978f0e2b124adc44d195d236e04180d891430e7c65745018fea269c4cb4417919e04aa1a0c3e10b6e23e42f4807d10fa1a0c36641af835e0d0420b419589fe236a0a1c143032a49bc4bd81430a023282357c95b195114060a1849319ce050c280858b8e1a338a280c14314b2065c0ca88a1028614042758153185e1e1c3ad919115f6140c905894518e514060cb850109d606540a986af028626bc29187090b1626d44ce819502a60d7496180f709d6050c5b589a90eb646449058c0901e206dc4d649af832a054c0a192bd0e12162a357c14314b206540a189af1142054c617899908ee1d6c8c88503241618043578c72935f065c0ca814302a61c242c592bd06ba13ac28089b5258626bc4cec99d152d26be4d489af0eb64bbc604458b95f2162c61685c51dc926d60a986f50f3a2be46388897185926ce3c38abe93531e1c612499b93361c643868a5493372a2c3888a508ba3059c4bf4143828606541c580bf1c56046c08b899b0ba2147c937897f136626a44da8d290e32175c3d38cb6936b1c443868cbc9367473c0158363234602024cdc1970285254e4a98b670e2e2e724a9c7110e122d922e8c1950286065c2e8899b1142254c681499b8e22254c65645d1871602fc715811b070e22844cd85d11711266e1c580bf1c56046c0cb83870e222d742e8c2071ce106fe2d48e2b022e046c1b191a3037d050e2e8814313d517460ca926f028629e40a1870d14ea1c440a18195136617444fe83e1133629222e8c5d1089a29922e8c19502a6139c28189b50a4a12ac50189b706ba4b0c77c835d23ca4af477283af01fa02a44dc85e90bba21f425288d1103e1bc42e886c7128126e68ea91f30d7a23424dbc7091406254c53649b58fea1d743a98a02936726cc2ad88dc93671c2437a8a7693631d4c504447388e639924d4c9a916ce1c645cd49a98e221c345b145b78c3a16da483c61d03d9229622689068eef02ec05e80228507001414141438286438a34ac6950e221c64591469595d61c345774419914a1c4438b8b24882f)) (q (ReplayFast.packedGroup 6 0xe7c0d885bb0bd2139c01885250c021fd43ae855926190e7e25684fd09ce1404292844d073e1d4c3ad875f23221d6498c8ad31582041c093439f967a2a640af8b2c861721cc26d85291cfa21a426389ce860b21b4439839121c620944348be904c22e0213cc41d019e19b211ac235089a01543888d02846b0154388814305d612b427384fd0a4a1fd43ae823504f10bae3888d1e846b06bc4af8054835f015438b814312c6273441286870d2606bc6d081b1046a12b427e84e705d614942268be504c22df2175c7f30fea1e4c3ae875316aa0bac59b42358b7617b401884ad09fa139c29286010fe61fd43c9875d07e24c340768091060a1a340de835f04690c166098bad05d7041c3c041af8d0e2fdc4b4814584c22e3a093c305028901561858143024e015422984e7073e13f4256852513021fd2093c127061605dc0a1805508a61c34660838f260e06bc27e8601100230620d7c8010919015618580551979049e185805509ce050c14784fd095a049c4e587530eba1fd40d7412782ee0c2c02a851f12fe20943498143051e12b427e8da109ce0bac22987130a4a319c3f98601020e1e4c61081270f022f32175c1770616015428f897f02860a3c2568da119a2319408382eb183e049c5e5851f12fe3684632828f095a041c412869309fa139c0d787f30f261e021f6c7a71a0d0c2e0cb8176835f25d4292417782ee015428f81af0616068a1cfcb5f0c6632ba185c14306160e7c586845309ce0fb427e84ad0a4a1fd43ae875315350fb654e863315fd0e7e0a1830b09ce140c1cf84ad020a0fb422985250f5a1fd41b9875d077a1d4c5a643ed873e140c0a1830b07da11341de854d0a7e1da224fc2f70aa50fb6256850309ce14941de849e873f050c1858383077a15a41cf43bd86ba393c6b791f5098e1a2493091d486170e0c1858b09161a114c400897286170e0c2738503077a12b4082830b08a61eb41b9879d10021804606430b877a154c1c184e7061620043ce86728617041425685030a4a1eb43f987f506ee0dcc8c8875d0f1202a4642830b0532264a1dec38310021e741cfcc81187a17142954297a3b62baa0d7c05502ee06bc871428f8cba331a0d7c297028606bc25684fd09ce0a3c1cf875d0fea2294292439f930a1c4c4eb428f835e0e0c1cf8569051d0c7e8fa83bd131a0fb2147c453089a041425684e70b06344c5bd8c3706a61d849988783063e0a3a1cfc4ad09fa0e0c27385250fea1d741cf87130ad226821cfc3830ad212b427e84e70a4a1fd43ae86010ea62d1214bc143035e12b427e84e70f3a161414b87350eba1fd4292845316422b241cf8ada8e6b26f4389847715950a5e25684fd09ce041414b867389fa1134229854d0ed21d742c1c453089a139c3c38c368a9b482c63d42978f5a14941bb8373052e1c4c4d5815317790a5e5dd8153102d06be1c183fb035e15344e082968a9b139c2a68713171e0254990454d9a621cd45c642978a06139c3ad875d0eca46443fa883d07561494356830f09562674368867d052e1c4c3198b8e852f34c414b8b8c835f0fec273879d0ad20eac92a81ae87f72c543898b168757140c90589ac835f18ec38989b682ef050c02a817707f64c740d7888b0756114c6948453161a08043b484530a7f1d7427fc75317090eae27383ab0a4a1fd43ae896b130e0d7408284fe8757139c1d58527820a0dec3d641af828601541fd81af08a6267a271c0f11ca90fee256888a835f4c7427384e307f6139c08285250f5a1fcc1bd83732322149c63481af02a6274a293c79d1981138e98e885b0f3a14943f9919109c614ac2c144e3991a1c346484177828605dc98e8893020a12b428f897f09ce149c29f844d0a4a1eb43fa837b0eba1d4c2718b9a8a7f24cc38687131a2d149e4498105095a147c4bf84e706b6138c499844d09ff1eb41b392150ad206ba271c70d0e2625c20d7c7ad06f624aa0bbc53f0a9901560d7817700aa065c41286930e06185c34384e7028636844298869260e123427e84e3089a14943fa875d12c1138e5e18c170a4e3172246ccaf09fe19ca02ac177035e1c0c30b81431b4220941b5819700aa21fc20480fd0d0e1a4c28d816b0dbe139c28f8969131213f4256848d0a4a11345e1825f16b512363f987d7091a11c427c84e280ab20943818617035a16ec20e80cf019601543364989995e2d7c1ea8cc692d3209435187030c36063c1f0495b86b6384a0d7c1770a3e06bc2c281a2835f256c0d781769233140c4a841af8286139c0d7886d123213f42568989089a14943f9919112d1262657e84e71311149e08385269313263c1b98988931f302c0af8bb292332fa467d89a3161106be0a181af12ce12b427e84e7123211344c78b0515820e7c569498f931e2e8c5d989bb2681263e1bb8989a66230c248cc4ad09fa139c29287f3232224644b4c96912e712b427e8601158525a625684fd24163ca43008b9e92331fd43ae87f3232213f44c792e9123106be0d789678c3e07b20d7c4e712ce11342738967080220cc0d784ab12d2268c5d38bb712a22fda4b4c9970ec211b42e081ed07c21f0430d85cf20ca21324b3cd09137231dc57f8c3317be1b641ab875b02060bf413b92e092b705dc0a1851f12b610ac0d14673983619cc657495b89ce27244b386ad23ea1214304895b095a) (ReplayFast.packedGroup 6 0x129446882472375197665d865d1a421c54691465d9976349469081c903261974585415d86c615b4400868b062a179419782b910d20574368465d8cba19cc310c38d10c6131c8fc87010c4221a2339ccfd07522faa32ec1c9032609c45c98b1b1a1a1d4c3ad91911e522fec937861b250918ee54f839b160118de5bc8d050b8a31e230dce4f0d5a47d418884d1098e188c310873b004e1a2475b86ec8bff12fc6f4868b062a1fbc48045d78992179442e86eb10d219ea2e2d2eb0ea516c604a8a008b07160c4b28a508b0709a413189fc893f187c24286a911e10f164398869104907260e481a114e5072653981c90b060f1445190e7100d11c64d287e6878b0f142388a46892316ec2f6866c88e3099450a43c594e607242c183c5093e11c452a90e714a60d5c2768a130a1e29242008611268a3ca440786930ed21d7441b85410f9210449144471893e439c529835708de284c2488a490b8a173c2f685e1031e06b4238832f0fc10f1653981c90b060f1487382650e1628821e2c46f0b620f142eb85c48b6311bc30d85c50b6228622e2c4910cd219b430b85bb035a009c3f0832f064a0cc4117854703761a1459380e509920ae436591b68b6317fc2f685e1035a17142d8461b84ca288a2ffd0e704ca28822ebc5ed036227aa2e2c34b21ce201c2f085ed0b9e1b7c2898491035a490c0c7832f14ca11c627686d9080214347948769106e1e6c37484710cfa19ea2c5c4c10da9160e525826b1405156641682588a9b09dc44f44918c36124229fc26113f113fe40c8752873713bc2eb80950ea641bc25e41c9839229ca122c703104a05ac347874b073507260d081c9048a13fc504826b14a113fe52c853f09fe250c4fb44ff8a7e098c2eb8a1709fe257229fc53f148e27f42eb84ef0ea602543b087c1097a292229fd15b03321c3c13789df13f22834395926f071a27ec50286f90fc11406277930c89ff1d8427780950802113c8334245848a29d21e2c19913e90cce149800f040e0ccc14983c521ad09160e484ff09ea1a7c11e836323761794378857d040e37fc235857d098222dc28082451262032c2d782588a030ffc2d083f689ff099c1388a12891b003c06241c989fe2a1452e84ed1506174c2468707150e072450380950ea61d843e084bd14d107262498a7b07062a0c1ad81970f3a15a41cc89ef147e28bc17b85090fce09dc534876d0ee23e24200844f11c21cc434984830392059227fc1a1091b123490184ff14961c54280819913e1140652f850114121cac29f926f04c2287a29fca4114fa1f9c3b4875d1361140652f84ed069614041328a1e8a031cac5208513071a081c93792090c421c0453e81ad0d261f9c447876914621d741af81bd0bfd13fe52982711511139e3fd83371275138e35585b0893f06644f2448d882a295454584538e2a2a3220ac4150e0e1c3c529441594a21c2c54441958b76009a093c031032a049c650871919c50e7e651871919d109e646f86ae824f065402a803102860e7c20a845310a61a1c275830b036216ec2f4827901fa12342568127184912366518bd504c22db2229c39f1b42015220ac39f00aa1a1c01884150e2e09945ed44158062065402a8415073d049e3c3875f0eb2136c0938c5a873f06548714369820a11520cac39f00aa00c40a1819709d606541de8cdf09fa12b42c283f1091a0da426d8abf06e6127c41043bd8f3a0ef20cac4eb10a64af4436830b032a114c25683f1091a154c17b836909c60dcc41044e3952e097c555445395e62f5466b8c2724c63ca21cfc19700aa0e0c2b48143006201541cf84ad09fa13ac229810709b630b455f837306d24cca26dc2fd08a9114e0a1803100aa0e7c25684eb08a60fc4246c4a91811114e0a1803100aa0e7c27589c9091a12b422984a9860e1152246cc2d0e2630aa22ac4e30f0d114e07e859e873f0e0c6758af30e26140c6748569073e309c8fa859f01e2187c07e933306ee2f5220ac68712d22f0412f8b5887e3041c0828ad0873f33ac6368af31232309a1b4c0f118490156018805506d233dc1cf871919550e7e1b4803100aa050c676839f18e626644548107095a33dc1b984a90f590e7e018836900aa4af420a436980aa00c42c5405580aa00c44bd43018eba18da02ac0550062065c65042cd841a008a02ac4eb00620b3402a8ae115f6262c3848af880ab0b3401880551316328202ac2cd00aa00c448a81530856339c08282010e121dac5ed8c710f2e1a5c3c042cd80aa00c41668ae115f626cc55f87090eb62be43c992bd08aa2b42166c03100aa0b342568143263a0c046558c2f257a03c49a08c72860308043b4875d13510b3608284ad059a33e461780f1060e21aa166c37b0e124cc461640558286337c018c05500620c1438c839f071e0da41f882cd100213fc25684fd09ce1d743fa899f0a490b366d084ad09fa209434987190e2e139c64c8107059a14942268d12859b0c043f987f70f261d6416681e9028d0fc64cf83f0888f2eec1308b5287e312b427e860118810da60a1805500620c141cf88250d261c0c304838f0e321c5c6988da1191a0da41f8880104d62e321f8c4e70c7631243ad82cb0f8a03f420e80a9088e341a1cfc9cd00a90c1638c82358e2234a20d7c61b03d900c611a81af00aa050c3f1885310da0c1427e84ad0616))) (q (q (ReplayFast.packedGroup 6 0x2f323ebca1300622f023c4c1970fae019c1e2878914251f5e0cb8067078a2e845098bcf00aa108c3848bcc8f4728c40188c2a80cf065c03383c518311cde62b870918a914f60d4853d1be5184651a87091465128625d8920844b12ec11240678326019a247c36b253e202a033c611078a019a0b0c437091d019e0cb80670942058452988b50e6d12860cb806704be27f2033c12700ce22d42504067832e019c3c487a1997a1e3e3898cbe8f17035c77047898dea049a3c0c45f02991d3e52987378e262942332ccb30e2632d2308c1930cc91836308860c8ddf243427b874e8c1f183c65b4665878a26440cb8e6109ee015452542498396092232ec70d14e917de1c085688a7f12b453c43c58bee0f143328193078a17dc50781270dea0f142fb865c878b064c2fb86ef0e6e1c6438b8781024e28c41e2853e8f0330b40188a328e6f1bbc2fb87370e3218ec62047378dde17dc38c87170dea3152377c5f70dde01543888a348ddf17dc388871718b2125c1308b488bef09942fb8193024e1c4451186ef0e32287a377c8530e2e28822fbc2650dde1e0439b87190bed1e0637a86ee8e9f398448646ef88461c4438b8c048943028c1af88250e061694250406790a60d8434586ef0e061e8403344f989f21e8a398c7190e2e2a22393c7171a4d1bd623381b10b7617ac33646dd824e2a32339c35f0be6119c86593430cda082c2da862e8ccb1c645d546398e3218e232ec711175d18e63888c028bef1c5c60045dd8e221c5c62c451b8e2e3152253ce6109ee049a246c467014617cc46c889488673adc8d3421586e61b643f387690eba1c9c10a854087df36844bf43b188da3b5a1d3c46d261d0e7623392e686eb46047c7866485e348ec2194299863a3e4214ac1f11fbd0a360858ea71181093e13b81cd0fce042c7534245864e1d3a115c8f72635075e54f81b7158d06ee008848c827702240418022804b0a5424b802481c3038409d813f02823c4a09dd05d02763d52070d13f208e04f47a3404b81c24892012c04b032e0a5402580251b06058465d86731a4905866c182448097009414a83630dba1e0402582071cf20dfc2fb404b852a1e040258025076204b46c1856d02c20a34189856903763f9411581251a7e0cbc20980f50036075c12783031905093e8408f7920e6093c207908501ae09a60f48f18837f1694013404b804a0a540df804a849f33bc1338bd6837f1b7414c824f017a0a4a025c02504f60ec4096829506c61a2c18683ef1dda35542b6890501ea179400d80b50d9e2314178402587620a54012804b0dea065c31092bd04d230a46078c4f158e30d40df8c5284d3012c0128295032e4af431083b11a4a320c44b8b0a837f22746ce91d90c161db431c87310739012e14a80250762065c4a6812d01ee012c95e81bf04d20e9c5f5834f06ea099c58d437586ea09dc17e86db0206122c6ce43a79a722ffc6798b1f07523442134c0f1257a04b42498383024a34fc6d8901b037e07345eb8ab317e613bc1b99330837f2ee43c78ad881cf003c079404b98522ea428d8c4e804b0a5413483b1025a00940d188ab094e012c3c5820702d602fc1c58947074d00961d8829504d218840128207025a332c0b5862d017e0e2c1d382550b5206fc0738191098e08f2012c295076204b4012829884d309a465d451b8bba2b1a134c295129a0a543c4826905ca19cc32e426984d22aca172c3630dba0e3c28d882510d2179410582e5019208ca134c26916351e3e6498c6f075231e23c4c17f0f03332c1d8465d97fe09a469c45dd875230d21d8c295129a0a5424b81c90336197214acb8307620a544c585dc8ee30c5470f46eb913a482a357c34d040a1baa31dc4f70bde1bb43418d67064a471443981ad1c0e009a1d8c3b103361aba1dec0bb25210ec65c182950d5e4cbc0e4819707621dc43c083bd158e18ec62946f9a4aa3b921dec2950d5e1dc499781c901e209dc17e834d0df20ef23c0c0f7265e07241ae8493258635140928c3f01e206dc80c47718762320a2eec26b197501f62ee85e900fa21f423943b1a57a1aba110c3b104411d4627b85ef08ce47143a886ec8d5f1abc65d4295852a348239dc1cd17c10a5614a81970e750a5614a819b0e771cec65d468f88c210ba14ac73b052a09b45b08a9f06ba1a3c18991e504ce2cca31bc31304f618da347cb97140e1cec5b08b43257a225c5a8463b9b3a1da43ae83bc8c6b0dfc31a463786ba1fc21dec75319c10a565c183bd070615a414a43bd8e76098c5e483bd0a9e32921dec73b0d1d0a5614a826d04ce153c59942958e76072414a8b6116de2a7c5a191e709de1e1c3ad919124160ef45a8429583921cec3c487810ee20e0c31d8637052a0bf4637429581e20d4c31b8cd918de143413b920b0ed21d743c7829502e918de277839b0c6e31e428b83730206489c165463b8c762bd23c4cc29073630d23c0c73b077a1dc63478ca48e6f0d843d044338e6e4604219474b8a1e47aa2afc5090abd153e1c691c50a9e002c193874b03662194013474b8d0647f22a7c54f0c46219a39dc73b04d62e4a39dc26f17050bd693f82f484ff0cdc13f887a8e6b196c12c46f98ebe1e448e046eb8c221e7a357c26b17051a7e34f826b16651a7e1308b828cbb338432e8cba8d1f0e6c658465d8cba19ce3878d20894b) (ReplayFast.packedGroup 6 0x198c53f448f93e61c5c4f2446195021c4452643ef94c21d4c50543cd889a28ea1b0ca390ea627ea19bc96312ad0586397816081030a2418d808102a6438a13fc1270e32291c4fe8633149106d64f3875313bd064623088da829b083405d84050136023a05ec0bd04fd030627e8832814b462431240a1848e0fe2040c289063602840a980810d0e02942ad805510e1020605082890636020414480c106350286144831b071602fc0cb80a102860304343812710e20d8434581b50de215b426385e9032209fc3fd40c1832e02fc0a1838b024e0a3c4cd83610ada368420e8703104a2cac0d987d70b02004c90682b481430a2418d83ef08ce02fc1c5814d061a02846d480c0814302fc1f78467079a0534186848f071617440c880a1017e0e2c1f783cd08ce123c0a6830d0ba2064426888691ba203d477883370586234c1e24337891e187412584a70b761b0419b44a78cda250402d8523164e1b0c19d40a189a6131c05084a68ba3004c90688691ba10536247838b0f76096c30c85d1052e067c0a680b48ba339c40078ef110d20aea247c68d0d0a04ac1e243cd88ce02fc6f483cd078a028430e80d900b61e2a1f7c423032e0e2c28f83ef0dde17443818b2b101e06cc2df80bf083a004c906848f07163a0440c8dd090e3237452a8717151921ae4b687170e22345a434c1c50b021e02432c5d30979203e34681b30e05201e7f28806901720b46f94337850a04aa060c467017e036405083cd014a0e2c2e0886310160c3406083ff07fa1a6c214881f0cce095494f83370652203a060c30d0b821b0c2db9207050a2c9c21484d101820fe2405c0bf10c6170423380d901420f34052838b0f76095441683f908520f823ddc337065235044058e3b0d361eea431c6850b6d030671f80c090bb0ff41ff881f0d363ce240cc4610d360fe440bc0d10fc9203e77882bc879b02fc1c58e2b0236045c43881090799202e7768e4a900f014415e47fb80260bcc0e282bc8f7723940c84417871605ac10387bb06be105c00f45b18b62295a2dbc45f0b6e016c3c088888fef01147e542cd859a39c2107c20f04b51fbe84b848722b91f761a984eb02f11f5e19b827b13a11d3e19b8886810302fc1c5816b040e0d7c00f80a3119e020234ac82d253e0b0a32ed241039d18de103835f118d129e06c80470859123e03c848e879b08348c9431b82ee111c03387d7079a18dc18d898b082729dc3848a7886372244253831b0cba14fa18dc89106261a542b4832f082603b427587310fce1da43ae817906361dac3cb810b06ee1eb40e682d10cb21a5c545473194821c345224695913627d44c589228c6f16143eb45898a92151435b44a78f3a18da1e6c7d7085605dc3eb8067088e16242b483670d2a184c3b587970ed220dc19784a7024e0f342c2831306b213ac0f692070c12173c71d867d0e621d3c3848c868e9f34ac5ab83530dd11cc608284711a561ba418d88a68d2b1624253858508f619cc08384a7062619cc0928303039a41cc87281ec8ce72b7c3848adc8b13161425388548ad7162478f43cd86b215a419890ca852f1704367428f8e621d3a13cc28f0e320a5a0bbc279033609e41e681770ad6262c2c285690bca049c325c64b14fd164e58b8709163115ae13c819b02ee0f3413c844700ce15ac2c28d1d0e12347a2b5d32f0ce6049c34a8a050ea61f743ad4177888e019c13c83cd0fee066c0bb439194fa1c4c53f417782ee15ac0bb85850b2505de3f783910ff6102c0bb8a7d0752299a3fdc4970ce51fde223806704f20f343fb819b08160e440bb8a7d04c628123fbc27903361fda2c9c7130b251fde2238279079a1fdc2b5871304c62e3a2b5c3591a621c242b58d328fef108c2538a5a8fdf1fbc579819b0d291fbe21183fa879b0f340cd8278879b09e41e687ee8fe329bc3848a6c8fdf050c249842310a918e61318a88879b050c1898224878b19a433585b500b509e6223806704f20f141e682650c711cb61308a9c8d2b00c44f64673824e296a31ccae71946268c65743cd878a09e42238265028612fc3c4888312ad0f1613c84470c72108c1e287171a3905a62e084c301164c3c36a83cd02d10f161e2825f16bd18e613c84470c7217fc33986948c73361431c89568d2b36142ff826112a518e66f487fd0bb6016c30b8781004d17fe25d87888bcb0cc419290ca8baf18bc2ce866c84f3111c03382790963099465e428f852e1c5c59042798e3209e41478ae708461cb41cf42798e261c642eb81430bca12c413c83a9196912c60a183150e1a1c6434585ff0962098c5b345e5862a0a5c34a868b0961175e3898719084632fa2b1caeb08a22b8a223cba5088e066c3f74447888e1c5c5e244478fde111c5f783151b06158c31c89548ac71a2c73088010ada39f4263832f0bca175c0d686cf0b3a1bf2223c7ef00ce1fc42238bee874f17041d34447862a1a2c70f83610d161bc427b83150fee1c6431c8b3517b2158c2588753088e4bac5fa47f786c21a2c37884f7062a2ca45e58bc10e1a1d4c5e7875b0ac612c48c892f0896312fc25847f195522adc3888ab910a61c6455a47ef974a28643eb84a70b0a24a23ebc06721c51e2635587fd0bb6170430b89490d990f162f983e080cf064c1e280670f121f5c0cb8ba08faf1fbc0cb87d68fdf065c5e584230e26)) (q (ReplayFast.packedGroup 6 0x584275878701e21d6c8c882c70e120804551878b060e0f5607b9028858f13ac3c384ad058e0f3608284a8858f1d9441e8b250b8211220b0c161060e0c0c2aa416189d612b427e82c7188a1c246098acb187214ac083869708e2149c0b0876a858f13ac25684c308aa041433941b582a206d402b819b08f60b1c18783e70fe218441e681b7073a0f521f3ca0d0e12282a1eac5c107c207b429e8251105a000434283f8879b18441f3844d079a1c2450581b70f4e000c2e78976879b1b741ea8a0c858f05440cd8057032e226c493861104ee0d3c17d854d151a085450641b582a2015c163830f091613ac0da837d242a0c9c25683cd020a12a42238c450e12097c5a343cd824e13ac1e684a901fa0bbc0cf83e0891705440cd805709161c24510825f1415122e506825f1445076e0cf81da858f06d402b815103360b1c2458105095a149427584a90aab30543848c128a4b041425684fd0a560dcc181876b10421e5c0788447039a3644622448b895a13ac33984c3079b2b343848aca858f249c44d8611038f0bec2a6824f144506d60cb815080af13ac0da846d02a2065c2aa8491058e071c008800f013e011402b42c7891a049c0a887d7139215540ec895b032e066c163852309150b1e17b84fd058e0fbc8c887f30a4a183c1e6824f1456113451442c793ce27a44f189e1089a25040e686cb222906d64b3846d08f605444e487d70336065c09281b5073a16c43198105095a13ac16384a9088e097c59c42c7895a14ac87582c68c6718cc549825f154d18ce25684eb098618cc2234687895a13ac27e86010a4a111c3f9919125d218ce12f8a908b6311ec09287d70b62148c30b83ef0ed61e5c51e82c78fae07641c182c70913170429e419580b60652163c2f703b20dcc085882b09121b2c13a925703c20b1a30bc9df04be27822d8c1d9091717044a043ef8fce28ec7948a10836b049c0da848b0c2e183c1e687e70ed21d741f785410b62113412f89fe879b0f3451c424f86ee093a30bc4eb09fa11ec29284ab0b820f8442688f925e5122e4ef89e713d20f544f941b58fe61fd48c8875d100206d2244c6c90d9647f424443e794c61c2453041958cd219b430b819482a3122c0a8868b0ee202020a8c6330e22122c0a883e70e0a049c53c43e788da122c382815109160f9c31987110b82022c76b8fe50e5e148c5c486f3000518ce343848b02a213ac23683e70c6613dc6b385ef068a1bb433e87e302f21d7c3c88c1914960c1c14d81b716b91f8e52587af81e23062343c48b0f5e125c8e281c30d0d1ebe245815108da170404583e71dae3f94343c46d18322d742eec1b725461cba1f3c55b07cd123e2ee89128917054419b43478fce042c1a382f904ee122a1b5c05b0cd105460a8929b02a20dac247863b024e0c2c4368a1904c2280a247c151091e0c6c1b587170d0e123437a8ab704c22a8a343c12714ed0dae0a8836b0c7618ce0938a4a86d705441b5848f8d0e0f14093848e86d7054423d851f01ba13ac18d8a4b06d6130c62f8da115c9130e08384da86d7019c419415182a2214c436830b0c761f8c1b587af0986148c4118633088e2cfc27f8c248c6718cc5a68b2f16d6042c44780ad080211f41f146338c6631ac27f8bb48c671f9c3b482610eba18ca261c4c310472f741308b7489870db4425844b0b82022c2618ed7261e3f9441192f4909713ac27e85250f5a1fcc08591911e522ed23d7cca1195a2d7427f8bc486d70544185886d06d6064c547436b88f6022c1d38ae506d620920a8c84b02a21c5c1e2826517dd05464258529078a119c43385c10116130c1d387af10461cbc2918bc518be042c0e68df302a241da294c3c508ce14a2433c19315c9212e4b3847b1096217623685c10116130c1d381ed07fe124490f929e9097212c42e871717de2e1c67284ff1a01217642585c109861ebc331875b23221f9c62f484b83262b9438b8b0e82d30c540b44311862205a2419cabd0e2e2b2a1bcc83319aa2f341bc8c6690671b643848bcf250e31a2415d06b03c207d483c882b1e3d20663548e06901f29240188c9e90031f9c1b0460f942a113450b45f1980211445f245298116028c2f985c1074e03643338075253e11ec0bb848c87cf0d8c6c185f107ce14a473e866d1da63cd42da890287631834307412989861ab43d781290b7208f20b4ce1f01160ec439c816886e322e45e7837118d11fee41a883b23221ccc0c4863d10a1175e23385f30bae4d0a3c0c5f3112a0e740518db6851b0dcc146474b870a4882293c4ad0a4d1a9614792028bd717ac3c0439d891a0e7231bc09f0c6d140e281874a8abf140c2af44738d4a11ca3ebc54511191eee2238ba886370a2418d4177851205da02ac12d00a900c62058030824f04b40934069870a01a2245c37109151bce0db8c44801b0d7400691c50de6178c2dc84a0876317041d8472f811611b4397478b836e2b2a397c5c109863d4c188885c8d472d142288b3c878b119c30f84850d460f12377c25b03a61cf2361c84b178d134630f88fd09a215d4433468588520362331cb5d0ea63282319c75317a518963838cbc8ba3427c8b7847f22c516ee2288cb689a3187c334416988da05a205ec38d1001008e36f838d01860d7c0518023067a21e2011c35f040e028c0a686370466247c05e8022894f) (q (ReplayFast.packedGroup 6 0x1f4089871117e20994089c113129a051a089c07d0226064c20c886b00ae05dc246807d122a268c4ac411380fa0374089895900ae05dc247837112a6064c20c83790ed23ca443540dd80ae05dc03e80dd028a359c24684e9068a19f40ae846125aa05843888bf904c22e420b0cc1b16be11dc18381b72055057602b8177028a119c03e839d091a0bac02b8c1b0bba2d7a0a2c05700fa015423081450e2209ac42e8b90828b01f402b8cc9178e328c0a288a115cd051602b807d00aa064c23040dd8baa16f203ec96700ae03740a2830b0c7601f40188127140a098450d4031949a00c4651414581ba015c0bb8145088e05840a1848d18321c5c11a414581ba015c0bb8145028612340a38717038d051606e805702ee129c018815d0e2e2fdc675848d028905760188ca308ee1d6c8c886c30dea2b9a06ec05702ee0574223806701ba0c2c31d807d1682309c61984ff158908d61308b4682c3306c38b8c4a82bb015c0c980dd061618ec275807d02ba058413c875b23222fa4794823484f321445c0809519bd08d61308b7682c31cb4558415d95ce1b0c92a866280fb1ff412e832f064a11cc03e92d1121d03760c980dd0e2e05742ed860902c214a40e3cbef04c22e1a0b0c717161e34045f7853319c9057606e87170326015c58b8bf702ba33ac294814482bb1c5c02b89a31a11037606e8529028f2f1412f8b5c81bb015c0c98cb90bb618245728cad194214cc5e24057828e03740b0837f0ad2071c3868c45038e03740b0819703360dfc0a380570e1a14fc275885506ba4af41cc82f702ba1cc41b48ade82bb057416389f4838f03740b0837f0ad2015c620805702c2066c0a382f9257a21520dac39b196d05860a381610e32015c4a7416180ae051c11a894e828f06d406e838d0ad2066c0a38161038e153c3108127145227e41cd8a2a838f1c4c62141b5828e1c6406e81c70369098e656839b194106d638c878e828f03740b0838d00ae051c2b48c40828f058406e8057028e02040da854f0f4506d628d8c1e82c3037402b81b504c6058413c854f0c42049c5328a590736280a13cc057036a098c0b0871309fa11ec9828a770cb218020b0c19704f2167c07e84eb02c229d213cc4eb04f209fc52084ad079909fe0ae8a7484f327c40ae8ada84c706d406e805704c609e42a7862104fd09e638c84fd051e18543324263836a037402b82630a9e0c12131c1b500ae0a3c23b80f102ba1d7c3ac82631b4209e418389ae84c7319438b8c98836b066c06e81470e3206d40e3c54f0c4232b4650839b16b906d60a38719038d051e06e819300ae051c2a7861b0c4232145868b850b8a338a0a3c05702531c9c3d040dd828e04a418d805701ba057e620870d1889037606e815f257a06d20afc14702520c6c02b815f04931cdc389870d18b1057e02b814709d604a4448892501ba057c0cb8892828f051c06e812900ae36843ce830f23ea393c35684c709a6092495e8447063613f41318361086613ac2568127020a0ddc0c387ad0ed2112c351875d0a7610c2124c14701ba4af40a380dd025236843ce805709fa13ac124871307de12b430084510be2057c58243ef941618e4510424980ae0374094814709d636843ce8249095a0f345864249a3ea18246d0891b143e2824535820506ee3ca4056876d10821e14124414782520c6c02b81b5088e019c0a38c11144a2aec2568377020a13ac3d684511815051e0da8067088e04a418d8057028e0fbc09384970d0e097c35143ef863628b20a3c1b508f604a403381250636037402b8263095a041c03383610a561dac3ac8447070636c40e6830320e641e40a386cb03fe41ea1b0cacb0e262b22131ca310e2628ca0dac12904c606d41b08a11154e12b408284eb09510d860ae8a18836b098c094805709fa06d42758a3d095a057c3008adb08a22b4a0dac15d036a27aa0aec4eb02b9098e0cb80dc82c312b425441298336037627e812906360d8438c870d01ba295461184ad0b76180206ec16102520d8438c831b00ae03741f78263092e049c523880f075227921f7c4fd1426111c30a8bc284c7160c1f7826316750fbe25684eb09fa18040af856281bb058409483610636015c23d82e5104a1aa438187190636147c13f91ed09ee037407b87e30dda1aec35c905b0c8e41621b0c12902c2015c1b08305051b125c1464305824e29d217cc4eb14ea32140aec4ad098504a60948057060a0fba094c3ef0e32058402b815d02520a362248bec82bb0fbc38c816100ae064c5f6844902ba125c5868c41190a33fc67182f904ee02b42998241051911261308b8487df0d840b0819315ca32b41f78bc50752125c65043ef96ba098c5e243a3864e3cf21b0c0571979058602b8161038e1c6469341c7997e015c3898717197906d617d824e82c3015c38b87a082a30d6c23390cb014617cc270820b1ab219b41cc83a30bad015e0a8819b0102015c4a6815100ae4cbc09392bd032e066c0b081b50c6a0bdc0e38a2d147a0b1e2a68a78838f049c4f541b582a2066c02b8197257a05849978127145a27ac0e389fb04be28420b0d32f024e21b42a982f70c2e0fbc3b4875d06c22864127825f13f1015e0a8819b00ae058424681270825058623681b5024e05440cb805703360e740b09215061e0d1416383e7988a1c2462142c7824e) (ReplayFast.packedGroup 6 0x2c652444980162d0a223c00b185110fe0058a2e8867002c623442380163072210c00b18a110660058c528827002c53d43fb801628fa1f7c00b150d0fb60058a8287cf002c54243cd80162d421d5c00b17290e7e0058a9e8723002c5b7437980162e4a1bbc00b1a1d0dc60058cfc86c3002c63c434f801632c21a6c00b14d10d1e0058c348683002c58e433d80162c7a19bc00b1a710c8e0058cf28643002c69d431b80162ffa188c00b172d0c2e42683c907e90c1687d847f20e503062e785ed0086030217cc20724ee466a12dc73d04b50bc63b7850f1c5d0bae2ba876285cb2bb43838aea858f331c3838cc4851f1b843718026850731a4632870718cd09a6134907284f3066413c85bf049217040d0828317de2f1438a8bec85071e642e0827903420a0c14782c7075212c2163cd0119fe1c54656428f858e0a3c67242c784ca329a147c71519410a0e1418b0e851b2b8438a8af685072c3413fc71515c909e62608698849308d4122423d89ea08f2122c38d0fc108d642f92088443002c69242158f1a087410f8f8083af06b40e3c00b197506b60ce815f0e2a0526005819d004a05240c4c00b1a4505260ce814902ef002c6904149833a05240b0c00b187d05260c98149001606740b08d19161606240bb8c828313002c1a586d904ee0d1c10a8beb09aa2e0a0bbc40b062105860ce800b19c20f14246869e829306740a4815f801600946914149833a051e005870b1a49043e279810e828b002c0eb41438cb6151a094c7150e162c8a093c3510db209dc19188c0823b002c0db8b508103183404041138146108206ecd2904de2e22060c207070a209c0958207070a209c8d281d30506063c11740819796182c5e140678146019c103835b0466179c116891f00460e0c0d68701125e3f9c26384d3001e10b40678e7080cf0e0c02b86230929015e103835b23620cf448e405580b6117c2184031a02a403c23e900c801b032c000400b80ae0154018800b0182019c0a180dd0102003412440dd8016030402b80310626057a060c0c100160d7402a8067028613dc37892150cfa125c02b803101ba11dc078875f0f220abc03e8b4c81bb29d43868a788183015c018885480af002c02a819b02864cbc018808107ce002c02a89450016066c040805502860e74246932f0062015c23b875b232203040cb80dd0a562a943848aa281bb2d543848b568183015c23b875f0eb21d843c1875b232203c4183834f09d6002c0cd805502864cbc2338031036e159c7c8800306420c742908523029201fc0cb8673031202a406c80910441015e02a800b0336050c997803108250156018805700aa222a03ec34d036e0c1c14d40558062002c02b819b00fa4cbc02a8a7080fb015c018800b0336192c02a8081091a047406e84770eb6464403e931d0b26482c0609215064e0c3c1be84eb08ce0e74089411d97221c245c74113860e11dc3af87590eb6464407881b71f22000c18e8523030e052485d80fd03fe0bbc35f90bc81bb31343848c4a818332443848c8e80fb065c00540318016015c249807d0062153c24b8be904be2e02018c11300ce002c03e849300ae0e4404080dd08ee03c43ad9191023a00c40cb80c107f6482c4d6830f1c9e167c26384d300d6181c17886e6823b015c00584930226019c1c8808101ba11dc3ad9191032e1e741d583fa8227019c005807d0706124c02b863b032e0f1427585690182272424681131682097c22341138226286c5db85671661044e12f8a05171e2d3c4a88a9c81bb31243898c4a80fb019c005849300ae049c53840678336002a018cb8d0e262e3a005c00b0e321c440188d2900ce01f4937800b0e3200c4146807d00161c64018926f02ce176c3048b0d19c62fb42998cfe801700c44a7800b00fa015c93781771831002e018894f051201f4033926f0d6a059c12e83250016050c27b86f10cfa13ac3f192d70eb61d7c8c8879101ba2f147948cac81bb27941578ace801701f412e83250d56019c2ed84bf01ba044c005859d11c5044e03e926f006225d45e28ca10d56145c0b38ae5087e32b206ec25d065e11cc19286ab0bb6129446886890de101f6033803100ae216c03e81130e3231240bb856d084602f42e7839f07da2e3203ec05700620a2403e87191a3501f602b803110b6019c662807d0a9e125c4378bc680fb00c402b8cc510b6019c1cf807d178e1884657839b16bd01f643782e51109019e01880670e3204a2033c7a10063019c06e8751006204740a1403180fa019c06e855b00621c4402b826b172100c6033805701ba1d44018806701ba044c08ec4bf08da17041a0411380ae32e206ec07d066d00c60a1803080cf01f4033871117e20994033c0dd0226050c03e851f00ce051408e8958828b037403381130286147c0a2811d9ace13a40d183270d6604746cf82450d92245a0a2c11300fa015c0bb80dd0286123412f895280cf2f1402b817701ba044c0a1848d00ce05145138abd180e2cec29587e324aa1f720a2c11300fa0dc402b817701ba050c246814480cf01f41b8805702ee03740898143091a019c0a2c1451ace13a407b83450cfa41a418c8cc10db6051c51b8b4b02bb03c4373414789d609dc3f192d70eb61d7c0868791040a0abc4fe414590e225bc4a9834f04ee081423b875b021a1b6c36c8cd48227))))) (q (q (q (ReplayFast.packedGroup 6 0x1acc35886a70d2603040e4852300b20e740cf81b710860c0485f40c186f613c4078871b26621d6c25384a5232220fc02281b7075e1bec22090b680af1e7405d8029004a001c43b86b306f2066c0cb860104da0cdc22a8c4100ae122a05dc6ad000d013643b819b032e013417b8029000e1a4c35386b10d5a1acc28180bb087e10cc20c810504020dec3b788470df61c1c30481ef0a8e11241b5815c8177140c1bf82f703360c1c1f7839906f613c41a8819b0db20d6c291805910861d7441b85410ef20a4414582190dd101661bd81c90df61c1c304836b07d9015e27884b4809b118418385248053009443b8421000e066c1f380f1060e00a4026805707560c3c0224057800e0dfc1ad8207054e469406480bb0b4a46c448f805701821d8a026c00503a20b7402c804507560d6c10382e2808b08448c08f8f202e48ec0e08045043e3dba014c877004a10840cd83e7060e03c4003802905ba01341d581b707a9013600382dd03a20d6c103822d05260b8c068854a8053009401483ab06b6081c43a4029804a0844014804d09fd00a643b8025084206dc0cd83e7060e0c3c0d480290196034439a821480fb13d40124007861e001a016c2992661001e003887703420094016807d084231043838165083101f601681a1004a066c0cb800710ee07bc03e83ed02ca159a03ec38500fa13fc29f84550a8e13c438d8f910eb609d418e919105de184c07e848b1dca06ac19b407d870a013438386ff04da0c42026c26d075500b60d080250336065c003874b03a607441c2887703de1bfc1cc8375064e0d1419482ef215603f406780cb019219a42e7802d06d60a1433e804d0842118420c84f10ece3b92026c025009a0f9c29283ef09e222741bd87fb248d013602680f107420c8438d91ab00f900b60e4804d02ba0c1c0db8f81218202541914007870a21dc0cd81ef0732065c0d0832706ba0bbc07e80070392070c30f860d009a00b430380f902bb118422384190df21d4a07cc15d039100b643b838503de065c0d0839906ba0c9c177819b01f20bb412880070386183401685571d6e21ea016c02d01120e92016c0fd0392187c026802d060e10842ec8446805b03f40e4861f009a18c40fe865f005901361d5839f08920c448f3837b12f100b60168215009a087485a8273000507f6236866c8387066c0e481a1032e07f40e081c300d61ad48d041fd8c0614ec0fe83a507d6035c0688611060e17f41d88390800f0e141cc832705da21dc0f78369073a119c30f863108160cb419581a1032e0a5c1f085b7044a170433b882d0a3a001c167845b07f21f3c00691b90e9a07cc0fb912686e310e41b84285915a0a14091436987320c9c176835d0342065c0cd83690c1b41a47c786ce86d303dc30786b5105a1844306830702ba0eac1cf84a709e203c41b4904908fa40f2308c44904da3102307c60d06f205742108c410e0e1062306c52304da0fb2300c56707d90de61d583790e0e0c422fec307042907f62fe81f303fa43ba2fed14103ee42fa125c38521b101168a081f703fe42fc0228f4481f3092c07c42f5870a0bd2226c44d04e213fa2fcc40f1072483c22d45f58b8e033431745f181e231022f6c5ed0be2418c09b8f248be304e40a08f148bdb41ac85d81351e5510962fa84248bbb17742f3c197038d139e1af823109ce08b22eec71502bd176e28884b90c99175e3878b248bab1c1c6554081810203822e2d0851e7e04dc89745bd9a261c2c68a45b189820ff214ac5f90b6107e60fc8f051fea078c7f541f983f23c0c0f28f0083f307e414a45bb8b9610c22d8c3b52471043e00193131e9a3cda04cc465021d020604c808119a5101e23e847f21450f5e7f282bd0afe0f5a1d8d1292266103c7d4437787e2040c579434f869e1c541bb420982522c8204cc08107622f3a047c2090132023c20385fc8b27067453a458389ea206a2b5c02504e211322b3c3e70e0e0fba2a9c4c108ba193225ac37b2661118e2a28e8a87b30f642b58141027e3c1a1eccf19210e04f480e40a5a3ba0292083c105020e2b6a1d3c4630cd90d1e28692ee8117022c1d385c110150bf617b81a1032e384c1ac8329068e0f6405484b506c2154c17e8461015a1eea2a9c473015a13da1ecc2f71c260d640d08347032e154c2b383d905f60fea1ecc2fd09c211cc249871b0a1a14f41ec875a8acf0bdc7098359034213ac181843e86c3146c0568524868f0d841a682fd068d0dae233836a8ac706b418c455b8af215fc336454f86be0d0c3d488f3013e153a2aad0b103d23cb22a7c3271b8115262a481948a9b028c2f98467085d002e005873a804b002c01241c9801607222a3c00b25c909ce00582728a7f002c962453d801634fa29dc00b17a114ce0058d8c8a57002c705452980161faa22bc00b08ad149e0058c8a8a4b002c4f745238016281a290c00b1665147e0058ab28a37002c50e450f80162ff227fc00b1a6d116e005845a88b3002c22c44fd80161c72257c00b095d13de0058bb889d7002c60744e98016318a270c00b1929130e0058c96897f002c58544b1801629ca256c00b190512a60058bea894f002c5c544a58016341224ac00b1625123e0058cc28917002c6964477801634ba239c00b15b111860058ac688bf002c574445580162c6a228c00b149d11360058ccc8897) (ReplayFast.packedGroup 6 0x2fe136852280b3066c42083fb05f6124c2098025017e093c28d402f82c218c40cd849307061b7c2ee80250232001c430853d024a046c40f926d1b4a235400d800f01e601641ad820700ce473c49780d5005e41b41178fe707f100be01782870ec501662ee9299028e157c0ab895100b1055e0789018823718c40cd84930bba0464003853d004a02fc08d814784da0e7a08dc3070abe046a05fc2a700ce032405f411b89e21c6c4a889790eb60c748c88f91030a131402c41198926177408a82670a3e13dc08bc55f12a104568fa8841131a167a086c631004a043490a835b0229043608b8313004a066c2b385dd021a0c84261833d083203c41b98103113a4cca08bc0250336159c086811703de099c18d41178c62009408ac26d06f104362ee80250e0e099c27083410a1e225c1bf8569084102fe103837f06b646c400382f9102623c201ac1570461004e00980bf071638ac08b811b03320e1c2ee817708da12ec2e0803500820b32026c4db009a4adc165403588da036404482cc802706642ee817708da06640128189006a02fc0cc8013083a051a01ac1990bcd004e0cc85dd02ee170400981190d2a05ac0cc85dd02ee064c08a85c1032e009405f838b07f204ec044814d041a0bcc0e48255006a043416d810b207a3f341b8903e82d706642ee817702d602fc1f480d911020f820b5c1990bba05dc2e0816b0027064c00982f3032e066401280bf071614cc7408035040e042c18c81c1205207dc821416b833217740bb85c102d6074c47b81990bba05dc2e0816b05b60ba436981d304760534067416b833217740bb838b058622fc30e820d11ee08ea0b2c079253d00d61c580bf0bba05dc0c98165006a0ca43168e8104aa1864186821305761fdc174811902d61f7c367416584f61d3a01ac0bf071605ac74b81651d020cfc01a4165861a084c87a403582d60e2c1a1820d031a17740bb8417032602fc0098165006a13e41f0801d05790596236816501b21f9443182bc82cb1704236890707c210a41738857109905761d88fa1081a3e920aad1bd01ed05162f983a682431324927411d8a2212ca060c6e502be07540608024821b0c241838422821712c407cc0f102c1033e115884c8183030426085c1019e17a42f780f90d06091c49840f98182130407c80cb0b820eb427a86f10d9a1b5c19283290b4a1ec412a892c81f3033c2e080c10982176c1fe83ff253e003c98040cf8b8219b4060c46f004902f69538024812f3f5c84190890a52421200fc2db00ee007c93640358812172c107401f806a007c7188ec6806b007c71882db02aa1ec47f6803511fe144428c80970626068a04bc0250a8a154447a403582aa0b6c03b80e90242007c7f68545045249a4718890b101a025c0a683b8803f20b471883fd1c620b6c03b8155006a369411481251cda05b4074801f03320fd42ee802502ee18b4333833f019a063416740bb8e2a05da047c075253d008e06780c1034202f44e18023197e09c46894023819e03040d086370dbe0e340618777040e095405e802306be270c04780bb00ee107412591cf05f2024407c85410eb61c548c88ae318ba1f9c9378cae81f331ec58185410eb6464493787e71a0d033e06086370dbe0e340618777040e02f4011835f1386023c05d824b239e0be404880cf0a1a03e4278810b0a821d843e088650a821d6c8c88c852416164a085c0230182068410386df071a02f41af89c30c6e030c3bb808f0176092c8e782f90122033c07c810d18b614342a0810b0eb5043638a8ce281f303040d080bd0046270c65f80f904e233d2085d191021503e606780bd0182068465f850d071a081c31b86df01861ddc011835f1386023c05d824b239e0be404884ef0a021d6c3b091910f8203e464c810ba41606740e440f9817a03041c682070c6e1b7c061877700460d7c4e191cf05f2024425e85cf045e06f412440cf8182068431b86df071a030c3bb820704aa02f4011835f1386023c05d8077083a01ec12591cf05f202440e580cf197e2b7457c8b2105fe13bc1228693046a06f411785cf005e12f443c87bd04ea1e4c16440cf8182068431b86df071a030c3bb820704aa02f4011835f1386023c05d8077083a0a344e180c10342008c1af80bd071a18dc36f80c30eee473c17c8091040e095404780bb00ee107403d824b0396033c5758adb05fe10041ab84f10db2081c1af8289048a1a4c11a86ab037a2c5411785050b9e00bc43c827505921e543ae87bf106e1e6c0be841b087a1ba2067c4f10ba612f43e187650a81030631b86df071a030c3bb820704aa02f4011835f1386023c05d8077083a092c8e782f90122072c304817702a60d3c22680c10e2a117a060c17709e2030438a844a81831b6428681770ba6113c2008043097a1fa438a88790f7a49bc27482750f8a1e4c24783730886042c24182d081770a4c2a74059823a13aa02bcb2b0329013692982ae808b0dcc0868203232900b61bb83f118d9001e0d0800680530a3c3a14007800e1a4c43b80bb00ae065c35386b10d66066c3ce802908c2106421f84330892140c1bd8105040205743b78e3506d500a602b80070d661ac490a832904964724187879d0336065c05d804d005221dc016839f028a1494078804507a900b627886b30a06016418883ef08ee06dc016405989e2)) (q (ReplayFast.packedGroup 6 0xc6c0cb88970a3d00be18d88bb09ed002e1f0800b0162002c2c2802f022f06ec2e484d0805f00bc0bf81c6801709cc0a481a3139205a40a4816703620e0c07b810b005e057c139853d024a002c30f848506ea1b0480c81f72049002e092853d01ee042c6d8901b02c212b400581ad022e12520d6c50512a2080a0b4c14901ee042c0b38273139214f409282fd203905260b380f98c6205240cd81c680af0cd492b402f89aa00bc2548265038d00be02b86f7005e135413981ad02ce049429e815f070615a43eb82fd01ee03e40ec875703d2406a02bc1670336075c02b8168835b1e740d64273832e071c00982650951098e40383b883bf06040ef426189821b5a056ccb3015a2baa12ec66b011e0fe20bdc17b170e025467241b58e2a1c1c5b381b51955093e26083f684130c1c60c41298252175c104424985ca2bba122c5bd19650576288881f11fe0ce2079c3b101e60572102c0f11885077626384c9097243da0d6c1c702ce077402c9177063e06b20eecda10345015e2f28056836306840bbc059040a0fec0bb8523069a104c0d8851b005e077429283810ad21abc21f41b1840a0fec1bf8569087e09dc209802f0d2e05dc29181b107ce0d541a685050026149429e81ed0c1246143cf91870152475a102c1b107ce05dc1a682050856065c29284f10a460d5479487690eba042c0bc4205800e146a0d8c1c9265e01620bbc05902260722093c0bb024e04e420a4127834205da05dc243005e1e640e4402f8362090c01785230176146c102852502ce104c01283e7048a0e0c2b4843f069a0d8409383fb13920162122c45104c2146a05dc1c9078a0162017c2430392125c1f3802f064a0cc41c18451219602ea017c1c900ae05dc24b83e7005e1a9202bc54d112a206423380571fcd06c6121819903920e3c2ee8177036220642338548848707241228a0d07de13cc23280a304862a2c2f99343028a10c42ce84030f0218ba121c24314aa091450681c9092e114a122c24304d62952121c1a107dd0906192927a827304e40e4849701820904138826b14110906528826d13f908ee2f192a6842b165421b8645042908de28884b9264900d601a842e845708ac80742358ba21fbc240847d212508ce13c85b0845f3c643658f1e8457403423f8fda845315d499c422587861edc3ed84ae8433018c21c8219077d08860908338843f11ac2368058842b08541e04219a43a14da10ac7b50fa21162108c6cf0b12271a107c20f048608fc83e420f9faa09047ee41fd98ca040c57541d58e161c3c693419f83aa0b1c387819e83ab34d440a8cc8837f1a6c94782e7237d05c60b8856906260cbc6aa83e10bc2170423686d70daa06fc335417183360d6c2b48331219606840af8313065e0d9c4ad85f70f3a054c1f081ed02e2173c0e4860903aa0ae436780ed0d26085c29e87790eb6464441f81fd0df63b94283849483ab13c40c7c67d06ae1ba441a919104061bac25641718d8a1afc2da82b91dda063c0728b26829f075426087c7029e171c0df8170841b13041624203841a2b941078a9b040609bc586420f80222c3c1018b0d041a09fa101c20d15ca030458782030e162c42106c1a1097d080e25f88a3155e06841328ae483fb11dc19e831b25d20fba0f7c2210e16071a0dfc675037d07467d98fbb08fe3df20c9c35f0465063688981e121a905460c9818c80cf47a4033412786e6049a089c11302a1035e2768864801b035c00641cb8cb60baa0e1c583004907060cc85dc837b456c01241bb871a127a004c28f001106ae3838c68833f205469840e78036039a0b3c19f0d5609e40ac872b02ce124c0ce8318833f49bc25482650926071a0b3c5ff02cd05fe13582650a41059e0b3805882d706ec0b580f4817f02fc2e241678972145c16286ab092612e4937878904ba0cc40b384e322b609e436686d50d1a067c3b1918b02fe4bb20cfc2ab04f21b320bfc78924de04c4249819f02fe0c5424981a302fe1aac249831504f21b3415582ad22b60c342358799023a48fc98d83ff01a2139c5ae82631979067e25c81c6832b09ac5c2405980b205da0c9c4072142121c8bd418da12a459424091668313422489d81371e8504be24c849b059d0436086812e80f716bc03d855c821b04341ec417d800607d479f413184ca09c45f6407180e21922008c01108d60092015c02b127904660988118825f0f6446b8133026e3c3205fc0bf028224da06fc12f01be04cc09e8f1c82d7008400d80c482af3d14822813d2279051e03e83630de104e60d0802481bf414481081371e1d004603e802506c639f487684972376066406f931b110224fc0088dfe81bf00941b1807d0272037c87686c707fe00942ed915b21da125c0ce80f706c601f409c80df0d8e24c441691bb22fa00340a380c783c2031a0a3c02522b606740d084970392439c09a4139804a125c11e85b902710046008800f21e2036209cc1390b56162a09cc4c1126904d62f882710f5d04c632b863f2269046e32a86592261046689886412285045600b843503cd04360988139026a3c42079c4111ab903563288236817f3d2c09c8f1c80cf20b4932825480b301640338715038d019e2b58059804a0624086802f870616140cd802f0392016406a8db100ce02fa06ac00702290166318819b0bba00bc292843f00b2) (ReplayFast.packedGroup 6 0x7b41f0823d0182051491940cda63e210a026c0750182050402c81ed0c12013427d80cd0492090c69588fb0a821d6c8c881611922482c58c41618c26080a066c1ed0c12016403980c1197e330410b817a809b01640458161009a0332124c70b0516321a03ac07500b2013606081ed0c1209240a2804d1a560a2e10184711a3901360a2824903da1824039804d0e16085e10184711971013603984f1198223ec0a28249009a080a0a2c08b08da0e242e088f903da0f8403981210282085c0cc806d0b4e25f2026cd1f028217040a281c9020601341a583e10b9e022c23681ed26321da441b86e90cfa06646bb8c450cf20d7c1eb8754849301cc0608c87191205ee3858c5e80eb0244236808b02421704060814100ea01fc12481c900b201cc1f080cb011203340f688f902ba463c14a92330bea02dc12084cb09ca15f41ca82f7063204ec97c80ed02f60a2c1618299197e09ac5aa42c3812a2d5a14cc0950e162d2a145cc5b18e61c2c638417b82f60a2c155829915c10aae081875685172be49608cf882f70a2c65f834902f602543ad8aa3068e2df2145c0950eae040c15540cd81820f840f680cd0aae48cc35b857d0331092611e8075012209242698153018201cc0f6869b001a1824094821b05860a2c65c42c384062d342388b8880eb02442e0808b08da0ff406c81ed058601d411e929e8587022c2e0846d07fa0ffc06083e103da156c2ab8246857b12bc8d69288856f1704236893903d90abe2b9877511910aae552870b15290a9e1188db70e7d082e1058192838f022c0e342a1a2d6457c23f9098828f17c410287150fc5041e0838c8d02062c5205ec14723e202f2058c0b1033d0a663858afa852f0e4c65f42938cb2193c14940b18162041401742958292050c08b4293843e19548b84291826a411209fd139027e415a0a8c21f02a2195c11a428d82920842145c71f171d0a1e2ce85c71052009c09c818f042240b2080c1131ab2045a07fce310d820472057c0af01fe040432e40af834e1c94391877f0e8e073c08180ae84cb195413240e18c860382132c64f0c8645fa0fccb5d0e1e2e22056c265015a07e2142cbcb04d62cd213fc70b04d62e6213dc27b0e2a1c3c68b427b997e1c1c65b4279822610b4269811684ef1c8c13ac77b039d09ce0cb8ce284c320242d94197832e1c542ea425f88b6483c3a641698b0214b2003c169000d05760ae800683bb0774003425784c2001a127c24f000d083610680068443088400341bf837e001a124c909000d08ce1198006829f053c003423b8476001a11bc237000d01ee03d8006847b24440034227a37e001a108c2c5000d05160a2800682430484003411d823a001a0f7c5db000d076e2a9800683b30a5400341cd84f2001a0e3c64d000d06de11e80068133026400341a38f8e001a0b9c173000d06863cc8006833b46dc003419b8fc2001a0ccc7c9000d06463958006831f0eb40034177844e001a0b8d335000d0586350800682bf21240034153a386001a0a4c511000d050e25b80068283067400341398a26001a094c515000d047e22e8006822f14c4003411389e6001a085c127000e06843188139016103e63668319055a0a8407540e781a2001c2d484f30e4216ec01340b1882a02ea053c2590146473c0c8838524d9029693285588117130400340738342001a037c00709e61674052406d8766001a02cc199000d0116037929e805f04a4124402584ae023c12a400f819637ca003c00700b1002e42c81fb00e5001e007800701f20c5404540078016001c0b381c6801f068c005c46d001607b40cd800704e618240128177001e057c29e802f05ee0c4c058852b00da011424a8433112e149a022c2730a0e0114239897909d501160e6804480db09cc19e84190a0625e2022c8451d3500be0cd8025001e05dc017817106b215a419785c108da19b410885cf031d00be003800f21ca11b4017835b07320cc40a181130cd900be0cd802502ee00bc007c19b004a05dc003879d061e10ac0078488803340a481881411e11003e1be9215061e0114358842b0f3a066c23687ff00da36f41748019001e039c06c810d03b6029a022c327074626341764025800e00941be9215061e1acc19383a305da047c3ff402587c2171c32d8025008a0c4c05b402587c2171c012810b02e20c4c2b48605019a160415b410b83360724085802e822706a48be8df282170f8410b865b1296057c1ab84f107c2066c0e485cf0cfa1ba441a883b23221ccc13a40458336001c089802f0a36097c291402f800e00bc0a48311079a225c224402f805e097c3dd402f84e6097c0db802f0a3d001e1f0800708da045c0ec819b021605dc0a98045060e0582085c27b05ee011600384ad000e11b408b81d902a6066c085815f0ef21d6c8c884b103de0d5c1bf86d904e609dc022820284f7001c236811703b20dfc8f283290faa171c32d80b7897602dc2504007a2ee001c0ec40b5816a156c3aa418f82be13c4139818e84eb1c6c0f7c273083213ac6ce8460838f071c0af870b04ca0c6a0acc6b302b1068e13981a283d34b1c36641d983de057a050c0a10cd5075e3838b5d0377004465f41b18afe24fa0d6cfe5046215fc3b1419799521c3c67c417f9eae1ba20b4c45d09e60fac1f9853101a2134c8e14149832e0e7a058c4f70f76))) (q (q (ReplayFast.packedGroup 6 0x47c00d83d107b609e200dc03500820ed402a83c70b5e006a02ac113004e100c02a401b80820f4c00783e5076a00d408f805b1ab2006c2d3866680b701041da811f0d39010601a811f0d1e016c1e3806902a6134c1ee8210806b034401a8079023e01041ff84290cd9010601a8079023e0f3c2f580a10cd900d6045800f014601e403980d1023e044c1ff8041076a107c0a080590136042c01a882d01e20324056828504b2169c0b2929f0e7a015c125810680f301cc1ed83d10b42003c08f811301da009c8c485e30b8e177c03c80a580f6084203cc1a107b60f442d083df023e044c00b8211052a04a40b7927d014a01e40a080b1041e04c432c8bca81db0f6c1e8811f0aea05c201ac1491d8e0f241478898801f00d434d80a3006a1a6c1da811f01320f1c1e5800e8133044c01388cb267d003e01a8099001e0f3c8e580150d9900d604c800f023e00d42a283c709be03b42e782e70086054c26c840501160ffc0b18831027645f402c827d01d622cc16c812481db047c0764035823e00d404c80270b0203b6347808b01d900d608980348133047c08985a107a215ec0138035880646241738226801f047c07d8035001e18a404c84d3042100d634d881707fd003e08f80a3006a076446582470b5e003c12c40fb87ba050c4054099823e06fc1e9809881e3043c19a86570aa900ce0b68109006503b606883fe805b00b40768ca0805b01346718141043e064401640ed809a338c069870f04de00445b940e581160672069c073019f050410f804d19c609cc0c88167005b07340e481c1005a049432c8655213101d636a86a9019d006e089828f2392009c00d840308f1002640980090c05017606990831e320174255810d023e42147028e03072e0edc096805901ca080c10a8075211a03b406c8fd7084e10e409c8d0281db12ac086812d01ee3c64701816b04a6093412882a3060a078c2f640d389560f4c1e8818901a604140a740d388f620b483981f11e3103360948210817b34ac69487151981019e65b8b6719a60e6c655402f8b8201cc01791f102820724033807d037a02f40aa92cf0d8e027c05ac3090411027e148864f0be22e1410e902880cf07342e0802f00ce027c138827f1a79027e38a870b04d62e6a033c073197e18940da8cd2805f17040e6802f0c5501262a08cbe805f022c2ce81b70b82033405a83bb039601cc0e6821f0c12004c103814103920124360812101a603dc8368325068a019c0a48295094603fc27280fd04aa02a40178147013e05e43ad9191031606142868cb6813f0db40c1809f0ed231043ae92d681a7022c02486c10b3a06dc2e080cd016a0ccc10380130776072c03981cd0c12462c0c988111f1a02441b38141043e00bc04f8ce3048a143406981870ed21d742808cbc81a703f408e80b0809f1004286804f0885027e0a081c9043e09ec0cb8401089e143406f844301fa013e33f87ca809305040e482070026022c2ce81b70b82033405a83d1039616fc1478073039a087c0278091013e032405b835f231601244778255065e034c17980bf005e03b4134810301e209ec227819681e307f44278c9881db0c24181865918c9034e0a081c9043e0ae433e81151bd61964671840d02ae373414b40b78e7e03dc0a3801903ea07cc786404f840e16740db808b0b8207342df8231016e36dc02791a3021a1a4424e86d0819b16740db81cb0b82073404480d10b3a08c415388c30416189a063d0bb218611f485b40c1816201cc2e081cd0177022c0cf80fb03ea3c8478d847d045d02de10f80d90462064c0478fe7049d02d6045821f049e239c04f81ac80d3097406c404d88da01340b981af02ce170404583e111ee3754426404d816e0f842e7804303da016402680cd08da022c09085c10182050417b830d016a19f42be86bd017608f411b8295023a072491984cd09ca056c15b80fd05b6081c034834501a603b410281790eb61d7c8c8879101e2031c14d40f195963b9462c40ed8e1605843748c3b159a20d4286836d218d034e65f87e301a61ba205dc0b50cfa013418683e10b9e033406080bb01da03c465f8c2306ae0582078c0ed017602d435e83e10cfa013418682f70b9e01641a480f1159a31340a2931909e21d9a078c34907c2173c02c80c102f60584592850906da03c20bdcd3502c313c40bf40ed81760f8405a867d009a0c342e78059019a0304076870b1a3a013402c82f7061a0f8405a80bb018203342e7867d01da1c2c0a2836f0d7a141c0788202829f016410140f181e207b402685c1011611b408293311c6e139403f811707fa01ec15b808f0e920bd20a2c0c1188503b665f84f106ae1ba441a883b23221ccc38d8c1b04022af205dc04d061a03340608141039202ec2468a4b0e1609ac50540b5809a11b42e088f90116066435980b4819b0c3c05bc3e1034615f40a7407586f60bc4100404d88da013414a84e50996050411e81c900ea1704060808b00e60f8402c81ed11f2182405b82f7028a15142bf857d0b0212441ff830b033217d403f80cb01121ec4068869304820c641ca87ab056a03b40668cbf02c205ec960820282c32bbc634837302c21f62066c8fb019a090c0b08e37020609ac5ab4161842e0582121c26b1549085e28682ab18fd0586592850d1a2d033638580cd0df619842858b04828b) (ReplayFast.packedGroup 6 0x4cc7ec403d8282072409181251c620b7c06d82c1007a3ffc7e7900b08fa01e201ec08d0cb200d4880904b229a069c030823f0b3200dc13b40358872013467f40318282001c0e483eb043e032c068805901060024018914f228e40047d6912500c602340238035209a00dc09990910246049471882df01b60b048818069034e08fc391805a806b0fac10f8141019640048a78007011201cc906909108fe00cc220802f22a500c610f80d1028200240188fa5006a00fc01e80031f1a3dca01ac21f01a2050400480311f4a011c0658f631f66001c039803503a200cc220802f1f7d00d610f80d101963d8c0a080091f4a3eec02c8073024a0b7c0378fc1040602ac23e80328063050400381c9043e032c02c80090076017401a900f1ff601d47e881331fb6049416f803100f3021c96a40758282002410f80cb006a3fec8078089007601747c6920d000208ac2b982bc806b022401d805d0282001c0e4821f019601640418009011a01d401a915d225a01e4849805f0266413c7c68001034a15cc10d9289055e1e94144814b022101e60a0821f0246049471882df01b60b048889163034e01842cc827680bb087c0908141001211ec0368047225e1ae489b856f057900d60318083043e032c1f5800700ea023401d8141039201640448073001201e48978081241a048c09280db058200d423e813f1c6643f402e859b04e900d681f803325aa337c2208ec31aba00d489a4081843e421423f8033088200bc89a4079843e0164039814100f2049418c804d037a07343608235033d01e6041821f0196001c03a808d007605dc03982c100de01e441788c50f620b5c0008235034a00bc031821f077a04ec06d87230e8e1ecc05983c30882165c8bc4079811a00ec0a081c9043e00bc03c911520ee021423f803280f3018c10f859b015e4274220877c80eb087c11c88c5005e260a037c2c100c6087c0658059010605040918e3105b20b7c06d819b00ba01a402d82391306013431540698b36165c88d405da3721c8c29c928880b71dec3d981cf0786445423e911a806701340198d06808f087c09086c100d9010e1fb80530d360c5c47340418822116a01ac65b050d00ce1388cae80571ec408e882c8053169c8e4816705a5006e0a0810b039219ac00cc00d07fe01141fa400b8cae17e2004c04d0012002c085800f00e60c2465f86251981003e10f808b05ee06840e6807504ad002e0858073037a02d2004c21f03de087c0a4804d02ce0bdc039808b02420844085830906060c1c65f80090016003c35982370da20acc0ac86b3011600bc3a583df0101003e181830903560102005c00b03520f7c11b82828013087c04580590292045c26784cb02420844085815d03be056435981dd046e074c2df802f0da20b841ef800901ee03846204009870a37a4109873d00121732002c029000a022c007811f07ee0ff42bc85b900561a6c45b804d0282042c02c81a100e6044c14a8033003206f40cf8035008638cc0fd81f31e4e006c795404383e617b201ac113023e0a540268073034200640de819f011601640a080b1001e00141fe83f70af222dc2dc802b0d3600a4019810b076e05f401a82f300ba421a01ac1bd033e0ff415d86590cfa1ae45c28d27018e087410d8dcc8033003c0a0800500e60134045811f07fa0fdc2bc81a100b222dc2dc802b0d3600a408982950066042c1db80f7026a02dc00c842503e6027a019c2f70d8e1b04718823b018100a6002808b001e047c1fb83fd0af216e4015869b116e01340a08059034201cc08992c90016005c17b86c70d8208ec14a80b10176049404382d905aa0d940148659002500ae0518098804304e41084005809a0014010807304e2099c5e24021800a004e039813119790036045828c800b01340a6801300e600ac00781410042087c06583e9076a04ec0028259001a369401985ad006a11d40ae40358216049401a8107012e0106184830318c900d60a8811906120c0c630403381960504010802b00e6001412c83b5001a36941f480d1008e087c3d88319006a0c941988033086a1b32019c1bd045a00ca01ac1bd04b236941f491cf0067118c080400d84b20e143774005843e00ac1da81130366010c01a802b029a04ec1c280050226003c1f483b5043e020c01980410042039c205833b1282032c00681f703c206347fa911f08fa0862021c02b07d2087c0908113001e00ac0a683e9076a04ec0a08083006606cc0208013024a39b486280730042016c0218fe680b7050409280f90351010e13e88bd01d501060a48475256621f40364005800a3f9c061869a806b169401391dd08061fe2015c21f001e008404583f48043087c1f582290042032c12c852f0b460e1412d4021825606cc037401b88fa3cc2007c14100b60ed401a801b0082003c010802708060f3c08f83b5051e0edc05281130862173c02183d325ea0364085833524ca052409788e900ae03d409981371e11008602d8035003601041e9800f0b5e047c087840b00421b9401585fb01e2116c3e987ed032a13f2015c11f1ab2076a010c05b079e00d408f81010036118c01a804100b60f4c2d783cb076e16ac2d383cf001e01a4010802b06be07a2034c11f019a03640628207115e469202dc03502a6134c10640558be2049a020c3d102a6100c45b401b806a)) (q (ReplayFast.packedGroup 6 0x1c03f8141043e006c1fc83f70052002484240298286050402c806b00fe087c0f381fb00ee39d43ef817c8037001c03f821f03ce006c0fd8e7502fa07fc02988cd2261006e10f81fb2109001e03f821f01fa001c005808b017d001e045821f03ea000c07e807f02820ff47c680df000d00660fa80028027022c005821f00023d240a0915d07ee04dc09e90930096413a005c141000f0134085400181160504004821f01120344065800107be0f4c003800b02363e9c89891271ffa103c01d825f08b642f43e791b90e8248647e482b08017087c06880cb0002002c00383d307be004c7de8faf1f3a3d9c32c823f0052006400d866d01aa3f12014cf67043e3ef43358fc704b2207200dc08300520002009c21f0106032c000800b000e0f4c1ef801b0cb200ac8029107011a018411f802f0026104421d915700524562017c00700020f7c1e9821f0196401403984570876456400c804503de033a015c01b0cb2103c01d845b0a6a1f3a00dc21f0112032c000800b000e0f7c1e9801b028245448b59011222e00ec04681a700c200ac84c920d20a600bc94487a501de0442017c5730ade000c8ff91728057087c099803120a5004e32c840f08b2401488387cd011a018411f87450165001e10f8001005e001c005d2690055001e10f80d100020f4c0038653001600cc01783df003601640a081eb1f3607dc7bf80351eda04cc05c8f7700263e7a014c04d005100ce0f58f94801700bc003821f00020f7c1e9801b019601640a0800b0066400c0fb8fe323fe00d401f80130d9900ce003800b0ca600041e981eb006e201401987d10082442201bc00107a6441401780070ca6087c1ef801b00b205040fb90a923fe00d488690370aca04cc2d990750b1a004c887403380020f4c003800b03d600bc32980891006201491687d103ee1164854843b23fe1604867910b221a091c14485650cde1a02017c00700020f4c0688141001200bc019800b03d643e2019c1eb1f2500be003800107a6020c0bb821f019603440448141001201ec40f81810422045c1c284cb00fa0e54069813b01e60a0400e81f7216a002c7c0400780020f4c0418177043e034404481410012001c7d2803300f616bc108811700fa07dc069800302d23572003c001043e00bc015802f043e00041ef83d30036001c88a9077026600c481c40358552056a003c21f00020f7c1e98591000e00c60ad82a9128100be00083d3043e01640448141241a007c009802f0b22001a017c21f220640e488d86550171004e24e9274800f087c32a81eb2206024c81c4001843e032c02c8089010604840a08009000e0fd4000801320223fec0fb802e8027000410f800707ea032c02c8089010604840a08009002644c4018802f8006161c7f3815f052a021c0174031800e000410f8013028200248988031003e4c9a018c0070002087c0098141001244c48af82a100621b343d893268063018c8b586bd22ea165c11240138002087c00383f501960224041812102820024009912f03ee07ac00191150b0e23ac7f3869b23fe0a7400f80eb054a027413140138002087c00383f501960224041812102820024009912d03d6444400f81f7005e000a009c21f000e0fd404480630b1e004c23d82950786057c6ea87b90ac20a4c130401380c6004c000821f006200cc01a803708fe07ac83b40378b1e089201ac21f00b202240418141241a048c09280db05820b7c2c78063011a19540f59039223600dc23e83c308d21ecc2d985390e4500ce0a08009043e07ac87e4031800e087c018801f1c661b52018c0630002087c00383f50196020c0bb807302820024018809708fe00cc220913503ee16a445880028063163c000821f0f6208d4112402f91d63f9c34d829d1fca03ac04e40138002087c00383f5010605dc068808900e605040048fa51f6607ac7cc87b1003e04740e8803303ee11040018fbf0b0e16a42964001800e032c068802f00023ed47e185291ec9000610f80d10196001c017801307ea020c0bb805900e6050400480311eba3d9c00082211fca007c7ac81e51eb500067b081410392020c10f803d086e3da400081eb1eb500062d488b103ee0002018c141043e03440658007005e004c0e483f5001200d47db8fa303d63e5c3d8801f1ef604cc7b887390d99004e0398012805f032c039802f0027084409c8659009a32f4002801304d615448d180a7170900be32c8031002201340178ce28063087c00383f5009a034c068802f1fca06c4118402f812a2e12003c21f019602240398007006200e4017840f019e01f42bb8011052a0714000865904bd00be018800701960344017804d0cb233fa017c0471ec210dc0178f68808f10e421d802f1f7100f60268659006632cc5818ce3263213bc99440398062001c1f580cb01a200f402380391f563d7c0318215005e3ec2023c1410012448c7fc8063042a00bc895403da292400c0318215005e455201cc0470062001c1f5821f019602240418141007a3e34906800101ea036c0ad82ad0072070c7ff8fd901a601942088215200e072c804403980b60a24156803880b7018c02f908e8073023401c81a502221f343b980390cb2086c22c81b9087215c48a5403d808e05040e4805900e600f401f805b203e412c23f84390065016e099908f006b196401a403f9f9e) (q (ReplayFast.packedGroup 5 0x41423d8073075210042278003077620b41f180a9001a019c5e7820704b200943048367009d003622780030776053c1bd860b009d00260a78141000a07240398c9f196e13bc1bd8707266232fc0de8c168003001c0398cad000e01cc0078009001a0e6c0008b5c801f001c0398cbc8017001c039800b001e32f2005c00b000e0014039821f1946050c0c780d2801f002c0038073001e0e6c000816716bd00062278003077610040a783a90a1a01cc10f8011197e000400987790eb61d843e287c1088a18f406b4013828201cc5e280230fc5003e005800700e6059c657400b800e01cc65e8073043e003c14a807d001632fa007c00500e6328c6578cc907361c1c0dd8b5e801701cc3838cc0800f002c0b3821f03de001c039870f0179003600280d28017002c00380730e1e02f400881bd001a09bc5c8400d829e0db40a08005039209bc5b982bf1691002e0c8800700e6087c04581cd001e003408c800b0ac5003610f8001039a08cc1ff808f01b22204149400b8002001c09c8005043e477c37e832f064a022c0e6800f02320ffc13286bd07ad002609c821f038d001e0048167000e34a2004c0071a5200040a080050392016410f808b032207341198107024a0ffc40f8fe500ad001e10f800903de001a004c00519c613bc0a7836d0282072468d9331188206f4003c70b1a4d00160038073000a32fc0268625000e044c039821f01ca3302002c0050bde00440038073197a09b45ae40078012001c00285ef00220652004c1a100e601340ea80bc800f001c00881a104de01cc0fc400782261c5410f870f01ca34aa002c08b004201cc002804d197a33040eb800500e6001c0068cb8800f0d4c02c8203000a01cc660837b0016184c3b4875d0226050410f81171ab2024402481750ada1f8a002c04d0016044c0a0821f06920a5408b81391ab20244051814f000a4c643b480dd0eba1c3c0ea81750ada0152002c7291a35000e00380030282087c00080088007022c10f800300020ff2001c0010016022c00380130282087c1fb8579000a037c78e80511f1a019400181a501c604840f08f370d8e168c3608f4f1ea219ec2b88597053e19c401387b90b86150a002c08b0052087c045800507ed00260048f3e800b0b7c16c821f003e15e400b8fe700a6005434d800509ba03a400d881100e20362002cb27000a0ee2003c00b000e01fc0a0821f01160ff41fb81210af201640158019003e0b6416f82d500da01ac0af8117002e135c10f801d0085006603f821f003100ae10f807f01160ff400580070052006606f8f8d003100a610f80590282049491f800d11cd006e11188ec800f) (ReplayFast.packedGroup 1 0x9a01cc0038cbd000a002c23d8073005a001c00580010012050400281c9029e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33159 : (runProg 6 (evenMask 217) (s33159,get4 s33159 0) p33159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h24 h42 h64 h72 h80 h88 h100 h103 h106 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33159 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,Z7129,(R u1 Z4 1)⟩,⟨(R u20 Z1009 20),(R Z4958 u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u45 Z1873 45),Z5582,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2783,Z6242,Z2783,Z2783⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z4197,Z7343,(R (R Z163 u8 8) u36 36)⟩,⟨(R u93 Z1292 93),Z5046,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,(R (R Z5687 u42 42) u106 106),Z2199,Z2199⟩,⟨(R (R Z2970 u42 42) u60 60),Z6514,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z515,Z4406,Z7588,Z515⟩,⟨Z1419,(R Z5287 u103 103),Z1419,Z1419⟩,⟨(R u45 Z2385 45),(R (R (R Z5821 u42 42) u103 103) u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3260 u128 128),Z6734,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z741,Z4614,Z7835,Z741⟩,⟨(R u93 Z1582 93),(R (R Z5488 u42 42) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2555 113),Z6036,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3506,Z6948,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3848,Z7180,(R u65 Z28 65)⟩,⟨Z1120,Z4977,Z1120,Z1120⟩,⟨Z1962,Z5606,Z1962,Z1962⟩,⟨Z2828,Z6352,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z286 72),Z4231,Z7377,(R u72 Z286 72)⟩,⟨Z1337,Z5218,Z1337,Z1337⟩,⟨Z2237,(R (R Z5718 u42 42) u106 106),Z2237,Z2237⟩,⟨Z3025,Z6556,Z3025,Z3025⟩⟩,⟨⟨Z559,Z4456,Z7625,Z559⟩,⟨(R u29 Z1477 29),Z5308,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u64 Z2443 64),(R (R Z5843 u42 42) u106 106),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3318,Z6777,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4651 u42 42) u106 106),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5510,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),Z6078,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,Z6982,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,Z7241,(R u65 Z62 65)⟩,⟨(R u24 Z1155 24),Z4998,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1996,(R (R Z5634 u42 42) u106 106),Z1996,Z1996⟩,⟨(R u64 Z2848 64),Z6388,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z340,Z4334,Z7518,Z340⟩,⟨Z1360,(R Z5239 u103 103),Z1360,Z1360⟩,⟨(R u124 (R u100 Z2285 100) 124),(R (R Z5737 u42 42) u106 106),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u124 Z3087 124),Z6604,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z585,Z4506,Z7718,Z585⟩,⟨(R u93 Z1498 93),Z5437,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2503 49),Z5954,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3373,Z6832,Z3373,Z3373⟩⟩,⟨⟨(R Z930 u84 84),Z4690,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1788 u36 36),Z5533,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6130,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩,⟨Z3675,Z7014,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4080,Z7307,(R u1 Z100 1)⟩,⟨(R u24 Z1203 24),Z5027,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u100 (R u72 Z2069 72) 100),Z5657,(R u100 (R u72 Z2069 72) 100),(R u100 (R u72 Z2069 72) 100)⟩,⟨Z2878,Z6430,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z434 65),Z4374,Z7541,(R u65 Z434 65)⟩,⟨Z1400,Z5259,Z1400,Z1400⟩,⟨(R u109 Z2326 109),(R (R Z5797 u42 42) u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6654,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z606,Z4538,Z7771,Z606⟩,⟨(R u93 Z1533 93),Z5459,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,Z5998,Z2522,Z2522⟩,⟨Z3455,Z6892,Z3455,Z3455⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z4923,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R u100 Z1855 100),(R Z5561 u103 103),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2764,Z6184,Z2764,Z2764⟩,⟨Z3726,Z7084,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3799,Z7133,(R u1 Z10 1)⟩,⟨(R u93 Z1076 93),Z4962,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),Z5589,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,Z6256,Z2787,Z2787⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z4202,Z7347,(R u100 (R u72 Z180 72) 100)⟩,⟨Z1307,Z5052,Z1307,Z1307⟩,⟨Z2210,(R (R Z5692 u42 42) u106 106),Z2210,Z2210⟩,⟨(R u124 Z2983 124),Z6528,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z524,Z4418,Z7592,Z524⟩,⟨(R u20 Z1430 20),(R (R Z5292 u42 42) u106 106),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2395 45),(R Z5826 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3267 64),Z6750,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R (R Z4624 u42 42) u103 103) u106 106),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5493 u42 42) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2575,Z6050,Z2575,Z2575⟩,⟨Z3547,Z6952,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3855,Z7204,(R u65 Z32 65)⟩,⟨Z1139,Z4982,Z1139,Z1139⟩,⟨Z1969,Z5620,Z1969,Z1969⟩,⟨(R Z2836 u103 103),Z6364,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z300,Z4240,Z7491,Z300⟩,⟨Z1347,Z5224,Z1347,Z1347⟩,⟨Z2241,Z5723,Z2241,Z2241⟩,⟨(R u124 Z3030 124),Z6572,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z563,Z4470,Z7692,Z563⟩,⟨(R u93 Z1486 93),Z5420,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2470 80),(R (R Z5849 u42 42) u106 106),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3325,Z6798,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4658 u42 42) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5516,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),Z6086,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3635,Z6987,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,Z7246,(R u65 Z66 65)⟩,⟨Z1174,(R Z5004 u103 103),Z1174,Z1174⟩,⟨Z2003,Z5639,Z2003,Z2003⟩,⟨Z2852,Z6408,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4342 u42 42) u106 106),Z7524,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1382,Z5243,Z1382,Z1382⟩,⟨(R u109 Z2314 109),Z5742,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3094 124),Z6612,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4518,Z7734,(R Z591 u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5442,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2508 113),Z5962,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3385,Z6848,Z3385,Z3385⟩⟩,⟨⟨Z934,Z4702,Z934,Z934⟩,⟨(R u100 Z1800 100),Z5537,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2714 113),Z6138,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3684,Z7029,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4095 u42 42) u106 106),Z7312,(R u65 Z115 65)⟩,⟨(R u24 Z1210 24),(R Z5031 u103 103),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u100 Z2073 100),Z5662,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6440,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4379,Z7546,(R u65 Z447 65)⟩,⟨Z1406,Z5263,Z1406,Z1406⟩,⟨(R u45 Z2332 45),Z5803,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3183,Z6662,Z3183,Z3183⟩⟩,⟨⟨Z615,Z4548,Z7789,Z615⟩,⟨(R u29 Z1554 29),(R Z5473 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2527 49),Z6008,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,Z6897,Z3462,Z3462⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z4929 u103 103),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R u100 Z1859 100),(R (R Z5566 u42 42) u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2771,Z6194,Z2771,Z2771⟩,⟨Z3733,Z7088,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,Z7146,(R u65 Z20 65)⟩,⟨Z1095,Z4967,Z1095,Z1095⟩,⟨Z1940,Z5594,Z1940,Z1940⟩,⟨Z2807,Z6268,Z2807,Z2807⟩⟩,⟨⟨Z247,Z4210,Z7354,Z247⟩,⟨Z1323,Z5209,Z1323,Z1323⟩,⟨Z2215,Z5697,Z2215,Z2215⟩,⟨(R Z2997 u106 106),Z6538,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z538,Z4434,Z7597,Z538⟩,⟨(R u124 Z1449 124),(R (R Z5297 u42 42) u106 106),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2409 109),(R Z5831 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3274 64),Z6757,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z776,(R Z4633 u103 103),Z776,Z776⟩,⟨Z1606,Z5498,Z1606,Z1606⟩,⟨(R u49 Z2579 49),Z6062,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3566,Z6957,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,Z7208,(R u1 Z37 1)⟩,⟨(R Z1144 u88 88),Z4987,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1974,(R (R (R Z5625 u42 42) u103 103) u106 106),Z1974,Z1974⟩,⟨Z2840,Z6370,Z2840,Z2840⟩⟩,⟨⟨(R Z322 u8 8),Z4250,Z7495,(R Z322 u8 8)⟩,⟨Z1352,Z5229,Z1352,Z1352⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R Z5727 u103 103),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨(R u124 Z3034 124),Z6580,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z568,(R (R Z4486 u42 42) u106 106),Z7706,Z568⟩,⟨(R u93 Z1490 93),Z5425,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2482 u128 128),Z5858,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3335,Z6804,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4667 u42 42) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1735 u36 36),Z5521,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2628,Z6106,Z2628,Z2628⟩,⟨Z3642,Z6997,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4055,Z7265,(R u65 Z70 65)⟩,⟨Z1193,Z5008,Z1193,Z1193⟩,⟨Z2038,Z5645,Z2038,Z2038⟩,⟨(R u24 Z2856 24),Z6415,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4350,Z7531,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1386,Z5249,Z1386,Z1386⟩,⟨(R u109 Z2318 109),Z5748,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6624,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u80 Z597 80),(R Z4524 u103 103),Z7742,(R u80 Z597 80)⟩,⟨(R u29 Z1507 29),Z5449,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),Z5978,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3422,Z6861,Z3422,Z3422⟩⟩,⟨⟨Z979,Z4715,Z979,Z979⟩,⟨(R u100 Z1847 100),(R Z5551 u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2742,Z6150,Z2742,Z2742⟩,⟨Z3691,Z7045,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4102,Z7318,(R u65 Z125 65)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R Z5036 u42 42) u106 106),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2083,Z5678,Z2083,Z2083⟩,⟨(R u49 Z2895 49),Z6498,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4392 u103 103),Z7553,(R u14 Z471 14)⟩,⟨Z1410,(R Z5277 u103 103),Z1410,Z1410⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5809,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3207 u128 128),Z6674,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u14 Z688 14),(R Z4592 u103 103),Z7803,(R u14 Z688 14)⟩,⟨(R u29 Z1564 29),Z5477,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),Z6016,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3467,Z6908,Z3467,Z3467⟩⟩,⟨⟨(R u20 Z999 20),Z4933,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u100 Z1863 100),(R (R Z5571 u42 42) u106 106),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2775,Z6208,Z2775,Z2775⟩,⟨Z3756,Z7093,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7174,(R u65 Z24 65)⟩,⟨Z1105,(R (R Z4972 u42 42) u106 106),Z1105,Z1105⟩,⟨Z1948,(R (R Z5601 u42 42) u106 106),Z1948,Z1948⟩,⟨Z2817,Z6278,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4226 u42 42) u106 106),Z7371,(R u72 Z276 72)⟩,⟨Z1330,(R Z5214 u103 103),Z1330,Z1330⟩,⟨Z2230,Z5703,Z2230,Z2230⟩,⟨(R Z3020 u60 60),Z6548,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z555,(R (R Z4444 u42 42) u106 106),Z7608,Z555⟩,⟨(R Z1460 u84 84),Z5302,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2421 109),(R (R Z5838 u42 42) u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3284 64),Z6768,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4644 u103 103),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5504,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2590 49),Z6070,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3589,Z6963,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,Z7219,(R u1 Z41 1)⟩,⟨Z1148,Z4993,Z1148,Z1148⟩,⟨Z1984,(R Z5630 u103 103),Z1984,Z1984⟩,⟨(R u24 Z2844 24),Z6380,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u72 Z328 72),Z4316,Z7514,(R u72 Z328 72)⟩,⟨Z1356,Z5234,Z1356,Z1356⟩,⟨(R u124 Z2274 124),(R (R Z5732 u42 42) u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3080 124),Z6588,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z575,Z4492,Z7710,Z575⟩,⟨(R u93 Z1494 93),Z5431,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2494 49),Z5865,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3353,Z6811,Z3353,Z3353⟩⟩,⟨⟨Z908,(R (R Z4672 u42 42) u106 106),Z908,Z908⟩,⟨(R Z1763 u106 106),Z5527,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6118,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩,⟨Z3649,Z7005,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4070,Z7272,(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),(R (R Z5022 u42 42) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2055 u8 8) u36 36),Z5652,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u64 (R u24 Z2860 24) 64),Z6422,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4364,Z7535,(R (R u72 Z402 72) u88 88)⟩,⟨Z1392,Z5253,Z1392,Z1392⟩,⟨(R u109 Z2322 109),(R Z5791 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6636,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z602 80),Z4530,Z7755,(R u80 Z602 80)⟩,⟨(R u93 Z1527 93),Z5455,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),Z5990,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3434,Z6887,Z3434,Z3434⟩⟩,⟨⟨(R Z984 u84 84),Z4720,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1851 100),Z5555,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2754,Z6160,Z2754,Z2754⟩,⟨Z3718,Z7058,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,Z7325,(R u65 Z129 65)⟩,⟨(R u29 Z1261 29),(R (R Z5041 u42 42) u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2133 u106 106),(R Z5682 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2934 113),Z6506,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4398,Z7578,(R Z509 u106 106)⟩,⟨Z1414,Z5283,Z1414,Z1414⟩,⟨(R (R Z2381 u78 78) u106 106),Z5816,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u64 Z3216 64),Z6682,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4596 u42 42) u106 106),Z7813,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1568 29),(R Z5483 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2551 113),Z6024,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,Z6921,Z3498,Z3498⟩⟩,⟨⟨(R u20 Z1005 20),Z4953,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u100 Z1867 100),Z5576,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2779,Z6216,Z2779,Z2779⟩,⟨Z3763,Z7118,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,Z7130,(R u1 Z5 1)⟩,⟨Z1042,(R (R Z4959 u42 42) u106 106),Z1042,Z1042⟩,⟨(R u109 Z1905 109),Z5583,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2784,Z6250,Z2784,Z2784⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z4198,Z7344,(R u100 (R u72 Z174 72) 100)⟩,⟨(R u93 Z1293 93),Z5047,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2203,(R (R Z5688 u42 42) u106 106),Z2203,Z2203⟩,⟨(R u124 Z2973 124),Z6518,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z518,Z4407,Z7589,Z518⟩,⟨(R u20 Z1421 20),(R Z5288 u103 103),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2386 45),(R (R (R Z5822 u42 42) u103 103) u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3261 u128 128),Z6735,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4618,Z7844,(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5489 u42 42) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2556 113),Z6038,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3531,Z6949,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3850,Z7181,(R u65 Z29 65)⟩,⟨Z1127,Z4978,Z1127,Z1127⟩,⟨Z1963,Z5607,Z1963,Z1963⟩,⟨Z2831,Z6358,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z289 72),Z4232,Z7386,(R u72 Z289 72)⟩,⟨Z1341,Z5220,Z1341,Z1341⟩,⟨Z2238,Z5719,Z2238,Z2238⟩,⟨(R u124 Z3026 124),Z6560,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z560,Z4462,Z7688,Z560⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5309,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u64 Z2452 64),(R (R Z5845 u42 42) u106 106),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3319,Z6793,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R (R Z4652 u42 42) u106 106),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5513 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),Z6080,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,Z6983,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,Z7242,(R u65 Z63 65)⟩,⟨(R u24 Z1158 24),Z5000,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1998,(R (R Z5636 u42 42) u106 106),Z1998,Z1998⟩,⟨(R u64 (R u24 Z2849 24) 64),Z6394,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨Z343,Z4336,Z7520,Z343⟩,⟨Z1368,(R (R Z5240 u42 42) u106 106),Z1368,Z1368⟩,⟨(R u124 (R u100 Z2288 100) 124),Z5738,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨(R u124 Z3088 124),Z6606,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4508,Z7719,(R Z586 u16 16)⟩,⟨(R u93 Z1499 93),Z5438,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z5956,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,Z6833,Z3375,Z3375⟩⟩,⟨⟨(R Z931 u84 84),Z4692,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1789 u36 36),(R Z5534 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2681,Z6132,Z2681,Z2681⟩,⟨Z3679,Z7016,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4091 u103 103),Z7309,(R u1 Z101 1)⟩,⟨(R u24 Z1205 24),Z5028,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2070,Z5658,Z2070,Z2070⟩,⟨(R Z2887 u128 128),Z6432,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4375,Z7542,(R u65 Z440 65)⟩,⟨Z1401,(R Z5260 u103 103),Z1401,Z1401⟩,⟨(R u109 Z2328 109),(R (R Z5798 u42 42) u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6656,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z608 80),Z4539,Z7774,(R u80 Z608 80)⟩,⟨(R u93 Z1535 93),Z5460,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),Z6000,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3456,Z6893,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z992 20),Z4925,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u100 Z1856 100),(R Z5562 u103 103),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2768,Z6190,Z2768,Z2768⟩,⟨Z3729,Z7085,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3810,Z7135,(R u1 Z12 1)⟩,⟨(R u93 Z1077 93),Z4964,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,(R Z5590 u103 103),Z1924,Z1924⟩,⟨Z2795,Z6258,Z2795,Z2795⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z4204,Z7348,(R u100 (R u72 Z185 72) 100)⟩,⟨Z1310,Z5053,Z1310,Z1310⟩,⟨Z2211,Z5693,Z2211,Z2211⟩,⟨(R u124 Z2985 124),Z6534,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z531,Z4422,Z7593,Z531⟩,⟨Z1440,(R (R Z5293 u42 42) u106 106),Z1440,Z1440⟩,⟨(R u45 Z2396 45),(R Z5827 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3268 64),Z6751,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4626 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1593 93),Z5494,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2576 49),Z6052,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3550,Z6953,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3856,Z7205,(R u65 Z34 65)⟩,⟨Z1140,(R Z4983 u103 103),Z1140,Z1140⟩,⟨Z1971,Z5621,Z1971,Z1971⟩,⟨(R Z2837 u103 103),Z6366,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z315,Z4246,Z7492,Z315⟩,⟨Z1348,Z5226,Z1348,Z1348⟩,⟨Z2242,Z5724,Z2242,Z2242⟩,⟨(R u124 Z3031 124),Z6576,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z564,Z4472,Z7693,Z564⟩,⟨(R u93 Z1487 93),Z5422,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2474 80),(R (R Z5852 u42 42) u106 106),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3326,Z6799,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4659 u42 42) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,Z5517,Z1712,Z1712⟩,⟨(R u113 Z2615 113),Z6088,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3637,Z6992,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3887,Z7248,(R u65 Z67 65)⟩,⟨Z1187,(R (R Z5005 u42 42) u106 106),Z1187,Z1187⟩,⟨Z2030,Z5641,Z2030,Z2030⟩,⟨(R u24 Z2853 24),Z6410,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4343 u42 42) u106 106),Z7525,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1383,Z5245,Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z5743,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3098 124),Z6614,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u80 Z592 80),Z4520,Z7738,(R u80 Z592 80)⟩,⟨(R u29 Z1504 29),Z5443,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),Z5966,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3386,Z6856,Z3386,Z3386⟩⟩,⟨⟨Z936,Z4703,Z936,Z936⟩,⟨(R u100 Z1801 100),Z5538,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2719 113),Z6140,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3688,Z7039,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4096 u42 42) u106 106),Z7313,(R u65 Z116 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z5032 u103 103),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u100 (R u72 Z2074 72) 100),(R (R Z5673 u42 42) u106 106),(R u100 (R u72 Z2074 72) 100),(R u100 (R u72 Z2074 72) 100)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6444,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z455,Z4380,Z7548,Z455⟩,⟨Z1407,Z5264,Z1407,Z1407⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5805,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3201,Z6664,Z3201,Z3201⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4550,Z7797,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5474 u42 42) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),Z6010,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,Z6903,Z3463,Z3463⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R (R Z4930 u42 42) u106 106),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R u100 Z1860 100),(R (R Z5567 u42 42) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2772,Z6198,Z2772,Z2772⟩,⟨Z3735,Z7089,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,Z7148,(R u65 Z21 65)⟩,⟨(R u24 Z1096 24),Z4968,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1943,Z5596,Z1943,Z1943⟩,⟨Z2809,Z6270,Z2809,Z2809⟩⟩,⟨⟨(R u14 Z255 14),Z4211,Z7362,(R u14 Z255 14)⟩,⟨Z1327,Z5210,Z1327,Z1327⟩,⟨Z2223,Z5698,Z2223,Z2223⟩,⟨Z2999,Z6540,Z2999,Z2999⟩⟩,⟨⟨Z548,(R Z4440 u103 103),Z7599,Z548⟩,⟨(R u124 Z1452 124),Z5298,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2411 109),(R Z5833 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3278 64),Z6760,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4635 u103 103),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u64 (R u24 Z1624 24) 64),Z5499,(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u49 Z2586 49),Z6064,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3572,Z6960,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,Z7209,(R u1 Z38 1)⟩,⟨(R Z1145 u88 88),Z4989,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1975,(R Z5626 u103 103),Z1975,Z1975⟩,⟨Z2841,Z6372,Z2841,Z2841⟩⟩,⟨⟨(R Z323 u8 8),Z4252,Z7497,(R Z323 u8 8)⟩,⟨Z1353,Z5230,Z1353,Z1353⟩,⟨(R (R Z2267 u36 36) u60 60),(R Z5728 u103 103),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R u124 Z3035 124),Z6582,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z569,(R (R Z4487 u42 42) u106 106),Z7707,Z569⟩,⟨(R u93 Z1491 93),Z5426,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),Z5859,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,Z6807,Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4668 u42 42) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5524 u103 103),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6108,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,⟨Z3644,Z7001,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4062,Z7266,(R u65 Z71 65)⟩,⟨Z1194,Z5010,Z1194,Z1194⟩,⟨Z2044,Z5646,Z2044,Z2044⟩,⟨(R u64 Z2857 64),Z6416,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u72 Z392 72),Z4354,Z7532,(R u72 Z392 72)⟩,⟨Z1388,(R Z5250 u103 103),Z1388,Z1388⟩,⟨(R u109 Z2319 109),Z5749,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3102 124),Z6630,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u80 Z598 80),(R (R Z4526 u42 42) u106 106),Z7744,(R u80 Z598 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5450,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2513 113),Z5980,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3427,Z6863,Z3427,Z3427⟩⟩,⟨⟨Z980,Z4716,Z980,Z980⟩,⟨(R u100 Z1848 100),(R (R Z5552 u42 42) u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2748,Z6152,Z2748,Z2748⟩,⟨Z3692,Z7054,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4107,Z7321,(R u65 Z126 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R (R Z5037 u42 42) u106 106),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u109 Z2121 109),Z5679,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2901 49),Z6500,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4394 u42 42) u106 106),Z7555,(R Z506 u78 78)⟩,⟨Z1411,Z5279,Z1411,Z1411⟩,⟨(R u109 Z2357 109),Z5810,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3208 u128 128),Z6676,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u14 Z689 14),(R (R Z4593 u42 42) u106 106),Z7805,(R u14 Z689 14)⟩,⟨(R u29 Z1565 29),Z5480,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),Z6018,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,Z6909,Z3488,Z3488⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z4935,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R u100 Z1864 100),Z5572,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2776,Z6210,Z2776,Z2776⟩,⟨Z3758,Z7099,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,Z7175,(R u65 Z25 65)⟩,⟨(R u24 Z1107 24),Z4973,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1949,Z5602,Z1949,Z1949⟩,⟨Z2818,Z6280,Z2818,Z2818⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4227 u42 42) u106 106),Z7372,(R u72 Z277 72)⟩,⟨Z1333,(R (R Z5215 u42 42) u106 106),Z1333,Z1333⟩,⟨Z2233,Z5704,Z2233,Z2233⟩,⟨(R Z3022 u60 60),Z6550,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z556,Z4447,Z7610,Z556⟩,⟨(R u29 Z1469 29),Z5303,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2424 109),(R (R Z5839 u42 42) u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R Z3286 u60 60) 64),Z6770,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4647 u103 103),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5505,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),Z6072,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3591,Z6964,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,Z7221,(R u1 Z42 1)⟩,⟨(R u24 Z1149 24),(R Z4994 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1987,(R Z5631 u103 103),Z1987,Z1987⟩,⟨(R u64 Z2845 64),Z6382,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u72 Z329 72),Z4318,Z7515,(R u72 Z329 72)⟩,⟨Z1357,Z5235,Z1357,Z1357⟩,⟨(R u124 (R u100 Z2276 100) 124),(R (R Z5733 u42 42) u106 106),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u124 Z3081 124),Z6590,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z579,Z4494,Z7712,Z579⟩,⟨(R u93 Z1495 93),Z5432,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2496 49),Z5868,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3355,Z6812,Z3355,Z3355⟩⟩,⟨⟨Z926,Z4680,Z926,Z926⟩,⟨Z1765,Z5528,Z1765,Z1765⟩,⟨(R u124 Z2665 124),Z6120,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3651,Z7009,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4074,Z7273,(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),Z5023,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2056 u8 8) u36 36),Z5654,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2867,Z6424,Z2867,Z2867⟩⟩,⟨⟨Z406,Z4366,Z7537,Z406⟩,⟨Z1394,Z5254,Z1394,Z1394⟩,⟨(R u109 Z2323 109),(R Z5792 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6640,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z603 80),Z4531,Z7761,(R u80 Z603 80)⟩,⟨(R u93 Z1528 93),(R Z5456 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),Z5992,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3451,Z6888,Z3451,Z3451⟩⟩,⟨⟨(R Z985 u84 84),Z4730,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1852 100),Z5557,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2757,Z6164,Z2757,Z2757⟩,⟨Z3719,Z7060,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,Z7326,(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),Z5042,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R Z5683 u103 103),Z2189,Z2189⟩,⟨Z2942,Z6508,Z2942,Z2942⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4400,Z7579,(R (R Z511 u78 78) u106 106)⟩,⟨(R u20 Z1415 20),Z5284,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2382,(R (R (R Z5817 u42 42) u103 103) u106 106),Z2382,Z2382⟩,⟨Z3237,Z6684,Z3237,Z3237⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4606,Z7821,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1569 29),(R Z5484 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2552 113),Z6030,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3500,Z6923,Z3500,Z3500⟩⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z4954,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R u100 Z1868 100),Z5577,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2780,Z6218,Z2780,Z2780⟩,⟨Z3765,Z7120,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3795,Z7131,(R u1 Z6 1)⟩,⟨(R u29 Z1044 29),Z4960,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),Z5586,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,Z6252,Z2785,Z2785⟩⟩,⟨⟨(R u100 Z176 100),Z4199,Z7345,(R u100 Z176 100)⟩,⟨(R u93 Z1299 93),Z5049,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2204,(R (R Z5689 u42 42) u106 106),Z2204,Z2204⟩,⟨(R u124 Z2976 124),Z6520,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z519,Z4414,Z7590,Z519⟩,⟨Z1425,(R Z5290 u103 103),Z1425,Z1425⟩,⟨(R u45 Z2393 45),(R Z5823 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3263,Z6742,Z3263,Z3263⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4620,Z7846,(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5490 u42 42) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),Z6046,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3540,Z6950,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3852,Z7182,(R u65 Z30 65)⟩,⟨Z1128,Z4979,Z1128,Z1128⟩,⟨Z1967,(R (R Z5618 u42 42) u106 106),Z1967,Z1967⟩,⟨(R Z2834 u103 103),Z6360,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z292,Z4234,Z7390,Z292⟩,⟨Z1344,Z5221,Z1344,Z1344⟩,⟨Z2239,Z5720,Z2239,Z2239⟩,⟨(R u124 Z3028 124),Z6564,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z561,Z4464,Z7689,Z561⟩,⟨(R u93 Z1484 93),Z5312,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2457 u16 16),(R (R Z5846 u42 42) u106 106),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3320,Z6795,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4655 u42 42) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5514 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),Z6082,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3632,Z6984,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,Z7243,(R u65 Z64 65)⟩,⟨Z1160,Z5001,Z1160,Z1160⟩,⟨Z1999,(R (R Z5637 u42 42) u106 106),Z1999,Z1999⟩,⟨(R u24 Z2850 24),Z6396,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4338 u103 103),Z7522,(R Z352 u103 103)⟩,⟨Z1380,Z5241,Z1380,Z1380⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5739,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u124 Z3092 124),Z6608,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4510,Z7725,(R Z588 u16 16)⟩,⟨Z1500,Z5439,Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z5958,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3382,Z6834,Z3382,Z3382⟩⟩,⟨⟨(R Z932 u84 84),Z4694,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1791,(R (R Z5535 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u49 Z2682 49),Z6134,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3680,Z7022,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4092 u103 103),Z7310,(R u1 Z103 1)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R (R (R Z5029 u42 42) u103 103) u106 106),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u72 Z2071 72),Z5659,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6434,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4376,Z7543,(R u65 Z441 65)⟩,⟨Z1402,(R (R Z5261 u42 42) u106 106),Z1402,Z1402⟩,⟨Z2329,(R (R Z5800 u42 42) u106 106),Z2329,Z2329⟩,⟨Z3158,Z6658,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z610 80),Z4540,Z7776,(R u80 Z610 80)⟩,⟨(R Z1552 u78 78),Z5462,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2524 49),Z6002,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,Z6894,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z993 20),Z4926,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u100 Z1857 100),(R Z5564 u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2769,Z6191,Z2769,Z2769⟩,⟨Z3730,Z7086,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,Z7137,(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),Z4965,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,(R (R Z5591 u42 42) u106 106),Z1936,Z1936⟩,⟨Z2796,Z6260,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z195 1),Z4207,Z7349,(R u1 Z195 1)⟩,⟨Z1316,Z5056,Z1316,Z1316⟩,⟨Z2212,Z5694,Z2212,Z2212⟩,⟨(R u124 Z2987 124),Z6535,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z534,Z4424,Z7594,Z534⟩,⟨(R u124 Z1443 124),(R (R Z5294 u42 42) u106 106),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2397 45),(R Z5828 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3272 64),Z6753,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4627 u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1594 93),Z5495,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2577 49),Z6058,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3563,Z6955,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3857,Z7206,Z35⟩,⟨(R Z1142 u88 88),(R (R Z4984 u42 42) u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1972,Z5623,Z1972,Z1972⟩,⟨(R Z2838 u103 103),Z6367,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z320,Z4247,Z7493,Z320⟩,⟨Z1349,(R Z5227 u103 103),Z1349,Z1349⟩,⟨Z2249,(R (R (R Z5725 u42 42) u103 103) u106 106),Z2249,Z2249⟩,⟨(R u124 Z3032 124),Z6578,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z565,(R Z4482 u103 103),Z7697,Z565⟩,⟨(R u93 Z1488 93),(R Z5423 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2476 80),Z5853,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3328,Z6800,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4660 u42 42) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5519,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2616 113),Z6092,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3639,Z6993,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3890,Z7249,(R u65 Z68 65)⟩,⟨Z1190,Z5006,Z1190,Z1190⟩,⟨Z2032,Z5642,Z2032,Z2032⟩,⟨(R u64 Z2854 64),Z6412,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4344 u42 42) u106 106),Z7527,(R u72 Z386 72)⟩,⟨Z1384,Z5246,Z1384,Z1384⟩,⟨(R u109 Z2316 109),Z5745,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6616,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z593,(R Z4522 u103 103),Z7739,Z593⟩,⟨(R u29 Z1505 29),(R (R Z5447 u42 42) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),Z5974,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3388,Z6857,Z3388,Z3388⟩⟩,⟨⟨(R u20 Z941 20),Z4706,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1817 u103 103),Z5540,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2731,Z6146,Z2731,Z2731⟩,⟨Z3689,Z7042,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4097,Z7314,(R u65 Z117 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R Z5034 u103 103),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R u100 (R u72 Z2075 72) 100),Z5674,(R u100 (R u72 Z2075 72) 100),(R u100 (R u72 Z2075 72) 100)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6494,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z459,Z4386,Z7550,Z459⟩,⟨Z1408,Z5266,Z1408,Z1408⟩,⟨(R u45 Z2337 45),Z5806,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3205 u128 128),Z6666,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4552,Z7798,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z5475,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2529 49),Z6012,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3464,Z6904,Z3464,Z3464⟩⟩,⟨⟨(R u20 Z997 20),Z4931,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u100 Z1861 100),(R (R Z5568 u42 42) u106 106),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2773,Z6200,Z2773,Z2773⟩,⟨Z3738,Z7091,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,Z7150,(R u65 Z22 65)⟩,⟨(R u24 Z1098 24),Z4970,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1945,Z5597,Z1945,Z1945⟩,⟨Z2810,Z6272,Z2810,Z2810⟩⟩,⟨⟨(R u14 Z267 14),Z4212,Z7364,(R u14 Z267 14)⟩,⟨Z1328,Z5211,Z1328,Z1328⟩,⟨Z2224,Z5700,Z2224,Z2224⟩,⟨Z3011,Z6544,Z3011,Z3011⟩⟩,⟨⟨Z550,(R (R Z4442 u42 42) u106 106),Z7605,Z550⟩,⟨(R u124 Z1455 124),Z5299,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2412 109),(R Z5834 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3279 64),Z6765,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u80 Z809 80),(R Z4636 u103 103),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1638 80),Z5501,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2587 49),Z6066,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3574,Z6961,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,Z7216,(R u1 Z39 1)⟩,⟨Z1146,Z4990,Z1146,Z1146⟩,⟨Z1976,(R Z5627 u103 103),Z1976,Z1976⟩,⟨(R u64 Z2842 64),Z6374,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z324 u8 8),Z4313,Z7512,(R Z324 u8 8)⟩,⟨Z1354,Z5231,Z1354,Z1354⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),(R Z5730 u103 103),(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,⟨Z3044,Z6584,Z3044,Z3044⟩⟩,⟨⟨Z573,(R (R Z4488 u42 42) u106 106),Z7708,Z573⟩,⟨(R u93 Z1492 93),Z5427,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2491 49),Z5862,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3351,Z6808,Z3351,Z3351⟩⟩,⟨⟨Z883,(R (R Z4670 u42 42) u106 106),Z883,Z883⟩,⟨(R u100 Z1750 100),(R (R Z5525 u42 42) u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u124 Z2659 124),Z6114,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3645,Z7002,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z4063,Z7267,Z88⟩,⟨(R Z1195 u88 88),Z5011,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2053 u8 8) u36 36),Z5648,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u64 (R u24 Z2858 24) 64),Z6418,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4356,Z7533,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1389,(R (R Z5251 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u109 Z2320 109),Z5752,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6632,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z599,(R (R Z4527 u42 42) u106 106),Z7750,Z599⟩,⟨(R u29 Z1509 29),Z5452,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),Z5986,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3430,Z6865,Z3430,Z3430⟩⟩,⟨⟨Z981,Z4717,Z981,Z981⟩,⟨(R u100 Z1849 100),Z5553,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2749,Z6154,Z2749,Z2749⟩,⟨Z3696,Z7055,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4114,Z7322,(R u65 Z127 65)⟩,⟨Z1254,(R (R Z5038 u42 42) u106 106),Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R (R (R Z5680 u42 42) u103 103) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z6502,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R Z4395 u42 42) u106 106),Z7559,(R (R Z507 u78 78) u106 106)⟩,⟨Z1412,Z5280,Z1412,Z1412⟩,⟨(R u109 Z2358 109),Z5812,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,Z6678,Z3209,Z3209⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4594 u42 42) u106 106),Z7806,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1566 29),(R (R (R Z5481 u42 42) u103 103) u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2549 113),Z6020,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3495,Z6918,Z3495,Z3495⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z4936,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R u100 Z1865 100),Z5573,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2777,Z6212,Z2777,Z2777⟩,⟨Z3759,Z7101,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,Z7177,(R u65 Z26 65)⟩,⟨(R u24 Z1108 24),Z4974,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1956,Z5603,Z1956,Z1956⟩,⟨Z2820,Z6284,Z2820,Z2820⟩⟩,⟨⟨Z283,(R (R Z4228 u42 42) u106 106),Z7373,Z283⟩,⟨Z1335,Z5216,Z1335,Z1335⟩,⟨Z2235,Z5707,Z2235,Z2235⟩,⟨(R Z3023 u60 60),Z6552,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z557,Z4448,Z7612,Z557⟩,⟨(R u29 Z1473 29),Z5305,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2433 u103 103),(R (R Z5841 u42 42) u106 106),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u64 (R Z3290 u60 60) 64),Z6771,(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z4648 u103 103),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5508,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),Z6074,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3595,Z6965,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,Z7239,(R u1 Z44 1)⟩,⟨(R u24 Z1151 24),(R (R Z4995 u42 42) u106 106),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1990,(R (R Z5632 u42 42) u106 106),Z1990,Z1990⟩,⟨Z2846,Z6384,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z332 72),Z4326,Z7516,(R u72 Z332 72)⟩,⟨Z1358,Z5236,Z1358,Z1358⟩,⟨(R u100 Z2277 100),(R (R Z5734 u42 42) u106 106),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u124 Z3082 124),Z6592,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z580,Z4497,Z7713,Z580⟩,⟨(R u93 Z1496 93),(R Z5435 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2498 49),Z5871,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3359,Z6829,Z3359,Z3359⟩⟩,⟨⟨Z927,Z4686,Z927,Z927⟩,⟨(R Z1786 u36 36),Z5530,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2666 100),Z6126,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3671,Z7010,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4078,Z7274,(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),Z5024,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u100 Z2067 100),(R Z5655 u103 103),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2869,Z6426,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z408 1),Z4368,Z7539,(R u1 Z408 1)⟩,⟨Z1395,Z5256,Z1395,Z1395⟩,⟨(R u109 Z2324 109),(R Z5795 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6644,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z604 80),Z4532,Z7769,(R u80 Z604 80)⟩,⟨(R u93 Z1530 93),(R (R Z5457 u42 42) u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2519 113),Z5994,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3452,Z6890,Z3452,Z3452⟩⟩,⟨⟨(R Z986 u84 84),Z4732,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1853 100),(R (R (R Z5559 u42 42) u103 103) u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2762,Z6178,Z2762,Z2762⟩,⟨Z3724,Z7064,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z139,Z4194,Z7328,Z139⟩,⟨(R u93 Z1286 93),Z5043,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,(R Z5685 u103 103),Z2197,Z2197⟩,⟨Z2946,Z6510,Z2946,Z2946⟩⟩,⟨⟨Z512,Z4401,Z7580,Z512⟩,⟨Z1416,(R (R (R Z5285 u42 42) u103 103) u106 106),Z1416,Z1416⟩,⟨(R u45 Z2383 45),(R (R (R Z5818 u42 42) u103 103) u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3258 u128 128),Z6690,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4607,Z7825,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1580 93),(R Z5486 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),Z6032,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3501,Z6924,Z3501,Z3501⟩⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z4955,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R u100 Z1869 100),Z5579,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2781,Z6220,Z2781,Z2781⟩,⟨Z3767,Z7122,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3797,Z7132,(R u1 Z8 1)⟩,⟨(R u93 Z1070 93),Z4961,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),Z5587,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2786,Z6254,Z2786,Z2786⟩⟩,⟨⟨(R u72 Z178 72),Z4200,Z7346,(R u72 Z178 72)⟩,⟨Z1304,Z5050,Z1304,Z1304⟩,⟨Z2209,(R (R Z5691 u42 42) u106 106),Z2209,Z2209⟩,⟨Z2979,Z6524,Z2979,Z2979⟩⟩,⟨⟨Z522,Z4415,Z7591,Z522⟩,⟨(R u20 Z1427 20),(R Z5291 u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2394 45),(R Z5824 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3266 64),Z6748,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R (R Z4623 u42 42) u103 103) u106 106),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5492 u42 42) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2558 113),Z6048,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3546,Z6951,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7202,(R u65 Z31 65)⟩,⟨Z1138,Z4980,Z1138,Z1138⟩,⟨Z1968,Z5619,Z1968,Z1968⟩,⟨Z2835,Z6362,Z2835,Z2835⟩⟩,⟨⟨(R Z298 u78 78),Z4239,Z7490,(R Z298 u78 78)⟩,⟨Z1345,Z5223,Z1345,Z1345⟩,⟨Z2240,Z5721,Z2240,Z2240⟩,⟨(R u124 Z3029 124),Z6570,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z562,Z4466,Z7691,Z562⟩,⟨(R u93 Z1485 93),Z5419,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2468 80),(R (R Z5848 u42 42) u106 106),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3323,Z6797,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4656 u42 42) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5515,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),Z6084,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3633,Z6986,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,Z7244,(R u65 Z65 65)⟩,⟨Z1161,Z5003,Z1161,Z1161⟩,⟨Z2001,Z5638,Z2001,Z2001⟩,⟨(R u64 Z2851 64),Z6406,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4340 u103 103),Z7523,(R u72 Z380 72)⟩,⟨Z1381,Z5242,Z1381,Z1381⟩,⟨(R u109 Z2313 109),Z5741,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3093 124),Z6610,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4512,Z7733,(R Z590 u16 16)⟩,⟨(R u29 Z1501 29),Z5441,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z5960,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3384,Z6835,Z3384,Z3384⟩⟩,⟨⟨(R Z933 u84 84),Z4696,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1799 100),Z5536,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2708 113),Z6136,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3682,Z7023,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4094 u42 42) u106 106),Z7311,(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R Z5030 u103 103),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R u72 Z2072 72),Z5661,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2889 u88 88),Z6436,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4378,Z7544,(R u65 Z446 65)⟩,⟨Z1404,Z5262,Z1404,Z1404⟩,⟨(R u45 Z2331 45),(R (R Z5801 u42 42) u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3169 64),Z6660,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z611,Z4546,Z7785,Z611⟩,⟨Z1553,Z5463,Z1553,Z1553⟩,⟨(R u49 Z2525 49),Z6006,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,Z6895,Z3460,Z3460⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z4928,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R u100 Z1858 100),(R Z5565 u103 103),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2770,Z6192,Z2770,Z2770⟩,⟨Z3732,Z7087,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,Z7145,(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),Z4966,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,Z5593,Z1937,Z1937⟩,⟨Z2797,Z6264,Z2797,Z2797⟩⟩,⟨⟨Z244,Z4208,Z7353,Z244⟩,⟨Z1322,Z5208,Z1322,Z1322⟩,⟨Z2214,Z5696,Z2214,Z2214⟩,⟨Z2990,Z6536,Z2990,Z2990⟩⟩,⟨⟨Z536,Z4426,Z7595,Z536⟩,⟨(R u124 Z1446 124),(R (R Z5296 u42 42) u106 106),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2398 45),(R Z5830 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3273 64),Z6756,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4628 u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1595 93),Z5497,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2578 49),Z6060,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3564,Z6956,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z7207,(R u1 Z36 1)⟩,⟨(R Z1143 u88 88),Z4986,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1973,Z5624,Z1973,Z1973⟩,⟨(R Z2839 u103 103),Z6368,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z321 u8 8),Z4248,Z7494,(R Z321 u8 8)⟩,⟨Z1350,(R (R Z5228 u42 42) u106 106),Z1350,Z1350⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),(R Z5726 u103 103),(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨(R u124 Z3033 124),Z6579,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z567,(R Z4484 u103 103),Z7705,Z567⟩,⟨(R u93 Z1489 93),(R (R Z5424 u42 42) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2479 80),Z5856,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3333,Z6801,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4666 u42 42) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5520,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2617 113),Z6096,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3641,Z6995,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3958,Z7257,(R u65 Z69 65)⟩,⟨Z1192,Z5007,Z1192,Z1192⟩,⟨Z2033,Z5643,Z2033,Z2033⟩,⟨(R u64 (R u24 Z2855 24) 64),Z6414,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4348,Z7529,(R u80 (R u72 Z388 72) 80)⟩,⟨Z1385,Z5247,Z1385,Z1385⟩,⟨(R u109 Z2317 109),Z5746,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6620,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z594,(R Z4523 u103 103),Z7741,Z594⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5448,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2511 113),Z5976,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3390,Z6860,Z3390,Z3390⟩⟩,⟨⟨Z962,Z4714,Z962,Z962⟩,⟨(R u100 Z1846 100),Z5541,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2734,Z6148,Z2734,Z2734⟩,⟨Z3690,Z7043,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,Z7316,(R u65 Z118 65)⟩,⟨(R u24 Z1216 24),(R Z5035 u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u72 Z2076 72),Z5675,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2893,Z6496,Z2893,Z2893⟩⟩,⟨⟨(R u14 Z460 14),Z4388,Z7552,(R u14 Z460 14)⟩,⟨Z1409,Z5267,Z1409,Z1409⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5807,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3206 u128 128),Z6668,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4590 u103 103),Z7801,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),Z5476,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2530 49),Z6014,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,Z6906,Z3465,Z3465⟩⟩,⟨⟨(R u20 Z998 20),Z4932,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u100 Z1862 100),(R (R Z5570 u42 42) u106 106),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2774,Z6204,Z2774,Z2774⟩,⟨Z3741,Z7092,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,Z7165,(R u65 Z23 65)⟩,⟨Z1101,(R Z4971 u103 103),Z1101,Z1101⟩,⟨Z1946,(R Z5600 u103 103),Z1946,Z1946⟩,⟨Z2815,Z6274,Z2815,Z2815⟩⟩,⟨⟨(R Z270 u8 8),(R Z4224 u103 103),Z7370,(R Z270 u8 8)⟩,⟨Z1329,Z5213,Z1329,Z1329⟩,⟨Z2225,Z5701,Z2225,Z2225⟩,⟨Z3018,Z6546,Z3018,Z3018⟩⟩,⟨⟨Z551,(R (R Z4443 u42 42) u106 106),Z7606,Z551⟩,⟨(R u124 Z1458 124),Z5301,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2420 109),(R Z5837 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3280 64),Z6766,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4643 u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1644 80),Z5502,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2589 49),Z6068,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3575,Z6962,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,Z7217,(R u1 Z40 1)⟩,⟨(R Z1147 u88 88),Z4991,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1983,(R Z5628 u103 103),Z1983,Z1983⟩,⟨Z2843,Z6378,Z2843,Z2843⟩⟩,⟨⟨(R Z325 u8 8),Z4314,Z7513,(R Z325 u8 8)⟩,⟨Z1355,Z5233,Z1355,Z1355⟩,⟨(R u100 Z2273 100),(R Z5731 u103 103),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3051,Z6586,Z3051,Z3051⟩⟩,⟨⟨Z574,Z4490,Z7709,Z574⟩,⟨(R u93 Z1493 93),Z5429,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),Z5864,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3352,Z6810,Z3352,Z3352⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4671 u42 42) u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u100 Z1751 100),Z5526,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 Z2660 100),Z6116,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3647,Z7003,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4066,Z7270,(R u1 Z89 1)⟩,⟨(R Z1196 u88 88),(R Z5021 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2054 u8 8),Z5649,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u24 Z2859 24),Z6420,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4362,Z7534,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1391,Z5252,Z1391,Z1391⟩,⟨(R u109 Z2321 109),(R Z5790 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6634,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z600,(R (R Z4528 u42 42) u106 106),Z7754,Z600⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5453,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2515 113),Z5988,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3433,Z6876,Z3433,Z3433⟩⟩,⟨⟨(R Z983 u84 84),Z4718,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1850 100),Z5554,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2750,Z6156,Z2750,Z2750⟩,⟨Z3716,Z7057,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,Z7324,(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R (R Z5040 u42 42) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R Z5681 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),Z6504,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R (R Z4396 u42 42) u106 106),Z7562,(R (R Z508 u78 78) u106 106)⟩,⟨Z1413,Z5281,Z1413,Z1413⟩,⟨(R u109 Z2363 109),Z5813,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,Z6680,Z3211,Z3211⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4595 u42 42) u106 106),Z7810,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1567 29),(R Z5482 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),Z6022,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3496,Z6919,Z3496,Z3496⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z4952,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R u100 Z1866 100),Z5575,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2778,Z6214,Z2778,Z2778⟩,⟨Z3760,Z7103,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3843,Z7178,(R u65 Z27 65)⟩,⟨(R u24 Z1111 24),Z4975,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1957,Z5604,Z1957,Z1957⟩,⟨Z2822,Z6350,Z2822,Z2822⟩⟩,⟨⟨(R u72 Z285 72),Z4230,Z7375,(R u72 Z285 72)⟩,⟨Z1336,Z5217,Z1336,Z1336⟩,⟨Z2236,(R Z5717 u103 103),Z2236,Z2236⟩,⟨(R Z3024 u60 60),Z6554,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z558,Z4450,Z7621,Z558⟩,⟨(R u29 Z1474 29),Z5306,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,(R (R Z5842 u42 42) u106 106),Z2435,Z2435⟩,⟨Z3317,Z6772,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z822 80),(R (R Z4650 u42 42) u106 106),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5509,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),Z6076,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3596,Z6969,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,Z7240,(R u1 Z45 1)⟩,⟨(R u24 Z1154 24),Z4997,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1995,(R (R Z5633 u42 42) u106 106),Z1995,Z1995⟩,⟨(R u24 Z2847 24),Z6386,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u72 Z334 72),Z4333,Z7517,(R u72 Z334 72)⟩,⟨Z1359,Z5238,Z1359,Z1359⟩,⟨(R u124 Z2278 124),(R (R Z5736 u42 42) u106 106),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3086 124),Z6596,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z581,Z4499,Z7714,Z581⟩,⟨(R u93 Z1497 93),(R (R Z5436 u42 42) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2500 49),Z5875,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3372,Z6831,Z3372,Z3372⟩⟩,⟨⟨Z928,Z4688,Z928,Z928⟩,⟨(R Z1787 u36 36),Z5531,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6128,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩,⟨Z3672,Z7012,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4079,Z7285,(R u1 Z99 1)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5025,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u100 Z2068 100),(R (R Z5656 u42 42) u106 106),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2872,Z6428,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z415 1),Z4370,Z7540,(R u1 Z415 1)⟩,⟨Z1396,Z5257,Z1396,Z1396⟩,⟨(R u109 Z2325 109),(R (R Z5796 u42 42) u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6648,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z605,Z4534,Z7770,Z605⟩,⟨(R u93 Z1531 93),Z5458,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z5996,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3454,Z6891,Z3454,Z3454⟩⟩,⟨⟨Z988,Z4922,Z988,Z988⟩,⟨(R u100 Z1854 100),(R Z5560 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2763,Z6182,Z2763,Z2763⟩,⟨Z3725,Z7082,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z141,Z4196,Z7330,Z141⟩,⟨(R u93 Z1287 93),Z5045,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,(R Z5686 u103 103),Z2198,Z2198⟩,⟨(R (R Z2967 u42 42) u60 60),Z6512,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨Z513,Z4402,Z7582,Z513⟩,⟨(R u20 Z1418 20),(R Z5286 u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2384 45),(R (R (R Z5819 u42 42) u103 103) u106 106),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3259 u128 128),Z6696,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z724,Z4608,Z7833,Z724⟩,⟨(R u93 Z1581 93),(R Z5487 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),Z6034,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3505,Z6946,Z3505,Z3505⟩⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z4957,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R u100 Z1870 100),Z5580,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2782,Z6238,Z2782,Z2782⟩,⟨Z3773,Z7128,Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33159 ok33159)
