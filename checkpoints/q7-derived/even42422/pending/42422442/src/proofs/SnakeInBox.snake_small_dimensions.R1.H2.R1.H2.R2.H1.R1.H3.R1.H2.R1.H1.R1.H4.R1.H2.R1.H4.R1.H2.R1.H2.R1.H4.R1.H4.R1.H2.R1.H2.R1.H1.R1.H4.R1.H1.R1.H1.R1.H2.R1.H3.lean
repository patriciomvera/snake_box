import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s36323 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249067233) (lf 9445615762534310641702) (lf 57349)) (node (lf 48932092846103) (lf 954870334661230632) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953443865) (lf 7895990175650529263644) (lf 35737953443865) (lf 35737953443865)) (node (lf 778333) (lf 13288824902) (lf 778333) (lf 778333))) (node (node (lf 1122313) (lf 3391789) (lf 1122313) (lf 1122313)) (node (lf 125905692598437) (lf 13422362691) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862583865) (lf 8265105202209998159902) (lf 70922862583865) (lf 70922862583865)) (node (lf 1876163) (lf 7674737322161552801800) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 15772016811) (lf 7822194185559232315408) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 139649520484396) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241449) (lf 108861583835156) (lf 15638241449) (lf 15638241449))) (node (node (lf 46732801187861) (lf 1008895936393117712) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 7379481339386699038744) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 8265096213702441074752) (lf 5704933395) (lf 5704933395)) (node (lf 16443547861) (lf 15973351534) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1204363) (lf 3482023) (lf 936857585956028486) (lf 1204363)) (node (lf 253979) (lf 864786790463569966) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 7379562406379015110684) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 96768029392923) (lf 1663131) (lf 1663131))) (node (node (lf 92919001325703) (lf 3506487) (lf 92919001325703) (lf 92919001325703)) (node (lf 100617059377319) (lf 1144031964036055126) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 8264961092519480180776) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 90169349013516) (lf 7852630117) (lf 7852630117))) (node (node (lf 6420178585566483398790) (lf 3342691) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318390243469) (lf 8264961079325340647440) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044945627757707400) (lf 109962840309806) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941739) (lf 108861718052886) (lf 1941739) (lf 1941739))) (node (node (lf 117110136348821) (lf 963853888912908312) (lf 117110136348821) (lf 117110136348821)) (node (lf 64325255864341) (lf 9371765728147973521432) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 117661971955796) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783927) (lf 134153572876356) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630814725) (lf 3490067) (lf 891820484265033796) (lf 4630814725)) (node (lf 846763051944411276) (lf 12080930868) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 9371954881531346681884) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1071965573368102982) (lf 15101321431) (lf 15101321431))) (node (node (lf 7379454317793767399556) (lf 3522881) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57727112241189) (lf 6346364587667236257808) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369674949) (lf 7822203208151649861676) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 9445831921022773657612) (lf 1892455) (lf 1892455))) (node (node (lf 79724190736521) (lf 3342709) (lf 79724190736521) (lf 79724190736521)) (node (lf 11142328850567594852366) (lf 5829873772398985314328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 129756332376260) (lf 105565196386356) (lf 129756332376260) (lf 129756332376260)) (node (lf 131407344877742) (lf 9445615753738217619478) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836371463) (lf 963877533110681628) (lf 47830836371463) (lf 47830836371463)) (node (lf 1098981675319459988) (lf 123155503644696) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 48934106488855) (lf 936833943771676680) (lf 48934106488855) (lf 48934106488855)) (node (lf 17181884660) (lf 140751448047696) (lf 17181884660) (lf 17181884660)))) (node (node (node (lf 4764803079) (lf 3408159) (lf 1153035862406791248) (lf 4764803079)) (node (lf 352291) (lf 963875879145463872) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 98966650126366) (lf 8523341879) (lf 8523341879)) (node (lf 140752589668560) (lf 11812274184) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 86321394720907) (lf 3342675) (lf 86321394720907) (lf 86321394720907)) (node (lf 128104984289445) (lf 85771570872336) (lf 128104984289445) (lf 128104984289445)) (node (lf 48933166964805) (lf 7822284272944942678060) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 140747018862606) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 8264852997332330070040) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879407054862) (lf 8265006136212335362102) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1675403390463148084) (lf 11140530214) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 100615985488007) (lf 963857187447791646) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 7822176177757792567324) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 10403086356) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 115457138711704186634747966) (lf 891802890870915108) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 548871) (lf 2105537) (lf 9445669805729839185958) (lf 548871)) (node (lf 48932092846089) (lf 13087604776) (lf 48932092846089) (lf 48932092846089)) (node (lf 516157) (lf 7822230220953321111580) (lf 516157) (lf 516157)) (node (lf 761883) (lf 1007704) (lf 761883) (lf 761883))) (node (node (lf 22541666230281) (lf 3359023) (lf 22541666230281) (lf 22541666230281)) (node (lf 125906229502117) (lf 963886874261880899) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441222253865320508) (lf 9371954882630858309662) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1892547) (lf 936823495189987336) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750411) (lf 3490139) (lf 25840603750411) (lf 25840603750411)) (node (lf 59926403964965) (lf 7822203192758487072784) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147973) (lf 7822239238048180518958) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 134150351650836) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235091) (lf 13087408144) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308936883) (lf 9371729699350954491928) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 117660629778496) (lf 14295916691) (lf 14295916691)) (node (lf 69826975260727) (lf 13153894456) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1597587) (lf 3211529) (lf 1107999869354557520) (lf 1597587)) (node (lf 1302683) (lf 13087653934) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 105563585773596) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 1044925283906158628) (lf 6241820701) (lf 6241820701))) (node (node (lf 110510650499205) (lf 3326265) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005875314855) (lf 15033720928) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 105564391079976) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 108861046964236) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206245908614) (lf 3309929) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 6936768500368374268044) (lf 7822284257551779889168) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 614411) (lf 116559910174766) (lf 614411) (lf 614411)) (node (lf 15906676909) (lf 6125057705276382412822) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230220957885309074) (lf 1143997876692082712) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 8265006119719660945432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 123159664394326) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310421719) (lf 13288276038) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221568645) (lf 3326231) (lf 1071964470836396100) (lf 13221568645)) (node (lf 10551960982613777399830) (lf 864791188510081078) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 92369580261406) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 140747891277912) (lf 14967038111) (lf 14967038111))) (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 31338833158153) (lf 7379382255796850196496) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839069255) (lf 6715425585324827770924) (lf 5839069255) (lf 5839069255)) (node (lf 7047274535) (lf 90169483231246) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559503) (lf 3309943) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015240155303) (lf 7084252369413516525592) (lf 105015240155303) (lf 105015240155303)) (node (lf 129756332327052) (lf 9371846808334429126708) (lf 129756332327052) (lf 129756332327052)) (node (lf 7986913395) (lf 91270471270436) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301523) (lf 13087506460) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 6420178592157042720796) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 1098963530357309448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 16509747288) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 4765048839) (lf 4765048839)) (node (lf 1400995) (lf 12885426211) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 100066161770526) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 114358336749576) (lf 843877) (lf 843877))) (node (node (lf 10537246859) (lf 3473749) (lf 10537246859) (lf 10537246859)) (node (lf 1044931881915957412) (lf 8264852992934283558928) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729796874311) (lf 9371810775139363586092) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 96766553423886) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 756694357259911184) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783081) (lf 6420223625954293252120) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436416017) (lf 7896161326730020814902) (lf 5436416017) (lf 5436416017)) (node (lf 2007283) (lf 11140792358) (lf 2007283) (lf 2007283))) (node (node (lf 6715326495144419672198) (lf 1008913529518686238) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107986125593821334) (lf 6420241642551826022428) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48934106603593) (lf 10403102742) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304358953199) (lf 8560181053094384680996) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 9445804913718660546598) (lf 1138821)) (node (lf 84122774184073) (lf 900814488306475052) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 9371756723147742019612) (lf 516147) (lf 516147)) (node (lf 680011) (lf 16375832692) (lf 680011) (lf 680011))) (node (node (lf 79790579942186610048679940) (lf 3522863) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526037914533249156) (lf 14227767363) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624304816) (lf 9371720700947792756776) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925283) (lf 1062924286098604040) (lf 1925283) (lf 1925283))) (node (node (lf 3154370575) (lf 3408225) (lf 3154370575) (lf 3154370575)) (node (lf 11068532865973856059428) (lf 6715425569931664982032) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147913) (lf 7379562416274619760686) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 96766955814932) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657349) (lf 810737553325326360) (lf 86321931657349) (lf 86321931657349)) (node (lf 8929043885775664726162) (lf 98966247473176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 139650862661696) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386390070) (lf 15570108472) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1409359877) (lf 3457291) (lf 891820483057057848) (lf 1409359877)) (node (lf 10478020865789331144716) (lf 864790088998453300) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548349) (lf 9371846795140289593372) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 1153012774474874918) (lf 8523620447) (lf 8523620447))) (node (node (lf 110511187435657) (lf 3506491) (lf 110511187435657) (lf 110511187435657)) (node (lf 6715398561535624495238) (lf 1144037459110920259) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953868501719538221060) (lf 109962437656616) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638241477) (lf 134149814779916) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898509) (lf 3309933) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707709974640019669132) (lf 7822320286348798918672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906513099) (lf 123156980039726) (lf 15906513099) (lf 15906513099)) (node (lf 8523735143) (lf 747680005273993238) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237015) (lf 819744752848519196) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 109961363914776) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112082825364) (lf 698136016694919176) (lf 117112082825364) (lf 117112082825364)) (node (lf 135805189939383) (lf 134153707094086) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074183301) (lf 3522841) (lf 8560226107782356140102) (lf 11074183301)) (node (lf 122606218043535) (lf 12215148598) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548445) (lf 9371720695450234617886) (lf 1548445) (lf 1548445)) (node (lf 70925010280529) (lf 76974940848136) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10920724715757726105608) (lf 9371630615761105649680) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 127008023044231) (lf 9371756731943835041836) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 107761669537806) (lf 7986798631) (lf 7986798631))) (node (node (lf 114910844559497) (lf 3219847) (lf 114910844559497) (lf 114910844559497)) (node (lf 131403519221903) (lf 8264843990133075312664) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449747527) (lf 117659824472116) (lf 7449747527) (lf 7449747527)) (node (lf 16443662515) (lf 114360215797796) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985504407) (lf 783715955963707422) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633159703) (lf 7379409283991684235292) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 96766419492876) (lf 135804116164807) (lf 135804116164807)) (node (lf 17181868268) (lf 135255903092846) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 13355786375) (lf 13355786375)) (node (lf 29140078338053) (lf 1144019869408149568) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292335) (lf 105563719991326) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 140746616209416) (lf 827427) (lf 827427))) (node (node (lf 95118293082253) (lf 3408215) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 7822176171160722800656) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 7896161321232462676012) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 1071934784022183950) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7748434236364146507923) (lf 864780748316999696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390276241) (lf 92369177608216) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101206729) (lf 123157516910646) (lf 15101206729) (lf 15101206729)) (node (lf 16443662517) (lf 135251071254566) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026205551489900678) (lf 1144003926154002462) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772813353) (lf 7822194192156302082076) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106505241) (lf 1441819) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153061708313116862) (lf 1153011673150980132) (lf 1153061708313116862) (lf 1153061708313116862))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 135251742343224) (lf 1138823)) (node (lf 84122707067016) (lf 11543273516) (lf 84122707067016) (lf 84122707067016)) (node (lf 417835) (lf 7896026204447548293148) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 16509788278) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605869320014209030) (lf 3506485) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88858040197222780681601030) (lf 1008923977362178134) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140750441922736) (lf 98967321215016) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315726437) (lf 5460875833932270125068) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387271) (lf 3514795) (lf 96216999387271) (lf 96216999387271)) (node (lf 11068532865973856010252) (lf 9371756716550672252944) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035209) (lf 105564793733166) (lf 128107132035209) (lf 128107132035209)) (node (lf 200118431989860) (lf 9445831925420820168724) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 117108257235077) (lf 878307490654584856) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 7822239225953552613400) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 117661166649416) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880279) (lf 108864805060676) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483134469) (lf 3375377) (lf 108857557303352) (lf 2483134469)) (node (lf 103914386137229) (lf 954870335466537012) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 9371900838335818137628) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 114359611818040) (lf 6376054815) (lf 6376054815))) (node (node (lf 7379382255801213173892) (lf 3408193) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 17047249022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295834821) (lf 117659019165736) (lf 14295834821) (lf 14295834821)) (node (lf 15906676901) (lf 9445480640251838119948) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389073414974177288) (lf 3178869) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 61026049810471) (lf 117657408552976) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906513093) (lf 100067638165556) (lf 15906513093) (lf 15906513093)) (node (lf 140203773485231) (lf 96767090294806) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 30238247673863) (lf 954852741669879836) (lf 30238247673863) (lf 30238247673863)) (node (lf 1098981675319574692) (lf 9371900836136794882072) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761367) (lf 747682759421771784) (lf 1761367) (lf 1761367)) (node (lf 17249001705) (lf 127557308317776) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1105927) (lf 3473693) (lf 1153030364848652358) (lf 1105927)) (node (lf 999903581552459918) (lf 900825483422752832) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 95668115193886) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450695248) (lf 82472499068936) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 24740957921293) (lf 3457359) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318121824393) (lf 6641530507245635469328) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466154191170060422) (lf 7896026213243641315372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 127552879132686) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845489248256140) (lf 3408255) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8781505959783715651750) (lf 6420178589958019465240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449698319) (lf 139650057355316) (lf 7449698319) (lf 7449698319)) (node (lf 2007157) (lf 134151425392676) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 864777994370547742) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 9371657643955939688476) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 9530466318) (lf 135804116066455) (lf 135804116066455)) (node (lf 16376496316) (lf 7305658340891777351716) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 11208417415) (lf 11208417415)) (node (lf 88255274414891845003001860) (lf 963880277192015939) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 9371846796239801221150) (lf 17114325167) (lf 17114325167)) (node (lf 942147) (lf 96766150508552) (lf 942147) (lf 942147))) (node (node (lf 10537246853) (lf 3539287) (lf 10537246853) (lf 10537246853)) (node (lf 11745468587) (lf 6641602564839673528336) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 117659287601196) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257865) (lf 91269397528596) (lf 15638257865) (lf 15638257865))) (node (node (lf 29139004497941) (lf 954852740864573456) (lf 29139004497941) (lf 29139004497941)) (node (lf 864788446912544912) (lf 7822194189957278826520) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123159329702032) (lf 7896107289032050409536) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007221) (lf 13288996934) (lf 2007221) (lf 2007221))) (node (node (lf 31337759301653) (lf 783718705078321192) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772715033) (lf 9371720694350722990108) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287234073) (lf 1007672) (lf 53332287234073) (lf 53332287234073)) (node (lf 211114890362944) (lf 1153018272771211302) (lf 211114890362944) (lf 211114890362944)))))) (node (node (node (node (node (lf 155653) (lf 17249067201) (lf 891803991590617126) (lf 155653)) (node (lf 31337759285257) (lf 963877533915988008) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511025036863824265240) (lf 8264925057125391384604) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 761939) (lf 13288562758) (lf 761939) (lf 761939))) (node (node (lf 13745036271623) (lf 3440941) (lf 13745036271623) (lf 13745036271623)) (node (lf 99517145063557) (lf 13423370312) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 117658348077086) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 891787498916200456) (lf 1876131) (lf 1876131))) (node (node (lf 25840603766799) (lf 3391835) (lf 25840603766799) (lf 25840603766799)) (node (lf 8633859947400709554314) (lf 94567664025616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 8264952088618760306734) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 114359142055956) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 83418980840614172431630340) (lf 1008885487811190800) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7717953587) (lf 7822203197156533583896) (lf 7717953587) (lf 7717953587)) (node (lf 102158438002440724053245970) (lf 116561118134336) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443547829) (lf 16376004724) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335435) (lf 3514795) (lf 114361021169744) (lf 1335435)) (node (lf 221203) (lf 1008901984982138926) (lf 221203) (lf 221203)) (node (lf 1548443) (lf 7822284264148849655836) (lf 1548443) (lf 1548443)) (node (lf 122059885199514) (lf 90170355810340) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 110512261111943) (lf 3178809) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218610196615) (lf 1144031961552699459) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 100066832859176) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 91268860657676) (lf 7315693637) (lf 7315693637))) (node (node (lf 711647915559436422) (lf 3178857) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130304007577765) (lf 100065222246416) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249747592) (lf 9371846805035894243374) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726061) (lf 10067050518) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136283269) (lf 10939990040) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987297813) (lf 7379562404179991855128) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 9371909876321398472788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781975) (lf 135253084520516) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9463472261) (lf 3195157) (lf 9445624786226239815748) (lf 9463472261)) (node (lf 1302559) (lf 12080144436) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 139648446742556) (lf 12953559197) (lf 12953559197)) (node (lf 17114603743) (lf 1153035864219058256) (lf 17114603743) (lf 17114603743))) (node (node (lf 1138699) (lf 3547567) (lf 1138699) (lf 1138699)) (node (lf 31338833174537) (lf 6420151563962208682000) (lf 31338833174537) (lf 31338833174537)) (node (lf 14295801989) (lf 8264925065921484406828) (lf 14295801989) (lf 14295801989)) (node (lf 7449944167) (lf 81373390077966) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316511015053) (lf 3162487) (lf 97316511015053) (lf 97316511015053)) (node (lf 91277957943849737030778894) (lf 6198808653873847435288) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114362766885004) (lf 9371810779537410097204) (lf 114362766885004) (lf 114362766885004)) (node (lf 139654017663150) (lf 9445624760937472376854) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 47832447049751) (lf 1008892084880957468) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 9371954879332323426328) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 85221278679048) (lf 65426915254295) (lf 65426915254295)) (node (lf 16510779624) (lf 15570108504) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 1543626759) (lf 3440927) (lf 9445831958406169002064) (lf 1543626759)) (node (lf 417827) (lf 1008911880586788928) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 7084369466302363254814) (lf 4228243487) (lf 4228243487)) (node (lf 15101313232) (lf 9127264264) (lf 15101313232) (lf 15101313232))) (node (node (lf 95117487743115) (lf 3375445) (lf 95117487743115) (lf 95117487743115)) (node (lf 128104447385737) (lf 9371648630159615164432) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 7896071249239915102252) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 738668410120208398) (lf 16577781959) (lf 16577781959))) (node (node (lf 82814444134824463330082835) (lf 3178881) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318524526761) (lf 86871619387416) (lf 97318524526761) (lf 97318524526761)) (node (lf 12322920488879407022094) (lf 105565330604086) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 13724904574675183108148) (lf 107763280150566) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118208171532423) (lf 963877533244899358) (lf 118208171532423) (lf 118208171532423)) (node (lf 855784546461073558) (lf 7895963154052764991516) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1108007568553853078) (lf 9933119508) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 115457138711704186634616894) (lf 90165859516452) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 548883) (lf 17248821441) (lf 1044926379995103270) (lf 548883)) (node (lf 10330573011789929414664) (lf 783720904101576748) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 499763) (lf 7896017197248293535772) (lf 499763) (lf 499763)) (node (lf 778323) (lf 15570526312) (lf 778323) (lf 778323))) (node (node (lf 40133852274697) (lf 3408175) (lf 40133852274697) (lf 40133852274697)) (node (lf 6641602578041397330052) (lf 963886881576763476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441222253865320504) (lf 139648580960286) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1892515) (lf 8560226073697495678984) (lf 1892515) (lf 1892515))) (node (node (lf 2080497675) (lf 3539291) (lf 2080497675) (lf 2080497675)) (node (lf 59927477723173) (lf 8264925050528321617936) (lf 59927477723173) (lf 59927477723173)) (node (lf 110514274869385) (lf 7896026214343152943150) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 135249863294996) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 1143993478645571600) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 7084360455804573614104) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 9371909865326282195008) (lf 16309215443) (lf 16309215443)) (node (lf 69826975162423) (lf 13288128568) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 7158066364012550996100) (lf 3260681) (lf 140749300564056) (lf 7158066364012550996100)) (node (lf 1269907) (lf 1144009973803499566) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 9371810766343270563868) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 1071946881670430756) (lf 1826911) (lf 1826911))) (node (node (lf 92919001325701) (lf 3359035) (lf 92919001325701) (lf 92919001325701)) (node (lf 127004935774343) (lf 15033172035) (lf 127004935774343) (lf 127004935774343)) (node (lf 1728707) (lf 9371810772940340330536) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 114358605185036) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 3342697) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707709976289488486564) (lf 8265006115321614434320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1925323) (lf 9371900848231422787630) (lf 1925323) (lf 1925323)) (node (lf 1941677) (lf 738672806019235862) (lf 1941677) (lf 1941677))) (node (node (lf 7822230218758660702340) (lf 734173611149213724) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025196665124454420) (lf 105563317338136) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 117112149942421) (lf 9371954913417183887446) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310421687) (lf 127556637229126) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 10000375941) (lf 3408153) (lf 1153029265337024580) (lf 10000375941)) (node (lf 10551960982613777399822) (lf 900819985864613942) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548469) (lf 7822194193255813709854) (lf 1548469) (lf 1548469)) (node (lf 17114587295) (lf 140746079297624) (lf 17114587295) (lf 17114587295))) (node (node (lf 11476770955) (lf 3293509) (lf 11476770955) (lf 11476770955)) (node (lf 57728185999397) (lf 7822104113566684741648) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 7084360466799689891884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 91268994875406) (lf 7986864231) (lf 7986864231))) (node (node (lf 97316510998665) (lf 3342711) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524477583) (lf 7379400274593406222360) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436432455) (lf 8265096207105371308084) (lf 5436432455) (lf 5436432455)) (node (lf 7986896979) (lf 11812503588) (lf 7986896979) (lf 7986896979))) (node (node (lf 100615582834835) (lf 1144000075715338268) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508519) (lf 6641539521041959993372) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 1107970729612066824) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1007731) (lf 17180917848) (lf 1007731) (lf 1007731)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 9597689991) (lf 9597689991)) (node (lf 1466531) (lf 12886237248) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 9371765731446508404766) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 9127526408) (lf 876645) (lf 876645))) (node (node (lf 86321394720901) (lf 3490133) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044928033423917192) (lf 86871082516496) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120453641) (lf 7896107278036934131756) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1071953477867782158) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 756683906732064784) (lf 12013723795) (lf 12013723795)) (node (lf 97318524493969) (lf 7379454317788934766616) (lf 97318524493969) (lf 97318524493969)) (node (lf 6510223377) (lf 116560447045686) (lf 6510223377) (lf 6510223377)) (node (lf 16443662549) (lf 127554489745446) (lf 16443662549) (lf 16443662549))) (node (node (lf 7895918115861830975622) (lf 10940039198) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1107989974220062870) (lf 6641602571436743295004) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48934106603545) (lf 1153006726825377814) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153061708850118878) (lf 9445624768634053771300) (lf 1153061708850118878) (lf 1153061708850118878))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 107763951239224) (lf 1204357)) (node (lf 84122707067016) (lf 954857684640227372) (lf 84122707067016) (lf 84122707067016)) (node (lf 516139) (lf 7084369465202851627036) (lf 516139) (lf 516139)) (node (lf 679963) (lf 16375570548) (lf 679963) (lf 679963))) (node (node (lf 79791760533807327459983364) (lf 3375413) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 14228676692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151792) (lf 8264925063722461151272) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990851) (lf 1071931485487562760) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365067) (lf 3440993) (lf 87420906365067) (lf 87420906365067)) (node (lf 11068532857727317475340) (lf 7084360451406527102992) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107132035269) (lf 7822284274044454305838) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 96766956077076) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339658901) (lf 819744752580083736) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 9371756720948718764056) (lf 1482805) (lf 1482805)) (node (lf 64327403610195) (lf 7896161336625625464904) (lf 64327403610195) (lf 64327403610195)) (node (lf 13798700558169410289718) (lf 16375513144) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 107758045659192) (lf 2483101701)) (node (lf 10478164998020038606868) (lf 900818892459933748) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 7896161312436369653788) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 130853695766555) (lf 6510338079) (lf 6510338079))) (node (node (lf 110512261177481) (lf 3522875) (lf 110512261177481) (lf 110512261177481)) (node (lf 8486322024707362447522) (lf 1144037463741677664) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953940559313576148996) (lf 7896161319033439420456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241445) (lf 135249326424076) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898505) (lf 3162479) (lf 44531361898505) (lf 44531361898505)) (node (lf 8707709976289488437388) (lf 109960827043856) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906463941) (lf 9371954891426951331886) (lf 15906463941) (lf 15906463941)) (node (lf 69826438291503) (lf 8560036930209727168534) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 30238247673875) (lf 864780749122306076) (lf 30238247673875) (lf 30238247673875)) (node (lf 134702859460757) (lf 9371846792941266337816) (lf 134702859460757) (lf 134702859460757)) (node (lf 134154714497172) (lf 698139315229851656) (lf 134154714497172) (lf 134154714497172)) (node (lf 9372058511608756486326) (lf 135253218738246) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 9445669823322025230406) (lf 13221666949)) (node (lf 855771350710796430) (lf 12214362166) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 7084333437505344225310) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537232) (lf 78074452492296) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1155085) (lf 3260743) (lf 1155085) (lf 1155085)) (node (lf 97318121824421) (lf 5829873768000938803216) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575462789314) (lf 7084369473998944649260) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 108861181181966) (lf 6912794663) (lf 6912794663))) (node (node (lf 792713258540826760) (lf 3416479) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 96218744414351) (lf 85772107743256) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436399631) (lf 9371909858729212428340) (lf 5436399631) (lf 5436399631)) (node (lf 16577880243) (lf 11006574628) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171548823) (lf 810737553727979550) (lf 118208171548823) (lf 118208171548823)) (node (lf 93694038668630720082395158) (lf 7822131141761518780444) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 1153006726154289164) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753864851644) (lf 135256305746036) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 10134610055) (lf 10134610055)) (node (lf 55528894341157) (lf 1144019866924638272) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292319) (lf 9371810767442782191646) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 738665109437841416) (lf 942183) (lf 942183))) (node (node (lf 10537279629) (lf 3424599) (lf 10537279629) (lf 10537279629)) (node (lf 3154485291) (lf 8264898028930557345808) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852101) (lf 8265096202707324796972) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282128667113555558440) (lf 9076734911060837531662) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220629) (lf 864770297789153296) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 9371702677753190219800) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027399313) (lf 9371954895824997842998) (lf 14027399313) (lf 14027399313)) (node (lf 134706483601589) (lf 140748629475366) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7896026205551422750854) (lf 1144001175226966046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813337) (lf 7895981168451274506268) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332425) (lf 1441947) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148553160883421374) (lf 96768163774502) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 140749300564024) (lf 1204359)) (node (lf 10268885128) (lf 13087637548) (lf 10268885128) (lf 10268885128)) (node (lf 94905178124558540946620442) (lf 8264961085922410414108) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 17181139072) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605869320014209028) (lf 3522869) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 88859811084653856798556166) (lf 14362632278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441906352) (lf 7084369471799921393704) (lf 140750441906352) (lf 140750441906352)) (node (lf 7852597349) (lf 78074720927756) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938927759) (lf 3539297) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390292645) (lf 7084369458605781860368) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747652) (lf 9371810776238875213870) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1639370194860933164) (lf 91269531746326) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 117110136316053) (lf 900809545872900120) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987412517) (lf 7896026202248525037592) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610133) (lf 9371909869724328706120) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880247) (lf 114362363281476) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630618117) (lf 3408145) (lf 1044943972181000248) (lf 4630618117)) (node (lf 86321998758028) (lf 963877534721294388) (lf 86321998758028) (lf 86321998758028)) (node (lf 4094074909) (lf 117658213859356) (lf 4094074909) (lf 4094074909)) (node (lf 1040479) (lf 127553751547960) (lf 1040479) (lf 1040479))) (node (node (lf 7379454313395251101828) (lf 3440961) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 5756068777307456864272) (lf 1384489) (lf 1384489)) (node (lf 15369576645) (lf 123156577386536) (lf 15369576645) (lf 15369576645)) (node (lf 16443547845) (lf 96766418944012) (lf 16443547845) (lf 16443547845))) (node (node (lf 1225023080250851340) (lf 3195253) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 61026049777679) (lf 123154966773776) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027366541) (lf 9371765743541136310324) (lf 14027366541) (lf 14027366541)) (node (lf 140203773452463) (lf 1107982275423682582) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447000599) (lf 954848888547205148) (lf 47832447000599) (lf 47832447000599)) (node (lf 1098981675319574676) (lf 8265105198911463276568) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48934106587207) (lf 85221278416904) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248985321) (lf 130855843250256) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 9445831952908610863174) (lf 1006706695)) (node (lf 8191210140077751713934) (lf 900827140743299136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 9371729702649489375262) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450662480) (lf 9445408580458776805384) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 24740957888517) (lf 3539279) (lf 24740957888517) (lf 24740957888517)) (node (lf 128104984289447) (lf 6715317483540607893520) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035945575395639430) (lf 8264961094718503436332) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 130851414065166) (lf 15638257831) (lf 15638257831))) (node (node (lf 936845489248256136) (lf 3441023) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8781442908838841073806) (lf 7084261376612771282968) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7449665551) (lf 7379562420672666271798) (lf 7449665551) (lf 7449665551)) (node (lf 64328208916533) (lf 135250937036836) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 100615985488019) (lf 900809546275553310) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 6346436651858344083484) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951430) (lf 738675560569667598) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089087) (lf 747687704002871332) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355901063) (lf 3326247) (lf 13355901063) (lf 13355901063)) (node (lf 88255274414894044026257412) (lf 963880284506996808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 8265096195010743402526) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 936845488643768328) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11610988677) (lf 3211609) (lf 11610988677) (lf 11610988677)) (node (lf 11611234443) (lf 6715389541134645952528) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 9371909854331165917228) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257833) (lf 11812372500) (lf 15638257833) (lf 15638257833))) (node (node (lf 46731190542357) (lf 954842291477438480) (lf 46731190542357) (lf 46731190542357)) (node (lf 864788446912512144) (lf 8264916047727113371672) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1728595) (lf 109964048269376) (lf 1728595) (lf 1728595)) (node (lf 16443547861) (lf 13960085584) (lf 16443547861) (lf 16443547861))) (node (node (lf 48929945346069) (lf 810740302842593320) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953542185) (lf 6715398554930970476572) (lf 35737953542185) (lf 35737953542185)) (node (lf 12691760790363645214744) (lf 13153894427) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2105599) (lf 891803990382542886) (lf 2105599) (lf 2105599)))))) (node (node (node (node (node (lf 548869) (lf 141304358772929) (lf 8560181054193896308774) (lf 548869)) (node (lf 48929945329673) (lf 1008898681950724136) (lf 48929945329673) (lf 48929945329673)) (node (lf 11511056563710617518104) (lf 95667980976156) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 761931) (lf 720923) (lf 761931) (lf 761931))) (node (node (lf 22541129293831) (lf 3457325) (lf 22541129293831) (lf 22541129293831)) (node (lf 125906229469349) (lf 1144024264971190339) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806492703664705601592) (lf 9371909846634584522782) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 8560181037701221892104) (lf 1925351) (lf 1925351))) (node (node (lf 2080514063) (lf 3440987) (lf 2080514063) (lf 2080514063)) (node (lf 1417261) (lf 6641611572038928285712) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 98967723868206) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638012073) (lf 9932832788) (lf 15638012073) (lf 15638012073))) (node (node (lf 86321931657363) (lf 10939924496) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282405043) (lf 7895990173451506008088) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 9371900858127027437632) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 16510222454) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1071971072335528016) (lf 1597579)) (node (lf 221195) (lf 11678277678) (lf 221195) (lf 221195)) (node (lf 1564851) (lf 7896071240443822080028) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 882795697320525860) (lf 6510321749) (lf 6510321749))) (node (node (lf 84122371432581) (lf 3211577) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005338443943) (lf 1144031966183538774) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 7896071247040891846696) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 11812306956) (lf 7315693605) (lf 7315693605))) (node (node (lf 783705509597364358) (lf 3211625) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 130304007577741) (lf 9371765723749927010320) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249731208) (lf 7896161322331974303790) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726061) (lf 134150485868566) (lf 15906726061) (lf 15906726061))) (node (node (lf 6641530511650192507012) (lf 10201096216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93089501971846011145191444) (lf 7822284261949826400280) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974708232082422267924) (lf 123159530176596) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577781943) (lf 140750642741316) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000343173) (lf 3162391) (lf 9445669822222513602628) (lf 10000343173)) (node (lf 10551816850382935736334) (lf 13087703092) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581245) (lf 7084306415907579953182) (lf 1581245) (lf 1581245)) (node (lf 15101321375) (lf 130849266401307) (lf 15101321375) (lf 15101321375))) (node (node (lf 1006739467) (lf 3178821) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999399) (lf 6641512492847125954576) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 95669054717996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 6051198666989325418510) (lf 7986815079) (lf 7986815079))) (node (node (lf 97316511015049) (lf 3211639) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524510351) (lf 6346382606463792283672) (lf 97318524510351) (lf 97318524510351)) (node (lf 129756332376204) (lf 7896107282434980642868) (lf 129756332376204) (lf 129756332376204)) (node (lf 139654017630382) (lf 9445669796933746163734) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 84022336846697872777953286) (lf 10940022812) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772796967) (lf 139648178307096) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003799) (lf 1044920334828765192) (lf 65426781003799) (lf 65426781003799)) (node (lf 17181884648) (lf 15972810840) (lf 17181884648) (lf 17181884648)))) (node (node (node (lf 2617434119) (lf 3473695) (lf 1153052355081388120) (lf 2617434119)) (node (lf 1351843) (lf 1008911876090257472) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 7822239229252087496734) (lf 8523341871) (lf 8523341871)) (node (lf 17181712606) (lf 107761266884616) (lf 17181712606) (lf 17181712606))) (node (node (lf 9731940491) (lf 3391829) (lf 9731940491) (lf 9731940491)) (node (lf 128104984289417) (lf 7084261372214724771856) (lf 128104984289417) (lf 128104984289417)) (node (lf 40136939708425) (lf 8265006130714777223212) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 7674593210272011567118) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 734170311808974864) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 9371657641756916432920) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 9371810780636921724982) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 108862791794726) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782210711) (lf 1008895937332641822) (lf 118209782210711) (lf 118209782210711)) (node (lf 1107989974220161190) (lf 92369446043676) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798001593970114710) (lf 96766956363796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186097745982) (lf 1071946878650089508) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248821441) (lf 1071947978161979430) (lf 77978150488493595035746308)) (node (lf 10330573028832560988180) (lf 819749701120606252) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499755) (lf 8264952078723155656732) (lf 499755) (lf 499755)) (node (lf 1007711) (lf 15838961772) (lf 1007711) (lf 1007711))) (node (node (lf 40134926016521) (lf 3457327) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412526040113757855906) (lf 14227767331) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441222253865304120) (lf 6641602578033813061672) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1990891) (lf 9445669789237164769288) (lf 1990891) (lf 1990891))) (node (node (lf 25840603750407) (lf 3318163) (lf 25840603750407) (lf 25840603750407)) (node (lf 59926403915789) (lf 95667175669776) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 100067235512366) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 140747421515796) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670547) (lf 734172511369134104) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308953267) (lf 7822230218754297856024) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 123158187999296) (lf 14430134419) (lf 14430134419)) (node (lf 69826975031351) (lf 13959299128) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1089541) (lf 3293449) (lf 1153055656837644404) (lf 1089541)) (node (lf 1269899) (lf 819754099167117364) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 7896107269240841109532) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1153011674963247140) (lf 6510338135) (lf 6510338135))) (node (node (lf 110511187370117) (lf 3391803) (lf 110511187370117) (lf 110511187370117)) (node (lf 100617059360903) (lf 15033983072) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 7822320299542938452008) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 9395961868) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187857) (lf 3195245) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 105562780467216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663115) (lf 117659421818926) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 8560027923010472411158) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 756694358065217564) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593222676) (lf 9371810764144247308312) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470204565) (lf 139652339056726) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310323415) (lf 129755660517446) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11074117765) (lf 3424537) (lf 9445831951809099235396) (lf 11074117765)) (node (lf 86441664369572064459407374) (lf 1008906378532118582) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12684992669) (lf 8264916051025648255006) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621446814) (lf 1108016360619688046) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 11476787339) (lf 3342661) (lf 11476787339) (lf 11476787339)) (node (lf 57727112224777) (lf 7895891089861657165840) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 7896017206044386557996) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 11812323342) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697043081) (lf 3449251) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403519221927) (lf 7822122132363240767512) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449747531) (lf 116560312827956) (lf 7449747531) (lf 7449747531)) (node (lf 16577896691) (lf 11006312484) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 756694358199435294) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508503) (lf 6715326497336932417564) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 1153006725885853704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248985325) (lf 135255500439656) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 12885450816) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 7822284265248361283614) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 127552476479496) (lf 942181) (lf 942181))) (node (node (lf 95117487743109) (lf 3539285) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044931881915957384) (lf 9371657637358869921808) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57730333745223) (lf 109962706092076) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621353597059760200) (lf 1153018271160598542) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14161207443) (lf 819744752043212816) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783057) (lf 7822176175558769311768) (lf 106114751783057) (lf 106114751783057)) (node (lf 53331750363153) (lf 9371900852629469298742) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662517) (lf 129753513033766) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026205551489900690) (lf 10603749406) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 6715389547731715719196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 11007123492) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153061708850118846) (lf 1044925280483475492) (lf 1153061708850118846) (lf 1153061708850118846))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 114361021104184) (lf 1335429)) (node (lf 84122707067016) (lf 1008913530458210348) (lf 84122707067016) (lf 84122707067016)) (node (lf 516123) (lf 7379517370382741323804) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 16509747227) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 79791760605864921497911300) (lf 3391797) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 1144030862041055299) (lf 1368103) (lf 1368103)) (node (lf 140750441922748) (lf 95668786282536) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 1152996279988191240) (lf 1990819) (lf 1990819))) (node (node (lf 96216999387275) (lf 3473761) (lf 96216999387275) (lf 96216999387275)) (node (lf 11068532865973856059404) (lf 7822230214356251344912) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455598217) (lf 7896071250339426730030) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071986469458493610) (lf 9445669795834234535956) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108525703317) (lf 864780748853870616) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638579237) (lf 7084369463003828371480) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369429) (lf 116561655005256) (lf 48933972369429) (lf 48933972369429)) (node (lf 113039213249465437307715638) (lf 16509747256) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 1044942872669356088) (lf 4630585349)) (node (lf 10478164998020038606860) (lf 900818886352986164) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 8265096193911231774748) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 140749300785280) (lf 778327) (lf 778327))) (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 17046986878) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 116559507521576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 140746884644876) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361882121) (lf 3285391) (lf 44531361882121) (lf 44531361882121)) (node (lf 1433647) (lf 116557896908816) (lf 1433647) (lf 1433647)) (node (lf 13624713357) (lf 139649654702126) (lf 13624713357) (lf 13624713357)) (node (lf 8523735087) (lf 96767090032662) (lf 8523735087) (lf 8523735087))) (node (node (lf 30238650343447) (lf 864776894858919964) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322458773) (lf 7896161310237346398232) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098995421161226388) (lf 698140414741495816) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001717) (lf 140750776959046) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 1044943972181147718) (lf 13221798021)) (node (lf 999886538786652302) (lf 13087719478) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592311) (lf 7822203200455068467230) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 81372987424776) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740152582155) (lf 3293511) (lf 24740152582155) (lf 24740152582155)) (node (lf 92919941079177) (lf 6346382602065745772560) (lf 92919941079177) (lf 92919941079177)) (node (lf 963880284776317062) (lf 7379517379178834346028) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 114358739402766) (lf 16040927463) (lf 16040927463))) (node (node (lf 936828446616682632) (lf 3359103) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 131403384938639) (lf 9371648634557661675544) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747471) (lf 123157382692916) (lf 7449747471) (lf 7449747471)) (node (lf 16309182643) (lf 127554355527716) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834823) (lf 819741998096760862) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855638) (lf 8264852999531353325596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 698139315632504846) (lf 135804653068487) (lf 135804653068487)) (node (lf 17181868220) (lf 140753863966836) (lf 17181868220) (lf 17181868220)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 11208351879) (lf 11208351879)) (node (lf 88253503491431971867082756) (lf 954873085252239432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 7896107270340352737310) (lf 17114325175) (lf 17114325175)) (node (lf 843843) (lf 9445471630853560107016) (lf 843843) (lf 843843))) (node (node (lf 11611021453) (lf 3473751) (lf 11611021453) (lf 11611021453)) (node (lf 3020251147) (lf 92368640737296) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874309) (lf 116559775957036) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059530792) (lf 82473304375316) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 29139004465171) (lf 900809545336029200) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751733905) (lf 6641602569237720039448) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101206673) (lf 139650191573046) (lf 15101206673) (lf 15101206673)) (node (lf 2007269) (lf 1441848) (lf 2007269) (lf 2007269))) (node (node (lf 1253401) (lf 1144021518340046878) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 8264916049926136627228) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332377) (lf 1441915) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105473) (lf 936845490657034278) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 936856486444400708) (lf 1335431)) (node (lf 10268868744) (lf 810743601377476654) (lf 10268868744) (lf 10268868744)) (node (lf 1564861) (lf 100066027552796) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 17180917883) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432583) (lf 3359031) (lf 84122371432583) (lf 84122371432583)) (node (lf 88859811120682653817520134) (lf 14362001475) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 7379517376979811090472) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 81373255860236) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 3162467) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739125901) (lf 7379517363785671557136) (lf 130303739125901) (lf 130303739125901)) (node (lf 936859236700815496) (lf 7822320302841473335342) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 200118431989804) (lf 11812388886) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 99516339626117) (lf 954846689523949592) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638464533) (lf 8264961083723387158552) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 123158724870216) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 13154058308) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483200005) (lf 3457297) (lf 127550328864824) (lf 2483200005)) (node (lf 103364630364308) (lf 1008905283517022260) (lf 103364630364308) (lf 103364630364308)) (node (lf 4094009373) (lf 9371909845535072895004) (lf 4094009373) (lf 4094009373)) (node (lf 778271) (lf 130852286480440) (lf 778271) (lf 778271))) (node (node (lf 7379454317793297612932) (lf 3473729) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31338833174565) (lf 5829855753602429288464) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490495621) (lf 139649252048936) (lf 13490495621) (lf 13490495621)) (node (lf 16443547813) (lf 1153018271026380812) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225023080250851336) (lf 3228021) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11142112669538808283150) (lf 9371954874934276915216) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15906513037) (lf 7379562419573154644020) (lf 15906513037) (lf 15906513037)) (node (lf 139654017663206) (lf 1153018271697469462) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 30238650327059) (lf 954870333855924252) (lf 30238650327059) (lf 30238650327059)) (node (lf 1098977826827436180) (lf 117657945423896) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106587159) (lf 882790748243132424) (lf 48934106587159) (lf 48934106587159)) (node (lf 140753999134952) (lf 134154378182736) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1543577607) (lf 3522845) (lf 1044949469739286608) (lf 1543577607)) (node (lf 303139) (lf 954868679756505152) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 7084360459103108497438) (lf 4228309039) (lf 4228309039)) (node (lf 12987084341976316444752) (lf 90169080578056) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 9887580933094851559428) (lf 3244369) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 128104447402121) (lf 7084252365015470014480) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 100067101294636) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 134149948997646) (lf 16577847527) (lf 16577847527))) (node (node (lf 936845489248239752) (lf 3473791) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8781505959783715651726) (lf 7822131139562495524888) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879407054918) (lf 7822284278442500816950) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1675403390463279188) (lf 140748495257636) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 118208171532435) (lf 900806791725080606) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 6715371533333206204444) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917328870719638) (lf 85221681070094) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70927023792239) (lf 96768029818916) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 13356032135) (lf 13356032135)) (node (lf 99517413531813) (lf 1008916280780783688) (lf 99517413531813) (lf 99517413531813)) (node (lf 9371810785588483047582) (lf 116558836432926) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 882780299661443080) (lf 1892581) (lf 1892581))) (node (node (lf 11611119757) (lf 3277145) (lf 11611119757) (lf 11611119757)) (node (lf 15772000427) (lf 7084324422609508073488) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 123156845821996) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 9932570644) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46732801155093) (lf 963859940119330832) (lf 46732801155093) (lf 46732801155093)) (node (lf 864788446778294416) (lf 94568200896536) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5839167571) (lf 9371846814931498893376) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 1441880) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759301641) (lf 819747502097350696) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 7084333436405832597532) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792317210438467608) (lf 13154607172) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249067233) (lf 91265371144230) (lf 17249067233) (lf 17249067233)))))) (node (node (node (node (node (lf 286727) (lf 2105569) (lf 9445624769733565399078) (lf 286727)) (node (lf 48932092846101) (lf 11275624488) (lf 48932092846101) (lf 48932092846101)) (node (lf 11511056563710483300376) (lf 9371729701549977747484) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1007709) (lf 1269848) (lf 1007709) (lf 1007709))) (node (node (lf 40133315338247) (lf 3506477) (lf 40133315338247) (lf 40133315338247)) (node (lf 125905424130181) (lf 1144024269602144328) (lf 125905424130181) (lf 125905424130181)) (node (lf 11806492703664705601592) (lf 123155906297886) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 9445624753240890982408) (lf 1990887) (lf 1990887))) (node (node (lf 3154255887) (lf 3473755) (lf 3154255887) (lf 3154255887)) (node (lf 24741897609229) (lf 7084333429808762830864) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 7084369475098456277038) (lf 114912455614661) (lf 114912455614661)) (node (lf 1049465172316979368) (lf 130851816718356) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516071190675) (lf 9664225296) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 95667712540696) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 8265105220901695832128) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 17181311104) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3178761) (lf 1098992670099800144) (lf 1335443)) (node (lf 1286299) (lf 11677491246) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 8265006121918684200988) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 891802896575283236) (lf 6510321693) (lf 6510321693))) (node (node (lf 92918464454789) (lf 3277113) (lf 92918464454789) (lf 92918464454789)) (node (lf 100616656707719) (lf 15033172003) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 8265006128515753967656) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 9395699724) (lf 7852564549) (lf 7852564549))) (node (node (lf 783713206245908618) (lf 3260777) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 130303739076749) (lf 7379562399781945344016) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 8265096203806836424750) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 135249997512726) (lf 1941733) (lf 1941733))) (node (node (lf 7822122132367603810436) (lf 13087473688) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593337380) (lf 7896071238244798824472) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726246480931749908) (lf 139652204838996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577650871) (lf 114362497499206) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074084997) (lf 3277079) (lf 1044942872669519940) (lf 11074084997)) (node (lf 10551960965571011592206) (lf 864791194952532022) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 7379454321087469649950) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 130852286480472) (lf 17114587351) (lf 17114587351))) (node (node (lf 80396297311661228071944203) (lf 3195205) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 57727112241161) (lf 7084234350616960499728) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 9371729710346070769708) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 82472901722126) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697059465) (lf 3252619) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403519221931) (lf 6715317487938654404632) (lf 131403519221931) (lf 131403519221931)) (node (lf 129755929673868) (lf 109963242962996) (lf 129755929673868) (lf 129755929673868)) (node (lf 1144045712696983726) (lf 1153003976569585686) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84023517546404981246148614) (lf 10469531676) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 6346391615862070296604) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426780905495) (lf 1071941932593037320) (lf 65426780905495) (lf 65426780905495)) (node (lf 17181868264) (lf 16375513176) (lf 17181868264) (lf 17181868264)))) (node (node (node (lf 4764917767) (lf 3490079) (lf 1153055653616320600) (lf 4764917767)) (node (lf 1368227) (lf 1008913531800387648) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 8264961087021922041886) (lf 8523341855) (lf 8523341855)) (node (lf 17181712592) (lf 108860778528776) (lf 17181712592) (lf 17181712592))) (node (node (lf 95118293049483) (lf 3424597) (lf 95118293049483) (lf 95118293049483)) (node (lf 792726454291169416) (lf 7822131135164449013776) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 48933703852103) (lf 105564659515436) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 936845489046421518) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 734172510832263184) (lf 12013707411) (lf 12013707411)) (node (lf 97318524526737) (lf 6346436649659320827928) (lf 97318524526737) (lf 97318524526737)) (node (lf 6510223433) (lf 109963377180726) (lf 6510223433) (lf 6510223433)) (node (lf 1675403389523623988) (lf 114360350015526) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 118209782145159) (lf 1008893184392585246) (lf 118209782145159) (lf 118209782145159)) (node (lf 1107989974220161174) (lf 9371702679952213475356) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348821) (lf 1071941933398343700) (lf 53332287348821) (lf 53332287348821)) (node (lf 115457101795695841518534718) (lf 9445615761434799013924) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1153012772662607910) (lf 1106053)) (node (lf 10330573028832560971784) (lf 864785697394393132) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1007677) (lf 98966515908636) (lf 1007677) (lf 1007677)) (node (lf 778267) (lf 15973179502) (lf 778267) (lf 778267))) (node (node (lf 40134926082057) (lf 3506479) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 14228414548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744817) (lf 94569274638376) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925315) (lf 1044909887320686600) (lf 1925315) (lf 1925315))) (node (node (lf 2080497671) (lf 3375457) (lf 2080497671) (lf 2080497671)) (node (lf 11068316684945203691532) (lf 9371729694952907980816) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614601) (lf 9371765740242601426990) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 9445471637450629873684) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283283) (lf 774708756306296856) (lf 117110136283283) (lf 117110136283283)) (node (lf 16308920467) (lf 7896017195049270280216) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 9371954901322555981888) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798732086116386390102) (lf 720952) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 872488965) (lf 3326217) (lf 1153056756349272182) (lf 872488965)) (node (lf 1286173) (lf 864790095440904244) (lf 1286173) (lf 1286173)) (node (lf 855787295240175770) (lf 109961632350236) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 794719) (lf 91269867438118) (lf 794719) (lf 794719))) (node (node (lf 92919001391241) (lf 3473723) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875364007) (lf 1144037461594194016) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565910847266882) (lf 7896107275837910876200) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443580645) (lf 127552744914956) (lf 16443580645) (lf 16443580645))) (node (node (lf 9346855575561) (lf 3244397) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709976289488486540) (lf 9371810759746200797200) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027415749) (lf 9371909855430677545006) (lf 14027415749) (lf 14027415749)) (node (lf 8523735147) (lf 792724803948953622) (lf 8523735147) (lf 8523735147))) (node (node (lf 7822230220957885309060) (lf 783715955829489692) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 99517816152213) (lf 7822320290746845429784) (lf 99517816152213) (lf 99517816152213)) (node (lf 134154714497220) (lf 139653010145376) (lf 134154714497220) (lf 134154714497220)) (node (lf 140204310192311) (lf 130855172161606) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221601413) (lf 3490073) (lf 936857580050448454) (lf 13221601413)) (node (lf 105014031999119) (lf 1008913531129298998) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548461) (lf 94568603549726) (lf 1548461) (lf 1548461)) (node (lf 1843297) (lf 1153055655428358260) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3162439) (lf 13624270987) (lf 13624270987)) (node (lf 57728185999369) (lf 83572547584016) (lf 57728185999369) (lf 57728185999369)) (node (lf 118210990497927) (lf 98967589650476) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 9529917454) (lf 7986798663) (lf 7986798663))) (node (node (lf 114910844559501) (lf 3187075) (lf 114910844559501) (lf 114910844559501)) (node (lf 131404458762415) (lf 7895909108658213191704) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436432399) (lf 9371900851529957670964) (lf 5436432399) (lf 5436432399)) (node (lf 16443662547) (lf 108862657576996) (lf 16443662547) (lf 16443662547))) (node (node (lf 87421443301511) (lf 774708756708950046) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633258023) (lf 7084261378811794538524) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038389123694614) (lf 10403020812) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248919741) (lf 135255768875116) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 11208302727) (lf 3260709) (lf 11208302727) (lf 11208302727)) (node (lf 29140078370853) (lf 13087801408) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 8265006123018195828766) (lf 17114341567) (lf 17114341567)) (node (lf 827459) (lf 135249057988616) (lf 827459) (lf 827459))) (node (node (lf 9731940485) (lf 3359063) (lf 9731940485) (lf 9731940485)) (node (lf 1044931881915941000) (lf 7379454313390888255504) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 48933166964745) (lf 9371846803936382615596) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621353597059760168) (lf 936826793187803150) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 14161436819) (lf 819734301515366416) (lf 14161436819) (lf 14161436819)) (node (lf 106114751766697) (lf 8264898033328603856920) (lf 106114751766697) (lf 106114751766697)) (node (lf 1513262256791027728) (lf 117659958689846) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16443662549) (lf 130853024677926) (lf 16443662549) (lf 16443662549))) (node (node (lf 7896026202252887867526) (lf 13087522846) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558581) (lf 7084324429206577840156) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 11141341222) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153061708849987774) (lf 1071946878650351652) (lf 1153061708849987774) (lf 1153061708849987774))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 134152230699064) (lf 1597573)) (node (lf 10268885140) (lf 11544059948) (lf 10268885140) (lf 10268885140)) (node (lf 1007679) (lf 7822239228152575868956) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 16510050422) (lf 1827027) (lf 1827027))) (node (node (lf 79791760605869319544422404) (lf 3424565) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 30239724216359) (lf 1144030866671910996) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151792) (lf 6715425583125804515368) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8929278100447367282850) (lf 9445831918823750402056) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 87420906365063) (lf 3490145) (lf 87420906365063) (lf 87420906365063)) (node (lf 90673421238057828838834188) (lf 98965710602256) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595131529) (lf 8265006131814288850990) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1153002877057957908) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 864774695835664408) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579221) (lf 7379517368183718068248) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610181) (lf 9371900862525073948744) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114783987) (lf 17180917816) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 1153029265336860728) (lf 1409392645)) (node (lf 85837127663780156267462668) (lf 954862082686738484) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 116558702215196) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 108862053597240) (lf 8523604055) (lf 8523604055))) (node (node (lf 6198790635083801870468) (lf 3375425) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 17046683715) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940565910645915652) (lf 9371900844932887904296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676933) (lf 9445471633052583362572) (lf 15906676933) (lf 15906676933))) (node (node (lf 1224988445433233416) (lf 3482023) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 25841409253391) (lf 9371900831738748370960) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906463885) (lf 7822239241346715402292) (lf 15906463885) (lf 15906463885)) (node (lf 13503584176538450182190) (lf 936845489583292438) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 47830836387863) (lf 900827138327379996) (lf 47830836387863) (lf 47830836387863)) (node (lf 846776247694688404) (lf 116558433779736) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 134154714382484) (lf 738675560167014408) (lf 134154714382484) (lf 134154714382484)) (node (lf 16577896681) (lf 13959364688) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 7231862348606289805445) (lf 3440925) (lf 1062958370959065158) (lf 7231862348606289805445)) (node (lf 999903581552459926) (lf 1144014369366499382) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 8264925058224903012382) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450695256) (lf 9445399573259522048008) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 24740957888523) (lf 3359055) (lf 24740957888523) (lf 24740957888523)) (node (lf 128104447402149) (lf 6420169578360718196752) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035937878814244998) (lf 7822239236948668891180) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 9530179598) (lf 16577798375) (lf 16577798375))) (node (node (lf 7674638247921714299016) (lf 3383707) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7010555477762724118670) (lf 6346391613663047041048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7449698375) (lf 9371954894725486215220) (lf 7449698375) (lf 7449698375)) (node (lf 1108019665060905138) (lf 130852890460196) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118207768879239) (lf 864780749256523806) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730988573316399126) (lf 86871887822876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976533143) (lf 10403037198) (lf 122609976533143) (lf 122609976533143)) (node (lf 17181802684) (lf 140753998184566) (lf 17181802684) (lf 17181802684)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 13355835527) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 963880282359513160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 109961766567966) (lf 12819226783) (lf 12819226783)) (node (lf 876611) (lf 9445480638052814864392) (lf 876611) (lf 876611))) (node (node (lf 95118293049477) (lf 3490135) (lf 95118293049477) (lf 95118293049477)) (node (lf 7181017131) (lf 9371702673355143708688) (lf 7181017131) (lf 7181017131)) (node (lf 44535120437257) (lf 9371900847131911159852) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353596925313064) (lf 90169885884436) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 46731190509587) (lf 900799095143686160) (lf 46731190509587) (lf 46731190509587)) (node (lf 797232803100295312) (lf 6715389545532692463640) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085524113) (lf 7822320312737077985344) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007253) (lf 13154779204) (lf 2007253) (lf 2007253))) (node (node (lf 13745439023113) (lf 774711505823563816) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 94568469331996) (lf 35737953558553) (lf 35737953558553)) (node (lf 48933972287513) (lf 1269816) (lf 48933972287513) (lf 48933972287513)) (node (lf 70927023611969) (lf 1107982276497424422) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1153029268558577732) (lf 1597575)) (node (lf 237595) (lf 864786796906020910) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 9371765730346996776988) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 747687708499165220) (lf 1728667) (lf 1728667))) (node (node (lf 110510650499207) (lf 3424567) (lf 110510650499207) (lf 110510650499207)) (node (lf 88859811120685952352403462) (lf 14362894422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 7822239234749645635624) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 9445408582657800060940) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 3309923) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915728511141) (lf 7822239221555506102288) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560226109437932765320) (lf 7896107279136445759534) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 200118431940652) (lf 10066788374) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 117108525670533) (lf 963859940656201752) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325255864357) (lf 100065759117336) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 139651399532616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783959) (lf 127556503011396) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4630683653) (lf 3522833) (lf 130849266401336) (lf 4630683653)) (node (lf 103364630364300) (lf 1008913530995081268) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953559221) (lf 123155772080156) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 1071964473856475204) (lf 8523603999) (lf 8523603999))) (node (node (lf 7379454317793767399558) (lf 3506497) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 22542605918217) (lf 6198790635077291409424) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 7379481350381815316524) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 1152998479011446796) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023080250834952) (lf 3277173) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11142328850567594852390) (lf 139647641436176) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15906414733) (lf 7822284277342989189172) (lf 15906414733) (lf 15906414733)) (node (lf 1144045712696983726) (lf 1044917583901818902) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 30238650327047) (lf 963859940924637212) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002857884217955877012) (lf 9371909843336049639448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 891797947497889800) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753999134952) (lf 135253889826896) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 1098992666073038928) (lf 2617319431)) (node (lf 319523) (lf 954870336271843392) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 8264952079822667284510) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490641) (lf 91268592222216) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9887652990688889487364) (lf 3277139) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318121808009) (lf 7822122127965194256400) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120453701) (lf 9371765739143089799212) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 135249460641806) (lf 16040911047) (lf 16040911047))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 7895918115857467949080) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322848423588385046542) (lf 7896071254737473241142) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1675403390463279156) (lf 11812519974) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118209782145171) (lf 954849988058832926) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 7084306414808068325404) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553951382) (lf 1071941932995690510) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 115457138711704186634747998) (lf 1153018272636993572) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 7305658333200028598407) (lf 3375405) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119098552453) (lf 13423108168) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 9371900839435329765406) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 9445615746041636225032) (lf 1925349) (lf 1925349))) (node (node (lf 6346382602072256233604) (lf 3293529) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452171) (lf 7379472327789397770256) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 9371954890327439704108) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241481) (lf 107762072190996) (lf 15638241481) (lf 15638241481))) (node (node (lf 29139004465157) (lf 963849490866397200) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466419) (lf 9371720692151699734552) (lf 1466419) (lf 1466419)) (node (lf 7718215763) (lf 7896161332227578953792) (lf 7718215763) (lf 7718215763)) (node (lf 16443416757) (lf 15570698344) (lf 16443416757) (lf 16443416757))) (node (node (lf 48929945346057) (lf 864783498371137576) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339638497305) (lf 7822203199355556839452) (lf 31339638497305) (lf 31339638497305)) (node (lf 12691792317210304249880) (lf 13154345028) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249067201) (lf 1153012772662345766) (lf 17249067201) (lf 17249067201)))))))
set_option maxRecDepth 524288 in
private def p36323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13563cb87ef0c2e1d5a202c6590fca0f764aa890e82530d948634087922602164a6884c8107129c2ec86e309b5016623c87f2800f017402f806100b604b40438083010a174c26a8ed31e423de47b280590696099c20286c10dca1b847d7800705620f7409446c58d3e09da094c12904a207443f98b690e6a2dca003c05922763eac003800105a63d3c40b8f8a880b016489d8fab04ce001c00082b505723e2c16983e11e9e3ecc34f86c508091356096805d00be016c02c84a709aa37a47638f1b1e3a0d2c373812909b643e4324847304ad13562538135025a017c02d805909aa229c7bd8ed51ece23f43738f6d21f1229e26a8085010e04b402f805b00b2229c47e89271ede1b7c88a911d0a0e3d8a493c0590dce44ec87c911307c23b6476f86c5223a141c86b8ed091fb23f476583511edd23f61a6834b1db5229e7668f5f1f020d5488944d58ba604d40428083010e04b402f805b00b2001c00084d51ef63b547b3834b04ce1b9c89d82b51f720b4c3618f8d1ea2205e34f84058de624944938813102e21b44538277080a0c1423f837889ab02140418087025a017c02d8059225613545cb88fd2276444c76c4b97a24e3daa47ec2670dce0d2c76c850d05b6443489b44d5894e174c0428083010e04b402f805b00b223f487a8ecb222a04a47b1850709aa07940e98b96a1eb04b402c86e721ea444e87c86e7094e3db609481e509b523f689584a7010a020c043812d00be016c02c913f222a3da488985070a7213547b685b90d321bdc493881711fa17f43278578a27f0d2c373805921eb43d488e510da21a0ada87ac50721ea3b42895c05f00b23d7c373911d0a0e44ac7bb513d88ea1fb289dc2670db60b6c15a51398efe1f0a89bc4a70a1a1b6426c5135870a0f92899c053035544c689488a4a25f253c491512d902e23f42fd510d83b22daa39bc935114d174e02e805f00b601641e187370ba63b1c78d8f1d069643e239bc3c3026a0214043805f00c2016c02c800700023e9c7698f791eca0d2c13382b905621b0437086db05a63ebc7d58f4f0d3e43d4379910d124a204c4368277061a14e47d645d3826a0214043812d00be016c02c84a7225a3d9c6f78ecb0e6e04a40928251019e44547b1850709aa174c3114737a25a017c02c81351ece016c76591271ed63d7c0428087066a0d447b791152226141c88e85390dc63db439b8f70a22b01648938f6b094e44bc26d86e3222944be02c91271ed6176488ad1151ee144b61e1813500b6016487c912d1ef60d2c76a512d80b20f0c87c86e700be016c89691130a0e4472896c3c300b2099c37382b721f20214043805b22560d341a582db1db643d476c512b8dce129c042808700b2449c26d8f7f0bb244547c24ddf894a099402a802a92671424892480f901e1bca421c951108524766ef8622901f44a449247378d96002400386990e161bcc491880f123a24cc33d87890e6d232e48688caa253254443651278a1a449636c911ca247059c217487380a20ed40d5481d903a21ca068c22d01a1448649a88fca23f129c26a511d894e135a888c6df0dce0d62881c4a7222120964348659104a246a42fd10310bd446e396835ca233157c847c82110c9236684788d8a22f1c3439e51158d8a435a889ced11eee0d2c7b151118dce135a887c6e5056d44367cc90f91ec5442e13382b8a21315c4331510785f20d8c1ae5105889a08f246bc8d72207255c4875101833e063401550ff8312066401550fd894e136a87dc4a70dce136a87cc2670dce0ae287bc717062120d64a38834a1eb1b0c86b50e9844e43a2879c95711ad24be4a3892ea1e31cac67e489b904a226a877c951118d43b637382b6a1d7243c477c95711dd23de42a89109043208446c488192a62202479c91911ed207e40f88f2914323dc48c88a0a1a3089c86850e9888608fa873c36909254396465890d10e1438e22090bca1c317ec86fc8c712a223ea86ec897129a215a86dc1d30435436638287c4a1af0024000869d0966435637990d3918e254449250d188a208fa867c3690921433636e873ca1970be41ac46878d0e1a3439e50c98cfa19fc39e50c788821242862c3ed218710ac1b050c181f208fa85fc26904d610ba85ec2f9065d42ee227872b0fb1428622a90a0a173208441e813aa16f22e442ac95310a942d60b68256a1670ea445c889592a62252858c4a90956188a857c381075142b62be85cca1570e14854c2f9088e10ba853c44903261232852c23f047611240d550a3868210641ea50a187020f5284fc19b0439427611481d104ad426e35d84c4a13321ac3a2c94f10e91d0e3a186850e89425e0818ecc824f049c00c8128a12b2584849c485118320944604891904a2242848c80f123a19ea844d0890fc9423e49b895ca11b02840ea821aa1170d04844c95d111b24dc446488992ae2222843c165005509661148258a10b16142d9508385060baa840c8b720ff255c42f507d92be219e48c8866907320e44aac95712a941ee21f8490a0f3122483bc95512ae22da83ac22701fa41ce226823e9047208c42d483b843e036411a813b10aa254c41d50718c5e196211ec227032a08f2246c2270479122e2468409091541be10f8627086e08ca836c2210c661164124506b816a087232ec52b0a81196e32e86010cb541a61fb84550915) (ReplayFast.packedGroup 6 0x1852457c9090c2922b648186148b0723842c1484191be160a20dc8b1083520c6457841a902b22b420d41639082058a063c831018d003640a800c90332064006481b903600328e0c06923810fae25383eaa343129c8d0518984ca462213bc6a504ed43d611490f49e3718f478d513f859644fa094c46b025141ce113907282e308ac0b8430384d20c0a15ac26705690ace13382b28477089c11d4241844e0902149c26505250a461328290851b0994146428f84ca0a3a158c2670561136625384d8872309ac1c8458f8956163a145c26505150956114825484b708a412d42538452094a1f0c07907c1176637185d8a27701d489d4f6d88ea3db287cc07d21f148462c885fea41f10ac21383e4a41b0724015520b85b2051405d5209822600aa4a5c4f912950a76364825f221e0a72903c9251086060a199c06f04ce0b641a582b4865b0cb42108332a40b05cc10b52038a164472900d1b921be17fa8ffc07121f946ce01f91b2a3fb06948fdc02101fd47e6038912f8dbe447243ac6c710ea44bc8c650ab88e242aa42dc85b0836246445851d5872606aa43dc8b510f5233e16291d490eb097c24f8875119e0a7426583c30b7207ba8fbc1ef004204928aac69b0dd9434e3238058880f11fc203494b807e44dc86991b2880b18c4202484992962122887d1550de50f8613383e1221d47d648888e592a623928d9c49d0d3a46ca8f7d0b709051d3e24f91ee82db1d3c311816d0b1d43ee03e90fa896b127425a51f384be0a728eac25f0d9247528f8c031040a025a8f7c5c1099545a63869168925720bc49586f0a3db05840fd81c68ba317542e845d9894e01ec2ec84d8a3d71b6426bc4a700e2135a04cc2c300be1b4404c51e98daa1c1a8f3c2e50e0d24b64a8892c9157255c455841a908f211c49a882a929f170424f894ea3cb112c1db494f85861b4c4a783c92381231e24e8207118d478e24e88c6a3c3011405c51df8e0a02e28eec4a70db2144426b50ed84ce43b204cc0990e921e4c4a5887a92931e9c1f448ff842202f247dc045016d231e2cc803f0bf623ec47f8951121a231c4a484b50cda1e4a8edc7a70bc1131625284c4929f21e426548c5807e16640b084b5038e2314422c94f108947661e68792a3af19c433491d587920a724a1c8d512861e4a04cc25f0131474e385871aa2770d2c89d51d1866a049243cc87911a917462e88622a39f076410d51cd8f2e1a5a8b2c5090e0d252e45a894a928724344a442b784ce0ada04dc94f1285000e00181c681331b448b240018132000404d51cb8e1a1d028e4c85510c1471e180842ea38b08e40d651c3806a46e28e0c25f0da60a728dfc49f0d9e16fc26551bd869a44ea8ddc47b0c96095a8d2c6c9079246948aa91ba90f3243443c51bb8d321bca8dcc49d0d4e165c25a514f8f9e10ba2f1c4a70a16453a2f0c5e10c2e178a881c07d220546de2c285dea36b1d3435d8696a367166425a509b894a426a8d8c6cf0b8e132a8d7d18d00c224a48d6c097105b243441651ab80da02f21f5c6e300e213621f4c3e9084a0faa89fc25d227d469612f91a4a353004c00781e8a34f003c0f5515984be0b0c14d9159012d469636480650539134e25384d2a34724d442351a180ee135a1e0c28303460ef61e0841f0779467e11087c90c62119c3f1907d049146763208662a1db01f4876519b83a619242ef519988ea1fba0f8c1f11dfa08147c741f18406082478241ed83e2006c0f6513d8f4244f28cbc265009a0a2a8cac4590c662da28c9d1931e0a3e3c0fc8f22a327464c77e82011de9464e10381fb1e3d46460b281a4a31f008407490a4910b24dc442518d8d8e1bca8c5c2f30681462635f82928b5716ac3115187819203fa8c2c47107c5460e0b281eaa1130d043e49088925722d4495427784ba00e41868276a30305940d5517f83420eea8bec0c9024945ee0648120a16b08a485a8622a2f3063424651778c9207ba15cc2670dca0ae28bac80d0ccd45ce1b780c09167258420d88c3116545c61ea916f92b6227e4a6889e847f089c11f516d8b0e1d5a49dc951127545ae0648122a2d31fa439e516784d20bec015516587960a728b1c46b0921458600e8696a2bf127c03484ca8ecb1d94437893f926a24fa8aec385085d456e13386e10d2d45663a28826a2af0254436c86d12a220a28aac7451245454e467894f104d454600d80210245239e4a688e6a29f0124262427b84ba439413d514d88ae12128a5c9110cad452621b8486896712742595147929e233a7bfcf4b1efe0b047af514584ba09da8a1c06d0171450624e869d09ea12ca3a7c74f0c4544fe1ce869f007a09e289bc69d09f21bca895c40310ea253c45151158f0a1f52889c165034d443612b847b08ee1d0a87ac1d30c92096a86bc64b08f61fc284ec47321392da65b486569edf12e42a14f6d8c8e1ebc3f74f638442117c0da82489e370884231811104953b6640187ee9d8f1e043b78696972f19645b4c489124f245c48c88be84af08a412b48fd88de190c40287ef0dba11143eb870d035d205e3218816914f18942f98652909b1ddc3ec4817900a204e23787f08937173424cc81f10c506be3ea87d70e9a1ad434b41a98352004c0d740c18936107424c40bf8182003c05f48118042006c32481228ba720a426dc00d10262042041c07b0105)) (q (ReplayFast.packedGroup 6 0x4c9644f8862a64725543f253218b1205c298fc11906ad23b642e88eca63b434419287d6a63709f41dc52ef88820d9497753198b0a177298bc0f121a14c562ba8666a42b48542a2531382e60ef2988c19b07754c3e03a802aa61b03d4197530b88de200c24b52358dba48d2984c469092122ce3e4878d070222ca983c44525e14c1623387e320fa092a981c6e309a5236646c855ca6031cd43f252ff8c7a070c264911904994bf60bc8232a5f71f9446c8560a5f316142d752f78342123297ac7790fa922be457895ea5e71ddc3ea48b391661f9a978c36d25df11ac24b52ed8f1a1f8a975c80d0cc94ba633286170b5d4b9e3208664a5cb0dd406050c982360d7246dd0c923d1224644888daa5c723cc4af52e18d7a0a3296fc05105154b760d892db8f0e0f9a96cc2a106ad4b3e40692cea5af203496852d59042157a969c6b305194b4623492cf888a1252966c07b223d4b2e2348494a59320f443252c780be13bc369809722a6132a870c21123052b0e1038599007e438425a4abd9586044455e52c58d66011c14752c3a3ae14440ec80bca3af14448eb51658d624592960d29b073e44c2436c203250a21b400051b980824a6c87291b8a10f01cc84352bf8da60a6a95ec1690349493634f80331052209c894874504ba09e4926843905e64ae2003c097000e000295cc6c900be493495c91f2a577222c1a052b98702117495bc341111a20c24a3c075128d4ad636486f2a26f1b2489b52b3809647140d690bf21490a6643f8314838b01341474109904e21143a2882904be4a0c1e481610cea0a6408481c484eb0e7413a52a78d7e4a9a958c86d04f1475635591d4a55f192412c47518ea20e42956c04b094a16b401580e90359471602591c4a4db1afc02a926ca557014435e83b505214aa647885c88baf175c87e5227905a489a953c05509894a9601786c3026a24ac04a52a384120002950c05524dd484e0299212a4df0b5c937529f80fa24ca94dc39f25354a7603d9124a51f1b64947529b8d5209e294cc6ab09654a5e2898706a52b14ac38a5293870a0f9a948c279226344c42014c9d87d20f2464e528f8a1a4682946c6d90e0d4a2e03c926ea5131b9c15a528780d6050406491d0a50b00fc1ce8278a50701941e491f2a503239c470527f8d7a0a4292fd25f124949f61c2847107cd49ee22390bca4f3066c8425277839a05c293ac2e3008e01bc93752738d660a3a40ec0410d5649cc1ce88cd103a09e2939c599096949c6355914521ca12d2937c6db0d6649b615b82b5052242ac147526b8d7e0a42934c6bf051d499e190828ea4cb07ec931c74f0b8244b689688d2a4c3011c145480fa27e1a7c407525fa25209e292ec0710a2202ea92dc07123b9496602485170175495e224848ca4ab1bc4929c92524a343bc259524f8d3e1bca8eac041096a09e42c891d4a49b1b24163829aa497017c16391f0a46f00fc91b51d18da601a43a291d1053548260b292092305251e1aa89469e5711cc1f341c582c207e40e2474f80ce1d3a388c7690d2d0c762e08f2a81970c7438880caa493221441852478cae22b448852458dca0ad2921c38d22d9490618086968197032c181523f8f72199a91ec46d092d48ee3bf85aea4731b548e54f298b823ca286fc071016d17fe2ff90df096148de2cc84b09e9f3d3c76452358d0e1eca919c85520dd48c6210823ea45f1a643764f4f9e9e48bc76448cf80ca233a917c0711ea2155487e86df1ead48b60b383eca45711ec914c64b04b1489e49486f4a44b063c0b852238d361bca910c41d07d9487e221848ca43b11b4129521b870e05c290cc2dd00de02ea90bc5b10c3a150a90ac6190cc5237616c806f12991bde46e88c88deb1bdc33486f49e9f3d3c7a852138b5a426a905c071223d475e0388934a36b159c57951b385ba1b6c38351b18c96096a8d7c52d01a1389e7138622a18b11c486251a58d5a1c1a8acc6df09b11d363e3874d0f893d3e2a98f4ea2830ecc2d750d588e20f92852c0e100554286322825892af2034060495380761a7486a914092a32004333494f8c2e16ca4a6c34d128f1b8415a46ef8d321bba49bc6e709b124d636c84d88213042426d48c583f623120b6d0b102d9248602f9158923f13c48d74919844e429241dc43d1075245e034894e921b0b148d2490b80ea482a484c6d523cd02661e58098920f01948eb4905894a46d2362c49f2361097612e86c491fb23f440b4233843e08ca122c2210489092e110824a84eb097413a427984ba09e211ac21f046908de10f82368463087c11844af893a12ba258c49d096112de24e84b692070fbc850424d84420932124c2210491091e1108246853f097c14f429984be0a62265c49f09950a6e12f829a8fc31f243f047e78f921f9a3f1c7c90fc51f7e3e487de8fcb1f243f248c389f246ca434c8c310d12176461885c90a3230c428483f918620fa457c919115d058e48c816291d7246448b48b5923223aa427c919109d206e45a881a915322d4454482f916a20ba40cc90d1031235648688d4906f243441b40c7926e031a43ec93710f920f649b883c912f253444b48ad92a622b240ac953102922c64ab88b0913b255c44e4841926a210246ec94711b920ce4a888328cf7248433d4901923e19ea30ac90b0c292386482861491bf241c30a48b19202) (q (ReplayFast.packedGroup 6 0x231ca0e8bb50c3e16bc2848513281e501a5cdcdbb1b8608040d88423085210b430f8db304322e6c1f387b71b9216cc1dd859b07422e325cdc1b11b86186c30f90ed1b7e17742e08b9a918f2ed46e182bb085210b430f8db9118e36d47058db303f636ec71483e304320af41e494031b9638942d885991731382e5da82bb1c15231e5da82bb118e382e7148dfd80a2500a463cbb50576231c7148dcb80aa500a463cbb51b66370c15d8dbd1bfa38047149403001e1edc6dd8db9045610a4216822907ca372c0f983cb0da216e44634e01976a0aec211842d1c520eec19192d29bfb2ed46e182bb09ba13849468dbe9b8b38345da8e3b1b8a37f47054dc59b7638046e24e3b85761ae4a01832300a20a34211842d0ef20eea717c323282538a67078db71b720af46dd4e238096055270fc6e1069a472a703c34d1c0d383e70782c90586387a707ce2f057e388a705ce3b059a388a6fec2cf1bf9381e2ad8dc69c030b2c1678db69bfb37141648e289bef076410b4def8ab637726f6c211016d378635c8327051d2ed66f98e0b176a01b415d822b045237b413383e10db62374a0c8e17056e46947078dfd0d960f0c26e8511286e381c70081eb21c216fc0fa91e31bc12ed67058df3176a0aec6fb8ded9bda37ba6fbd439008a08ac2118227085210b430f826700de1b6ca0c82b707ce1edc1dc85af03592ed615d8e0b1bd237b46f7826700de1b6ca0c91a50a22085c5da4ded9bee0aec15e8dec9c170aec6fb8e0b059637b66f694391be550ee39e8360a873011ca0154378c36187c28885daa51b1ab49464bb58c36187c0d885dd0b6238045da8e06a86b1b743a04bb59bc22ed46fe5403864622425dac5c10b3207ec5da51658b5a500a8a2c6d922c9282e35982e10e0d26be4d780d91415426684c9144a867012c07f414d829a010c05d5157a2ae4512a15c34b285550c615f8094a85f18fc125542d8d320b1c378542b845a08a403a812aa8534204243528980fa4a22a13c8b909054a96281869f059a4a92a12c8851179456e3868429085a1ab48ad879b07cd508e3cf85da922f13bc48b542183fe1704963541f9012125a872d0e50965503e370870d0c3610a4a07541d8db64692a0dc1d90f4e0f9aa0cc22b045a1294024802aa82f1fec3ea44b1894a150a0bbd0ef09b605dc25854158ed21f52a08c7690ead44b62cc912ca7df108c21692d328224fbaa09c423085a0b5c96993ef0ef2504602883baa81f1cf43fd93568f0701443c1540d8f721edc3ea540b90520242a04c12b02a5501e6df8dc70aa237028b4c6dd22d150160299190a8070ed40d654018e1a456a9fec06105924ff29ffc2c327fb082404b53fb873e0f2c5164847908e071a9fcc7770b654fd69fa8276a7ef138c8c653f590e220b40034e259c4a01540248db69c4b36f40238e24a7e718cc20653f18db60ad29f7c22b045a0a3c132868100554fb622c8486a37f1eec3ec511588964452896c5bf225a46fa9f5c6e700fa49b29f4c2a105d94f9e0cd8218a7cb1adc35a85aea7c719243d381e50bbd4f8644f88baa7bf1c4c31153dd84d2099c1ab53db8c4e4bf29ecd0d100964e2a9ebc1dd03c600aa9eac6310f92087c31388aca7a716142d84783876a4e723b8c7710f061a5a9e8c089027d4226179810721114f3e239864903ca095a9e6c62d0c62362a9e5c5250a3a1b6487e53c98c4e4eaa9e3c47303a2094a9e2c64903a609529e1c55f11eb208447a53c18c92074c12b508988ca1cd484453bf88e6078412953bd8c4e4eac47b8656a77715ac31793b98c4e4eac9dbc8f70cb14ed6082856b04964ece42f865aa76304ec41fc83f12351aee35d9213098a4ebe07c8240a75b187430c85de881b092c18cc85f0cad0c4e18c840d06254eae21e80d904694ea6318863318e54e9e40393a58eee4e8e22887d4a74315f42f585a2a7370dac9cd539f83260ef29cac43527294c7e210841d05464c7a9cec6bd05254e6e15182e6a73311e41afc79f0c8e1fba1adc35f084e0d6a9cbc19504754e561798314a7270a841f453918542483c1ac538f81e643429c6c8070ccd4e2e228848ca7131144868853d0fad4e1e079823aa70b11bc4029360a1171cd484587e6a7071b9415941718b1a05c29c0c0c126ff11ac1bb537d90121252867c46b219d4dee02280baa6f3202c9655377888a1f5a9bac26f07494d7e31f84670f1a4d7a9b9c80526d94dc603a82b0a6df119c31f87e4a6db190c332536b88de1ffc24a536986da12429b3c0d3061d224635c828e8ac30d044488560a0f711ac83d536582223baa9b1c80b0fad4d8621f8494a6bf070c3f3907d04990c5e0698316a237040488d535d8ef20ee29add3550681220e21c838107e209bc1d2888306314d6635c828ca6af1e843f7535590ce223a9a9c44325954d4621f92caa69f110c24a534d8d7a1ae43ec534b81e643a2449c3a91126226445588b50c26168a9a4c44525e32024978507b86da41ea9a3c4510fad4d16228823c9107225c441534388220ea29a0c1730b414cfe40392f4a67b0ab48c2533b88b61f8a2e6d2e30b994ce6220931d01814cde40480c081db06c490240e381da038a99ac94707d1038e071802aa6670e141dd53318d6e1312997c78703620fa2996c2a707c545be8b787e2a657066c2d953298c861ff4332532787aa) (ReplayFast.packedGroup 6 0xef438b940ea9bf1e14a0e54dd832e0edaa6dc483235a10dc5fa53018c764c02a6cc06b00e60852a6bc7050f8d535617f842ea9a71224a68c8b7299f41fca2854cd88b25142a65d253299341f412452dda4a64b7412454c78c3a151aa62c47721e9530e0cd8387295d530613683bca97f09aca3b511ba6de446ca1754bd85fa10ba144c44705121df41dc54658c7e51921e7c3cf067d48360e7920ca97701ac05d54b981fa0902a5bcbd50206300aa5ac5691b3952ce23d810124514d9e9b38240a17342e443254b1a95a132430885cea95f072499054ad8ad213242af54ab824e3b32a54c4630495529e19e841907ad521e08f9486833b06749d754458206118ca2254a5910a2162a51c25901925172a50c0790569527e325909ca93b062c0ce802aa93742dc2445499a1021222a4bd081049552560128122a927115c22c8c56a92307bc12b548f8a5a5172a46c8b7291741fc78d4bbb9776070c5b05489885610841dc5487823a00aaa42c1870055520e29185390a41520612b90b503dd51fe1c48756a8fb0ee41dd8051051d336e106884f117d2dee66d83f716f551ee5e083f71ae151e65568aa90d2d434e3cf90d2a8ef0e1c015542d897250b42d7535b9e36118c9ad42a38546047c1ad5475831600aa920d0bf248210ba09ec105027951ce0828c66a8e3116422a8c66a8df0134939546da16e122aa35cea51ef604c47665469826a3a92a33c389085d5196081824aa8c7049c7669461820e041462b545fa8523d8aa2ec25704b201cc092545ba102120a8fbc64b08f638ac12b82590f3e01cc8fb5459804207baa2bcfc10a7a08faa2ac1351ce147fe29291ff0a35514e03782b0a8a3041431e824aa89f38aca1a90d6a89b192c23d87f2a897068412054498e761a5aa23c2fd2529511631c824aa88711641255441889a03f4197543f82020962a1ec473085d50e60d882168e2b0bf438a5267809a499a97bc44925ed50de0e18639049150b630e8540a857066c2db541d897216daa0cc697280e0abc1f25413865a0cc417c837aa81f09b418954078f361e9434b53ff86fe0eea795c3851e5504260328108a5ff117c97f44058f9210128d9c519236521e63698878a7fb1b24a1653b58c5e4ed29fac05f27fd4fbe27793fca78700e49fa528b85ae4a2a4a9c4f512a5463e008918ea2ff1dfc8bf4e3d88da38f271bc62d1c6d4c76361922e9b7b1aa46de531b888a4df2844c63b21114c1631f9304a5fb113c98e529988764bf2003c02f000d44de1629136a52f111c98d524b8a0a492a13ac03d04e949c63589296908300e494c4223808249c20b1c22302c5160e2518840844b128c2c140c7844a031a929c63f24a546c623091b09c1f112c707536b80824a629b1c2db28394afe03492bea63f0dac98f5335888a4daa8e1c4fb2385175e36f85d6a1c301b487046c580ce1b12850c46d2141430611390c0a657110c11e4ddb8d72376a934c05524d14c3e2229362a58b0b8c962493780fa24da8c4c05523114bb623693c0a5b3191433252c9891a08fc0649100a50b067c120517f870a45fa929c4670fc5478e22591d583361e141dd51cd854246128d8c63725d946663219198a35b10d424151618c524eaa8adc63f20fe255412483cd0fc544b63fb86310cad44763bf85b2a2171e841f3460f8c5a189c32b449b893609221e7c9550fca1f8430783cf11553936325847b0fe6074499a8de6827b092c964813c9c8f112411e4e418c7206dc1244e3f8bde196a71ec373092d38ee32b8e3987ba1f8a71bc5e7215938be23892d89c57192c23d87ee9c53185c713c77f265538960e8847307c5383e3bc87d29c1b1114705c46d26f9381e1ac835d01924c3a700c72b0fad37be3ce91cc9bcf11ec8d84de188aa0bcc241841b078a0cf26eec04705be500a6edc04d064e0a4a6e5c5330c45372631a857d2786172a6e3c0330d3e247a6e2d0ef225247526e1c51723d537060368165042207ba43cc74f10f24a0a6dfd10b06d60ada6dec3a304f136ee007911c9b7312e4292429ba21e0a6a14ec3c9053936de039812a9b6b007c8b04db39b62080c8d6887090db1aac4364db18d564a125dacbb5158a05ec56c4bb5830205f455d4b9b8d3a4ad248ec69d24a5231e34e84b287c30f846f9442d809a37821f0ce0d1b8a0f842168e0f085a0aeca0180511c021ab41918779051910b61f082bb085a2e6c463891d00fa38f41648e2f1c55231e15d8b9b085a0f843db88c728060c8c00793ee923b10b415d8b9b07c224744634b9b8db625341a6801f00f2456c159491da83a1374a1586210c36187ca0180511b96003c8de891d1c8e39047268de71c7e38f402d8209225910b615d842d2806003c717442d85765074a1586210c36187c2168ddb1736376c28685551ea110b615d941d28560f84164842d0a1a37742aa8e38885b0f84164942b08592e6e2ad8e26918f38ac1648e3c885b37bc71b43e18576231ca0e8bb5285636c430d861f085a36d403c83e1237a371c5cd85db0a1a15546e04b9b9b621b6c87e91bd1b8e156c6df442d976a0aec46386db285636c421683c31b6510b615d88c70db62ed4a158db1173610b46d9d0ed0566381c6df442d976a0aec6fe8db7036236ec6e1822b0846089c214842d07ce1edc6e483b9073e36cc0d680531b7a165c6a64db38576)))) (q (q (ReplayFast.packedGroup 6 0xee4212836096f7339406c8c2696a3112c3ea87f50fb21c5c38f95c521e243443b08b7b29fe2fd4a388b5129ee571c06c88b906262154136931304614396189804121c94df629d8f88a1e335c4a7f90f10ef21c7cae293a30fea53d43b0937d091622dc83f8c870ec22f046508daea9ff57146c6537da8e22dec1fb957516c2568c5e150f1825a1c7cadb937d01a657143b0844b10621de4a7a87d90faa5614a7587270e421fd407f9187004608b487894670d2e0a941b0872d29fd43c638b842508a60ee413695c7062643c2ae3c87f110241fc45c94f718de2ea46b08ca11b1d4df6096871f0ec257145b7476788964df23b0d5c52a7919b63b3866d0ec1571641895c388d64c6a0e2d4d50389570621a8310a8931ce4a244cf38fea1c7ca078ce5087a036422587fb1b1e46c44ac8855110233cc8b083bd1b0209b44268717062556fe00781a6ab7b112c69987d8a8670eec02883b8838b50cc0e255bb86ba0d6403a916aab7334cc3e955b7804a005c07f55b5a9d603fc116842ea9bb0a0ca6e55b38c7e119c12455b188961e143ec515b88ce456aad7c467285d56b626181a30b6156ae2a3861d0b6956a62648fa8ab4f53442415571aae2011c1db55a589ba4daaad1d15b116d329e243908119412dbe5b7837d1ee92dbe5b78d6117520fe4653541988e22ab45549418ab4315543f2559f85fe03a48d7559d88aa120a640c1bb036a3202acdc72d02020d6aaccc585267b12e42d841e183c24cf2acbd0950fc95656134826706b1564e99283d2a7bb048c9ee5571876e55c414754ff9ae236bc5e08c8729fe3282ac8c78d0fcd563e2c2958d897216baac5c1e103b600aaac4d58300f20d5aac3c45f28a15616025804d077953ae21582ff01fe012ca75558386ba0d5c37082b6ab03538c61f50e5a1ca09e29cad3952ae9518e1139463268d55fe3bc87fb274555463eb94638e4254e20cec449033920c6096883128c65544325847b294643425bdcb7b19c955f61e6820aaaeb10d42445463825a1c7caba837928c555ee4319579810a0832a3ad2f70892089c85390c1231e51d2abad551100655d2aa8d5750fea34c4aa890891b5d51d6a3a9256a8a711cca2955598efe55620e2d571038a0edaabbc48f1d994b7631f846720fe255496e5575aad220c2ab9c12d28c54d5e23a9356aae30edc35e83baaadf11cc1f2556d80f607ba996c473265950f61c2943caad7422ca3255698ef24e8aab3c173271555761dc842f04da0bc418855298c7217aca94555983424212845c867083534ce1dc86b928f933fe31d908a998701140d34831987e112c3bc821f29c2330caa8843d01b20bccaae8cff06fe1f6438b8315110e221441193ab0c0e556422b88309987538468b843725ea1fd43fd8cc31a6622e4ab2c45b0911538640492f499871c7c661843d10aa2204a7052f588964bd2a52d4a50629558e14a83e4879f119444483cea9d3065ca74556180e607a2aaec43d10a621fc118955d061d33fe21e83b9077609b40b98cfeaabf0bcc1874cff99fe08c2aaec1732981556e324825aaab30dfc1c288ab08ba3582aabc46f10064d828bdd17b001e461aaaac64903ca096aa88c46320fe222412583410c565442aa9c82312bd554638f8cfc8ba7174c04b4cffa94a0c3a15ac2b507cd313623184651911310662080d919fd2f5662680d917a95476a8e8e631ec20b1c7c8554fa5fa3e1aaa6c64b2161552e85b8486aa9315f424dc6390935551e083813aaa8b0be41b1832aaa8318a4aa052fb8c764beaaa1c629086e55060bd8232aa7f0b047b0553da81e3632a9dc1d5267954e671590d70c961b74a785537820652aaa9ac17b274154ce344868f0e7954c600b8029034d54be2368494aa5b202499b8447092a109422387791c1e0c8c1dc54cb8f0e06c4a65552b8b161e643b6947eaa5315f424d550788ce541aa93c38507c5549612b807304b1548e30b8256aa433d7c766833b1f01547e8be8252a993010c05b42b58dca01d415a4e5f8c72119c8d881c32991397672e82c905863d2272ece5f057a3972a8ed51d058a0b0c736551d9ed60b3c72f551b875e10baa8cc3890771545e1658f48aa2b07f474a5513870a1e841f255118e5a1fc2a87c70505d554362c793deaa1701b40f7550980f22532a83c2f906ae432c080872d29fe50ba922c06f2489541603782b6aa074c941eb5501808a0ef2a7fd07d26dd4cb60f0932ca9fb1e8471550ad8bd642b2a29c7a703ca0f9a9c1c1b507a9328631f8f6285634e0c87c82b100f217825cecf7328a639c238ec1730e392dbe5b7840107ee32825b7cb9d07ea2dbaa7bc48b091210dc5a8cb5107ee306a851c64b21ae38ac12b82590e5a1e1c0d88101214548a686b92290e5a04041a047f38f5e1fcaa07d0a729ee1c7c5fa845b29f61224a0788b8a9f7112c3fa92f498f731348b08c7a97eb10dc21a8bf48e3f1de485d471d81a608c2335c71f0cd61c72a7cc77f03360ef2a7bcdaf29eb112ca0bc779282d53ce08290b8a72b50949ca54f1a16206baa77c0d91d4953b68e49450a9d70a0c1db54e985060ef2a73c7170f9a0c4413683b8a9cb1c9c3ec4cf382e6066c11982310c520364679540f910221542258cfd187e538c06c87850336503aa71ccfd22c23692a70c44b198603648b082311a4e05cc3c2940f8fb2) (ReplayFast.packedGroup 6 0x42dc11846bd838a35546c686bd178222e40bc885504611af622d86bca1cf372c2d74eb5838a35546c6845b29c6215445c86bda9ba536a240c4810d7936ae21095ba8d7b07146aa812d01b207147ba8ea529663bec1d0839d1f061af47a54c1b85d24e741764481838a35548fe80d9090204b475a81c52aaa52cca448f0c890347f460d839711161202559c10518dd120606c95552b6a1204430885522c25352240c47105422acc89e87a10e760f94135841f0732299c4f4848128a12ace6c78ab3155e322424090e70362076412486391b5556d623882a12b6a3db489e87a10e764e4c1f2816b03d609ac20f801f073156d66c783fd1785555609681c51d4e52cc77e818129ab36bc6d287a1296f1ddc3e054b3ab6e012c07f8021004606b43bb91c50fa21c043e08721280d47f60e291fd1aa952ae0d887870e5a43128fec88b183647f41cb54938e5a0d82a44c3a1073a3f5435e8f5ca3fb47f406c843d245236346438aad1552116c31f90e70362092443088550462538c1d0839d0eee47141708f58a5774714172821ca1cf439c8e6522981b210f46c68c8708b618fc8d688b7117241fc42a824901da08c28fec0d91ac307140968d6129aa36326b0d22923f9306e1cb80d9111607140968d6122f6306c6ab517ba1ae0d449154c1b9d76363c5598aaf22f62f0c1fe8c1aa2f70a848bd4c1b98362f0a6b0c397111607146b08d54a45305e45e04d61887a03649148d60a4931d647885229955a0a846c68aa907fa45ec5e04d61854235828bdc1d11c4a439e9c9841f1be31e941cc4d619b1a116c24188b910aa08c4a7181790eee2f043ea841f1c49222e404888a8d7b1af4026829298bf09b41d54c278e2e4dda445c397088a32ec409c46b21cd0e5e67e83971a611fce39387750fa10e5e409888b025a0de41cb94b729551c4623a87f287331f5c3ea87210e4e1c421cbc12d1bea37c417981c501b23a948bd8ecd0206317c6379493073222e48d69489072d204e61f81c51aaa34c444592290ffe204c2318c86902751841798d61184e21843968c87102618ac12552299b5e0bcc4458c4d1ac22184a328c869117222c67e51fb883e0f9a8e2c7770f8d37463bb87d0984f0bcc6b092ba983705e48fe488b9c1a07146e8888b181a300c61382f308ae306c8d688b72456222408083410e5a1fec86b4c1b87de3aec60d488b838a222c6aa4f118e2e1f42445c88b1a613aee3fd94fc9ac3036442a83990c0e4eaa445cdd11c1a1fec445439781b210f410f93ab0462181c1cb488b9116115c22e94fd1ac1222e86b872d05e6036475d93ab0c0e0e6444594b306813aee179847b10a622249144dd1838a35547068dd1187d379623995549ba337443fa8d3101b210e417995c51d764eac30383991bc93aeeae288551bcb22e42448d8c9ba330fc69880d9043e04b41bc82f32b8a56d47888de51ba2522475d4f11ab8a0bcc06c821f08724eac1188607073222e47888397873a0e5c924830e9e2357148d68d8c9bcb036410f8439038a04b442c8855110a22e418a830f0e2e1f443bb91c51bca06041ce91ad1b0137967888de52911471602591fb2389522621c9488ab8b115c2328d8eab6b0bcc06c84390fae1f5438b8315110e208c3bb94e2873310f410f8855110220541188399061d568e15090c4aaf31c14176553daa7a38baa9fd07f190e561c6b8553d88564732a7fd57910ad47f67538efd009647f2a7bc38b239953ae2c48587072153761f78d70a9ab0ff45e0548990a62164455888528f54e76023939ca8f710641ca830ea2e311843c69171236139363d08e4c856b4f1c0e882b51c4950de2339450a85f1acc148541988260c3aa07d07f2b5d4f863d0913d06aa0f92992d07f12aa4b7421590e4a6271e9c0ec8949251217828e3d33d0c3a3dba3bdd1c712051dae3bd876b289149fe0238218a38f4f8424151778ef61f1a88dc43b0c52060411950f188aa121a872c4672235437602281a4a19f117ca1b4f918dae1eca679c8550465310602a926a97eb215c44b83a496df070c31c83d5264a0922418d0dd07511d86009801b016d0cbe0e28d54850b0cbc195804d24fd071622581c510621d842388385044e471c5b782a107ca1de41dc82850f3650625ead53f1f210716418876108e20e1422581c516de473415083e50ef20eec1dc8265050a0a0c88995b10e42501c5bdc4ab094a16ba5b7c71f0ec20e145a8c7792b790716096871f1062112c3b0838508e207145a890cf239a5374a0781d50396299c5318b7b0056373ca6a4b51825a1c7c418844b0ec20e1423881c50ece1c7c096837d281e2dec75241c596a203fcada822d03892d46026804b076d1d865a890d101a6429c418876108ee112c38f8393025a1de43b393a30fb21fd438b8b6f1b1a0aeca3d848b1f2622e4440853d0a7e3e347c494b50d4e13748728cfc96a32f545a8871f17ea3634a3d8ea719fa036461f4bf5aa7a2f56418876108ee1d9a5a8c12d0e3e20c43b0847708961de43b387d516a211dc1148b6f29d6561421780ff230e0e1c00c825922ee094a5a8c8310ec211dc3b387792782503c6138d6119e6361a3b0d4f50ef2112c3ea87f516a21c7cae290f121a21d842258831025a3a9c5b78f7517aa31042338b7b29b622dc83f8955285e4dbc080812f0e5a398c16f82d92912)) (q (ReplayFast.packedGroup 6 0x57269c581852b924f1a6f8c1911be157460e594f6ab9b42548d855ab83ae01ac10d42e985d236baad3c43308b20fecad354b9889a52e2942c44d01ee4a12174d2bb05d14e76230939ca8cb1194a32558188824b2a61ac17918694c9632491b685d307141748d549e2311c49924c4dab9a32ea1d3d2e126b2465c8c492df2b550ba6626843308b60ba465d8cfd04de0fec24188b910aa220444a8f1127464d1c3ac8717074e1064ae04f1199fa30fcac080d90eee3c4418955cf84de3d729bfd37f092957361378cfca9c74b849ac87d2a81f034c8684c4d838a31346aa523d84de3d2a626d40f1b1a4d4c6b88381189a11ac9a74c4d85d204b41bb923d1899503e13f81c5187e35546c68cfd04de33f406c81c51aaa10ec22292f31b4a538c0c0885910ae221444b8313061e1c5c20c940eab97111498454dd870220c2a30c44525e50ba615d82e8955310cc1d442e99b5e518417494dd038a2aa2a6ec27f05d251846b881c51aaa0e0421993a30eb2116ca6e4df181f208ea174c2e904fe11c41138451217e2ab46f855c9a7b2521aae2c42b1f790ba6a3081c505d22aa413f93a30eb20ba4ae29460864b0c941bc55c588b607146aa8d7108660e04a6ec48311722254ab383a8955353746aa42e9a8c211fc13f812d2b8a4e8c3b48775268e2ab455482e90e4651e4a03955485d32aa49d1877508a207141748398a91f1864a4755c782fa4e829c1c863113e4e0aac8c2f30872205291ec44324794e0e1c083f327055186ac894611b19571697e8378a8c309fc8b99460ab7705cc1d4546188a2204c9a99460ab6f1bec05082ab05d55186a308daeab6b0fcc1d45461838a35546b88381189b1f240e28cfd1a6251846aa8c8708720bcc62695af0442422aacbd38b27b206aaac8c27f292a36326f8c451073237c4aaac6fb0f890ba637d82a905da0ba40238292a9570404a5554cb88e20a84233863f239a532c1f24311910220541cd8310a92b110ca97547187fa51b494c5415889e50529eec3ef28b54c9e011801d27b90a061b1847905f20a8471790cb0f420f941f4826b00e65254140516ba8e207146aa8c871b5235c4a28838107de070c993428186c611e417c82a11c5e0f941f4841f071a01cca24916b05020ca21cbc44f085d09fe1cb844f04fd1dee1f7877aaa67151ca998544906310ec418911a9c03008c00e812084ff0e5c700827eaa0f11ec11490bf2a0e1f5aaa2c0212a7f006c0924e018ff63802a9cc4c300ad47de3fd91f6aa6712e42bc43d587e60f52a83c7232a71536e21d817917ea4a6213fc27f1b5d31ee3aa858d072131be83f943684ff32ec637839718f609fc0e28d5523be536c6c694dd08b610cc243953f116d536ea598c86994f119c65354d5871a0f92a59c363054211c4a83549387020e9a8efc7f52575432e1b182a108e2432a883c45b2b2d1d4628780b884ff0e5c227827e871f477c173427f98de0e5c1b1827f0e5642f213fc1c508ee0be41c7836304fe441c1ab82a50ea21c8c39e475185f211dc114842f0fb254cc3a8427f871e08a423b82f9085e0d8c0e2827f21961a1c1c8816b02ce464c10b8bc084ff0714114847705f210bca5990bf04fe1cacaa2438f845211dc85f82f9085e0d8c1508e2f0716432ca6a949284ff047c08e847704520be4140827f00560e3ca6d553382d6094aa6dc2f9054a0d5434b872525290e3e1c7842ea9ab09fc02182e6a9671a4c0148390a92754cca4350e5a0fe25548724c7b98de31ec1cb54898e5a1f7a6dcc7051b7131ee235844106c61242637ccbb1b5e30fc197839718f631bc62b846729da113c88d872b109a349a637c43b089e3134a448c6f190e519483f88b709121fd47004c6f98de519443088552236431c6c0548986de4cdaa07c7d30eb20eaa9cec6372b2130d60be8c34a45342dc88d4c7b9a6231ec1cb9229072e4aee2278e00a45336340e28d550fea571421984891172215461f911b1b4a431e3bb90ba9d6b0ff4aa592989ae7099413382e898f731ec65d4d619ac236ba418c181106103ee13f80fb0659358639a8d3098f70e5c1b7846d218d222e0dd91708d7b0e2c1f34397872e33f2240d40f116d0e5e61f8cbb09021fec44583971d6a120435e80d9087a1fd463d8489117221541188173117a20f410e8081016a52d409f4c7b88aa116c6b94397911612041cb8eb50ff6036421e87f5065e35849148c7b08b2122445b88b920fe21549d582310c0205cc9ce4c7b81b210f43fa8c8908b6122445b88b912aa21549d5823118f618040b983a10eee4aec7c1522981b20cbc9148d60a73b50e412452bb8fea322463d933b0eee1e1c10e82e50f8548a69148dae9f7b41fc4aa95af26de0404a494397872e120475a8ebb1f7947f605a82189f7b036421e87f5038a35546d7845b0c76122445b88b912aa215499d82310f0e05e49c981d117813ad64458d8c890332ec2408c3e9aaf1fcc6f74b6189de1b4c490448196c212044458d8d038a35c46aa83ef1ee92d86240888b1aae036421e8d8d28e235c419783ef235a22e442a823102e6560495d80d9087a0fbc8d688b7117241fc42a9587046205e45b04d57872e1204445917b1b5e07140968d551d6a1ddc8e294d705c215e4a5a8f8d1f7a2f0e1cf8f508d7b036421e81c50d7a35cc6ab8d8f17860fbc22a8179235a) (q (ReplayFast.packedGroup 6 0x51ba8f3c51923cd457e369915eac971ee47cb5037a08a13848294763a06e41347f38f41200208041e4839f080519ce3b186732505449e7a68f61057e398a80bc071224d404e80b8597202559261fa83f716d5591ea4d906eac8b179c30756438f721fcab20c3f507ee2dc2481c1bb120558fe3fb8d58989b31346aa5229a452120ab1ec61d0b5d58ee30b8660a6f72eec9bd5639976e2f042f98bb0abe318c4af85637852e3dca13dc27b096d48062cb9200ab7f006cadf563589ca07f482c85d91e8d58ce47b86549fd73fac2708fe68fa711143e953a18c4a18b49d091f50ca958c60da845f063158be40393a2ac5b202c3ea562b8022003c0568a4eac5347241245627a5324724720488b8702222a240c48109154c461c29310ac4b11dc325922b04ae0724a43562390124ddaaf9c7792be5355e3fd8dd11aae38aaa30c80928c1588623c87ecac3f1b64269561da79e2b6ab0dc62715c14a563909294ac171c9c3c087d8abb310ec11942b780ea4fc2126c46704990a2e145828d001e19f415b546388a2518aa6fc19b29bd371e1668dc6a7df00cc9f7518f844e463aacac44f2bb152be0c494aea6031194980517f889245fa6dec03d1b7938f62208e3ca7b710ec9ed52b9858e4ae26f0c88f1bc14936163924c90eb01a443a4177893a05da703d5951c0d22ce23088b2a41301cc90448c5893a2312991c4372c15326e31893230cad31166558c9b1cbe31126c9c5ef0bf217d46c9561988b6115c22a8d0eac2f10f411a561583b2476ab09c453085d5846aa9906eac1f10741f3560dac1a29ec2f38a74ac1b17b42f98a8aac17552c11a5277830e49dab04c1031b69581e318863315d9581622c8e40a29311648a44d079a0e346c72f8d14a953040ca54560392221962b00c5e71af157fe03d84d8996732cc65685e7195d32ce2f985ed196557f63188b96abf710dc5cb55f98cfa1362afbc61d0b6557d621e8232abe7112c3ec55f19c721962991d323121d57be6be85f31b0957b6212841d077157ae0b481a68657099419555e988b610128b1c43f22c5512e224944aa44b1624912543d845250f2193c327273d57761048b6aa93b527424655d7886e08d2195c269065549de2c69276ab771abc35983b8a2df1ac426243d788c245bc1eb55a7a10255d2ab9cc390bea2d52ab0d561174a17bc6bf55618bea179c5d3555188961dc43ec4e3b8c6238eaa89c449297e0eec1dc8265293952d6132826705d5413e132904ea90b18cc4128246a8ef03bc0155225870e489293bc38724ed417622c848897ab2f547a6504f84ce0b9a744d04f20ba13c47445459808a521405e47ab88ea1eaca6a4eaba8b251dc755812f1cd151de09881331ca151ce0388047017551a642f8248a8b33b5474d81351ca50c6631983190491334e22c94969637334c58d93bd18254f86032829ca7073deca348e60a64f074c2ee530b857a3d2a8b5d07f1ec540a685f9477085d3c76079823e9de718cc22c8eef8cb2217c1254ee5a852092a6dac46327e510363198459081936ce475865a990307fc32d4c278c5a172200cc01928b10cbe05786fb065d306e88d91c9219d2eee00d800f03590916231822104892ace23d955094cf116c22c8c8887b708a41ed825a949f43fc10e43e1984e0f821e9c18117ea446a19bc7590fa9091683f889d1156091419b83d2947f1d64add427f838a09fa4f4c3812b2109feaf495d704fe363464395a71aa909fe13f8cba8ef7075415683e88d5b53448d645d78d5a1ad43df432f85520bb2174c45f27050a0601a8db284ff293c1748a6704fe175c3bd828106aa4364af4812d147e15e4a5a9473156640541f7832e86ab0a849078e2e850307141748a4f08f2299c3f685d72bd204b41aa89e905021f143828579296a40a480a8ff5079635c2140c4790fda0d54993828127c20fa41c681d51836048c3808025289127a652782e908f2299c3f6835506be175caf489e927c20fa41c58a9980e607aa53ec6b90525299e17487a10f0e293c23c835f04fe175c3bd95e922d527a6af489e91ae1293e2eb95e92ae528fe0968579296a3b9a4f4c1ed17763c723bdc44326151aee8c482930d7215022ebcc8105d211e43bd87ed06a20d342eb95e91ae2577486c812d0af252d435d477b838a0ba4640847906be0d8c2eb95d72bd209fc3c3879d0ef627a250ac03316c127a61138451217e0e623bdc9e9142a299c5278a99147e11640e184390ef51aee77986bb1ddd0f6e1ed842e8d770f2c7724121824255822ebc2e90f4232049c9913d26ae04b413f95e91eda11d41a6951307ca05ac135841f071a36d40ea85d7091a08f487087c50f821c1438086bb0af252d4a248f9b1f4e39a42728a7c9b6b1cec39c81eb091a007c0078db503561c043b587be990309fcaeb812d20ea0de25ddcc81177557a6174827f2bcf11ec1138451217e518a3a9c0f7032209021edc3db0ea5579622a877aabc73a94730812f1d99578602380b68243008400d8120abbf0af47a84d4b82f6352a13fd2bb04fd57760828c86abb716fc7c7516ba2d63632aecc7290eea1f4aaeac29300a2087260dcc1b0f8d09feaeb812d04fe0aec1be81c50fe60a347a595d519f9554611490bf2aa1355e3908d56abaf4cd4174475382d61d4aaeac26f1aa91d4e3a98390aba70e045b7c45f16dd) (ReplayFast.packedGroup 6 0x3f1c7c7839f1ea541660d887870bc1413672e9126a09715ac4c450459d2a195a821c1b120d940de31888a2a02f046c3a043dd87ba194a807c2e305213fc69c685711f413fae53783fb14893f9e1b290e29f4313cc5414f7788da4aba7a0cf47035913ce2798fe71e823ddc7f584a71f4213e47d54feb894a13842768f9e9eef1a2434084a523ce3fac2708f769fd7129c7bc44f39fce3fac25384e109e63e9a7f5c4a7094a3f9c7cd84e71f313f9e7f58f411fce0b947be4fe7894a3f9c7f850098f6a435a803c477278140062ad8ed69fe3129c7d44feb894e3ea426e86890d021c1c2528fe79f86138c7ce4fd594de1fdc55c49e394aa06d40dd89e29f43129c2528f989e8f1ddc5bd427b808209ea7a1c53d21a13b063238ec09e8312947a08f4309de3d162708e649e87129c7338f41094a129c27d8f989e83129c2528f179f3a3ea42728e6a9e2b11dc12c4eff8aa23f42779cf03040e3e3276cc47704ad3b0625384ab28453afe058851c9d7b129c2528705016a148275cc85711ce168275bc9111d3f18bc32b4e9788b6121a74aca9f0bce2a4a746c12f0121025602d81330a06025273fc05d1cfd3a1e030803322ad39fe01981fd0592025a73bc785262139d622192c89ba71a8c6e94e439c863f0c7db84e91f51396e76b8ed50ca23b8272bce571e42170c7d94e578b8216fc7934e4f9c9e3bfc2cb8f089c9f166c2cc8fa09c93154c76f4e138eee384a721ce351f7213b47d34e3589fe139c7d54e319dae154c7db4e2d8a2e1ac44844e238a16482a6f6c06d1bd90a6e163805f053537ae287815128e519ee504867a9ba700ec2594dcd8402498a6ddc3c30b7237024ffc0610062080c04b493f8ec206aa48fc557116121ee39a8d9e8cf71be434b429f84be1d241e8867b10f60a7a203c40706f1241e34c891e91ff01548b245fb840e17ea465c4452c592296037804705aa02ea451c7f726751c6e34e93f686471acc170832305191c2e385830d0e350a6e364829a90f30114711424588b210cc1c08483048a22da438c17b29fe5502422c4590c662e5a3b1c1050ad63bca2eac44b267d135e2378ed8896f19142368256874306d47b183f32af509ee355827a80730af443c402d80da011447f40038f724184001802d05ba3dca016c7b9005a000c830803907420b6c80784fb1ced0e8683087b9005a000c01c90451ce100e680082db203d000e3dc802d1f4a1ee43db964b20c200b401c82bb09ba13ec27080030bb23a1c82d82e30d4e165c4ff8041253621c446584b680071ee43db964b20c200b401c84fb00060e841718e7080071ee43db964b20c200b4001803909c213ec82d9063202e3a5a1d0c7b90f6e592c830802d0072138415d859709ae27fc7a1839f0741135e3dc87b72c96418401680390b2e13ec15d84d7073e0e8472d82e51e79135e3dc84dd0dae135c73a40398576137436b904b20ce00e481b8e9520b200d4b1a85d91e8e0f2482292c114163fc201cc2e52055000e15d84dd0aca39fc7f582e305ca0b748eb85d90b7200e481584f3209a3f9c3b18f4111460f240328201108a000c9604039a00213cc807402da0c21ee401c802d114a175480748a5914a139c4838e8d05ba401a483cdc30a024a7c73b48a5a012175616e929f1d1900b601c87b9005a3f021d0c2010ce500b63dc8fcb0f7200b42738fb4805b00e483087b70f72229401683a11c863924716850105c637321d0c7b90f6e00e4452802d09ba17646dd90610576592cb2186d71b86241c74a8ff103fa099495385910ce60e842ea8f16920f1ee43db8039114a00b426e85d91b76418415d964b2c861b5c10089070a023d4413292a70b2219cc1d08f150bab134c25285d4920f370c3dc87b70072229401684dd0bb236ec25290610576592cb2186d71cea099495385910ce60e8472b84d30bab1e642ea893f0d2d19ce1e48403114619cc3a28906914b419c83185011b863a5a016d64b0f7200e426e85d91b760f2483082bb2c860e7c3548dc3005a13142c8867308060804a8a4673914a228c49d87450ce536ee7a28f470a02370c72d493f8a5616aa016c02d00a6410c96040399ba600e426e85d920c20aecb2587b70dae1ee449f8e4f1bd63924100929f1c6236ec6e682e51be536ee1e4802f258238d45058e2c927f137401c893f0072137436b8dba9ba700e429d87b91ba64a7c75c4dd38a761ee475f964b09ba00e42ec8e9f0402374c3db8ec120c20aec1e4893f005a01549608eb6927f21bcb2187b70dae131429785ab2c9d21be2ea9302807314ec83087b92ca20b9475e965120c20b8c3dc886f00723d72437d64309ba594402484c520c21ee43db964b0576594c7ea8591073e4a6c437893f0cd9594e83082e30f723d72b28d6510f723f2c2778fb4aca31ee4738512ba2564702830c4dd20a7590c36b87069d1b3a34829905909d64182829c4ef0a02414a746ce951d1a139c7435043a0863a541038e56a08708241018f169fd73fac829904309e6416278cc39d073e3c62822c4fb205539fe8228e7f1d2a13cc7465045aca2140427d9044aca3412c27b9060a06f40dc74a84e5209540de27084ef1cfd3fae7f5904b09be41827f5c4c709ce40da4ffcfeb1fe127f64fe89ff07de27eab27d08509a551be170946ea86300cca18564d83fe17042fd546f8642))))) (q (q (q (ReplayFast.packedGroup 6 0x7a448784f31fe22ab47818ab90fee007c4fa8017095226dc8ab8a750c4a19649c79652895307a448788531e062ae47f88aad0fee007c4fa8627086e08d432c80d30aca12a20f4cff1155a3c0c0f48627094e005c55c8955206e1e1c83f87ed20da06c42f087f7003e27d47a3904512222154326d20520dd07a62538f031fe22ab455c8955206e1e1c83f87ed20da06c42f08f470c9a07a44e085c71f5119362538f031fe22ab455c8955206e1e1c83f87ed20da06c42f0801f0c99228e3bc939e8fdb27bc00fcf47003d17962b58b9683d326f42f389c0803f179400f8ff1155a3f540f489c91fe22ab400b90670fda07a4b2a90451e06246c4608ab90d13116c2abc437091107a67f88aad03d2007c7ea80171fe22ab483384a70aae3a547d44557802e3fc455681e920ce291485387ed1e06155c5458aa51476189422d84331d7a4114501891b07f6424a2abc0171fe22ab40f49067148a429c3f68f030aae2a5c51c845b08663af450083fb090e22dc4aa95db1145155e00b81e920ce1fb434486250bce15f47e28e091c0a155a522c4f30fda007c34484a72c1a296c53d8a751f8a3ea47048e050afa18942abc557248d286e17c90c8933323949a0938a923f046c9e344158c6e1f242be86250ca6243c4aa88ef0fc61f7c2e48415123d00a6637890e802f007c00b8ff1155a07a47ea4017a6c226644e48a1b002e2dec83040178ef200a400b8f4703564e2a50dc01f14de3d0c22d8631148a286c21a8b69152718947a38a92948b116c318871f29922da42198a44a99300a400b90c72caa06aca5c544b8e56213252fc9552601266600f822f0052005c7a381a72896266452f949182f617d4782544b9e8e41840f48ab9086e189c318845b16d148ce9198910a83f0be41b3835ca76710cc9d95059a0fe2554836905911454ece1fe8486a19311dc86453818f4e4e4a9bfc6491d813a5e21b8e969e07007c53742039cd23e341018f0285030b241404f4383d22ae278ace410bde4eca76ac62f0ca9007e00f89a790124aea0a7ced51f76156c7d3401f9fe22ab47a189c90c4e053c00f856503d25184a7089a7152617d455c8f15148947ee1b695caa00310f4aa04e0f9012383a7a1d6231e86007a7d0c4671c813dce7b98f5c9e833f148008fa88d030d2c8fd414f8d02053c22288091d7f4dfc06047ed8c6218b45524693888a507a340cebd029e007c7f88578896308843e484672ad5053e0a78ebd1f41053e00f9337029e0544340844521a24c6c212821d1e821de4a3e402588de1fb200fc4a7094a3e8400f8ebf003e3e8498d88091d7a4e0200fca1b095212c400b802501fe007c7d044b181a63e847f88aad094e12949a589c90c4e18bcb0b885512221a4c28e814109611a4e4d38ff1155a19542fa9461152512c6344944b0aa2154c76d401f888a129c00f84a510121a4c40994c90a3912a625484b0a3f747ec98452fb88ca1cd408392faa8971a242538fa71da64e562aa8faea6c33fc455650e3823637927f5c7f72bd12a1ea2d960494b7296c3fb8a869e2b18c4a254ec182363c5254fc45b2729295622b848893eb18c431989f48d1f42e412546898d1e1a242f2873c941320249654491888612422f2cff103d22ab2255c11b245507a676081e91d7607a423d864b131200a400f949083d3007c4c48029141207a425585e50ff627bc31789a714aa291454f85ef074205e49b04a098bca438c4c4868f0d1200a400f84750f421fec1af87ed03d61d049c989ef1fd62822a98c62728953fae4d38a6f148a3fac54f85ef036e5814430886310aa02149ed820d26c327240be845125e62a4a4f1d60521024fb22f2c7fb21c62624014801f26c211d40f484ab134e007c01481e913c654c2255c4a70956191c3cf85e4aa6329bc78f83f714a94d864c48029003e0d7c0f5957f222a54c48c989a6a1c7200c237936110062624237835f0052007c0f589a7269e005c0d29192a0c3269c2fa8a929507189c21b8844931355347608a9f1e8e2a4c2f389891392189c31684f31506129c25289ef20c21954825c5651d7e412a830d33514de3d1c549898913923b0454f890f122241fc42a90cf20da446c52a81b121c62912774d633223526268ab96511f423af49c790610c96009400f81231d822a7c549898913de179c3fd92bb020a0df4774565783865522b28c46f2ca1595631386251379594e4c4856d15055946401934eac9f1fec95d4927924e121aaa6c2292a9958d647b9540ac5b11ec1af483b8c4e20eaa8ac17d0741512e32a88f727b550ae42f8654a847118cb135353837621c21fcc3f904de0e04a6d4a2982f20832349d2bb292a4d4c012934b0d1e0c0c830862b08a2089c4f78a55131228a450d822108be040c125886127ee2954014869307222914217838108de56443e48ab8a7ef1de440493a2a71b1dfca155157832a455a833c4a70956419a80bd22b202e435a476d11b11da168a047c5f7011e083a9adc8b923594cfe179932782224d6a326c64d20c14abe079944a9e8300a400b8f40a4c70e148854e4f9c9e3c128b2c0f30481455e25284ab0b61449e23d93c0a2171de422583baa1c70e1423a910aa16f139473650b188f65172833c649264d418e058821ca0c3089c858505ba16e08ca75bc8551d6d09f613e83bc9ee739c415f8f729ea7) (ReplayFast.packedGroup 6 0x42c209bc0d320c235c40148633068203cc591810329522194446813721fd0d062288d0d20ea0d040798b22868300a46b18cdd086a41846b88459068235d43fb94d2868333740148d63086a1164a698a510fea0e643ce873b2c410a663228298862b190414cc8070cc9093631281c1a86e217c4e040299012030497e844300524d2c75f4029888612542378d7508d63434060802906ea0dbc591908919b900a60148d710baa1fd422184950fea03042358d0d0fea4d1c8748d3901a61c5c97e8cdd08720bcc18a887f20fe222468687f5005235c497e8cdd05e6382c6348a510a6635d431f846708fe4b9c3fc8d6f12c61d1414c8b2306ee040c15d824d06820cf40e0873323e50a663fa9207005300a49a58b228053434406987f5268e1c5c7058c6900522e7c8538d392636030423592fd1a1a3374179915708720a62014c029266a35d2014ce0b18d218cc22192051ad617d4312856b00521952903d3151ae1459e221823f22ce1232902c7f525e5480e3168e94a3eb179c31689111d29382e2218e0aa0b7196c32c85f520b635aa8dac58d03ba177a8d3c0210036377a8ccc7ad0f52057a3efc5ef0c1d152e3e4854b0aa222b44ac87dea25b189c896413785e6118c19e8305025a0cd46b183791e3610d414a886110ca41fc440883d116e0c3c09b91ad04da0af404082e71945459e25b8ff12141455e83f9465020635d42379510a23b0364a5293c8a21f10dc06c949b2c2d4406228819f275d42d66b586251382246c46090b521ff41d466e50b58916189485a9575173e116c1fe8d752afe34e285ac43514a218bc3b1856b18d22e5c22d84571be235d47038d0ca0b7189c60e84510bde35bc82d92f2a14b1fdc9d950998bce15f432a9093a3ea168a194c2f9065113ce17c941f06ce0ca61ab90bd09e60ca2843d20504652016321880508de1fba82dc585100e1ddc6b885af0bf212e46b34e97886e416c74b507d8b6650142d750718e6a101252fca5f116d419e83f906c8fd7191c3f55061900e412e9a390d10a7a199a822c459205355ec12448ed8c520604476500f836e54a23c9c033057e017c84c91f281374a6c3a4886b01361e4a7fbc6430e853cbe1e683c91fed12d679d83cb1e5d00ee01d84b49fe3032402580169fab13ec9514fad84b2107411f4f6588961de4adc4f47a8da4eaa7a2c44f282a56543eb872302bd06be36e87d70e1a06ba7a1c7a123313c8603b911e9e071c3436f815e9d8f016c0178e8c82673efc76f81331cdd3af63d087c49d2b189432b4e7588f642d2716c57d0c5a172a4a7c94f0cc907560e581d50fd9250e31994690ca91b1636285c71285005e00b90869c4f005c73a4d57802e355a703c0172c4937be00b962a9bd7005ca4e4ddf802e544a6e2c0172aa1361e00b94be949f005c5274d81802e40a2653c0172b1531be00b920c8733005c1cc4c41802e57225d4c01728911dae00b876a96f7005ca3a4b61802e521a579c01724812af600b92c89573005c7034aad802e37ba4c4c017280124ae00b9406921b005c9eb48fd802e43fa3b8c0170ee11dce00b91008d2f005c95940e3802e038a310c0172411187600b91668a6b005c7634533802e23f20d7c017035d057e00b86968057005c015415d8d92017c34f82c9006605748f9815f012e0fcc92f92b482bf1a7c495415d8d921a7c164910e82b3017c9268a02817b191c3cf87ea806f4a9c6208037213e02f45d48fa9006e399c0ac85351d5214bc7d381350a022dac5648ab902ba055489d8f6482b308247c540bd806e14b429792a7188202f40cd818f1bbe05647d48e671c862decaee8f8a82b3186429786630a6a18849f580772a3a05547558abf15de2bcc2fc91b51f6d02f6953861d223a310201bc0170a5614b429785330a6a1874953859118820e4c02a86bf04ca056448680bd005651640fa815f244a49dc2d992cd0ee63aa47d68e431f563c0434b80370d82481c917490d80de01b455680711eca3c847d68e43121a3eaa0acc52f0a6a187495380551882370c7d38ea916c201ac0ac81311da505666e185350a5e3e9c7d485330c321874620806d155a01ac79082551da608042aa8faf1c5a26240ac8e2715792dee7338fab059e3e2a55cc2950a5e187402a92a718821afc55c8b7b2a3a2ea473382c31f152ea600b852b18821afc13286d90d2e54ac2694b7b96c201c40358fa71f563b4c7bc890927292d8671380bc9573005c14a852d04ca1bac162951d155a02f4015922524ee4b347c54aad80e23e2a552c14729752a5e0389202952701449374a8b85a64faa53dc2df1bd529d6023900e94df29bc7a28e6694df13ec2778f9894b7059410880451b891bbe36186ee948b0fbc87846efa25224943774a3b84122d8251cc3f7194d280e02f94309403564445c49f59a5a1cd46d6487b90f634824f7c39f1465278e0b490b51393107424649c18ad641c24dec459086e189ca4d8234936f0ff44f1498980aa49a493d926a90f309bc18947ed802e0394a3b40eb802e03ac85246b9802e21e401580e10349129eab084a689e7005c35c94008953004c8d344a79b02361c2f58ba8894b33dc2fa8b7e803f0fec24540179fe22ab400b8989003d07a6980907d1e35007e7f88aad1526005c25481e9121e3fc45568f0315721fdc00f89f5094e129482586588953)) (q (ReplayFast.packedGroup 6 0xe3e1338015003a09941c78d7292cb1e341ea494f8e0a1f0a1d9c639036e4112091c8072096290400a8027076606944b3894f0246265454741238876201c0c08971024625d478241238e8e0604121801d0046259488d885320fe048c4bc8105089e263c74c4975aa8217ac429907f12e925e6134826b020a51446ea961292eb201c973932912fa50dc5504971900e25c44ba85f70bd64b9c333857714ed25d64b8880725ce199c4cf85770bd2266a4b8c1811e09253e1d9898d004e00540d28a41100e253c4dc817d1e0a17ac97389be8e8f005401192bb01fd0ece40392d9076609a413593290cca186c4b3897525ae25e43a3847107be10bc4b8844f09b11d1e53886910d1600740118a1f0e8e04ac39a81111de125e64b38459148210cc40392d9076625e400e92e70d16199487e862b1f1e3e2c2e0945b049125d64ba8979900e4b9c54d4975900e4b9c96c93290d161a543d98027003a07cc87e89699cae3ea47e485c71e45259e40392d913d50ece4f583b307be2904403868b04ce09a400e826b00464b9c99486650cce4c6c30d842f024643f42278969139a02d44e983e309b208444b3897d12ea2654264897903023c024e9c68b002a0074013869503e61ecc10b94b703592736348868b04ce09a4827943b06f125a600a802301fe099c13289cd1cba27e44b4926f13ed273600e802302461a443458267002a09a413280bb0a321cf41be8f7f06c227344b443df900e4c521d9c8070d16005400e8027083a4bcc3eb81ad062a199c10b821d03e60f7c3e28519234a02bc95d841d100e4b2c332862b0faa1d641d9897114820fec1f78807083a1f54979845304ce274c124824b0362281c4eb847107d21edc6b992bb06f1275e082896c93a7218442a8a8f223627124a4c1d91291253e4038015004e1ddc9d381a5129d27463bb9084932b201c6e887770b6e16cc29c963a93232054a13483988763ad23f0c7e107e60fbc4ca47e193220fdc51743b7802a009c135826507720edc3bf81a68bb315c433344d984d609941d9875909b2112c1dc44d9948217641d9875913f649e40968015004e09941c984d9016a1f8441c89d1083a3be4ac781aa93a3099c13587a707c920e609680150046099493c83b30fc203fc013801d0bb227ec26c80b5107207ac2398e10907304b41d9826504ce09ac1f1918508e628523f0cea1073e3a9a26cc5d9025a099c00a801d04d6008c05c8e25024609ac13383b30bb204b400a801d0172389450e81d913a211c41f282650eb23d4c3d0826904ce11c41b0872d13f60d5c1b485d905ca09ac1f28787003a1a2c26c812d002a02e4712808107661d6493c87c70fea1f84a658ab48fc3276c4eb89f11c6a116c3f08839027d2746132812d1c02274c083810513a12876133826b0bb204b400a801d017238941d98265230a285670089d3020a09941d9812d04ce09ac8c28e0113a6041c4e849d39d9e0e7c76445d9876627ec93c812d04ca099c17382eb0eb20aec00a826b00461c144e98379066a11c48e683e50bb21ee450a93a301fd285613382651d423a8c7538ead1ca23aa41048a1493a7099c00a826b04ca008c1e1846907ca0f8c3dc85d92596110c07f8ea11d463a9c7568e511d520e7c104912a876727ec096826704ca0ecc23484711d5e27ec50e83b308d211c4096826713a60fa43db8f0893a73d640968015003a02e40fa83c324f227ec1d9847308e2107415d868b04d6099410881d9076e13644e98ef91d4e3a747548ea1073a44aa77cc0150046123407f49d3825a380413382651ec23d2476589d31df13d6609683b308d211c44fd87051e130de46b94eaf86f20b9a4e9c39d13a50ece50e89fb24f204b4133801504d209ac01183c307ca0f8c70880ff1b9e10bc75382651d420aec00a87b71d5a52d47578eb11d3a0ecc10891909d630e7489f8207226138461358269044e11442174a1d9f06008c00a801d025a49e475880ff1bbe49347c9837904ca3d64708826904d611c421782391e120e7452049d393a6040c50e49fba59e281a4fcc2651d42005401389fb073e0e74758926b1d3927364fc812d1c02425c4e6524d844e4932967d279025a005401192cf01fe089c920924d06f949069208f74a59f099c1328ea11d460af475346ad88b21ab2964ccd309154ad62a88ed2a56702d4a8752a39cb249ee1008e6aa4f3285c937c0d9281e2712935c7770359497e20e83e2a49b11a422190bea483099c132930b1ebd26b64fb80d91359263e4c680d9131d0f561c083d4a45f0fbcae947ad8f5a1faa906c3ef29b948263c29278a40f159c5995205854244d28abc56b159d0d761ae898906ad43fe23692cea16b50a412450b185aa541282dc72b28812a7e22c94992951258e31a85690992158a42fd48b10a51fe618092948e67116c22b8d7509563432299c6250bea0c62014c02921a10dbea28856b29e50d060db85ef063104de23b811b04a500a607980291ac641d466e843520c235c409b8c6906823434317836f01a62c8c2b580f90a6635d422d8b972aea189445f8d6b11d6114411e905b173d14ce2b5862f14a2381c9158b9f02024ec482d436fa0c235c40148d6314a21fd43fb94631ae90d0619a813718d2034c8308d710052358c079907501d22c8c66e83411aea1fdc54f871708a2213485a43418c96) (q (ReplayFast.packedGroup 6 0xa5c9728a0686eb007413387352021007600a826704ca1fd400e8a6b260e28941ba846914a24b9450382971e920304503826b06e6285c7b2826f14810dd600e8a6b088a1fd400a826904d610bc24b83e106ea281a00ec6910d161a0c34a801d004f048ca3c401d88fe1fd400e89808047446c8378a4102e625b200ec015071e27ac1108267003a008c1e8913d14a2009c512812b1e36044483f88671bb23b2c45b8297140e54841b88a17086a3782013c47921a6009c54d43d1802a0e3c348868b0e8211e41af8a9b004e1e844be40279c22271421b89eb04d20074013826b03e629440e18de9085e112c1928a40871f1a443459016864b11649ee90ce802b26140918601002a38441c7832508f626ca192c12d0c020054868838f0fea279470883d108f20c9470089711d990f461c78601024626ca1c7c38f09690efe1f7838115510e3e4cf801521a2034c7088601024604b41c7843507a211dc1df8f872a9e0de21dfc0151c2211ec1df848e87a3005486880d31c22114c1b79075139d0e3e2298489116e41fc1c784530e910e3e45e883d116e255423b847b071e26e200ac9c50c0209a41e8847d08ee09ac114842f089e1364218899f0c4e00544d18475046a215448889c088eb189c4bc856b08aa18bc5cb4015825a0054011826907a211f423b826b045210bc22780ff0c02048c3fa89b322f611d4752447d933e12d423e87f513d6271422c847506dd11f64e284b5133e11f44de89ea88fb12d44cf826904ca034c06c847d0e8f10dc22c8633150612240989496896b180453543d18c0229ac09684b51c020f443fa874712e2271474d847581b227e21e8ca2508ae267c25a81230c0204b451283d11356189c134826508ea443c069847d939e113c23e43d1825a3804134826b0c66040c54f8dd71d9a3b84218842f07a20de225ac12d0c021a44345801d004627140928741245612d485d87770ef21d9225ac12d002a008c1bc80ff09691d96300899f130229ac5208a8f086e1d940c09646933f048c4cf4601935a38442358a25024618044d68e11133e04b42358e0121a2034c4f589d30206219441e95770276159472d49ad93fa26fc99b8369025a005401180ff088a11ac85f8dcf135a20241f049bf88d60d944df49fd82461a4434586830d2a51e430089eb0c024c6c512812d1c02274c081886110aa27149e4957713f34aec50b49ef886e591a4f2d3470e8d26e65578a2b0ad6551a4d9c7f5130209fa4d8d1bf0fad26be083883a934726cc9dd8a0e931b10d431287e0930327e4535497993620364506497192e227aa3f0c45b0fc125b6135826523c91f863fb95fc8ecb116c22b8a2a824717540914749a8a227aa300c229137112d61338ea52a4226ba1dfce1108da1fd41df8a6b156a18c42b58e1108e629442298b970cb210cc48d8a411182429c83489a2877f38442368a6b1c2211b42288625151e08f42398777077e12d4304860708a61fd42458a51148222e485d83812b22285a247c477144911f6395833087a30f44348868b091e1a0c34a847d08e229aca3c89eb144a1fd44c28633153e10dc83a89c488fb123c30087fb08f918063fa848f07a2180420e8363130a29ac4f58a5104d609943a483f526ba27f23a4c6330fea0414964460188a627945318981038a28f421994d28b37274c08190b888eb10dc24488b7117241fc42a82350c02189c4f28a23295226021e8c3d106ce123c22987f5262e27145358437091222dc83f8a251e3627aa1f1c5e706310f461b38371091e1fd498b89c514d611ec5038ab5086e11cc2298a2514a24c041fa90948797215448887de876f15f447643a38e5a4c9a1c7d3011449026e10f88b7117222ac42a83072c2d00f615d868304ce005400e826b04ca008c01e81f512f235cc827870501360e4ca7c84c5071e377caf683bd04220f8c1d183d10f72592c0018fdf205a407c8dc902a8747005401180ff136225b4a778a0c871f099c13287bb0f6e3fe47ef901b205e407c1e586ab00824a4204dcd730e0a0aec132838f013605cc1db87b907450ede3f087c0871f1eec7c3409b9ae61c14132809b0f72592c0018fdf13de40b204dc03d12f235cc82782671df608441f483d1131a25b201ecf87071e0edc01e809a87473d2c7c18f851efa3bec35487490b360e8c3b28dbc83d721549ed409ba66e12d47ba403d804e00540d282bb0d221a2c1338265078635cc3dd87b912fa0fa423a873f03d63bec7c085b91eea3d2c7c18f85007a1b2c04d43b7871e112c1db438fa71e0e3a23ac26704d611d41f24a2f8c663d8a516c4372a96550a50fd5af2b364dba1dfc26b04ca06841df4a1d86763fd250ac95513f718c43f249f98fee2ad24fbc0d9046127c62fa8e9493b722fc47589c09327115c5b447e184ca592c0018a331e323f7a25ac7e1145a291c1fe899287a3276c1e884b51e690f461e88f2f1fe5276e80c8f2f1e75275e39a811126bd274e31994a8939b256498044f589ea49524dfc26904d611046f9842e86571cac227832a937311b422290be933f1a4434586830d2a51e24cdc80d262926562bb917483d7099c00e802704d607acab781ee931f29bc78b498d84ce099426c8f871eea3d7c7a587bb0f723e0c9fd8f8492fb099c13590d492f302bc8274975a87256ca4b8c985020628924b3c78d16dd) (ReplayFast.packedGroup 6 0x3e140188fcd012213b427f8fb314f63efa048cf8502923ecc53d850b012105267c28ddd1f9e1afc16f8049051e0c140188fcd0d8e1a643768925125a19aa048cf851bba012435f82df0522499c95385450efe57da02ad1031f6500c67c280551dbe1ac40188e6f1b86145c484814880ff3b7c6e18fb30d62145c484810880633f2402a8edf1e16020402d8031040a01fc04882bb05c23e5410e8f5b073a09747df81330a02024c2a988291f6644a4284827915921a946dd815484bb3b7c02d853b1d663a34414912904ee0972048cedf0d62024428991e9228a05267e881478ab63eca048cedf1f7e154c184407f9e163f2402a8edf00fe3c9c03d8fb3012204ac358851323d204262ad8fd0812313bc02d82bb05c247c42a98f951eb620a47df91290a7614e413a8eb3061a3f3a03fcf0b1f92081401880551dbe016c04081b1042a01fc15d82db1f2a3dc40848ec701223acc29d813280ff02047e480371eb6051c7b8807f057e1b642848b6b24e214047df41479dbe1b6c03e92711f6604ae2a98fbe806f003c0408fc91dbe51bc759812f006e01fc2f08e570db62b349388154806f51bca0184c70db2142493880370a890156785805500d601dc03a8e6f1f663dc40188fc914de13bc171915322bd01567e48e1706163d6c4998fb325423dc402a8f0b028e39bc018820509de3e14170946f24e650bc7598305063e0c6c1718829104e20ac41991472242457c72b81491f7e04d42a88fd101be0d44061812b049e36020a4c1490a2615e4953864f24210b8e9fa8f94828f015417185172976370c7d985170d62051c8f48fd086173c2c1858f710cd344ec7c2430b9f0a056473786691f66142449a928f1f7e3e546b9830a8cd33e140ac8e6f02863efc29d8eb31542307415f93c304bb14e47e741439f0a056473782bf04ba13ac09681431406154475988291fa244a41a8923904ee3f3a203cf8502b239bc15f803300e601dc7938fb328423f2212ecf85009e3f340ac8e6f1ae6013c7e68f8502b239bc7ca829b057e00cc02f80971052209c894874525363f4c2038f0b242614247d991d1257e032412e4407809e3f347c28f9502b239bc019805f057e0a6c04b882b0e6e20a4894839d04ea09e4182866912420cd4203430b9f0a05647378033057e017c14d8097104e451c2dc915f061324cc7d9429b84123f2212ec3350aa23acc7e893c324723f3a0acc06b028a0b9492c404f82b23acc12e8e6f1b9e01ac7c28143009e0b04364869f0de2249449191290e8a4a1c7d9850b01723e5489f92831ba909760ac8eb31f0a050c29f8fcf05821a7c0808e151c3200cc28193fd05362494491833522521d1412e827906160c2495c85511f6601dc8be41598202385470c8dd71cde017c2818135254a05626ebc2c10d921a7c0358dd71f6613a47e48dd91f2a00e44078f271e16059443a4dd99f923ecc2748f9505821b2401c880f1ba9375e0248f85028a01ac16086c90d3e142c05c8f951f9213fc40793e11bab3c2c1088f269b9f13fc7e44dbd89f23f226ddc53f1f9d35ce2808fc899ff13ec7e44c1d89de3f220a3c5510ab63efc0a38ede90ef20747e440698da601a452d887711a247cc6dd915e96df178472b8cae955f43bc9b54aa99e162a861028fc893cb0b3c73748c39f2a0b2c7ad8ddd1f9e137446e8fd105b20ccc934931d060a249449689e486673f2415d86eb09ba3e8c1998fb30a361b1c0a88a771ee223747e88f9505963d6c6ee8fcf263a249449190ef228e230c3a78f0b139e3c9a199c50f1f7e0ccc7b88a77858a3e52199c8dd0dce3f4419985551dbd29c653886c70e36252c4918f0b228e273c53ac74f1e4d29c634e82df05b23e547ad8f71053a207489b8f271e16296c4924a6f80e601dc72b4a638f360e341f3471d8c32185c7b7871d2679294631481810b45291eb219176948315c42a04a3d88a21f62009c013001e07ba0b0c161079a07e40e343cb87964f6a279c471083e0e2c1c680e309e528ce21b8b689457191c3cf87fb08f21fba511c0b10435285e1f78e96941f10dc45b88b920fe215483681fb04650a76032829c935f15ac4d74a0d8bce38b24fec64b1ce926de21989b693f310fca9749e58d32474a445c3f31115273e0228dec937f19248da49b98026469a4d9c44b1ced26b60148c1c935720047a146b38d6629d2392c725288d268e28791f8933f1174851431188720c424c2d52529010f3e3e483ce930318d4a58497d88ba529a0bbc03f02ed0a76162829c916718dc4594979889237aa4b8c4332bc9102e205947a92db18d4a56492788ca33fa436c2c910d91d9622795068c0316142d784d98a7e434202cc64700b21fe48cc44b58c8e46643f7446f896a1d9423784d90c4a180465a907525ee32a465c8c8f193210d44db47658c4a32d430087498b0a11443a0d0d10eee213439fc53f0b5d18063138be489b31894a308cb481fb114485d872b01fa52e49559412896b189465a87f50c4e1ddc9d18be4891f1fec979446f8c4a11bc65a447d88a2515c9a3447588b255d2237c62716e24d145f243e18b6e14fc11d43d188de200c1af438fa9f249a49c64375924e195a195c44f0e564c3201ec01d24820cac01e8a0684d72024222801d04d209ac1ba8e1b085d0dd600a93070d221a2c237873f08d2289455a8a5106ea)))) (q (q (ReplayFast.packedGroup 6 0x541403792c31f663e142ad802f91ba3f42003c6db04ce000470b80070b7200bc0188e6f00de541402291d71f924fc42388e5702ca08444e790e107b200ac310825905fe185c30c842f01a208e435c9141222500c60178fbf00023e8c70b8081006a13dc0188f2700ba00dc7ad8a9325563e5403a8fd303fa04cc3538033012500de0188f27005e3efc7ca80011f461aac27b80351cfe00ce92888288063001c2dc86db00f200c487e8fb280633e5436d94a1006200040178081098e1474019402f800e00bc2868fc91f66395c03c8f85227646f40848ede805f3f2401b8e6f00023e8c00385b9126e3ecc27286db234a3f3c1338e171cae01e4a508f95152600bc01882091eb63b7c9e18278806f001c2dc851923ae3f240168e5680673efc0008fa309ee32c2003c6691dbe00cc0038e6f1f2a1b6c017928929420acc7d98f2703fa00dc1648f5b009f282c7c2403780023e8c2728caf26262daa017c02f00a900ce0038e6f1f2a385c26e80331f66143403e92891f922a4c0188f5b0cd200047d191b91fa639bc1048fbf02663f5441591210f763f5c32885fc8067001c7378f950db6131c01982b727e252841598edf1e4e4efc0fe821b0bc22e140888b5e8067001c737806109ba00047d18e17006601d44a38a931fa23d6c36684cb155e2342019c02f1dbd00c670b82c91eb63e140289273285e0d241d790a8805f156c7e8834d1f09001e133806f008a4fc4003802d02ca273c28c8511005604547df8e491f65001e03793f10db65414238927d07ce001c28c85111f7e050c7d94007808a099c03786db2a0a0e2c01593f11c2e49d47ad8fc900023e8c90c811509e6015426384e10bc232bc6a2826f19d500060038fcd000239bc7c2815900fd005e1728f84800f05240038fb3002e3d6c01788d512521a7c26e86c70dd900be01780011cde052428a8fbf1f9213740038fb30d8e00c43a785531e4e3b7c4e781451f0900be00b8f5b000239bc0a485151f7e001c7d985531dbe013c7b882d91f09005e0a480011cde00c400b8fd30b5a1e0c1da92ab20ea02d40d44017829213740038fb30d8e3f2400b8f270e9e23544949154802f000473781490a2a3efc0038fb31c2e01b400b8f7105aa49b43708efe802f000473781490062059410880171fa61a6c03684dd000e3ecc53b8874802f16b44394007800239bc6e1850b012100060008fcd006e3c9c0038fb300f624ca003c03100023f340198f5b1f2a385c02980371e4e4a2c7b882c300be097c0b28fc9041209940b98e151c32127c27780951dbe01cc7f880171d66030c067802f000e174c51d92c71052209c2dc85bb10661d148e083c3078e0f140f9816304a216ac95385131f7e04d406e80df087a0bcc20d409580663d6c0008fcd0ab63f4436a8f8505c204aa01bc03100023f347e480331eb63e5410480811c2e06c410d80951f66245c7b88a9305ae01d401b8f84812b00c40008fcd00663d6c04081b104363f247ca82090d62014c2848933253e484c262801b1ee23f4c2c882c30ce60e4c8c49075034900ce0008fcd1f9202547d98509253e3dc494e8f2703fe00cc2039124806700047e680951f664a7c7b882bf0066025c12e8fbe812f00c40008fcd012a3ecc94f8f7100be0afc28492131fa600cc7e48501012e20a4894929b1f2902560008fcd012a0aec15f8f851ee244ec36d8edf025749c4095412185b63e1204ac1211ee200c40008fcd1f923e5404a8fd32426144c7df81438cd23922090c03100023f347e484ef00661ac40298e1728421b4c79381431f7e14ec28985390a5e3acc2628fcf0b561a9413b830d278621ac3c98e8703ea1d141e1812d025e4afc76f833504a204820a1c03300023f347e494211e4e154c76f807302850256354803327de0e7c16492b0800300047b880951f6605747df85531dbe01d413a415d8a76052425c80011ee20204018805304ea006c03c821b1232069a000c2c7029213740188f9502ba3e147ad826506160b8c75983210f063f4c34d829d1e4e3fc429d84dd010204cc14d800086171b240a484dd0062209c41687451252233c9118f271fa605943c1907511fd0b8e01784dd05a74fd47e4409580fa025213acf8504ea0b3e1678f9484eb02547d98fc904ea3e52166c55b1dbd09d601882091b8e3d6c35f82d324ce37f47598fcf005e241a04ac267029213740188e170a0e3f247df82751fa21b0c7c28a8b1eb60b34019924f125220b404a8edf1f2a082473f80071e4e09e67f88eb284eb09d415d894d1f0909d67ca81491f92099c26e80311c2e08247c28a8b069a3d6c87c869f00660f0c9608fd31c3e3f3c9e186f51d6624944949129105a09e473f83931e4e059495641498dd6024601892130f8500c67ca81491f6600c47e68fc9012239bc2828f851e160b3c13a8f5b02ba203c7588f710d860f0c7e8834d21f109d60188fcd1f92024473782cf02923ecc2828f851e16385c5458f71244e492a0a4cf0b1f92024473780311f9a14147ca82cf244e27fa048cfc901223d6c13a8fb300623f3436381491e160b8c7ca43099c923efa171c2cb101d09d67e480911eb63c2c0188fcd02923e54165880f0d822a5a102d1031ee105260248f8500623f3478584dd09da13fc7d98fbf00e214e40a889a31f9e02ec7e882bb1f2a1bbc89f40919f92) (ReplayFast.packedGroup 6 0x33e00a8b7a818b00545b040c3802a53c205dc0151579025e00a8aac812b00544954091802a243203fc01511f901d600a877080e700543b94069802a038a033c0151209018600a8534807f00540af402b802a00aa01ec735267d009e21987e080471e7ca264015802a00f200ec4491e39005613586910d161a0c34a802714d600740338015144a115c011401580ce18bc535801d002a1a44345826704d20dac5038061007e0d8439e802308b248ac4f54023938a189c21b862f2c8e12245cb8173117215942b3885514fe08d406991c700462a3a01fc9c5086e114c23c847709122ad445b88b9117e41fc4aa885511d600fc99d4067a71e0052030c01504ce09940a2904c80bf1144247405b9ec6420483440558eee563a027c43306490106214861b0fe100fe09186910d161a0c34a89eb28f2271455a906d004641bc89685c3151e05cc4e88a9a807705cc2d9403592aa41fc31f8035049100e6a468488806b4cbc929403188ee0e5a017c809088a0e62016c11f023a00ac65394f6802f1a6c9f040078f921f2c3ca4001800e3f340008fa31b7a005c73780011f4600d40168007123a3f32016c02d000e1bd47e640179f0a00b40008fa3000e3f3434e80171f7e00bc37884f512a6249401f80411d6643bc7858f5b064212bc3c18fd30b2e3f22017c0071f9a1b24361802f1ee1005e0168017000e3f340008fa302a2143c7e48a711f6500b67c280170002001c7e6802d1ee20b1c1998e6e805b005c0038fcd1f2a230c4f24017800e3f3400b8e6f059e00047d180171cde00d40038fcd123a00047d180071f9a1a748c686f31f66001c7e686c90409005e01880071f9a00e47d986c7002e3dc40008fa31f9200b416a8f5b1f2a207438d8f0b124a248c52d914714e900b67e48031000e3f3401c8fb30d8e00047d18b6f005a252c7854031800e3f340188f5b05963e52018c0391f66005c7b88f85114a011c48580308073005c1024037871605c2019c045005a00ac0b485de802f001c7e68a77002d00c60a88308802f00c47e780171eb637747c24031802e3d6c0038fcd0d9200047d1869d0de224948778dd31d6600c47d9803305be3e12019d47302963e12018c0011f46001c7e686c90d3a1bc449290ef1ba63acc4918745002e3d6c95f92871dbe3e1408382df02962bba00bc0071f9a0b0400b89250061005e0008fa30082001c00b8fcc806300045cd8fa2802f43bc463400780763c2c01b8f5b006600c473780071ee200047d18f95057a3f2400b85111f6600e40348f26802f00dc7ad80071ee23e5415e803b1e1600cc00b80311cde00b464e8f268077001c7b880371eb600cc0008fa31f2a0af443b40379f9200c4737801724b63ecc96282650066001c7b880011f4600dc78592ab00aa3f4c2dc85e10d4e165c8af806d02ca273c46880e321de00ea01bc0370daa3f440188e6f002e496c7d98047009e016c28c8aa50599013e01b86d51fa200c4737801724b63ecc01980011f4616640038f710da649947938f9500da05cc96286b3088e011c7e983bb0d4e0e1c1c28d87158616e402f81f30ab602ec0898ede806f013c01b80311cde005c92d8fb3258a099401980071ee200047d18f9500be16e42f0915f11a2234c877912100c23c2c9558165139e3f4c07186a70b2e00ee01d8eb280c316642fd405f9f2a00dc0188e6f0a323efc0038f7124b63ecc36992c50d66111c01980011f460154785803f0b32081c6e68f2700b63f4c2db83bb24020e1c1c281ef016201762b58b3480b73e541038fbf00023e8c2cc803f006617fc32887bb1fad01567ca80071ee200c4737801724b63ecc36992c50d66111c01980011f464aac7e985971b9a3c9c6e090e1241e50f201bc0311cde14647df925b1f6601ac7244033806239bc0008fa309ba3f2427091eb1f65005e01880171cdd00c67ca8033000e3dc40008fa3006a00c402a88cc806300c47ad80011f4600d47e491c31fa6016c3518fcf006e0ed491b8f0a80b700042598fa280ab20bc169403786463e12018c0011f4600cc01880071ee200047d18033006a0b4a019c00119fe3e8a018caaf1051001e09080011f46001c78580311cde00cc7ad8f8522763b7c02d8f9519fe0a02019cf85006600c4737913b28de3b7c0978eb2806700dc01980311cde00047d180071e1600fc36d8f8522763b7c02d8055105220ac89491211f2a01747ad8a0b09ba14347e48fb30b3259342ad8f272a123f4202ec2c91b6101560008fa319fe024a01bcf85000e3c2c0008fa3006239bc7df84f7006e3e544368f5b006600fc89d946f1dbe3acc02d80c5012620a48778833096603743388176806f19a40994033806239bc0038aa8806300047d180071e1600fc36d8e1724ea3d6c0188eb30cd23b7c06280331f7e04c47c288dd1fa200dc06f830d1f9e4d8c2888146806f1aac41b88351262232438588411f9e13749b140338a3246947e7830d1f0a00047d191e70d5e3e547e9839d0b3a09ea018c0011f46385c93a8f5b0d5601bc9f886db2a0a11c41e180071e16010c01b80312276251c1a981411572497490c80b71f6613740e58fc91e4e019c01940378a320532018cedf00de3efc018803723ba3eca01bcf2700c600047d18e1724ea3d6c35586db2a0a0f0c0038f0b098e137c7e480339cae2312018c0430db6)) (q (ReplayFast.packedGroup 6 0x2a4431286571332244216dd345029b05344d242cf822e4efa0a6c9c7096e0b6c16781b70376053428b8a9106a206dc4f681b1069a10749c7851125e5145e0d88a5d13b22924239834d84a611441a680ba8a23114442687fb130e1cac55b8a1908b655d4284c8bf09e723ac25fc56b0cb50c7e3ac90ba829b4d2c0d881b7063e18b40a6921d13d9053624f84a102020d340a6897b0ad616a432d434d80ee127c7d4431f8fea12fa16dc4b7059e0b6c4e3831f0fea0d3425fd49513d90d3618f82cf096e0d344e343518fea4e921a6c7f5093a4e2c1a693a314ba16b47ce434d893e128c31685cb11f221449c58173041a0ff40d0431f859e12dc4e3831f093e128c31685cb103e244c32d834d14ba4d2c2b5897a869b5184536431f896e0b3c4e382db063e017c19289de863f0b3c54884b70c5a127c25185cb138e23e44608ab708b64ecc97b8a4285b7127c251862d0b9623e443484bf05b626eca3089b485b7091c16d8a5d269604144bd42db848e0b6ca30832085b7041499a82da85b301cc11d40eb8c3203aa167c15d05b20d341a889c313ce13cc31b859102ba1274251849f08a20c7c8c78f1d091a43444c181730a7e02243eb87d9140a1fd43ac82cf11c6255447791b10b96172452681b10f0e11cc0e282532b2e4e4ca9f431f88a21234868853f0fb20c7c90944f3893a3e721a8c34d1c0a189431b87c90b2216e433c849d094619d43378677093e128433484f306a2238c2d0859f02fa07dc92387dd0ebe24f449d892f124a1c6428885bb09ba1bb428b850b0a123a3a28bce830a2e41522ddc49f0b76415c7418049266116ee2dd8e931d22456400793308b7701c4afc85e28a23127424f85112092410473e807122b1144624e86750cde127c26e86ed208239f428890468b571fdc243434d85b20d344e345a991ae157a27bc4a3093e309c8759202896f0574555434d956e1fecaf389ec864b46ec868938b035e48aa16cc15d0946128411084bf0c7206dc16c88f9103e21a41928249082e23843128ab1138629943ff934b05af09fc4c1415d8ce60b5c1a685a90ce216ac1a484a1096e2a144e5815d08863c744c5810525fe4b2c52b44b7896e19c42dd85aa896f0d342d48635069219cc2f4866a85af0d342d584f705ae4dcc55142d78b560d3425b867b0d0618e416b81c325ae295a16bc6350c5216ac24e84a3093e172c47888e505ae167a341d3730b5519ee2d58635069217a45429385135628d460d8a4a896f0d342d48349096e19ae9b68a84896f18d41a686710b5617a433d86710b5618d424f84a1214219ac25b467b93e616ee40b85bb100919ce27b8a9c8ce315948ba85aa8b771cb43c385ba8cd706c40808dc88cd3128c25087c90c6e22c231ac5ab28c22a422ddc4a3093e128431a855d11ea1722279c4a3093e13ca1a6c6690b5645d440689ed08ce15941a685ba8cd343fc2d54621a69625ea30dd08f0ab90b8e251849f09420d34082863d082e0b8a2ffd36f0bfb1554ad744f789ee29b42fdc64125d5174e4f6898708ce0d322ddd315130d16ae27b8a6c8b5313dc4068a6c86a3128c24f83508b4b25443fe93888b3b01fc01584c30b6116663c290ba89ef0f7c27b4597a2064c0c1f4455b8c7215160e190cf0932172a2a0c3330a6b170c929452f8eee41f2283c807257513de4c384f7053227b227bc349150211642b4834c87331f2425184a1073113d68cd85dd0f4646821a6c105069913ce14d92a889bf4a042d044cb809201c405c44c58e2e1d6451e44bf8c720b6424c9604896b1f2425184a10c6e22bc8d844b383a629e2257c43707fa47bc94c442982220d32203c0b121b50f861fb8a2c87b31e9c4ea43c7897e4f4a1e2c49d094618a40bd8eb92a850ed61c29452875f034c8e34399a60218ec4574351853623c42e5415d93e605744e5434d893e128431e911904950d2640385d8864b18fc2338e410bd60c92199c2210946128430a886904910c96431881f05b10c8e0598db883432a440d08a42863f127424f831e864356cc124845914e50c7e7ce8fa90a1639aa18dc4590cf219d44ac88611172494c12491d927d90c2e11084a309421854434885d049604c411a430981620862171d2d511bd0b6e4b9938f13690b66251849f036e172a16bc75911950b4e04483ff041d0b3e2d286030b510b36083810518b10b1e3718a968587031412d42bf8cb620fc9e842b788b61f24179843513210ace23882a106b210aca65429d8eee0f8451e426984d2181497d429b8942128c456428188e24e4213dc7772c7a16bc2a085870e4200fa13cd5ed2a4d03ae075923101a109de2348369239a4e4c150842b0f0e52241ac427583a24f1c1098113022e01fa135c22713c6188a134c4650ad641c2133c457172d099621a87e084bf052c17f80d084bb40fc15e8fee84a3039c11f4239884a430a102c11b06b500964018024805f1b5cb2191e6802b0054017402d802a00b2019c0150065075600a84b480b3005402c41af802a3fc20d3c01503a905de00a8f0282c700540d7415f802a3d120aec01522cd03ae00a80ea82b300543f6414d802a389a0a4c0150cf5051e00a8d56828700547034135802a37ba099c01512f104be00a8dc4825700545274123802a329a090c01518dd042600a839881c7005462040df802a2ea206ec0150ed5) (q (ReplayFast.packedGroup 6 0x1f043ac87790d5e28da18dc49901860c6c25b8631004a053431384a309424f543e4821f248e218470683d912ea1ae21ecc0c31c1a12cc24c84a3094212dc0a693d512b2189c01287c9043e18c4923878724a61f8c310846107b112ce06188090f8a1be400a4499a8c2030a18dc9a5096e053431384a3094200943e4821f0c62491c2fc8a81029a12dc313821f004a128c25093d512221f7c214885d25321f2431892470bea2a7452183991521030e25b8631004a053431384a309424f5448887c9043e491c214885d01860c6c4cb86c10fbe4a642fc8a61146229641ccc77f2b1d0c6e25b8631004a053431384a309424f543e4821f248e10a442e88b9086e116c243906f040e2692061c1f501860e644f684b7094612840a693d512b240dc31380250f92087c3189247086e150434d884906350e6625b8631004a053431384a309424f54488865910c225642ff89d88187053425b842910ba0e640e88499026e1934012814d096e189c10f80c2893312dc012814d0c4e128c25093d5122212644e08972893312dc012814d094612849ea88b90d110e6625b8631004a053431384a309424f544888659043e10a442e88b9073227042b3897312de25dc21b845b090e41bc25a83f502e625fc4b581d323f90e6652984b70c6200940a68627094612849ea89110cb2159c10f8399096a1264510937f14c112660a684b70c4e009410f84b508522174837817320c612cc10b40c387322882012c0250186217455b8429829a12dc313821f094612843e486310c29030e06194611522053488d87f525ea290a061c025085212dc3638a72804b030c2148a6d07a22a7401287870932186e70689ec893312dc31684a3093e1262012c4b7085229b41e88a9d0c5a030c3fa849f094238ac01289ed0e5a151486786510c35030e21487f514a63db425b814d094653d454e8a6d1486030ca3087591522179c476438d871a5042214c4b70fee10a422a8459156e294c75d89ec885312dc3fb8ab70d921fd43cf8429148616a63bc87c088531b243fa84b70fee1afc1af8479144e58b44f685a90ca210a2364c6c9096e1fdc54e8a91156e179c2d494f5148516a625b814d2236060442b88e70b511b2625b87f7156e1fd4361cdd1296e291c39080968d7f2adc1af841d091e2a42356c7a30f3200fa1e2c4b7029a17d41e246a582e62742061c4450ffe1f52020c7f10082107406186230e1e1f5a34ec7290fb1071e42481c681e311340788240815702acae880a10055174e2b991c682bb0ff435640918c92024412d414d82ba053455544998386433c24c85ce89af1e1c26b4517818a09620a6c9c7029a1a942e985168d2b1a542fa869c8d2b26742f78a888ba7053435285d30d291ae64ef85f313b9174e35c86bf0d8615ac2e946c78fee29b22e9c12d0ba51b0e9c590d127b24f140c280c92b5600aa360ca5d0bea265a35fd38f130d1ae655b86b902991ace3fd80bd0dbe1aca35cc7fb21a24d1c29f849d1f4a19449c48f9a8d6711443fd81088d5f127425186250b4d1aae0eb90d10d4f03a407c802a8d4b0534352934513491a962f785f908a221343bb90d10d4a563c54e46a58a7e4be453c46a3897215ccb1e8542878f078c0488073078d1a7e34f85f50bde2a541e88a888d3f26a44ce83d10d3b179c4d045178a2e269234dc00b0012128c250822108b222c419988b7038e0f3424346999546179c54a4695953a179c54845418946128411088af0a8103ae9c380f31be20614075454188ce1502345c97f0bce25ea310c9e10bce277a2feca610bce297226cc4d9278a06440c282da8637128c2508221115a0c6a28bc5f51521142632c84df8bfa1f9226cc9c92781068632482db04aa1a2c7d6414d829a2a7428484d9096e271c0d081af13da518411086310f92269454893f709be05f452141a18a12136425b89c708a2145c53681a11e3a15ac4c341a18fee18842c8865b123623040d0845b214a2692310c7f70cb605cc48888e5152216a624e84a30c4a168228bd38b138d14262848a6d0a2e136425b86310b52271a28bc9c709b212dc31886212ace145a310c9c709b2053425b85090c621a549a28a5d0c4206bc4ef4621938e12dc26c86210d23119c9da450989b212dc4e3938b0fee18c40b98193032a145c51b84330d22116c3fb85090911145e24e84a30a2d1a5624e84a327164d140b9851715111a469c7897a835f19247bb846d21a24e2c0d782568d17038404844d9938e053426c4683894612841108633248d16362c681dd0316486a26cc67109b119ee2c2877721ce2132335c17322c9136655b8a9d27464d1c26c866a8cef2a241e88a5c8ce720243fd8a728ce31fec55b466b8ed21ad424e849f017a05dc82046698ff638aa0a6c9c7271e0532075c23f083a0b6c1298fad039e03ac09042db822e044c015423d832a08f46f882da8a8b128c24f85448c6b533c48745bb88b25344aba42dba72e107c07494af024200ac20e94d904a50b5e23b80c504a505360a6815d05b61fd416b862d0fea4e8c3ac93451522128c24e86250b3e239448889870ad619522d4c7f5268e1274995938b21a205cc29f8dfb1bfe2a4426fc49d0946128431284de8a2f18942d088e522951446404827e85b7057416d8aaa86a33c4401a82a106f90d363fd827e85b70b6c316849d0946) (ReplayFast.packedGroup 6 0x30ec8ef8cf910760404082922b1905099e2cd8b3904ce362461d86710cde0c82338cc3b0536320a30dc7fb21ae38ac3f9861a8cdf1fecaca90d70c3638aa133cb390ad6166c6c48c3b086e189c133459b967215ac59c864d064a320c696940f0b35193622887fb27461fcc08487690c9919a63fd959502be5054326c0df0f3a5882310c7fb02bd0ba68d1800c803336a459c82e91b120064310854519f236b461d845b0c4e443a310cb390ad62ce41748d890032188486880d3092215145de8cf91b5a320caba88b7117a22fc83f883d11d656cc640813e8c432ce42b582e91b1200642288545177a33e46d6863108b60994aba8625116e22fc6d0895511d644043bb884d2c161f9432d87210bf20a746cc818d097216bc4fa86170b0e11dc062825b007e567c09186f91b8255b429040199b122ce4174801929ea2ef467c8c8302ba354200cd1bb08f6192c75d87fb0032435c71587f328ba186e3cb80de8127162404945fdab3e048a2d3c17d04190ba66d48b390ad641d495d872b0fea593caf98bbd1b5a30ec31382e88b3f1ca4391803e8a8336242a085458fee36b22a0cd2d04d236b227bd1911df9137e37287b289b710ec11a44bd8fee09a225bc049043912d63ac85a68967066410b44a383a239343d0939286c7116c1b144a1897a1522207c44d0ea50f6e1ed840e893f306460583f117c512768e493c8893318ec883449188b611646424429a8a2320a211d3011b450a7e9808dac800b001414f400d800a003220bc0051035103e00289008813001484843db800a20621ecc00509b50f5617d8122878b146c37191fe84cf34b4317826686c7115c697433388ba0f52190d3bb19f102ee08f80ba863711b4248430ba1d243048bc80e902460b5a184d4bd07b655141c842e98c62196448888551aa24f6c61d42698ad609a2171d4d127650b1e1fb945e85371d1c4de4247836a250a0fdc3cd106107561748f62838f4e2c0c290d127b20b5c07481208307116c21a90792601058622c814dab4e3c6a07ec3852995030e17c80fd06c6416a049c18d2679010683f802592aa137a004c42725b9001e25e93ca800b00240208a91000e0f144d28005224e024c3c38041004a12dc54e8a910bce13da049c669000901060a38004800f001c536400b8ff658b2002c00513d9001e30d8005830600142c280070012191c04993e500161f543b780c30fd61eb402040c382c605dc2ed400b8c8e002a049c6470b0a1f443eb87810017107421181d527be1fc2004c0c3156d001e0618670800b05340028009000e10dc0b04009800a11640b04007800a058425b800720da41fc45b830a800f00140498161030612dc319814d0c4e087c24e84a3093e12840d88007001208040058217043605cc1198853116237fc1638e028017030c3cf89a8801312dc3198025029a189c10f84a30942121c45b8df91161001e002809302c2060c2dc84b70c6600940a68627043e128c25080010012121c45b88b91162215400382328013030c33c800b001219d410083cd038e1e3a003c001030616e40038df882c3030c3394093896e00940a686271c121a0a003c0090cea0f340b08849000d001625b8025029a189c0028e1d0d050016012849f1f6a009424e8fa5096e18cc0a6862706360c242858005081210dc1998a6d0362086c061869f096d001625b8633029a189c10f831b0942128c30a88c10616053425b86270c661284251821f0636185442e823501a608cc184850b09ba009414d89110cb2159443481830b72001425b8633004a0534313821f06360a6c4888659030651541714005825a055425b8633004a002c00480050202092c1238e7108be07ec423809285c70b8c1e889728613053425b86270c661284251821f06361854460818325760c2421e830b0b72030c25b83210be619dc54a432181862a141e88a588617009482e4309896e284c2f98a1085c7030c171898a830700940c1830906421fec70e841707b2060c25b83090d2a18cc012814d0c4e087c25184a10c2a0a6c43488c112221964207845920da121c18581b10d16086405880af19660fec1fa8a4324c6294a207c4b703060c242078320882f060c25b83090642105c0a643d9830612dc18483210ff605341ec8417886e103e99a85fc87b305cc25b8633004a0534313821f0946128411988531c3a22c2190c0c30d3212da18dc0251c390c260c184b70c66030c012814d0c4e087c25184a128c20c6c30a829b10d22174488865907b229cc5518321086e1164b02906f0bda06c418589a902e62a14184898a87b31ddc0a684b70c4e1fec2478dd1083a10c411981730b6e16cc35b86170fde1fc438680968637030c55b80250ff638720c1c4b7018600940a686270d060f640c18591029a12dc31380250d0618cc32b890f11de030c33c84a30cea19bc24f8545184e1e444a2893b0eba384a0c1c14d096e189c0128683081e18cc32b891110aa08cc20b88e5121e23bc0618679094619d424f8429068215146138791128a210c49d818322360c6c54a4183829a12dc3138679093a002c00284a30cde060c3af859e8853030c01283d995460c6e3fd8e4a85c7053425b8627043e15ac17140c3804a128c25084b7029a4f544ac863108522174313831b02e608cc20487e30f0e576424c80c30f92087c45888e31012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30da412d023203a13ec73d452f8a5e4aea40ecbd5103a0b14a8b481d9eaa0af47b547ed84d234a20f8c1f11caa398c1038e6a8f971f2c62c461f8c3e1fb240dc5f51b2920667c68fb7041239a2407c0f7043508ae11591228a5f202429748058c6650ac4e94803970617cc5c047ff8dc61ef23f8c6e30a451fb663d842e8fd700ac07380d08f9709a464547af90be446a3d6c6270be63ba23cac38102f256d2043c17d0bea021c32a476b88b21daa3c9c5f502fa19543c8c3a51136246a297d1df0a5d1daea2d89d28ec734644e98c708ea717d46c147119b0617d45d546cf820a041c62945df8ef2177a364c51b0092148a2f1c6ad0f89177e1dd94332225158e22d845518d514be38f852f165a431c2b190750a5e2b842ef891112362154460906f22361abc0b987471bee2c7a2efd0750a5e158c570862f2c36196432b8b350bea446c0c0885310aa255445c86af2c9e455c59f8b231d2e4c044a483fb161a0a8457a4563962e14be364852f0d9e1c4431389c112222154aec81732b3114be367852f20ea178c317856b0ec6189c4e0890f122241fc879885522361d4c2ef81052b0e3614a428d5d0c8e06c42b147638c5e15ac6118bcf0c4a04140e089c10e365214615890f08be06c432390f30ac6304a2f1c52f0d9e1c44313843b1382244442a95d922364f6c11a8173174a034c2f14711a0ea14bc61446cf8a5e3502362c6cf0d891bd606f80588ac71ebc2b187108a5f15ac36490750dea14bc3b1862705362704488891b10aa2304837911b27b61abc0b9959916ba37dc6324763889e1d8c312944b186d1d8e3b18bd68a5f1bd483a876b0c4e14bc4e089111236215446093cf2bae41bc88d93db0d5e2e6406981730bc51e3e22a88388ed7192411490750ed61894227867b186d1dae37a89c11236230435793cf13591bd683a86f50ed60a6c630476b97961d8c31290c718111bd637a86271382244442a95d720de034c0b9800b13a21dac2f1c1d313a21cac95d90bb0d3a1ed48cd85e10432178ca63476b8c4e27044888855086e1f846a7954117251bd683a8c0e8ac7178439684c70ac51b2683a86c92c361bd45938b1315ba159c31786591222215488d90c716511bd6364920720ea1b2437a961b0c661964487907f20da246c460891110aa1dac21988448ed706c456c843720de4fb40b981f9042e2b1237ad0750d92586c3b58b17218e18bc32c891112362154460911b20de1abc5738747163e074c37a91da8ed7586c56c8ad30c5e196448d88c10d5e58723a9cc6d18ba446c5e746c9a18e15ac83a86c90c9e15e47e08fb70ff61dac9d495ef0ea61dc6313862518451d4e32c85df122217cc42a87528ed71dac3b887738c4e189461b47718c621964487907f0ee217cc3b18c7c8ee3116ca288c768ed7369c31285f30ec631e22efc1c118d9176e2ef85db03ae44ba030d3250f4601823afcd851a86446c61547539aee308488d8d3c89eb074c32484f48d9341d429792bb0ad6193c2bc8fb7001615ac327857904524f3c85d87530ed226fc1c886c900630be401846c98e863eec43d85f31b4e1cd4694452f8a5e074c364452f8b0a14bc364c44f0d911d5e56e911b162513f63ab84fd09c642da27ecfab09fa399a3abcf991f3e13c473247538f6a42ea34ec44f0eea1a723a8cb630bea31f23a7c6e30a351d1e5da8adf159605e458a47458222103239bd64916391c6e3198eee8e1f075c0e6870e83cf079c0ef802a8e1f039c86846e18f461b840af470b87de0dd237fd6150deb440c4a446f388b6243c48d915b118216aa284d07f12aa23ac28446f18c5e0dd2377c45b21491bb63188e3913811bae3698ba107de2e4a371c6f90dfe00fa370c7990f6a167a36fc5f90bea365a161c47705851b4e1fb83fd1a751b2699286c9109901862c280610d5a130626085ae8d9b133401f46c98e521c8c35646c7947a1ca439186ad0d8e00fa2cfc59f14791b1e2c587568d830fbc4d646af8866291207bc1d70d5d039e07380f68d7f01c43a846b99b4e17cc6cf46358c6618d432c46b787fa17d41ba46b38c9211dc12c825703ba0312357c1cd00551a7e267851c8d371e7c35985e080471cb4011469981ce41ca064c40f278a074c2f089bf00ee00ac06490728d2b18cc41289d28d170e8495d46899c1a00620b4c16900320e8499b92fd21d2429c9bb8ddb0d07111475f866fa716061487480152b6e1a9a1d0c809003105a6113938b00324fdca30959702d2588c87485370c4618ac29e844510124b2c3378b390742199c13f43a1a71605cc1d0467990124ce233bc01b001e06aa339c045127d0e866418bbd1aa235bc33983a08ceb2efc2fa8da28ce72ef42fa8da08ce315b46cc4087810e0b4a337ce0b0031151615094d488530414347401980322ce46c4854519061164214886120fe215445b8459100e17543f992bb1aa233e48d683ef1ade412c61d911b1b42166e6e894b70e4202522a2c2990031150622792f287b70ab48624321884a571204bc0972c41099e21a8b68803300646d440f781ee00aa00ccb3904ce09cc00c8d89187615ac31384370fc236b2139c5451b11006659c82671b5a362422d854119f255d419088b720fe00640e3842884e309c413983da8a83030c190432783261de4af9832704750c8659c854104cf2ce42cd82670ad6) (ReplayFast.packedGroup 6 0x22b6a7d8d54874734c467e82f307450c0610f88ac840b046c1b582a1139e0d541028301219924e61c295bc915b05e41c0830c90fb0fb488191da8a8f46249ac85468f7f02c42b981548f03020c3e1473ba4721efa32ec7172b81176ea6095c08b371fec36144d58ef20e1404a88ac8643255483f8a1f06d60c8469944c18fe6166a25ac7210cba1f4425684b488f3563c2ed43118f021302186c89510aa08cc11883a50752181c18683070621025e23c87fb0fe6025c084841f09aa037c3fc803e89ab1fec3b484d4812f1a1439d809687b304b415d80af06d60f6473c44c592721d72168c727025d07de6d7845119fa07dc3bc95f3070a03f438b83b91a6209b4131c2f3106e5094ae041f79b5e18fc22c8cfd086a35541fe89b72766441c43a8da9116e22e445e872d03621e9c83f8881112a21f4ad7810104c6568c8628cbb189a0a5416881f7127e13141d64263886a0ff41318d3090e317ac43840fd870a1de407e95bc8c1b18348b54a1387fa42cc4cb404d88a24d3402642638486098a27ac4f52789098ea46826286bb10ac1c4835c94231cd44594a0f822602bc0c38212941711cc15a4275815e09d2503c7351fc926464c88f1a940b0daca9e406986ce0be40344a0388b65732500c7cd1a6527fe090821a93c334c467e8d5513be35c2498c43713c100262158008871b1fec1c64069826e247c23b811b0392073c498806913e515160c3821c813b027401542878f421dec057836b06aa0a84ae882e70a8a0a0408a8287005527e696f9261043905de2f081770fad1d963fd876487471fec75d913d0746321a4f9c0af06d6054a39cc09d2735175e0d8821a87b30f64a054187830e065c015438da6ae1e8489e86170e761ce41c6803f0eea175c3e84263a7da121c22b8c5684c3098413188aa92eb25d486749eb88ae27aa4f6d4332bd527ae1fa848293cf116ca4d49e582e624fa4f1c87907f622049ad49678702259a479c8f3111d278688d83fb23dd277e22b83ef070228044c542b787de0e0415b49dda12a4cea4ecc3672179275660d8b62939f0dac71749cb87de2d1a4e4c0950f89236626488d8938f2d245d281811715271629286d90a39270e2f49548937b20049cc49bb978a2e7c4dace5f177926a63fa94fc92f30fcc4bc92988b9b17bc31884610f1a17343018e3a8f0b1e14ade49a5901227e24d1c467118926867d091c92001267e31389288b9b46c40dd85cc933b0bfc0154999895e34e24cbc3fd0866120a4c8d081131710d422b8482930f0ff4514498387ee4d4a4bfc85311de38da4bdc1b708ce250a4bcc17929fd25de2648d5a9143228485648c58f1a403a449c2f311250f564628e0e8513111c1148473070a4ccca1983b9297a0a241d8809507a925d6433895f273925ce3bf87c692df115c9d9433383760cca143c28701bd25ae223941692cb04446da46d38da6122a47ac2ff11e9254e42893b292a3337c41b8d0e928b10d42198cd0872f244442a894482470e142398229072e0bec22394bd024525369ed8c429297100424543bb885610841dd4945a0de05cc93143d587aa3caa49fc43304de570420c83a49277460435e81aa90e705f443945cd8f1a1732349c3690d2524de2228a0886cb0d94ae54935a8c23532499c3652611048e3bc82892866025409192929263046cac48136925b46c49808bfa92574f648c0938a9253119c1a0492588c60d02491c62506e9080622c82c683f310dc313863308b2080432b837503f20c62490c733090d247621a82c6922f2f143fb8baa921b1d6421c883e8b4f0fcc2d3490b83ca4e022d4c7870b51241e2c59410920b34043fb8ce6920347249d548ff965a23f63fb8b3e91f3116caba48f588e24572456c8ad2b7923c61b582a1016655e243bcc710fee322a100c43711e221dc9f688530402419a478d06f086e21dc10393ec91c310d45e348d78c66235a46fc9f11a9923761378f0e91af17d4a8a485b843e216c9d548d58e6a0a5c80648d388ca1f244f448d18e6a159c20248cf8e6a322a466c41f25b923265b285f918f1231e8128a1d1dcd23162128d329007200c2fc85f51a39206e32796390bf2206a3f5cbc50bea369a03ac07528fd07e60fc92328c3b18743f545ab88b616aa43bc627141d01963168876800b019400248c38ad6481a3cac43b0f290ec61d8951a8a8b11c42a248af8bce480a355c1cd0d55005e162801690db12e4520479b88c221b22b1c4590ac51a2e297868a871b1e6c1c644cb8a16132a456c4712409229623d899e813710f404d454b8c76152a122c3ef048921de312909890eb116485a44158bce1052368c63120b10016368800490e717bc9d0486d83762592435c43d223921a6313865484cf1894133485188ae116c22c8c5a9093115c22c8c58908f115c22d8b0e8e67115439948438bea58c2420c627086e0dd2419c3f7106520fe1f990ae90770ff42199106817b1fec05e483788ae55d241ad5431a1120ce21b90f08a6f05ec69f43dd886a4532135c3dd26010686324934721a24f6429b826b034120be3bb85ae809b0a4c028804d047520b698982b0848f17d412346e9899a1be43d186e890530abc414482b9ece577c7c641398cb620fc09c48298f620fa2036c58503be01b405c41df809201142d8406d80da01c498c403783be00da413cb530bea)) (q (ReplayFast.packedGroup 6 0x2292456cbf923622fb2452c26918852286313843713b6295243ec77f23aa4c443e387c107123e423d5c62d09122da445b85e712aa2cdc8d88b1e8cf723ac3c143038efe4212065c47f01962e445c3844b06061fd4559891686071c7ca7a8b7d03062f12065c2290cf611cc0658b17161a3aec1c2844b0ef2048c47e87d916061c5c21a8837284a5572065c67b01961fd43fb94fd25ea3562065c67b1d76032c68282d584d23562065c47308fe0e1422587790e3e57cca1e83b92b7a0de4393872101960c0c0668095226a0b54af147a98c4e28ca33dc67b162e112c3d487f5156623f23d4cb0d0e3e53d45818183167d19ee33d8d391a0a1ea43fb91f71ab11ea61fb848b116e222444e8269114a356233dd4fb089611fc114871f29ea1ea46868d3520d218c42e688bf003223ac32489f10cf634a23d4c7ab117e23ac23f87a90e0200623d4c2290c9219ec3d447aba0d220dc66e47a984d2369c3cdc62513811e0e2b58ed48e0315ac71f43558bea33d2140c9c1164905ae09b811b13e607240ac411988b22a1a053c2a108e21e843d5835527260a041f280df022a04640b587010056029c17642e785da0b9c38095d48deb08743c187c6834f069c1ec81588d7b11644984547a32e151a0e5c1cb0d790aae1c08297219e070cac9412f883e4882078cf051dea07fc72a40a99d163a242768e80813f02a404f802a81b7036c39590bb025e07d4af987770f36036c85d812f0dea113c07a872b13b235843bb87432be603c41558fc5040e3c1a3cdd3170351171e30b89848747003c0d2420d8b7e171c10642ab83ea06a41d18efd1a963032097c12f17820aac06d93172576202422780f50e562764426871f0f36119461f8d8d1aaa32ec4988da48f37345c6018d031926349c22d89308edf4aac148875d814a0872155c0db21761dd43b4844f01ea1cac4ec87db0e861c9401f92bb0f7602bc1b880fb05da0cac15582fb13fe036c1b8832b05f6113c07a872b13b2502238cc373266d1bd6b2780da854f4f1493b82da825f036c95d87fb1b5d00d63fc812e801341fc00480352b5e0a9c0808159235e00aa350c1c30f1a270a109c385278e07441678113030e084c05795708a93112ca73447988720bcc5084401883e497a1ecc38b03124c82033c1d90a92019c1f343d58c6e1e6c3c681bb11410e8e0d48c351df90c5e38b831681b70e8c06d8d8d0706036c1908d8c87470e8c6d780db1b1a11146aa880925ca4b2c9838cbb189a538c6b88d310e860fc450343a381b64cd46c64383888a1d9c3bc83d486432024972430d815e086a159c58520f907de0e19503219d01662c283110c8e016437a87a90ede11e20dec5732859055e059857302ad03f677d92df1e95036e67e83a3124e03f406d8c8708ee046c6b88daf086a06f49e081371b5206c40e781c90f1a05644f98cbb07ea25c44568a02837b4e3c61f82291ae236bc22d8bc107ee06f46aa844b29f620cc51688b71b4a25548d88da9037f192433d41bd9ae22f041fb938f060230fa06dc0fd1ae2249c6d78cfd271e30fc1598d5529f657cc72f87210e4e36a406d83f519761de4356952b0f861bec01f40db99fa249c07e8d7103ee2f049c78c3f1b5e0acc6aa94fb1cbe36a49048da50c5257cc225863f08b60e8c21a8aa721e221d499188b7036206fc0de80db01ae255492987870ef217841ec90ed06410ace110845b086a0fbc1c089671b52120c45c8855223636944e88173061907de6d7863f08b610d451c8f6329f641fc6aa88b7132d03f64938daf08b60e8c67e80fd123e4e3c5e08c3f040a273c45c8855110222548008da50eee24e46d28cbb080218ec67e84351aaa31340bc83a5127e0eb41c187170d4237443ae87f5127a441c497872f0e3103f61d189271b5e321c07e8c8703ee4e3c61f83a3124e36bc67e8d5510fa0fec65d836b054202bc9f488f1065e252417387011b3a36a4149805105661fd42608da5030217a478942b3815e0dac9f494cb0566107c39e8721136121f69c78c3f08b610d443e87f5098248a46d2487d8c7e11c422d9149220e21d445b88b90e5a06c496e803510aa1fe4531841f055e446c01f960b1b4907de64389271b5e0e8c67e81f701fa30fc6438bc108e236bc6aa817907fa088422d8435090612bc45b88b90c5241fc1868da52b663e841bf8777036236a4ac787a710f907de4938daf074607dc07ed4fb01f907de5e089271b5e116c67e84351aaa0ff42418bc107fa11448b28173124e36bc1d18cfd116e22e483f8881112a56cc7d081b11b5207dc3d387f5272628749a349e18e2e24fa180c455086a120c18088b8924f025c1d1c3a3124e4e3c61f821f1b5e1f246988cfd030653ec4f04927874635c467e8d3108ae10d450c938f187e287c5e0898b11720c044934a1f99fa34c41d18d71143e321c32582291432115c21a91272376072451088b7090a1fd4512ce2b21ae1e5ca1a859b2a1928866b88d3111122274452c7fb1149287e4c88a1987de249ea7a8d54874733f469882f3086a28646438473074636bc4938bc1271e30fc10f8daf0c761cd43e482f308ae10d44e788b712aa22243f3833f0f0e0a54455837f07c9287638b893f1975249e39a87c908e6115c9c793c703a230fc080821f256e249c1bf92da943333f469883a3007a36ba4e7c9972aea) (q (ReplayFast.packedGroup 6 0x49a405793e70362391c225848f241244544d987f518b2341c22c906d20fe22dc2ab8c048337032c004819b18b253ec68c82a71a5a1de422587d90e4e1c840ec42a7854e30141898d28872f05cc4f7431388b222bc1cb831283b354ac35687c3007e1bec36c81d90bc206c4836907f116e3434602914907ea3252189c5e70632070c686419ba14e00220c7c71f0012032c18980a1833653e49c6877f24d2427c10b80a12412063c4d981f28627032c62c831329f61b9a189c0cb18b2002418987f52ad10c4e6948cc50c4a0de40c986330ef2228c11d957f24c628f413680d30e2e14fc189887f110e220447588b90cae3434809845f22b655d468d46e79a32301414d8b0c808318cc02042a78c4e18945ff41d983b21ec41f486e70bc104ce21a892280133414a7094fb170e032c0048c591a3207e46024009819653d4099844922ca062c957819d25ea57cc62c8d290c4a17d4319871f2c62195c4878d0d070a280469a8467001104ce224907525ee463c11f8379026657cc390853d0a7e3df4401896b2a56133c3a740cb81960a9c7068d188eab46c43c6895b103e152a36ec8f7279119de32582290db90a9e06582a71c1a3502184c75507210bf6114944f05fa0c222edd1810cee547a153c5db054d1f7eb1a89f08ebb2d4c9de8b7c8cf70404048456185e618bc083856b2316158444786050cf50a9e0658835114226946c887df0fea0a9c9e6875d114a1c7c4978d891b0626144ad881f0a961e346b149998bce360a4c2d1b11ac51f7e15387df0e861cd4a7d8d891b06179c832454b8c4e087c2be85e7082a152c2e449838bce4ef241ac0cb106a22844d288a491e7462c5fb48a5803a30a2450c0cb29f626946c88269165921f62f38b4c906b53ec0658835134a2eaa41ac627134a36442328735193617d42f785f91b1235ec1cc8d8290670a541a14785a3622e52250c08b0ada04fa144c5ef02f7179c5db41238bde179c5dc40cb82f63414065817b05121e1409184a1237648ac0898121014a303c0c8821c8dbb1fec512412382f60a243c291bb036248ac080912708ae1fd486b8e2b1aa21cb436e87870eca472c6678dd12316048c6a644a182f60a243c2912708ae18bc6a8859b094235323c2c17b2c7e032c14480eb02f6303c0bd843708ae122445b8955260235621f0c173028a0852144c28908f6115c0bd832507c21fd45598431181e2e44313835f028e3aec6a88d4d133217bc4c143e185120c940bd8c0f02f60a240058457028e0f845c68b8f0c5e12862f387a887c3115c0a38ebb1a9a0f8469c4289851205ec065938f181d0a260bd963f02f6356421b84570e6a22945c8417b82f6032c1448785106611ec32584a090670a9c3ae88350e3e24bc6948d2d2c8a243c4aa8d35236234323efc92f088e21f2144c0cb02f60a243c2c01d18090a260bd883305121e143fa844b15651e160a38784851320d4144878592d622844888855170e550c69442898efe53ec3ef8289070a08a422595b12c16498c3c2943d07721c849968095241e2a4c3e147df91e641bc0b9941d130a22845c387df0bf2347a4c2d619086e246c4608487170e0fdc686496b92d617bc2fa8d2492d72e0c2f38b84906705ec00593cf106620d63fb8d34906723cc837817312d6228448d88c1170e0c0c419883492d723cc83781730606200c49cd5f30e4e1c84a9587790d5a23f637187c291e7215445c8b87106634322a6c54d13f522863138e9e8ebb11cc1c293c703a20ad41678a0e82f705ec2edc44b1141128691591bb2a4a044c0c382138eba048208bc573022e0b6c0ac84a083b7076c912417b81961c7c0bd94fb214e084c62182130ef2112c22b87d91a021c5c179883713de22e40b988810bb5108e21a955e867f26b48d88c3a8427112c10990a708462fdc153892f08ae10d417993010e6a256c4ae89ad187630dc40f888d0f1a0cfc50144238c4e115c153892f030633d467c873511f905eea7d88f302f64e3c621417b886e189c22b8d01178a20dc4f78939116e22fc0b9817b12aa23ac3ef89d1084523ce479938f127b060c5fb48f3886e060c479493993de05ec6d343c98efe063e2c4818f0b650cfe71b83c9067d24be9c694f9213e02bc93442a7854e065c15381d3014a085247ec5e7193523ce5be84570e6a2292211c45708461dfca0e862f1b3617e45b448a58c4e18c464d910713f6081cb0844bdaa8a379a193c3791f0d0b56b0d87a916d210d456a427d99ea30dc1da8da6832b1e348d892e31c6d048e4798e368197065416a80cb0e3e2c12065c0cb032a0b5458b83270ef2048c4b5961b04fa10dc570427d91fa115c3458b23167e1e348d88e3b12c2179c4608b3513d6066c13e8af485ab065416a871f1a090b5638f84bd2c9e35620cac195161a06540658b17214e2b843bc844b08ae2c0c17982d511431fec55942d5886e087c47e8b3f2aea27bc3e488b702e64ffc45541958196065416a8d04876b189c3fb845b221d0b568538c0508fe0b5400c8cc529f64f2442a89110c4e443c457845b1a52051c69a42d58c4e002c1da8cc51a6a58643fb910e832b032c45281950fee0b5460783251ab10b5606588a5135e333a0cac47f11420b5400c8ccf181e20dc9c588bf032a23ac4578d4c85ab002c16a48a5a9f62292493c2f310d52296a7a88a1214e) (ReplayFast.packedGroup 6 0x1bec12c82eb0c2e0ec42da8539040507be22581bf0efe0f0423b8229079210bc06282d7068e55b47a041e3802656c4225877f0726016cb05872109aa06fc0f783c916a211dc2258229085e0bfc247877f0782442c16b802b1b820a8c0f1873c83df112cb0595b108ee0e1c1ae811f018a07bc26181a311c106fe11481be8507445c1b040178efa005a06fd1b1173d005e00b80df21ad078e15286fb05d9077627590548027004c97a4091823611dcaad81e303ba02440cec1590e8901d6215842100e902e632b8631178901d6add947c802708a41c9805b002642ac1c281e1019e0e142258b510bbe4732009d4f5002500762b58af4802f1df43b687b5088d004e1c9805b08ee004c22595f30e4e005c08d8137003a0dac1ae85de802f0e4c02d80132be61c9c39087790896005c03c80750df60b84a8c803e80f30b7c14183b9077a1acc1c38dc105ad01d600980170726016c2258477045201d4129811d023e0d2c1a290831b0101d61c9805b2be61de403a819d21a226e41d0956d0a7e14f428f88c31f6e364c492407580260e4c02d95f30e4e1c843bc844b08ee177c2158389070e00fc152874f018a0d848b487c2802f0e4c02d95f30e4e1c843bc844b002e1ee437d873d007e0a8c1c48075019e27b488540178726016caf98779089611dc114807905061acc1d082ef04a6047408f8d8101720d4c26e82891e463e3c7e38fc3002e3da2177d50b1b820e1c88540798e4e112c23b82ef05da094c1ae8079019e177a009c39300b61cdc09b801d06524dfc00991130ef257cc44883bc8e6f1c7c1c9805b08ee1cdc3b3837c8e6f0e4c02d847708961c7caf98a010e421c9c2158389007e1cdc36d86d506b11cde1c9805b0ef211dcaf9871f08962804393835d023e0e1c06287b308561c841c4803f22221cda3d9d5e12a011cde327839300b6458c3bc95850f6615e44618e4327063e3439b8b268f67520caf946e58ef2112c50087c308560e248b487b30dca0d82497c6f911b61b6c1b04785921e244448d8955110223043c2892f2b82104caba492f96ee46c45bf47858f0a2eb2492c5e70bda2eba141c2832a01248eac188f7085650ca480c7870a9523de4ce958280df01bc05b48e1aa4616d2381c43d0c4e08ca37ec6fd0e0600fa443c8c31f6d111e06f944c85df047c08e847704520bbc22382ec8e9f0a94841444786a60a0c6c04329823611dc114836705f2111c50d80f528ce0ca23a2c2ff235d19ae2c295ac8b1b2cfc62193bb1a01067623b858d033a0314acf809083b320240ec405ba9c2016a301cc690b9a322a19fcb951cbe2eb2133c70505dd016e38f805a8417159c6bd405b900618b40c780cb089653d413387790cd6118c02d89170c060e1493183b902e609b410585e7176e0cfcad889ef0e2e098c5a2420b84162d4a301c91708c62d4c19f8437091222dc83f90cf173d0cfe48b874e8417245c3d48baa80b7118c3bc844b0c5a17bc0db8e4129f61f6418c886320fe219c97a86030c4e021440f890f12be126c2e5865b0f0e016c1c29263140205cc10584eb129e30ba02dc62d0b720cfc615805b183d19ae3bc844b0c5a21dc5b185ef0cd61f641c292f50e421c9c50080950e8a45b401f86fb22711d1643b854918e2115c3a2466b8c5a17bc48084570f522f642e68bcc84cf200c0c782670cd645fc4438bb708c653ec457891b11822eacaba8b7c910f19ac0c7826729ea53ec40189250c4a45fc443466b831e099c23194f529f6200c33588a525ee2382452c6250bce2292470cb991cbe2ee2335c18f04ce118ca7a94fb100618b44928e4125ee189483f8867116e257c335805b2aea335a335c9851b09099ea7a94fb0ef257cc38b844b1006063c06592f704ce0e141dc826d18e2098c62742678196063c13388f706f219ac47042678c5a099a470c5ef11c2240401483f719b641a2480cc630b9a31ca47bc18f019618b447b826784ce179c5ae48f7819616e40f685ef1e7223860dd8028914b0c640e1802884cf2d6c5ab8b5d08ae099a450d34b02d10766060837303b1223e0f48c42906b15ac34a48058c663c6c2b3942a90075384181426b8c62159c135456188ca1cd42b042d588c618cc16a42478c4a091a3d8c56d10091d3e0f48bac8e8b2da43d488e08a93189c3128bd2860753ec0c780cb06063624641822108ae112c3bc871f29ea1f643ea8cf91b5a0bcc21a88370f9222dc45c88ab11020dfc2a44449986e17cc617440d916e02c483f904304310c0e065818f0e9e1ec4224952b08961de438f94f50fb21c9c390803f0d5a10343a2830324121f0c44386f90be607a46cf430388ae54ac41a839706051d1649e8c428893032c0c7874f0f625564224952b031e1de4a7a87d90e4e1c843568803106a221c3128744910f07a46d3483591fa206a401c4490ef21f6439387210d5a54ac01f86ab0f861b642f047b18e9e1c7ca7a8c4f0306322a3a7cc7129ea16660f48d90881b10343138744881b3c6c088907f081a22dc3128837186e16645fb46e78ace31da1fac56b15d5066e21a8a9e831f3414004c0cb0012063c0cd43838f1a595a0cdd52d03350c4e2f9856d0ca90a9e319856b2771066e0cd81d986420e0a0cdcc5903362c3416686271a6a331448095ae83374fdc602418faaae002638f818f0012032c0cd938d29f2)))) (q (q (ReplayFast.packedGroup 6 0xa0e0b083531ab9066e1c980171006066c2f38013050626cc67a42838726005c401819b0bda004ca7a828329be335472f8cee850716e41a3833e83370e4c00b896500110286a708393002e200c31680cb0012004c05082830c4e18940cd8bf085070e4c00b88030b72538400980cb01420b542f382ef0ef2112c00481f506f23e1c7ba8f830ff619b44a088a90fb20a0c1e1838508060aec500428385be308c1418c1685bf118c1c3843d0f560b7a177c2ef16020a6c5f842d5a9c20e4c00b88030c5a0024b04865707322444931885505aa05cc57e95f515b90e66231862d2c12195c18c891b0386230458d883715f50e2641b94250845066e312877103362b7a1c3c49d28890d7605793e686ab243c83f8d63219e36220b5d41d1185005e009816b002e0282141d0cf20fe22dc141435388be397c0e183e31b0905ae00990a702d5065e353824082d7005c0cb8c4f29ea065c0b58bf6868f179c72f8cd6867f33dc2f38cfa85df33842f38ce282d7004c0b581972b86339c6808cdd086e116419f40ed81da41ba0cbc017032e2f5c00b819705de0d1c1a9835506b331f42f38c8286ab24e463b43538be631f21a3c013002e05aca7a8563054d0bbe0cb80172b8631c2153c62f0f51065ea7a8197054e30dc009816b086a18cc62189ad0de6397c74a8c3b12721122153c19729ea004c0b582a71ad60d1c6d342a7802605ac15385e70be60bbc1a3835282d7112c0b5926286a735bc49c8d66868f116421a833f808222dc24440418c66189c379865908b20102177c6b9127236b2153c627086a46520cbc2a7186e0a9ca7a86251852310c83d8467032e2b82153c2a729c2360a16fd4e116510a9ea7a82ef0bce17cc15382df20f6362449c8d7a85df1de43138633277a195c487891120fe2154afa81732216498c1dd842505be41ec6c88d6308ce38ecad990e51f7a433c3c381b106d643b42f08d8885bf538459642c783823402141c5632ae909f631793bc84bf1dcc32b41978ad618d20c3c1c310e905ae1c2953b030e08b447a40178026005c09b81cf02d6004c00b8137039e072448f84ab08ee4f0408d844b0ef24bd4af995bd124610ac372892f1b7e0a0a023c137039e07247608619123e046c23b80a5015e048412f88f6802f0b1c23b8013008e128c00b922b023a047c0c383bd0776065c96287c30f8e1e743f490b106b20b7c1be41978026011c0cb922a83c30df4ac140178eda005a0cbc11d023e1512023c013214e1de400982c7008e53a40cb8477298638a428b419780261de4163804708961f640cb801903c2076c2f685e704fa2cc20f0c0b50e0a086c3c09482808f112c3bc87d903c2004c23b8b5106fa0e1c1ae811d023e03140c383bd008e087213ec2c70026065c00c85e704fa360a0cbc64903a649dc161819724fe0ef2170cf3d2056170c81742c788ee4c6a151c367048f0be419540138e3e004a107cc9b1c764fcca55831883df048c33a418baafa083a099cbd915da4eac62840b988aa1bc2009d4fb0ef2112c1c9805b29ea53840f087d90e42135409981ef25ee004c05c818b136a00a20c5c24708b22efc4528bb8817318cc327925703164bdc1c9805b2a5600fc5d5802916fa2f145db84350c4a070437980b90cb22b3cb1c8565022a027c26687f08027004c5b141ef826607841c9805b08961de43ec872109aa53d40098b6303de26ea123c33f174d07be1c9805b002653d4a7081e108961de43ec872109aa04cc5b186332a562eac0f7839916fa2d4c5e28bb1086a189c2b386590de62e7a0f7cb9f0d5a18cc3278b7d178a2edc21a86f31d2a23f4b1c413383c20e4c02d844b0ef21f6439084d529c253d40f792f724ae05cc0998633048e116401481b5058e0fdc822843506a9091e0148d8308be06d4299413380264bdc638856300520fdc6458c4f0ea231f4318813283df07841c9805b08961de43ec872109aa5384a7a81ef048e0a8c1708d891cbe3642170cd5f1826267c6b242d19872397c60b424783de07841c9805b08961de43ec872109aa53841518c291ac6091c31383992c620a962fc8d7a854718cc0fc8459135a24745fb42478ee2358c4218d8283df07841c9805b08961de43ec872109aa53d400981ef0c06320a0f7c62f03c20e4c02d844b0ef21f6439084d529c253d40098c7117ae31a42b183f7108217e43a8839918ed045617f81150a5a039406841e38ae63dba0f0c67d0cfe0b420edc64f0af2221a0d1d1511531067622f8246802753ec00940798dba21a2009c71f002501d6225848e802701e41c9805b0956004a01accf31221004e1c9805b00261dfc03c81e3033a0dac0f7811b08ee068c03a892f03b6236c8d2803483b712e42d7963d0b8d068e3bf87c70dca56c20cec19d0986068c2da86171d81067608d838503b607840ce802a83df19ac048407980264bdc00994610896582c1c9805b2b621c8426a81e306fa1dfc1e08477045201e410181ef054610ac1c48387007e031415286fb04b20bac30b83b10b650a8e1c9805b0896004cb0595b10e421354a30837d0efe01e40df80190c5a0f0438b848f07920ee416b826d05c255b43c2865b0cb217b431394831695080e2b28db9118507be0099461089606fc00c85ef0726016c3bf80792b621c84b0583c108ee08a40f7842b07120e1c01f80c5054a) (ReplayFast.packedGroup 6 0x1d5c06fc25703620bba055c0a1167222bc48d88c11222215405580cb2236064a055c0a1167222bc48d88c11222215400e80090156446c58b40ab95b21abc1c68ada803b02ac00e80df277633d206fc01d01422cd2055cc37003b028431280ab003a037c88d8855122222bc34492ed13822cb206fc1710c62032c23b829f04da0a0c0e893c701be1e1c1318631115e43ac2a5429f80124bb458993bb19950a0e0048283053e4eec666429f8c6200242f393bd0eaa3322141c353167109b600480191626260c665426387424b420b8c00902e22154488862504c64bb44e08b2e84c700240b88855122222bc344401d8156028400e80cb2236215448881810c4a270442389ee803b02ac31280a104da074413186310506446c0c0885310aa3a5c4aa891107f640dc32c878727260072131c625001205c41318855117224444e0847f115e006400f890b15ed09b6136845b05060a560c089ee8507116c312800906ba443c667428188b618c43e48437043e18944f784890b2a22dc45889550a9909b6312800902e2215445c891104c61abc140426380122c649dd8cd082e3446c58c916119a102ae0b880ab0142098c706838f1855098e7068adc83272b5441b8ad682e302ac0c980cb08661894050862f0bca05c20c9c45708b6301a0b8cae315aa060c56b40ab8142401c3448625200e18bc0508477068e195c48d88c1121e25540b893c703a202ac7068add185615ac20a8787067d037e34083e881572fdc00480a101be18bc32b891b118223e400f93c7023a07445f380ab0435037e06f8bea82e3189400488ad02e24c6c16a417181be1abc47c8c1e81bf30441a18264814302848dd9127039212ac33b40a181be02840adc4730569028605080df02b6383410f80cb04da05c46c2829f1a2505c69e0845303a64f14065828302e20fbc1314171a78210940e993c50c4e3a5c0b9817103260852141c21f1a5633dc6b689df13de0f846fa426d8196087c1368d851a260b44670426d843e09b46d18d6919e20adc692426d9b4e0924131ccd703063422124d1b120ee1aba0adc0a1186d037e0508009200e011c09b811b123e18bc0d881cf0392037c16f80090c4e18bc0ac81550aca1964487891b12aa230412484370fc2056c6a742499b0a09246ae415b8d5e009c6b640df981230e460b8c3307021e348b883d707de0fc414a8c2317c20db417340a181be028470680cb2236215445c885312aa056c14181d3278a4f3c06586af12a218c499d8787137e086c0c9c0a505b5056e065911b10aa244445788b90876189431786570be60a0c1b1848702b60fec0e8830d043602c4657415b8d5e342c41b8cd88143383406f80a104c630946008c3d03062fca050c0df001222bc48789111236255442a88c104da16e4050892d0ebe20dc60340df8c4a011c08d862f0326037c1b6838502b6446c2b293b681bf064c09b81c9039e06c4803891f0236011c3178625001205643df815513e6159432c80df122257ec42a845b08aa446c69d419380120e1c09b81c9039e401c48f811b008e1894317800902b205544f98565032619621c7cbef21122ff21c4c3ef14050e16236822900120e14065419b92aa066a1c3c46d04520e16023813702360db40e781c902a61a5c10e435d80122c5a1a9c62d16321d5458843478bce4c6c00c43438ad62b62131d3cf04c50cfe531939307d20f9c4a382af083e1fe401f877529c90ad69e381d1061a086c15a80a507160b6a177c4d71c6d0b7e023813702360db40e781c902b2054a14fc29f13990b466bf84791ab90a0e317821f01960a0c9e393cf03a211cc0808d191b221f2423287350fca25644ad895d103e223467382f32b220d0c1bf8d891b060a5448083ec850718bc065821f1a320a0c9e084531b221cd416887e48507364468c821f05060b464ac8ce711a6358a14fcce111a63572141c985053d09b69e381011852310c22d819b12ba2234602873511e5098e61480cb2c32310c0cd8961118210cc360848483374c0460240df8c5e066c06f890f0ca6229cb0040df92aa23bc06f4249a36236220cdc0091a8632ac6b28d7d19d20e040c0843904de0fc43c888a6832730a4487891b12aa230405084351886116c2428193093d06562fc85ed174d064e8d889ac81bf36248d88977141902864568bf280eb255406f401797f22fb40e1819480130284312862700ea0e4c00b80cb0012004ca70819b17ae064c11d88a3268a034c136838918d9066e5e39345189502861c980171006066c00994e1014201d42dc80cb00120d64a7c95b104da1c5c1318c7083370e4ca7080a100ea005c401862d0196002432b891b118220dc63840a180ea0e4c00b80cb189d01d600990a70726005c401801329c2028403a86270c4a53d40cd824913661dca0cdcbf117f226cc72f8bec80eb0e4c00b88030012004c4b285e7050601d44d98c3680eb0a0c1c9801710060024a70819b12ca179c050824900ea30da124c393002e002423188030c5a004c168838f06ba06c4124907f10ce22dc4af883705ab261461542838726005c401800929c2066c4b285e7002653d414189b324c605ccafa8855117220dc6c14283833610f41c9801710060024a7089650bce0bcc05084630442004c3168283071e478c1ae837f03620924430907f102a22dc3e488371b21)) (q (ReplayFast.packedGroup 6 0x322a01cc4630222159c38d4025804a00e400e8d83001230a46388d410f5e3462012c039004a360a101d07f12aa14d4ad9402580721dc400e8c2918e218cc0048d412236214c42a907f1222025c32c8d9108ce00920c3d11b1a81043602087c9086e189c22c8633044220dc4f388b713de08d483f895504c205fc0ba80d720da092c3f185c3021a0ba48f64041886e1abc02088b6826b0fbc0c34039826a00e41018255049e33d212ac1350072080c127825502c2025c6944255826a00e4101824f1b4e189c22c863308ea22dc28488be849f116414a42038012333c1018009049e35342f38d5102c228ac0c7424f8012353410184370c4e002410a8d58840710dc31384590c660c6432b81b112222154843403997ee04d410182750866116404b80391809080e1018c36847b223c6024203826a078431986250cb2116423a88b720fe2554101824a846f0fec4f24203ab42310a0f0c45912362304aba4135803a002409a8c61039631f488d85f310aa22e462781e10d5e007c6248c6911e231da09ac01d040604d210ac2810fc1080e00e81cb0a9218bc32b891110aa446c63e41e1906e316206ec0dd1221072e00e8bd6832741fc4aa85fe828710cc8ca413580123182095cbcf223631b206ec8552236312c1328c7e81a3034c26d4057a236360a015c77b08e2072c0154049a5c2015a00ec049002206f400e4049826a047c00e811d00fe00440958143009216dc06880dd289904ae08f801d023a04aa09ad22b0021034606e90088143188c296859c8023007400880a100c31a24114864903a616142ee91b700c214ac2e8404387e23e5a008c01d047a383406880430142004459193bb19b903467068043135a004623981d1014200743278011056a0de43bb80d08087383402140cd816a1c1417590f90a41010e00e8777003a02840f08379032650740b984b92c7a010c065843b04f6189c31680cd01a21074229884d026a461c2a1856503334edc11941938c9e15e44618f7a826b0de43a180cb04aa185c2d985af02e612e429c853f13de064ca358b0681a316e4327948f04ae094c30b91870b5e54cc25c853911863c8479b90230b824082066c0a1008607841bc8f870e86032c00e827b078616e4004864f0242080c296861729d6033420e842708a6093c42680d1026a14fc2db8173042227bc0cc88c30326209468840cd8a5a08a412c94a3019a453ca9942038c9e16bc8c484b90af2230c8138bc32029078600e827b078616e414f8215003a16e41e1827b053e11dc02186270c5a02840e781c90242031417f874504b207840698617040616cc2d781730a7e213421893b7046d010e0508043180a2b84621908917ed066625c87770b5e161c30b963d0452073c09093cb026a461c12780cd2a664a5421787cf0dc61f1a09ac259083a109c426853d235d010e23b931b05050046008800f0332130c09a812b0af2010c90b4283803a1ddc14142b585ae062410b4283803a0f0c2dc827b05060a7e14f82d7031216242d9429f88ee07246e080c50b66185c12c4283803a09ec141821585ae062410a4283803a09ec23b80a104ea0f0c00481cf0392048406282ff0e8a078412c82030c2e16bc8c484b90a763d447c683ef073e30842f6905e84f7066426185b684eb0024607426d88ae1ea20dec7fb21ae513c3868dd0814302848dd922b02260484052847b0c965494095801c82b7247c0ad40eb880e03aa0d3c21f07de37e44ef40a1803a0024050909d278e0b3c0e882750c32044c0d383d90a8e00ac03f80a52a71028600e806b019651843bb8171014203ac4fa8d6f1b1218bc21983ef220e36b2075c58509e9028600e806b0e86032c075862d0142064c0de86050c4e307c60a93010e6a159c46c41bd9aea359c2f6826a8327064c67381bd0bda30846be821f08f106f617984391b221cd472288b2832710cc22e862d0712064c2f68d9e83271ea462140a1803a01ac686801d00d603ac05086271809028600e806b019603ac68c80a10492331a0b8c777016206f425c8573138a1c9c13d40a1ac320fbc05085ed180a4c8c12480d30d46348a050d619087218b41ba406b9d8204dc08a8617039e07242ce401d803a0c94050817100d61fb46d340a1803a05c4065806b01422cdc584930112c223044ac88810e6a11943e48b0121a2034c7068b290e860de421183dd1c660e54ac84171838e0072055c735161901ae00e80ab01424e2c86881850d4e05c40b493c500d6436a0b8c6310bce15f40b88193271605cc86881c70c4a38341bc856b0ca6244447285a30eb228f429e90228327383459641718bce071c06586310c4a116c2198b688157028400e80ab278a4f048039545083a08fcad586a6815702ac7068d90815700244a281690bce18bc31281c7132634d2050c0eb003b02ac00e826d1c1a338200ec01d001605c4065843301560284344862d03262c045f88cc10c4e115c2f2426d814202ac0c9cb3501bf4eec61b40ab803a002c00e847b0c96028405581930d1218b4457890f122223bc42a911b01be09b20c9c0ab1c1a30a2055c0ab014211fc00c862d0bce22bc48888550326446c9de82638012333a0c9c0a108fe0064457891b118200740b880cb08661abc52a8ebb17f505c630d801c8157007423d864b0142002459c88af121e244447788550156) (q (ReplayFast.packedGroup 6 0x335200bcbdb17da2fa400b83f1052e2fcc4168ffe8087337c0218c9081bb007406e40df9a9e09bc65b401d803a08d4004804d001a2024341401d803a037c00e82351669007600e8235001a002406641db9012111400a87f30fae1c8437c85e2819b033440484452636282475f846b016a4364382906b0dea0bac5dd82b8819b2024222804d21a24d3c9a38a091d7e11ac29f80cc838318940c08034803b08d400e81db0be60a0400696510c4a0a0c63b81c10d710a0e2f98b328503003400e823503b617cc2f38b3305020f4463b824d0d710a06616867118ea18cc9dc41db846a076a132d33100a6087212ac39115e508d611a8241a696003211ac23504aa090400642579ad632d413783f11e9a0a2c93092d32a390906004844510120c84a718f5d04de32d211ac2350be6090412b8255001a0024222931b10120c84978845329c620b413280b114463dcc0d88be504eb18ccb14911a84cb3d741378cb08483007463e825704aa08d42f9800d088a0074004824110120c8497894e3056209940588f7318910996ae78c4684af09540068445046a0074004880906422824a7181f32b9e32ca12ac23504aa00341208009088a202419092f10562063c69c9637193109560068321001a007400484451012282497894e303e632cc7cb8f5d057a0b245ce424f8c16294201ac633006a195a120d1cf12925854058910283e7418c0588bbb043605940f94235801a20247e54189857609bc1be8fdc828710e41378142829b18c40c440ed86fa0d6a006c0ed046a00340a6801d012e1fec1bc81270d9e3bb2006c241046a053400693451b0609346c84241803a05346384235829a03b4596414d829a4d14006414d803a053411a8241049e002412a907f116e41742198cce84ab00740a6823504825334127c79b1895090611a814d003a243c83f94cd189d08d60a680ed160508b683f88b70d5d05360a682350b7608b211ac00d08a2053422c80ed012e1fec1bc81092aea1e7445b907f20da06c434d82e1003108b6006934501da2cd4076814d0c4a116421a9575108a22dc0c98b3e8313116c1ba414d803a00340a681888397107c1204189a68a31f20a6c01d01da0fd4004800d086a18943f08c61029a1aac34d8c8a829b114431284350c5e006432c8b971222246c20988811182122c0a6806502e60e749b3414d8eb20e7c32e8a3c82870fc4a494133883a36aa076d38f001902768d7809d02a9039623384631a35037600e8c4e814f11642ab40a18ace31f42e98c7680931964487891120fe2154076906c8083214c42a81932c0500360068041014230a4020c041001a0124053829b16060a6c0b080971619029e00e8c4f27762baa024c0490395010600680411852028667393bb1659010600e800d0142029c14d8041167e0a6c319862701ba214c487906f2bae19640b980d30aca471c90340dd83262a0a053c627003a0fd43178659122221540998265189d02865eb804997ee16ec5704041803a0104024829b08b2002459a8295162d0126313800907ea318431780dd0cb1010657081cb17ee15ac21a8773108900e61c0908b219d009623288d0801b00340538041004a03946148d190092189c6c4810d014200e46bd410d8b323462072c00d014e18cc02080e50c4e195c06bc90f20fe016678d8d18801b029c3198041004a03940068ce70c4e04540248d89046a35ec2b38659122221543528702809317b40b88d7a801b00340728627014e18cc32b891110aa010401280091a82136caec80d302e601641aa81150f420a1c01580a50986012413d400d81ca029c02080250b22189c319865712222154487907f001235045348ce71b22136caec817f02ea119c64d8e3b2b6656bc06b8063001a15649ea85c50e96160a072c0411851029e00e8c71008300940a1814d0082029c2cd8d00814f07a46624041804a029c0a1814d031200242cd822d021a010411a84b90ae603942968542808308b4020410d9a5a35440868dac808305840c78d2d1a6a1bfc0208d0c845b17b40b881e19b3e07a46904189980a05845fb40a1816215cc25c851d0b0a191cacc8235099e062411680a0829b050c0538025029a07840048ccf022a166c680824f008233e466e82350dfd07860a68143014e00942cd817104aa04540f082571b32367c02086ff1acd09661cb89d084af159c5414255822a0784127c11502e217b431384591b3e01043bb8d6704f600ac3c390372be2467c98289590a9e16f49ea41e18c4e18cc00481e10cb2093c6a882350ace351a127c5ed02e2351a0a6cbf70286002460781e1022a18cc0538025049e30ec11a8c2f08ea159c45c8659112a0532127c5ed049d08d605884b90ae6566428e84cf00fd05363bb827b02e210d408a858513a21bfc188817300fe26b4149873907020fbc9ba846e8287029c012801d029a2f5c42489ef02e6050c4e88c82829b029c012801d001231845eb81431906189c02c8c8b02e2274437f8173142e31a20a1c5ed0469029e053825508b2050c3138c05029a2fda0a1c14304ab029c00e8bd710920a9a053c025014e050c3138bf703c2196c2b3824f82e230ba0a1c6330cae050c00481e1199d029e01280a7003a08d60b88c76814f159c00e80a70c4e2f5a053c65b1236230400e800918c2313c357801f18d23124132836b014e) (ReplayFast.packedGroup 6 0x76449a845303e635646308d390d42351a0d3c7f5072638340d3843b28c20aac163828705e6095c88d82b9183621643ac8ca3110a1f4c13790f6858f31246278c6918fa09bc1c083f104c50ade99a8056850f33741418c8e834f30146078be5135a0a0c5eb405780ae016c9c787f5034e1fdc1438627042a34d448b963f08ae12ba10ac05b042a3aec89e872d056e063c63092bb05910ade4248627056e2e1cb138c58856f189c95d82b728464cfc5be42b7909212bc5b142158d8608540658e2b21ae1e7414f82b90eb2472c3e8429f8c4e2edc6b582478bde091a143c05b180a310c6078b5308ae10cc1fe8997023222dc5eb889d29fa38ac4d687871205069e02b805b271e18b43fa8bab1a8230a468c85ef27b6087c31395310876508c95d885310b2215c42e82470aca31c4673888511ce358c17989a91b221fcc3e484651156069c6c187771ba21c84105809524861ffa0d3c43b043e05e42be81c10b4218543ac839b095a149c3e883170a85015e02b87f7050e34d40d3829e854f15f42f387f51836070cb1f85a90935069e9c787f718861fd488a85412c7e241426081a71ae90a7e14380570fee4e3c6218d351b4e0a7c43b8f1b10c22154a7d911b2c7d0a7e6d3857d0bce310c313862d0b72032c1c9911b03020ae442b88550eb2239c48885a10caa12b42b285671b3e02c49e58bbb1c9d0a1e9c787f5053e527c89e87a129ea1cb4a5b82870eb20a9c15b82cf058e063c15c8d28859f44f431086d51d790b1e16382b905934cfc66742c7a67e33d215cc5e7076d0ade2dc8c7d06b20edc63042a78fea30145eb92bb267e2fda14fc59b00ae4e3c3fa829f054e085615592bb04290aae62c8d0d031e306c694421590921dcc97a82ab1e3621844318855103e0adc69c8ccf1a9a070c99f85e7042a250a15bd11b009e35aa155c437109231a463e8c6107de48a2153c7f5135a2f5c97a804f181d0a7e0658e2b23761d943c381b1053e0aac6948d6b034e33d214fc9711359061e313862d0b721fd46c180490afa446c13a83b70302215c42a81b10eb2239c48886550aca1fcc25a87d5012a107cb074057830e358c68c938f18521fd414f8c711e362184260805704250a7e0c3815b1ac5061e9c78c29043e34643fa845d053e31c486781c310c2218c40f81871b221f243c68e371b0644542a08d4113d2339a0c3c86110aa166c97a81871b050a7e9c78c291a32032c14f82a6855725fc88d42a79b22087c3fa873508f24e7448289590a82015e42a8056853f16e48dd81c90ced0a2e1f383e9083e0aa408442878e761f42141c3f108c60aaa140c9c70a6e09b60bc817d1845091e0dd8978842b15445064213a9f635020a3c01d003e032c5c883290011007e00f864b045216e404b81470ff6513c86b868d0a564f7c4fe858e803f4e3c7068393003a08545d68b55003e17b409182131765007e316801d0c1e246c46086af174209b400f8b89040a2dca10ac3930b72007410a85ed0bce091cab08ba304271ddc109424788b600745a9801d176e2ec43bb8397283908f60c18b7c842b00745d5845b0c5a00743d48b5284271a8c25c941d01de4af42d741e188f22df20a9c1111dc90486a308b5c821b00745d540fb96c600760068719003903d64678c58819b360c3d68d40803b0034151801c8093360c2f38d88803b012400e800d2c9e0432050cd5907f632f2024c00d2c9e0122033c5671a41012600682a3003a012422c80cd086e27bc24481730819012600e8049003a159c0f040498c66033431380488067431c006401d801a019c1b3801d18e20034b2780cd086e003407a86270c5e2144afd8c8b13de1ea410a817301410076033800d003a0e4c07a836706e2033422787650e5642ec019815b2c321a743b789ef066205cc17d8213042d02be69493011b4d019e03382470019019e033964f0019019e0578c71015e18bc00680f5019a189c21b885118b2233c6458feb1936441c3f2895910aa019c8378153060605cc2f380a080cf189c62c88cf19163fac2b280fb0e861c9407a83ef07f60cac0b8872b217631a4624842b084e0d64197806681f71b9c7f540af801a00741c980f506561cac85d82fb065a1a743b780af01f6048418642258e6a34620a9c01d18c104860908db6821f1564087810b1162105c2e2874b044902be0a9832d015e029414840cd801a4c5c0668bd7001a593c151823c84d71894189426388760f4a120c459090508d62f7897a838318a4a9a40e588b20392018c229006105be3cc8906829307d4009405b8726016a08bc3931005044e0b7830881bb18943c940878c4a021a034c6fd029100ce0068765001a1cac07a92bb21761ddc31787b502b601a40198d831b12358c3aa8d908067074c9e290db0c9256ac1868217022600ca066c0cd001a113c395884d0ee50336006872b01ea113c4ec92bb109a1fec0348449180a30bc1358c4280d302c483187bf0436059408b401d80d2032a006c00d28c2007467a801781ba189400e800d002e594406682c7160503361208016808710ec0e04017803a189406e8263001a002498d846b002e033411a80430d2a15b4676404397d2010c65f423595aa2bfc021c43b0be6070200bc00d263611ac2299335088a282440483210086005c21d911b038209d44298f970be606c48ad821b0162))))) (q (q (q (ReplayFast.packedGroup 6 0x2424328833b04b9024603187f5260e1114048839325761fcc1469461269606a40528c9517ca087c313843b092a114c07095d91dfa3bdc6f18853072a22ac1798c8e81c305e40c08b6c814b018c49b87f5260e1114034809107264aec3f9828d002a12540ed846d013b1e8c15887c5209a1b642f091a9235502460319461088a0e4c03487f501824c6c70692cb260e0dcc213845313f20ac404880150fae076c3d187c50db217840d881cd03ae056404e904d04ca263c6248be504ea32b204ec0a502a2051404e40bd9ece19447b44091a7b24344070814b101d01fe21c826f07fe0eb2034c063007611143fa92e501824b2c0ec8cb906e6538c67c8d5104de3d341f88d6e80c7018c05e806900d753ecb1f406980d6018c05e8069122e0ff43fa92bb120a10cc3fb818703c24f6c42a88b9131634d403f824110ed01fe9ed8857112e189c1c9864908ee046c6f2825b1aea06c43ca89790eb20acc3f5406b8c5e018c05e8069122e0ff43fa92bb120a10cc3fb8187034211449d1916510ee4bcc084875902e611646d387eb0f4640a446b81b11aea264469a8471055e0fb41bf8a1280d31fd405e80630fee061c9c7806903c221dc0358da713a201fc0b98d3510be41ba035c4590c6609d40d8806b1b3e05bc342872102121f4420f841d0eb2506c9068d7480d3061c05e80630fee13649e081d301d60784229830d04ad018e10980bd0fea018c95d89050fe6245c1c981870c5e01a4614862702f24f6c429907f1b22024443b8f6300b256cc6b1847103621e9c9c98001051a32a43ee83ff04de536c7ab8ef706fe1a1c0d483ed13123742048c187017a018c48b80691852189c9ed8853043e1fd495d89050c9203340488477023603bc6f2825b1ac606c41fc8979195217e41b581571af5042e6be80551b09033644489550c5e10e46c88d190f92119439a82f30fce22ac3c3837f0702358c6f281e508e6040441983ec80d302f43fa8063257624143f98917030e068422893a3268e459443b92f302121c840b98d830c4a17d446b8d63019a1da43178d9108ce01a4072c1b1105101a6814894307fe082c03485e2819b1d0c0728d911a32016439a82f3100a04444328d7b111a20cc3744063817a4e3c61481870fea056c43b81c900c601fe08a87f30eee374497989d102e209ec390807f01ee1ab498f85e1251a1ef2031c0bd02b621dc6c8846714d24e3c61481c90c5e189c1c981870fea360c0d38181223606c4429885710aa41fc4aa90f311ce2444125810b00c61eb432a80cd0ae605bc3fc84b5039e1cb4308857f0fce1b142ae416f8fe61ab42f084cd021200fc20f816e839f0e0488d885711ce214c4aa81810ff212d4396859303f61f9a031c0632236214c4aa81b10f9218bc313821f0fea4aec48287f30416153c2aa88b10fce15fc2c087870bc21334084841f083a05bca0d803f1ac61c241c0878b079a09c413141c9843e1fd495d89051b22346402c886110aa234c88d8d630982360a0adc0bd271e30a4317818707261fd49bf815b2782074c9e280eb0e86358c20e830d26e204240e486e90ca203320e4c7431b22346446a8ca8817b061c3fa835f083a1e7c05e81090daa1f120d3cc7104ea360a0bbc35f084a05bc20e879f017a05dc3ba87d4830f00ec139818729ea35420c3c03b04e61fd40c392bb19f2025c696938f0b3630ec6d0911b10a6215483f88b91e36262c64183ef29fa35ba0c3c03b1b1101ae2b387ac80af2fd4aec404787020fc4418403b8fea015c98381a700ae4e3c3fa81e10076004c48b8047257617bc9ed817903e6241442c8857110a021444b806b1ba24bcc38b841f030e1fdc1fe89871aea24fc0d891cd1979061e3fa81a700d64bcc210841d007637443908777271e07840098047122e4f6c429907f03e61fcc02b8d911ac63e8404a8c712486046c01f8205125e1ef2035d38f034e078401d8013008e245c9ed8857112e2164442885320fe1fd495d890503e605e42f7805700d61fdcb0283fd1b4e35d443b83b70eb208143e889e1197901ae9c7803b002606a40d381e1008e245c9ed885320fe1fd495d89050c5a17bca9881f302f2189c10f80571b22360c6b187c91f4215f463888b10236149c10285471952153c1378ec4807700ec03541378b7236440248d831ac6119c1c1406b834e53ec023d63f042500ee9c781a703c2015c3fa80470eee01ac43b8171098200ec3fb8d75245e1e1ca5b403b8c4e36446bd8d6308ce17b486781c30f1a218424d88550af600ecaec4047a71e069c0f0843b0726015c316804710ee04dc3fb84591b4e09d4153911b036235d4429885520fe22e41258101140a028424141379b22360c2338c1b030e358a023c393271e069c0f080570c5a247c08d8047026e073c0e4815902aa27cc3df8565019a1fdc39982579b4e24c465e40cd819a35ea0f0cc430fee30a20d3c09700af0adc0d3805b00ae4e3c3fa81e1031e032c60782472b022e446ac893518c2268466742479722356449a8c611a72119446241e180ae11143fa92cb00ae518422282b7034e4e3c3fa824703c217bc14f8337076d07869c781a7056e091c10f80570fea2e7c5c38bc5176e275471e81e0848f310c4d68b5307aa30da0f9c627048d069e3fa805725a20adc3fa805725ca4e3c2dc80c106e6069c065931b28c2) (ReplayFast.packedGroup 6 0x1fd41be813103c24d1c0e3804d27161c5c868817301a604dc3e487f719523464137887911060bcc2328e2110fe358c455837f141504de91e8cbc826301a402f806508721fd406c93c910b2215c42a8885112e22e407e87f7195209bc43c830f0e2e10646e8808f03020eac3ac87d081fb10e46c88cbd04de506404e40a18db60fa2046c7f5011a11449d193470d6a02840a587f700be01943fa92f300761c8408486fb01fa04dc098414b80be019405087f5011a00ec6c8934727461ad4228872102121bec07e8029009e04c62f1801881fb1bec4e440a180be01943fa808d268e1c5c1c98305009a00ec1be80a101df1fdc91e8ca88143364465e8459281e278a047c06500be360c3fb8da6811b01a4319805f00ca07849e4885310aa41fc45c8911011e09ac0c0808d01de1fdcad980a11af503be6c88d9f20da028605a85d6811b0c14032805f072600ec1be808d0fee32a413780fc811f01a402f806503c24f24429907f13a6215445c87f5011e02843fb95af2b6634646c1810103624bcc8e2841d0842086c17282dd06ad02864e98d911a6a369c83692f300c606c420f91cd1ae9023e02f806503c201a49e488551172216444280d907261fd404687f71b0632a46e8871710f102366c880a108b246b2034c06500be00ec47f406582b601944d38e0b189e01a4a308065134e33d446b807f926e3372034c1cf00cb1fd40ad93a30eb208bca30844501de017c0328e0b037a204c49b8069087226b43a88c7d191631641c083f308ba18940be87c9112501a60ad8065126e08bc03484450fea06f4409815b268e017c390807f27461ad411794611b4e0234694406580fe03bc22287f500ca204c5c3815b292a4d1c9d186b5045e017c3908bc516c60236a32935503410196077815b1c162d8c02f80ef178a119c00a8b7104de0734312807f0726056c182804d0fea4d1c38b93a30eb2518401d808f047605cc339806502d2076c40d8bb10ada1ec40468943170e39cc0d8882907e22e7a032c6250bce15f403285a311c623a483f88852b5e04c443c408f88ce052a03fc07f030e03bc0bb803b02b61fd4a4a8aeb28c2056446b801516461e94aaa407f81de05dca30815902fa18943fa815b27461d6401d807f07fe226445a884f2b8e2ce404781db1665056e3fa81a722e605c45fb81d928c21fd40d3917302e233d42fa84450faa1d640ad93db057223b442a8cf90c1624440ed826b19d905c622287f503b21f5c38b946102b6069c40981f30bea05c402f8c430ac230120b8d46102b611143fa81a7102607643eb871703e61f543ac80d92792249c15c885902e220f425041f3986e249c69441d9888a1fd40d3881301de45cc0ad8b5316fa2e1c49387170fad069e0ad9461037a073c0d389a719ea17d40ec82d3191d0766312884b10aa57645fb41cf81de1fd495d8b7c839b51840778bb682df11140b741c983022eda0dec305088a00ec3fa8ebe834f05e40be8c3682b7518422280ef072600ec3fa815915c2586c3a381770bea4f6c4d3801510ae056c3ea889711ce1d6415c807f0b462ce430587a3030e54c486c88c2830f00ec57a417780762b3a0b7c393060a09bca718ef681df0e4c01d87f502de570c0bb8e0d01de11143fa89a70fae1fcc3908187180a2f5c4e98865111a2fdc0d0c10308ca10e417984b106fe0e044d6833d08d20254ab1418780be310a0bbce0d28c2111401d87f5134e00543eb87f30e421f543ac817719ea0ae467c86ad2aaa1f141bb93130db2124c2f08453036209d41634177888a1fd43ea87590fae1c5ca3080ef124e4f2442b885511ce244469482b902e209ac2f9824e82e334840ed8d2c81df00ec1c987f501de05be9a780c1268e4f6423592fd14fa05b6337837681df017c01d84450fea3834077846b092e2bac570946102b2446c429907f002a1f5c3ea875905722ce40ed87a30f8a4d8c36c89490bc206c413a95b308be2c920adc03b160503be01d8ae101de269c58140ef926e03ba0acc03b166903be22287f50faa1d6401d801528c203bc59a82b916721e8caaa40ef8076017c70681270e8611143fa87d50eb20c1457594610726193c1bb94e301de2ce40ed882d0af2230c7a888c704de3252077c2b901dd055eac394cd1ac9054661582b91b09018e1f7806280f318b403c414b81a60dba0a2d3ab223633da05ec3390179045e2f6878280bf025c01d87f5022e017c99a81158fea4aec166803b024e0de4766405f80be00ec3fa811680bf00ec575803b00be1fd495d8b0d1e3641fc45b845708662c0c241933f07de1cb489e8b2280bf4cd408a803b0fea017c08bd0d7289e1c4c715879d239606f4b16864b045219dc3e8816d0979017e3b1907f121e1fd408b805f1b0618943c180490bea05dc3558baa822f34643fa8c29135e4aec6734115a66a00ec59640798bce01e2077cb09163e0a0c57840eb960209bc5784039844200e2070c5ef0c5a54c205ec38108be07da058c7590571029621983fd0ed5027621983fb09050246583811115c9018e219959c8077018c3fa92e5007501a646b89ac8077018c3fa80c100c601a4052809100761fd41b9836d022e032c64c8445002a076ca71836d126e0272052c09100d2018c01d87f501820dcc1b68117105a063c64c89f9209a20740588151028a1fcc41580bd1cb6)) (q (ReplayFast.packedGroup 6 0x2d6431880f517924f6c42a88b91222254c4f88c5328c2315207ac0670016016c62d86310076017c00e8b59031e4d2c629843307fa441c00580f480b7019c01d805f003a016c630813101f6045c2328067001600ec07a89fb12b207ac5eb413180be00ec00e805b00ce318407d81170c62019c01d805f02624d2c63841318e6a20ea07dc05f00ce00ec07d411780ce035e0058c8a80cf05840a9818f0c6600ec0b880670c4e04c2033c06702a63012033c05f02a605840b880d7031e18cc01d800b2696045c0bb8079030e10cc4a983fd117e441c475800b007621ec2fc80670cb5061e9a58d1882ef4d2c0c7803b0016345421983fd13ea441a08bc18f007626dc68c40d781ae189469440d7980a119c69486332696063c01d89f1022e035a0b8c1530076017c00e8b8682c303bc0a9c03b03d200ec02f801d00b6054c0a5816102db002c6ac416190be4f6a0a9c15302b7002c6214153807607a40a941178866045a0a9c05f269600ec00e805b0016054c0ac407981e615cc03c4159801636420a9c14b1ab200ec231863308660ff40a9414b8076007409dc00b178904de0c7800b0076301c1e58b88826301049ed411780761ada052c00b0c4e189461c405f801600ec02f87cb15d6017e02f803b00131c7c004405f8076045c02f80a502621a2c0068cc5170e04dc0c7815d027504de02f803b022e02941268d28826304c4694818f007604dc3138c0501fa2e1c4db813ba8c2346209bc46700760d040198b86826300ec12640a581de017e08b803b04d2045c0058d5900be189c3128c431b4e03f45e280a528c2364200bc00b0076369c3f580170bce1a2a08bc117161903f601d80fc822f00ec0f480cc821b1d6440487d481df002c69a40cd80162cfa04bc03b135a31a4591829b1ac5016622c803b1e29002e04b800b0076032c066801d00b601646304091803a2e4202cc03b019a007402d80590016063cb278161199d016600593350076016400e805b1a8101663fd800b01964cd401d809080170164077810d0076189c41c845703f20f2c04b8c59001634b202cc097021a03bc01d83cb266a01640058d8880b3043407793db10a641fc99a805881df043407783fd00761fec7cb40efa66a03bc614406188f61fec75d844f0cd238ac3cb8060821b03bc01d8117003a04341c987fb012e04c45a98bbd06be107424781a903923c32098c03b003a03bc5a987fb042902460938090821b4cd401d810d022f025c066d33500761fec06640efa71e03ba08ac625007622bc2be85e72125042645f88eb0e0103f6882800c81df4cd401d87fb0c9a033202cc05918e1039601d810c81233b84367809081c300ec83a800c819b593c19340b190aa47d204fc0d301f203a433d813a811f00ec4f88d8280f3078c2968078811b1d5c5944079ab3212e4049809f0d3e01ca035c03b0012303c9dd8cce80d31a2c00640618c960bf202fc8350077017c01d87f525ea018402f8c61012e032a030c05f00c200ee035803b00be084a030d4f5048600ec04b811500c100eea70803b1c1a017c630403b8fea4aec01d40658bea119c312819d046a250c01480e502d100ee03087f5007611ac9a7806900ca214c83f805f286e3562034c03b08d61fd49a7806100be0f442b58c0f126a333c03c8d508077017c0c78069011a4cd403089d320fe243c319824300be00ec49a826b126e351c12381db02d10236034804d00761fd40b680c080d3018402f818f13a6218442a806580be303c9e48cce80c3017c01d8b1680bf019402f806123be2412030c05f00ca018448b84390fea01a4058845127464bcc3ac808f0c4a05f42fa808d019a246c3c140cd87fa230444d9343132d0236032805f00c2245c3fa80b108a24bcc04785f50c4a01a43c18061011a02c402f80650fea1144979808f01c201a49d180ef122e17d40be86250eb210e44878911112a23942d18613019a242c41f8d6281df1d64032805f122e09cc2b5887281c3017c03287f508a204249798917072621dc46b892b1ac60aa43d283e8816301a402f806500c2245c21c87f503c2189c0bc93db10ae225c05884af07fa104c208886b24920ea2058c06500be018448b81e1072602c40d49491011d02c6032805f1b2218c4030891703c200ec03487770ad60384a9880190bf2563c6bd408d80be019403087f50fe6245c182839300760a34046845125e6023c2fa80b119521fdc65e40b1860a0622046c393060a017c03287f500c21fcc146803b06fa245c03481e127b6036442c8855110a22e407780fc80c3017c032808d10ee0c1401d87f500d201840f09347038e0de4868853d0ad63dea030c13100d2017c032808d10ee10e431393c910ae215444b8911026e1f243fb86310162358c1c0846110b60bcc68c80651ac60e0431380690fea0184047818104d635eca6b875918be017c03280690c4e0184047826b1af61fd438287c50e9a1fcc0a587212566178c26f406180d2019401d87f50eee0184a6b81171af5052e23b806900ca00ec3fa8dd10fa2023c3ac826b057235ec00c80b5256643d41a58266816304c402f8065011a02c443b413780d24f2442a88b90262017c032808d10ee36440318d7501630744239805f00ca1fd43f984c10516023c04a87a70e4209cc05887d08263017c032808d10ee10e418283930076) (q (ReplayFast.packedGroup 6 0x65a00ac087002605240fa804d0bde228440d80150f46133449585e0809b021c221934b002211ac03a8013029207d401d804d035e487c860816903564604445921d04560d149848028809b02bc0268011010e11ac03a8631002600ec63e817d13e2244c04282d30d263122057c04d00ea00ec348404d809a023ea30808680cb566451f958e809b021c70580872696193c05785791186023c83a808708864d2c00981490022013440480651ea2204c0754065810e4d2c03a80130022019400a40af810e004c03a934b011e02bc0ed88a0815f00ec49486251669023e043934b15d5021e0578087018e023a06ac1bf02d1031e0968075002600ec3a480ef02d1023e04380af025a047c345816900261d4c00980e100ea339c21c8631011e244c04289150ad6004423b803b14d2358c6c1846107e60e042d38625193638ec06e81b1037206cc398872f0f12556c13881010a520bd406a80c6823f021c03a8013007603be4458028810f02bc096808701de03e63a4816881eb16143a040ef810e03a4057402d88e20a8401683e501f2067c0e540e988a2004c2f790d1109a14f42b58fb6810f02bc0968013029207d400880e9010e05a4076cde5023e079432787a727c6476c4df93ad0b161a9c11d9133298e150c39387210d9a15e2043c0e9015e004c00880750c6200ec2b58d83082a021c3c38ca927b200b2074c0af002607d4096801108e201d40a493d92716565c4958173071603a40b487a7127503a600891cd18e217bc318803b08ce06dc494902907fe11ba070c01318e2358c46b8d82815f4e3c5964075826205642b5803b101211f202dc4430615004e0a880e1027603d400880af025a005c07484510eee2134009860102d1004e01d801308b6016c03a88b681d30044057812d002e03d409d845b01c2004c01d805b22ae03a202dd57500b61222074c01108a2054442687212c161ddc04a9243007e0abc88080af025a005c07a813b08b611fc318803b116e25543f2872d053a063407680ef21a205a407486a703ce13442f040ed805a031407640ef81ea03bc0708b6282a30384057812d22ae038409d8011015e04b400b80f5002605445ba898d17190546070813b01ea009c3128bb6827711440708013015e04b4008803b002e01345c88bab16fa202440995cf16e100b601685fd272504de5ad8e5f172904263958fe681eb038409d40ef807622dc45f82031b65032e316800b007610cc09a8d74815f4e3c0844069807600742f686a31761016e2198b74802f19e4061401181ea005c02d80cb002202bc37788b910aa4f6c034803b033622da008c069002e07d4008805b0196002c01d81371a3634bc603862727b620e431788552c3224440f289f10f4e4c946954069a71e03bc034801100b600645868171002215ac02d80cb1a5218940138d1880d34e3c07780170bde004402d80cb00762c342b581510cb5005e00b803300222e1a019c03b001a0074345401780222e1c01d803302c201a400b4161802203845c340ef802203ba0a8c91b11821bbc68c40af80223462034c12d002200ec5c380690022016c0658d290162301200bc01100b6032c01d814715ae02c458440118076005c1348010804b00ec25f4011804a0544a30800b0022005c318805b019600ec0b093db10a621544aa891113e202ba0b0c63100764c044af88eb13e230da0a8c05b004a002c3a18011002e06bc9a58b390e6a17bc7e240258022005c02d80cb007600940a8930112c223043778c2882a70154610415188ca00ec39a93db2aa627ea012d38f0022005c232805b019600ec39a89fb12c223043778b2c8023016c7068017007609a402d80cb002e0044012815102a6431c01d823c82a700440a88153002e016c065816112b2215488d8bb682c300ec980415380222d4a0a8c05b019600ec00e8153001900962328393007605445a487352602189c2028959004a159442a8ba32bb2136c0b983af138d054e3458ae10162431c59a415180760034863803b003a00343458add165202c601d80b08023005c01d82690022382c02d4011802e016c0a8938f0d1600420a8c05b0076051c0844011801600ec0088ac103062b1a084c0e1159d019e0058dac802f019ca308153025a016c065801700ce0e4c0fa8109014a00ec4e0800b02a2244208ac00b00760f2c61c8445021a0452084c46d088643a490f90c10bb5019e0a9812d0016005c02d80cb0076019c0b0868b0b19019e0338153025a016c084801902e311440df410982a6005c02d80cb00760564084896e82c3002c01d83cb188504560be811480cf054c02d80cb0016369c3128d910866019a0a9c15328c200ec0a9805b002e04c40fa80cb072606a40b0817910123c320b0c13102b5054e005801700b6032c01d813102b225bc45c815190aa2532098d38f0199045e9dd8b7e81f7002c6d3405f93a22efa00bc00b00be2f1402d80cb0076003400e80fb218e10cc22b868b0c5a00ec052801681f703ec07ec03b006503ee02d80cb01ea00ec00e800d0d16002c18f8150816302c488d40f59c1a016a02fc00b00be03f45e2405f80b6032c005805f086603845dc862500ce4e3c56840678c5e115c01d85e480bf032c1c9800b007641d40088bad2b2e24ac9c795452439005e00b8b6880b7002c01d805f003a019c02d818f18b6) (ReplayFast.packedGroup 6 0x22540098011168e2d245a284451012204c3ea8b430eb2050a03cc03b00f2092404680b11ad5023601d8249135901e6008803b00f2189c1e580b10c1e243c488895510aa46c426d8d5d1732034c084800c80f318c4009800b0076024c487891112aa023447282d523622d1c2228c170c4a01e2049c0130076097a046c03b001a004c0058955134e0b5201bc0150c62004c01d8037011e023423f845b00ca0064b0d93cf276a1522047c68b0066004c01d86270cae244442a93db2bb2446c3a393bd16f10236009808d126e1dc2046c037002a18c401d8657011a24dc318803b0cae244c042891110aa00cc009801100322d249e7826d02560b4c233820f05422f7a046c91110aa004c49b808c806f005401b8433011d019622d843300c9023e0098773010f116c032c63100762da201bc0150c6200ec01b8065079602c45658ba5277a019c5bc4065802600dc0d4893700c901e608695c680cf1114499801080cb004c5a4805d84da3c1201bc029006e02c46c14037805200b60098c28802b004c005803b014a00b4219805d002a00cc3758067006e215445c86af00ca2e82033c013001600ec05c8c1e802b10cc00980a5007618b400a84550e150176016843308fe004c052800b00760174019868b00324f3c033803710aa244432b86332c0e01ce5b28c5107fa3d1a033c00b007646545ec405d80b602c407d405b8026056a02cc013001600ec6158b2f04fa33a2016c013014a00ec75b802d0026002c62180378d1600cc00980a500164f6c0a28ad0805b004c052800b007618b432b891110aa1d7c08a802916aa02c45dc402980760044094800c802b004c0058c1f016235b2009d38f0022004c02c8029002a0524033802d0bde17e40b4864900f2351a016c06700b2114406a8013006e00540a4803b0b9a34e4039805d00b600dc22d806700b200540098149002200ec228960b0ad6196c48d884d11821c844a59575012a00b4646407380ba016c01b845b00ce016400a8013029200ec34585cd1a724a1400894b9031a0314014807305f211dc01d82ad0ad60d8432d872d142a243a03cd59901260f1c0cf82c280b7016400a80130292016c2f7807880b7016400a80130292016c03cc169035e350202dc067006e021c02c801500260524008803b0b9a01e402d856b21d2034c15f8c9706d20c6a043c059002a004c0a4801100762c4c0d7805b02d217345884067806e18c4043845b0076019c48d88c12aea004c00a8149199e11fc0618010810f016400a80130292021c2f785f502d206bc69f40878026052400a8059002211dc02e816d0c6207d401d8067121e255403c8443035e487c2b590e9218205a406991810b9a094c0808139011234e413b8c9880f3004c0a480151a81016602e801300f2021c00a814908a243442b58c6100b21ddc0b4884d0b0a1cfa043c079010e03a407c408780f20054009814928c22c4a03cc03700ba00ec0098631029200546a689f10026052400a890f20fe50dc6304067802a004c0a4803b11bd017600a801302922c5a01bc015002605240b64015a71e0052014c11d2b3d0056228805d01ea00ec00a816900ce18b400986ef116e255499d8787117e23ac71f88b9112a2204445805d002200dc014856b218e11445818777109a00b40b58717046e2bd201bc03b002a05a400980670dde22fc4758e3f006e0fd2033c01500260ff401d807500ce38fa02ed38f0076004c03c8631002a1bbc45f88eb13e201741fe8433220e22dc4aa933b0d9622f441e88b9112a00dc0a481f5002231f423b80ed166a2a3401483810f1215ac397809f047605cc1df83a50d521024262405d8076004c03c8631002a1bbc45f88eb13e205a402e8e3e80f301e4009801507fa00dc06b8649002211dc2978433001605240fa822700761144076807500ca22dc45c88bd117e225441e88eb0cb617d425286df1ada2cdc22a8381013e270411d86070c1205cc45583bf074a0bc4183875901be187c09f8a3d0e0a188c6e580810a62149203cc01500260ff401d81690c5a03ec4f880679236230424540658292002c01d86d2806f00ec00a8013086618cc1008029002600dc079803b002a0ff421993ed116e2554319806726761e1c883872d08b201940088ee50202567c43a81b107b60b6201bc03b002a004c1fe843327da22dc4aa863300ce4cec3c391070e5a019422c8ee5020221d40d88201136e090c23f80110d1605a404b959f0486568c1ed803706fa04cc16c406780ca00ec009801507fa10cc3198875036208044db800b010e019c6ba807901e61e9c8ed9103025e08fa043c0650076004c00a83fd08664fb445f88eb116e41fc3198875036208044db847f00161a2c0b480750cb607fc04381571649021e2c2801303ea11fc00887a723b64e4c1be8e6103be437a03ac00b0ad62cfa032c03b002618cc00a8433040200a4009807501e600ec00a83fd08664fb445b89550c66019499d8787220e1cb445f88eb13e2004422c8ee5020221d40d889b7218a368436893ad220615cc2a1850b02a901d601d801500260ff421993ed116e18cc0328459040226dc121847f00221a2c1a8809680cb00ec0098633002a0ff421993ed117e23ac4f880fa809b22540324015811e005201bc95520fe56bcad9936f24a604040d8872d0f0e567c1ed8073006e)))) (q (q (ReplayFast.packedGroup 6 0x2d8c020823280b7189c01d845b107200740a38b630c4e00ec22d88390406016c03440658c4e00ec22d8839003a2ef202fc037005a007c01386270076116c41c801d039227ba01bc03b004e00b421d8627003e18c400a80370eee03941e593db10aa244432c8d892b1e082a02dc85301a100de01d801d0c4e18c400980110c9e129c14090e3046601046384027805a007c013803700861ddc22d86270c6200ec4f795fb02e605aa021c6270076116c41c801500860a5456583b516f1010e0bd868a806f009c0088471002a004c3888777006e00643d385850086274201bc5ef1755009e016801f002a00ec0068037218e005401985e70c4e2cd42b58026806f00ec00680330bda113c01b884d0eee1a743918095248623f46bd4037933200ca016c01f002a004c008803b005a007401b80590eee00c42198b530bf21bbc1fe88b7011a00d4871958f17a100c60188c2480b300ec00e804d8026209a01bc0150bde01ca016c01108e2007c00a8013005a00cc3458019279e1e9c01880370b0a27443bb8043ab1e16bc83e805323b60694881922c806f004c01b85f515be2fc40ae8bd2806f004c01d8abb168209345a64031969217d42fc8153184500b600a80130bde2d4c00a85ed0bce004c01d800d186e113c3bb884d0d3a1c8c04a924311fa30ba00fc015001600ec016801d003e010c313843b006201349ed85f50bf2215401b88b907fa20e44908562809b010c313800b00762eb45d08bbf0d5e22e442a95d9223605cc4e88bb88087004c005803b183e30acab98b5507021abc1f784330bde17e445c8c3d009a30c200fc03b003e189c018814b0bea17e4a388037801636146be80551b1500c601d801d001617bc5e2402d807600dc02d8627005a4f6c42a88b91222270402c402d806e016c313800b007600b4019868b175a2b443758042805b005401b805b0c4e002c01d85e7005a00c45d68ad102461bac86380439e8e2dfa018c0150bce18b401b805b0876189c008803b001a035c018811301f61ddc2d98173046601d49db402d807600b400690c70016032c6c24037802a002c01d801f006e07d41e585f50bf200649e780431192015463f4043801600ec0fc810a806f002c01b804300662efc9e78b64808700dc00a801f001600ec2dc862d0bce17b40218ad103de431c08b4043802a007c3138011001600ec006844f05f2035c0e880750cb2244442a84db2bb2034c0b98219218e1cac34e8d97066202b405a8290806f005400f803b005a003401985e7006e0a6c06640378016431c6c2402d801600ec5d6829b15a1007e009800b003e55cc5aa85ef0bf230f402a8c30803f004c005803b001a00cc22785e70bda30e46188777109a1ca43918095248623f200ac0370c4e019c318803b0cae244442a911b27b6243c21d821f0f9200b400f8015003a0044021836d00be11841c08c9b11561cb417890c90241017ea308b98808700dc31380670c6200ec32b891110aa57640b9911b27b6246c460890f12aa007c00a801d008646c43578ba513a22e9a021c03b003a2e7a01bc067005a007c01d80150026004403289ad0b9a00d49bf8bd6806b004c61d402d806e00b431982210076189c21d8043006a195c0bf817500f2243a016c01500224d2400a801f006e01cc01d8013011e196c01686ef00be22da047c90f123641fc4608a2f0dde304a02fc03b032500de00f80150c6600ec00e800b00b6189c21d8043006a195c0b98179121e2e845dc907f219e017a00fc03b002a019c3188037043e189c21d8657121e244442a911b2bb205fc0ba807927b600ec00e801116c6007c8718bbc80f3255483f87c908ce56bcad9936f24a6098408740658076007400980111682007c9bf8b4e806f0194a3080150022004c01b807921c630ea03cc06500f2019c009802d08661bbc1fe88b717ae02363bb8955206e1e1c9218011007618c4883872d0ff2116c2388ee510ea04040d890c5055e00fc466960a806f019403c803b002a004415180670c62004c0058037023608141d3802d08661bbc1fe9107117e23ac32d8bf717ca09bc2aa8ee2806f00dc01d8079002626dc6144065802200548fd801300ce00b43b9806480f30054039c03b003a01ca033c03b002a016c313814b1d6e4f6a02ec013011a16aa02cc00b00762cbc3578b24806f004c5eb402583a212cc15a4015802a518401b80590c62004c01d805d004a189c32b891110aa4f6c3ae86270c6200ec32b891110aa4f6c48d88c1158223e4563402580b200dc033805d004901ce0098b52804b004c01d802d08b6009448d88c10dde55d45a240678026586c0328adc80bb431c00a4059802a518400a805b00ba03f4313800b0076431c02c86eb00ce3d1c5bf878f19bd019e313800b00762b443c78b2480bb016c00a8013001600ec01b805d00ce163202ec627001600ec863805900ba00649e78079053601ca03cc00b00762b440fc8aec80bb002c01d862d07962b449de8b7e806f03f400ac01300760054318803700f200cc047805d086602342d5814d117e13ccb0d408d87fa272a02ec0130ee6004c00a803700f200cc0d48631011e1a2c046805d186e111400a86310076195c489808512222254009803700f2023c345801102fa2b84169880910261f545ee890d17b50176009805c811b18c401d86571222) (q (ReplayFast.packedGroup 6 0x17c314846725de333ca7693aa80e3085c9bd821a80d700242fd8d5480d300246aa880b2576333c033c43d13ed0196004805d1aaa4b9c02e8065172235440db845125e635342f5892b1e4501960328d51271e002a032c0091aaa190402e866480bf00244068d5480bb00244038d5480b7016c02e805f05823cfc2e0903a80bf3fec2e08f3080bb40f41608ffc80b73f8c18e8fe080b3429c01540578c82442201cc78d08c600e405e897480ab00241ef80da809b002461f4049801200ac59d40478056002c0b48043862a0072015c02b001605a418a800c8057002c0b48315001605a401586ab0d3500ae004802b001605a402181c70c92074c88683791ac23e02021c02b0012299c64394d1007f002413f87f52aea33f2015c00b02d21b84005816900860124015870f271643442f093ad030a039c023803e80931934021402b881e11343d382510055010e00581690dc2002c0b480c9024e002c0b4840f089a1a6407b85e1275a12340218071081e002c0b48699101d011e0eb80770bc1010e0c881850c3900fe34e801b09a201f4038815f008608e401f86c68087057c17c869d089a089c34391170b3e09543dd834f05da0a1201fc7690f9a1c5401f400ba14e002a01ac5e92b51002e00580352095010615080b525661c1437a4035900e002e0048d55006a570c005403b801209fa01bc00919f900d60068037001600ec0e38009003a09fc3fa80350492319a01ac009003a09fc3fa84330c6e00d201dc009006e003400580e300760074643800904fe1fd422d8351116e11d467e403b8012002c0718037001a0074643800904fe1fd4a598cbb020a0fec2404037801619340084035826a35c2018c80702bd002e8308009001600b40e2801c805b00246aa402980120712005c00b05320024698800b053200a4005802d006211fc83a8379001235843a18f808067002465d4031864a002a016c325001238346c7800904fe1fd483a908919c900a600582990039009e0048c86803b002459d400b80164184009c0091a61002e83080090016007464380090c6e10cc009401d8012002c00e8c89069a2ba200ec009086618e4009cb3b001209fc3fa8a9e8017004c00a80130016002422185110039007e0048da4803b00245858ae910124b2c4eb8b208027002c83a83790fb6049c3a182251dd61b3c57287db0e862c1c05593648017004cb28800b002b202c9c49174802736442d287fb001209fc5954011801236ba006c0091b19002e00485111679002601d80090022002c9a480150c62009c00580110052046c23b801f0076007400680131a8210dc0168d4d0eee00c46a882b32ab500c6006803b001600a400f80151a82116c31880310f5100b601d87de805300346308027002a18c4014801f0c4e00ec005800d00220a8c667843d0082550449a4029801a009c630801f007600340fc8d40804f003401d80910017009ca30801f004e003401a802d001600a401983b51a81002e0058b930bf217bc6a480551aa500d600f8027001a00ec0b6863100524ef4019d0c7199d00b607e80268053003458b4027801a009c6a6800d0bea179c0198b90804f007c31380150c620034008803b0cae24444728029004e00d434585cd005900d6313803b002a18c432b891110aa0034009806b15f2400458a402da1760d943ac81c11a6d009e00f8029006a004c01381a9005900d6313803b002a18c432b891110aa0034aa18d4c805b0034a488d3e8053009c0068b90804f00a400a801f0c4e009c21b8086804f00346a0401f801a004c607401582da0036008800d08d611149b4800d101200442228813002a007ca30802d05121a2ca718937002606a43ea8759004e4f6c0bc85f510ae225c3ca8cd702de327a013c015002600ec01a8631006e009c5bb8b67008e2de201bc1a915822afc3a388dc806b002c3f5402d8022003422288091026518400f8015002600ec01687f30d160a3401a85f517e2573c5f040359686573c5a2402d8bde21f2013d1572771007e014800d802a004401d801f004e003400e82a3005a116c01b80350c4e20e4032804313a205cc74b83ef173d010e313803b08b620e4219801d0f922df45cf8bb707021abc1f781810136015a01ac015003e009c006802d006e00ec00e801300b22d4c3bb85f9006a563c61740378076007400985ef0bce09245a38b990eee016a018c03b0bde051a016c01100760034151801d004e007c3188015002600c4313843b005a00dc3bb804313a2563c0b9820b0331010e313803b003a2e9c6af81951af2338c1fc85730646329201bc03b003a1c42016c03b003a17bc0a38136801b009c00f8015007600b422d800d006e0064024825900850126016801f004e0054006843300ba22dc4aa90370f0e22fc475803b0c62004c01b80190d16193c02687770b0a2744ac785af20fa014c8db85e1034a204426580210af2230c07f86591d56586a01bc00d007617bc1248b9e801b00ec00680330bce09248638d6a805b009c00f8015005a189c01b87110eee012400c958f054a2eaa024c03b0bde2e5456384610f1a1bb201bc0150076003429790c7009100b6009802d00632d242f78030805b004c01d800d0066179c8638c22804f007c3188015002200ec01686270876009c00e803708b620e402f877700b6019487189d102e6) (ReplayFast.packedGroup 6 0xea014c02500d20044015807300f2007401d87f523622584460806500761fd40128069001a00a4357802c805701e401580130022007401d8033200e009c31f804100761fd401280690052510c116802c80670074015801302020414a62802680570194015801100f200740438029001a0094034802d08660fbc24c402b866a0022012c051005a00940138065001a116403c801d0056012402694cd10c241fc42a88b7223600fc863801e805701e400e8025004e0194006845900ba014401682e300d5009675d8079003a00ac012804b00d5009603c801d00760254008807d0c7601440168079003a0174006845b004a214c42a895511721f9404e803f0e5a432c019402580fa0144016802b009a446c012801e80fb0144016802b009a10ec008805d0026019403e800c80cb01e4049801c80974f3c025402b80f20074008805d00a200b4705800d0056116c03593b3116e2554032805100ba004403c8e0b001a0074015802d086601ac1fe845b276622dc4aa88bb010a1144239938b27b24f3c0b9863b02d2441c99d872d0f0e083449d8f8b017643ec907836080bb1fd401d804e80a300a4027c0790039012e0fa804d007600a4016817900ba012c027805101133c7c0ff8f8e80a300a427b404f811200b2025c05d0116013c01d8073014206c404a804d005200b40bc843b001a0ff477e887100a601440258f891e9a3a9c06c8222814301740268029005a05e40fa8093001a0ff477e8f1f035201440ff87771ea5025623f804080bb00a4016803b00ba02261fe804080cb4c04009405d809e00cc0268029005a05e40fa80731dfa398c0229191034a3c7c010801b071606dc8e68027002604b409281071bce00243a18ef0809f0134014802d02f204b40fa82bb07fe022404a4047808e017402780651d0502461038f8a811f022c2fb818a80e334840888c7680cb01742748e8e80bb011c02784ff09ce3a12027c5030a020772023c0a91d12141427790508087017476d403d84123c8a01cc45b13b9007600e8807003a00e496c8aea807300e4a30801d007220340218acf26522cfc01e8ae112ae45d40278393166a446c429907f2b663c6c0d8808f0ae201c201ec00b012100e600e8807003a013c0328b3f00722c8c59683ef12ce024201cc03909822cd201cc04715c2019459f804f2236214c83f95b32b5e06c408080a1160602ac01e8b0d27260a8401c91cc807b019401e8b3e8157011c5708b2d009e1af457a40a182be1a7434287a501422722023c043159e013c1c9804680cb2cb4027801d01562ce44d589bd16460fbc03280ac815702ac59640ad96062cb44c88b0c8157010c567800b15c20074321804f13562004591922f18361e1c59a87ef083a4bca03fc44326f1010e027807f165a0ff4219804302322ce204fc77729ad01fe03f8b39009e518400e880b26e62cfc2228b3507aa4b2c591407f8bf60072032c01d0ffa4aea027c02d0baa0072020c8071012003201ac037006a0a646274035806e019401a809f16f900e620f8163047100d601c8037006a010464785d519ce00b41fd8f74808300d467c803700aa2c0c027804119ba433c0e1886510c6208440f93291a02041472f878d0fea26042ec8cec809f2c0c12195371989010601b908d006a33e4403804119da447c2648f78806b00e46738cf9006e01fc02a8379015600b40278cdd211a201c0208ced223e00d42608cf48157175401b407f807201541be403980fe33e40328bf7006e02ac6808957012e1f2401b843b12ce0fc401c808f191d02ae9b98036813f027c04bc5d50059019667c8639006e025c673880d08864dcc05692cb1a022df466e80ab0f1a33d40ea92f700c9025e67c80af00162df401b80b119ea025c2ea8064812f17ac04b40b1a74e00da057c03719f202bc33380ad0aee2df467681b70be2132479192cd1f5102be4038036815b00dc67c9315001502ae01b880d08864dcc9658d011346337204fc037013e029640387771ba2199c29c92e8813f2fdc01b809f189e05e41c981f5035233d4782911b0bd617dc4298cf919da41fc0528cdd19424ca468040a593563404ad981b123b603c4287919c813f0a6401b409b836a018c122860d116d025e1fe817d0765025677e8e630ec24372049c809007502469738b38811f0da404788171196202c2228d352596343423085fb1a5a43fc3c6877718b234a40e189c30bb23482047c369011e4dcc69a408f86d21f6c3a1408d836e06ec63440878fea00ec00e405d8aa63eba016c02d00ba0a64630407d94be295202ec02d100e00b402e92e71aa1017603e8b1700ba3504a6680872576333a043c05d1a82116403e8b1700ca303c4308855020a18e406c91610d1e35342b2802d00fa2c5c02e8d4100ca303c43088550cc204144328821086e1c746a3896d0c0a4eac2a08cce80fb4c54016405d805a01744cd8b16801300246b040798012036a03bc009189901d6004856e80e700246d4406b80122f02034c0091ae1017e0048d9c80bb00246aa805d26e6356202ec00900ca303c6aa846700be017433286670c2e5144430885500d205cc2d880091aaa14e4987405f9a9a017c0398d0480bf0194607806b1aa2017ca32810310c221944318855111a227c8b08ccf088245cc9658c991a720a5c0e1878d12f901ce6a68065181e))) (q (ReplayFast.packedGroup 6 0x15400c807f014100be02d802f05960b147ed8f291fb100be0178099057a402c2e09004805f3fb47f485c11e5900a6011809a8007000c10d401f886e029cab28c8a8007030c001801f018a3b6200fc03b0072011c024803b241600a40478003017a031c3f9800f003e085c9bd8045006206b401791b32ba2454491a835a808f00a40118049241625a400c4003805202f406a80490006035c0938023042e00ec023801900ae4914a9080590f8e4aac7bf8c9480b3146482940038092008c00c800300af021c3e24003816a085c1f580d7000600c604292130f8d000e09380b50dae038c00140238192015404a84450046269c75f402380464cdc06f96230a720b9405a808a8047025402b803101be008a018c05900ba02543e0821d043600c4909801680bb1edc068405980b2143406440598db2037caff821a80af0874018821a807f0164039401ba71e05a2008c0890022015c04980d30072186400d84b9007e0e8478f80b10b86496c1e28000807f00e47b780dd0972015c09680b3028210b47a78f8d00ea3e2200dc01101260314063862b0072034c02b801b1e3e3e3401f85eb036e31f201fc7f5271e025401f8c3b1b121244516403fa71e31f46d18c331afe02942aa80aa803703141d085eb18fa06dc78f401180fa022402a81f5017e00fc006801100da464c02291e10d7e006cadf8f8b123201749be403f80aa00641d0803f2416030401d853905ca017a011c7c50f8e4c0c038802280a30144032806880a301447d440e9873e00b2073c08d1ade06d464140e580aa0b9405f40699f8601a47db40ab886e441a043d1d712d100a6014803a80ff01f404340739cda3f0c0398faa80ef12a48a1405f80be01fa02cc0ab00b201dc7d4406d801a01b2038d2130439017e02f903d00ba40d202fc4c700be01c203fc07f2075038e166801c80ff40c403f9038806718f40194071a06601c4818407580ea1bdcad24009a47e0022047c08f001100c6018800881c3141c00440df8bf6002206ec86d0011036e90a800881af4b6400440d59fee0022069c5d9001103464658008819b58bc00440cba74e0022064d1750011031e3218008818b191400440c3900e002205ec665001102ee32f800880a33e9c0288faa80cb01940388fb881731ed44b440b19f1e3c7c2e08f8a804714840114061807a018204cc05b05960af47994081877a438413c40619cb249ec044403d810202240fe803c802b00540044033806610a200bc0171cd63e740308fa8802f026400b80731f3102be2aa92b4815b01ec8c181f081233c040488fa8815739ac0388e66815300dc73540a599a64522050c0090532002418a80090692002405080a5176d02865de802716c615f403c855b173e3ea496685968137041463840999cce0174732400b801605a204bce670b7e39aa029c053096d015e02b80088127442400440898112398a047c00b25ce05a2009cfc700263c92045d20b010b02147d58fc300ba3e7a043c0271f510216042807100fe3e62042cfa900be3e7203ac4dd00e9005e27d801680ff13e400b407d8be2005a03cc5e9002d01de278801680e713bc00b407189da005a035c4eb002d01a6274801680cb139c00b406189ca005a02fc4e3002d0176270801680b3141400b405189fe005a018c9950061003e2ea8008800f003c003404f80360e8a026c4a92321012ea30801880930c54004404780aa0dea001c0031da2005c76b84e109f63b4c92d8e5280071ac4383800305ca3b32001c0171ca63b5c2778ed300061fd400492e709a5000e72980171dae13bc7698ee100061eec0008edd1d9e4a7c76580990b72587a01fc3a126ee006201dc667001100e62b880088063059440680310076084401c90dd12e6330a01dc03b0ae2009201dc80d01061f1201cce0b0bf601fc0f64031ab861be4382880d018200c41bb40378116005a019c569002d00ae4b18016805315d403c40278992005a012c523008e005a011c4fd002f005cae1800922ea15d499490ff10f61d0c09380711db5005e6bd80092652367c0048017053231da00bc017086e30bc1218022802f005c0118c2f0012015422d88070a0e33b45998c7701b218fca66810510c21a3c42a856504624584b1d817327f23652011c055001211fc83a8b3319da31dc02c8bb102ba025a00fc0a50011005e14c8008802717047d840118cc60022006c641001301940278033001a00940348455005201ac01d87f5276622dc83f802b005201ac012806900660034004803707e60c04026803b0fea11549d988bb010a22e444a843307020e4c3fd8011111601cc31d80390f0e05c400f817d077e023c1d2875900be253c03b4009801a00ec3fa802900d600cc012806908aa4ecc45c8895025a00240098023002e0132011c31f0f290026019800d08660094034802900d60fcc19a803f004e008c008805d0012126201fc033004a01a4014809b00d5008e0118033072601e4030402380ba00340128069006600a403580370136009c01f847b0c9611541f983dd116e222444e802300e60ccc3c3944d0e5a0122011c8b7111200340128069006600a403580370136009c01f847b0c9611540118049a87e462a01fc00d004a01a4019802900d60bcc19a843307e6004402e83dd116e00241e7403380a200b2015d4cd004d00a602780290ff6) (q (ReplayFast.packedGroup 5 0x3c00e8c8b18e22f5c01687c908b6087c21b80e1189e0364004885310b2215441188ef110a22e404e91ad00c631242058c690836130417982f718fa31642be82a1000e012401380790b9623b42e490030eb60012004c055018a000400180e1189e003c016800d00162f5c00e86172236019c63e817327f1000e02a80030039001e05a800d0c3200e400386bb2565000e02a8011001a000400580c7000636446218459086e5334430885523be340406c9161006600246d3401180aa031c001801d1b2216ec0708d0080070154001801c801300e438e400380060004062800900524c143c380111b060104a5b401180aa119c000945110c221540068019001630a48b080108013030c0044011801e00d401690bb22361d644298203076d002600192bb001a16ec01a4003820a119ca2888651042218c40f805500021fd401d8565001a006431580d3004e00ac2af87dd0c22173c0d8800280030024000800d0c2e0044711882e80230004050800d018a02b40304009801e028400481a923260004006807b01064b3487e86f901861f12004c0c3268e434429e803a800302840008009001e004406680138352464a008c055001a0064000801112d21edc05d8009007200c2008c0550002003400c8011017200ea008c05500120004050800d00320314008803b12d2004c3dc91930162009428d86c90976005c0d481ab20ea454414980e91e9d005e02a80110076003400c800112d21ee401280090fea02848c9851b0d9212ec00b80a3018a033c661802122a2059c94b80ff01b645a4021401780aa00940068019016203140638673016e01bcadf9075051e02040178c452c82328a008c0550002003400c803b12d21ee4028400980aa000400680190012185c4b4803b0f6a1ee4ac6805080130004050803d00224a8c0078055014200048c980cb009e02ec47d809f23c1000602980170002015405d80c50142003400c861700120134870877f24761f1c00e851300fa02a2004c055001a031430b85b103e2145403b4001802e0314029800d09520284000877f232200fa000c055001a006406286170b66438440c802500125634000807d00ae025a00bc0c500a6003425480a12226005c01fc055018a00340d18091007e38c402c82070aa63b3a02cc5531d8500fe7798fb6802f00e402a800d018a12a403b801722de00fa02bc06b1f51014e00780cb12550126006886f2c3e1f12008c0111f1d010e0a780af0085011e01180a0808b011404280e5266d0116050805500ee02fc04282dd008a0fa4200940c808b015400c807d010a03940f680e71e7100c6042803100a6021484d87c68063) (ReplayFast.packedGroup 3 0x80c30179000602a800d0002000c1d08445259601540628001004600340f680030036011c025800f0025000e02a801d00aa000c05d800d0002011c01180c5000e01f401b80491cd6030403b804501ca464c00285ad0f8d001e01c8002800b000400180bb002a15940238023018a18ac8c9803d035210fc9a88005092a17ac229813d18f900160628001004600340f68047011a3c8a001c0c900030154001800d0002002c0628bd700aa0034062800318e2031c64580050032030c007802d049231a4003911b098231f2003c003018a31c406388551172007a002c05500060034000800b00320314063862b0fea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36323 : (runProg 6 (evenMask 217) (s36323,get4 s36323 0) p36323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h39 h56 h80 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36323 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3296 124),Z7596,(R u1 Z3 1)⟩,⟨Z575,Z4288,Z575,Z575⟩,⟨Z1430,Z5109,Z1430,Z1430⟩,⟨(R u45 Z2297 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z141,Z3528,Z141,Z141⟩,⟨Z922,(R (R Z4575 u56 56) u120 120),Z922,Z922⟩,⟨Z1613,Z5298,Z1613,Z1613⟩,⟨(R u113 Z2509 113),Z6848,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨(R u93 Z1083 93),Z4806,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1836,(R (R Z5505 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u124 Z2669 124),(R (R Z7193 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z478,Z4030,Z478,Z478⟩,⟨(R u29 Z1255 29),Z4969,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2090 45),Z5733,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u126 Z2989 126),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3335,(R Z7652 u24 24),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4379,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z5138,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R Z6353 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z175,Z3578,Z175,Z175⟩,⟨Z967,Z4690,Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5358,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z347,Z3774,Z347,Z347⟩,⟨Z1133,Z4844,Z1133,Z1133⟩,⟨(R Z1868 u108 108),(R (R Z5547 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 (R u102 Z2768 102) 126),(R (R Z7298 u16 16) u80 80),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z504,Z4099,Z504,Z504⟩,⟨Z1323,Z5001,Z1323,Z1323⟩,⟨Z2158,(R (R Z5839 u56 56) u120 120),Z2158,Z2158⟩,⟨(R u124 Z3032 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3408,(R Z7734 u108 108),(R u1 Z45 1)⟩,⟨(R Z722 u110 110),(R (R Z4454 u56 56) u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1528 93),Z5186,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6586,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z193,Z3619,Z193,Z193⟩,⟨Z993,Z4736,Z993,Z993⟩,⟨(R u102 Z1755 102),Z5424,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2575,Z7035,Z2575,Z2575⟩⟩,⟨⟨Z380,Z3849,Z380,Z380⟩,⟨(R Z1172 u24 24),Z4904,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5604 u56 56) u120 120),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7361,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z530,Z4168,Z530,Z530⟩,⟨(R Z1359 u92 92),(R (R Z5047 u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2198,Z5998,Z2198,Z2198⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z7467 u16 16) u80 80),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3462,(R Z7802 u108 108),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4531,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2482 u108 108) u110 110),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩⟩,⟨⟨Z275,Z3706,Z275,Z275⟩,⟨Z1028,(R (R Z4764 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1820,Z5457,Z1820,Z1820⟩,⟨(R u113 Z2614 113),(R (R Z7081 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3886,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1200,Z4932,Z1200,Z1200⟩,⟨(R u39 Z2001 39),Z5658,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R (R Z7412 u16 16) u80 80) u92 92),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z555,Z4231,Z555,Z555⟩,⟨Z1406,Z5081,Z1406,Z1406⟩,⟨(R Z2239 u108 108),(R (R Z6174 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3233,(R Z7513 u92 92),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u126 (R u124 Z3303 124) 126),Z7611,(R u1 Z11 1)⟩,⟨Z585,(R (R Z4300 u56 56) u120 120),Z585,Z585⟩,⟨(R u29 Z1468 29),Z5120,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2301 45),(R (R (R Z6323 u16 16) u80 80) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z158,Z3536,Z158,Z158⟩,⟨Z927,Z4651,Z927,Z927⟩,⟨(R (R Z1630 u16 16) u24 24),Z5306,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u113 Z2513 113),(R Z6856 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z314,Z3739,Z314,Z314⟩,⟨Z1102,Z4819,Z1102,Z1102⟩,⟨Z1847,Z5525,Z1847,Z1847⟩,⟨Z2681,(R (R Z7199 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z489,(R (R Z4036 u56 56) u120 120),Z489,Z489⟩,⟨(R u93 Z1287 93),Z4978,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R (R Z5739 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3012,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,(R Z7665 u24 24),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4408 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6378,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z180,Z3587,Z180,Z180⟩,⟨Z971,(R (R Z4694 u56 56) u120 120),Z971,Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5369 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3799,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1142,Z4852,Z1142,Z1142⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5568 u56 56) u120 120),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u126 Z2778 126),Z7307,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z508,Z4119,Z508,Z508⟩,⟨Z1330,Z5007,Z1330,Z1330⟩,⟨Z2162,(R (R Z5853 u56 56) u120 120),Z2162,Z2162⟩,⟨Z3037,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3430,(R Z7750 u108 108),(R u65 Z65 65)⟩,⟨(R Z747 u16 16),Z4471,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5204 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),(R Z6650 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1003,Z4741,Z1003,Z1003⟩,⟨(R u39 Z1770 39),Z5431,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2579 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z389,Z3856,Z389,Z389⟩,⟨Z1179,Z4910,Z1179,Z1179⟩,⟨(R (R u102 Z1976 102) u110 110),Z5616,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u49 Z2895 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z539,(R (R Z4176 u56 56) u120 120),Z539,Z539⟩,⟨Z1368,Z5059,Z1368,Z1368⟩,⟨Z2210,Z6018,Z2210,Z2210⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4537 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3712,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1037 u92 92),Z4779,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1824,Z5463,Z1824,Z1824⟩,⟨Z2626,(R (R Z7111 u24 24) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),Z3986,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1232,Z4938,Z1232,Z1232⟩,⟨(R u39 Z2037 39),Z5687,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z559,Z4236,Z559,Z559⟩,⟨(R Z1410 u92 92),Z5088,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2244,(R (R Z6234 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3242,Z7533,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,Z7629,(R u65 Z20 65)⟩,⟨Z593,Z4331,Z593,Z593⟩,⟨(R u29 Z1473 29),Z5126,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z162,Z3543,Z162,Z162⟩,⟨Z933,(R (R Z4659 u56 56) u120 120),Z933,Z933⟩,⟨(R (R Z1653 u80 80) u92 92),Z5326,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2517 113),(R Z6864 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3759,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1117 u24 24),Z4826,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1854,Z5532,Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R (R Z7227 u24 24) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,⟨Z1304,(R (R Z4987 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2136,(R (R Z5749 u56 56) u120 120),Z2136,Z2136⟩,⟨(R Z3021 u60 60),(R (R (R Z7438 u16 16) u80 80) u92 92),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3366,(R Z7688 u92 92),(R u1 Z37 1)⟩,⟨(R Z692 u16 16),Z4427,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1500,Z5156,Z1500,Z1500⟩,⟨(R u45 Z2385 45),Z6446,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z185,Z3595,Z185,Z185⟩,⟨Z983,Z4707,Z983,Z983⟩,⟨(R Z1734 u38 38),(R (R Z5378 u56 56) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2551 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z357,Z3816,Z357,Z357⟩,⟨Z1146,Z4861,Z1146,Z1146⟩,⟨(R u102 Z1953 102),(R (R Z5577 u56 56) u120 120),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u39 Z2804 39),(R Z7321 u92 92),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,⟨Z1350,(R (R Z5017 u56 56) u120 120),Z1350,Z1350⟩,⟨(R (R Z2184 u108 108) u110 110),Z5958,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3045,(R (R Z7458 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3439,Z7770,(R u65 Z69 65)⟩,⟨Z768,(R (R Z4498 u56 56) u120 120),Z768,Z768⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5221,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2452,(R (R Z6716 u16 16) u80 80),Z2452,Z2452⟩⟩,⟨⟨Z244,Z3644,Z244,Z244⟩,⟨(R Z1010 u24 24),Z4750,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1811,Z5442,Z1811,Z1811⟩,⟨(R u49 Z2590 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z398,Z3868,Z398,Z398⟩,⟨Z1184,Z4916,Z1184,Z1184⟩,⟨(R u39 Z1983 39),(R (R Z5639 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2928 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z544,Z4198,Z544,Z544⟩,⟨Z1380,Z5063,Z1380,Z1380⟩,⟨Z2229,(R Z6055 u24 24),Z2229,Z2229⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R Z7484 u16 16) u80 80),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z900,Z4550,Z900,Z900⟩,⟨(R u93 Z1590 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z287,Z3718,Z287,Z287⟩,⟨Z1042,Z4792,Z1042,Z1042⟩,⟨Z1828,Z5488,Z1828,Z1828⟩,⟨(R Z2651 u56 56),(R Z7124 u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z455,Z4006,Z455,Z455⟩,⟨Z1239,(R (R Z4948 u56 56) u120 120),Z1239,Z1239⟩,⟨(R u102 Z2067 102),(R (R Z5698 u56 56) u120 120),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u126 Z2979 126),(R (R Z7421 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z563,Z4250,Z563,Z563⟩,⟨Z1415,Z5095,Z1415,Z1415⟩,⟨Z2251,(R (R (R Z6301 u16 16) u24 24) u80 80),Z2251,Z2251⟩,⟨(R Z3261 u125 125),(R Z7551 u108 108),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,(R (R Z7641 u24 24) u92 92),(R u65 Z24 65)⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z4355 u56 56) u120 120),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1477 29),Z5132,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z166,Z3569,Z166,Z166⟩,⟨Z957,Z4676,Z957,Z957⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z5348 u56 56) u120 120),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2523 49),Z6884,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z332,Z3763,Z332,Z332⟩,⟨(R Z1121 u24 24),Z4837,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1863,(R (R Z5538 u56 56) u120 120),Z1863,Z1863⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),Z7291,(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z500,Z4080,Z500,Z500⟩,⟨Z1315,Z4995,Z1315,Z1315⟩,⟨Z2151,(R (R Z5775 u56 56) u120 120),Z2151,Z2151⟩,⟨(R u124 Z3028 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3392,(R (R Z7698 u92 92) u108 108),(R u1 Z41 1)⟩,⟨Z714,Z4444,Z714,Z714⟩,⟨(R u29 Z1505 29),Z5177,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R Z6502 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z189,Z3615,Z189,Z189⟩,⟨Z988,(R (R Z4720 u56 56) u120 120),Z988,Z988⟩,⟨(R u102 Z1749 102),(R (R Z5404 u56 56) u120 120),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2555 113),Z6970,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3842,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1161,(R (R Z4890 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u102 Z1962 102),(R (R Z5594 u56 56) u120 120),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2828,(R (R Z7336 u24 24) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z520,Z4162,Z520,Z520⟩,⟨(R Z1355 u92 92),Z5041,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨(R u124 Z3083 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨Z88,Z3455,(R Z7781 u108 108),Z88⟩,⟨(R Z774 u80 80),Z4515,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2459 u16 16),(R (R Z6764 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z261,Z3684,Z261,Z261⟩,⟨Z1021,Z4755,Z1021,Z1021⟩,⟨Z1815,Z5448,Z1815,Z1815⟩,⟨(R u113 Z2604 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3882,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1196,Z4923,Z1196,Z1196⟩,⟨(R u39 Z1993 39),(R (R Z5649 u56 56) u120 120),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2946,(R (R Z7408 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z548,Z4211,Z548,Z548⟩,⟨Z1400,Z5072,Z1400,Z1400⟩,⟨Z2235,(R (R Z6111 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),Z7492,(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z907,Z4567,Z907,Z907⟩,⟨(R u93 Z1594 93),Z5276,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2502 49),(R (R Z6818 u24 24) u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3724,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1070 93),Z4800,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1832,(R (R Z5495 u56 56) u120 120),Z1832,Z1832⟩,⟨(R u124 Z2662 124),(R (R Z7189 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z471,Z4022,Z471,Z471⟩,⟨(R Z1251 u120 120),Z4959,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5711,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z568,Z4258,Z568,Z568⟩,⟨Z1421,Z5101,Z1421,Z1421⟩,⟨Z2260,(R (R (R Z6307 u16 16) u80 80) u92 92),Z2260,Z2260⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),(R Z7577 u24 24),(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3297 124),(R Z7598 u108 108),(R u1 Z5 1)⟩,⟨Z579,Z4292,Z579,Z579⟩,⟨(R Z1437 u60 60),Z5110,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2298 45),(R (R Z6315 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z146,Z3530,Z146,Z146⟩,⟨Z923,(R (R Z4576 u56 56) u120 120),Z923,Z923⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5299 u56 56) u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2510 113),(R Z6849 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z308,Z3735,Z308,Z308⟩,⟨Z1091,(R (R Z4809 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1837,Z5516,Z1837,Z1837⟩,⟨Z2670,(R (R Z7194 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z483,Z4031,Z483,Z483⟩,⟨(R u29 Z1261 29),Z4972,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2107,(R (R Z5734 u56 56) u120 120),Z2107,Z2107⟩,⟨(R u126 Z2990 126),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,(R (R Z7660 u24 24) u108 108),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4402,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1487 93),Z5141,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),(R Z6358 u92 92),(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩⟩,⟨⟨Z177,Z3581,Z177,Z177⟩,⟨Z968,Z4691,Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5359 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3793,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1134,(R (R Z4845 u56 56) u120 120),Z1134,Z1134⟩,⟨(R Z1869 u108 108),Z5550,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z2769 126),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z505,(R (R Z4106 u56 56) u120 120),Z505,Z505⟩,⟨Z1327,Z5002,Z1327,Z1327⟩,⟨Z2159,Z5842,Z2159,Z2159⟩,⟨(R u124 Z3033 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3413,Z7740,(R u65 Z62 65)⟩,⟨Z724,(R (R Z4455 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1529 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2411 109),Z6626,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z194,Z3620,Z194,Z194⟩,⟨Z997,Z4737,Z997,Z997⟩,⟨(R u102 Z1756 102),Z5426,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2576 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z382,Z3850,Z382,Z382⟩,⟨Z1174,Z4905,Z1174,Z1174⟩,⟨(R (R u102 Z1972 102) u110 110),Z5607,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7369,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z531,Z4171,Z531,Z531⟩,⟨Z1360,Z5050,Z1360,Z1360⟩,⟨Z2199,(R Z6002 u108 108),Z2199,Z2199⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3463,Z7816,(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4534,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),Z5247,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z6782 u16 16) u80 80) u92 92),(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩⟩,⟨⟨Z276,Z3707,Z276,Z276⟩,⟨Z1031,Z4767,Z1031,Z1031⟩,⟨Z1821,Z5458,Z1821,Z1821⟩,⟨(R u113 Z2615 113),(R Z7088 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z429,Z3887,Z429,Z429⟩,⟨Z1228,(R (R Z4933 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u39 Z2002 39),(R (R Z5659 u56 56) u120 120),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2970 u60 60),(R (R Z7413 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z556,Z4232,Z556,Z556⟩,⟨(R Z1407 u92 92),Z5082,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2240 u108 108),(R (R Z6175 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3234,(R (R Z7515 u92 92) u108 108),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z3306 126),(R Z7612 u108 108),(R u1 Z16 1)⟩,⟨(R Z587 u16 16),Z4314,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1469 29),Z5121,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2302 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z159,Z3538,Z159,Z159⟩,⟨Z930,Z4652,Z930,Z930⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z5309 u56 56) u120 120),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u113 Z2514 113),Z6857,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3741,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1113,Z4821,Z1113,Z1113⟩,⟨Z1848,Z5526,Z1848,Z1848⟩,⟨(R u49 Z2682 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,Z4047,Z491,Z491⟩,⟨(R u93 Z1292 93),Z4980,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z5742,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3017,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3355,(R (R Z7672 u24 24) u108 108),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4418,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5147,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z6386,Z2382,Z2382⟩⟩,⟨⟨Z181,Z3589,Z181,Z181⟩,⟨Z972,(R (R Z4695 u56 56) u120 120),Z972,Z972⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5372,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3800,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1143,Z4854,Z1143,Z1143⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5571,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u126 (R u102 Z2780 102) 126),(R Z7309 u92 92),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z509,Z4122,Z509,Z509⟩,⟨Z1332,(R (R Z5008 u56 56) u120 120),Z1332,Z1332⟩,⟨Z2171,Z5856,Z2171,Z2171⟩,⟨Z3038,(R (R Z7455 u16 16) u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3433,(R Z7753 u108 108),(R u65 Z66 65)⟩,⟨(R Z748 u16 16),Z4475,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5215,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2424 109),(R Z6651 u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1004,Z4744,Z1004,Z1004⟩,⟨Z1789,Z5432,Z1789,Z1789⟩,⟨(R u49 Z2586 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z391,Z3857,Z391,Z391⟩,⟨Z1180,Z4911,Z1180,Z1180⟩,⟨(R u39 Z1978 39),Z5633,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u49 Z2907 49),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z541,Z4187,Z541,Z541⟩,⟨Z1369,Z5060,Z1369,Z1369⟩,⟨Z2211,Z6022,Z2211,Z2211⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7473 u16 16) u80 80) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4538 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5257,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z284,Z3713,Z284,Z284⟩,⟨(R Z1039 u92 92),(R (R Z4780 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1825,Z5467,Z1825,Z1825⟩,⟨Z2628,(R Z7114 u24 24),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z3987,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1233,Z4942,Z1233,Z1233⟩,⟨(R u39 Z2039 39),(R (R Z5689 u56 56) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z2975 124),(R (R Z7417 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z560,(R (R Z4238 u56 56) u120 120),Z560,Z560⟩,⟨(R Z1411 u92 92),Z5089,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2246,Z6290,Z2246,Z2246⟩,⟨(R Z3258 u125 125),Z7538,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R (R Z7633 u24 24) u92 92),(R u65 Z21 65)⟩,⟨(R (R Z612 u80 80) u92 92),Z4343,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1474 29),Z5127,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2308 45),(R (R Z6339 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z163,Z3563,Z163,Z163⟩,⟨Z934,(R (R Z4660 u56 56) u120 120),Z934,Z934⟩,⟨(R Z1654 u92 92),Z5335,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2518 113),(R Z6865 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z328,Z3760,Z328,Z328⟩,⟨(R Z1118 u24 24),Z4827,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1856,Z5535,Z1856,Z1856⟩,⟨(R u113 Z2719 113),(R (R Z7231 u24 24) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z497,Z4074,Z497,Z497⟩,⟨Z1307,Z4990,Z1307,Z1307⟩,⟨Z2139,Z5768,Z2139,Z2139⟩,⟨(R Z3023 u60 60),(R (R (R Z7441 u16 16) u80 80) u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,(R (R Z7690 u92 92) u108 108),(R u1 Z38 1)⟩,⟨(R Z694 u16 16),Z4430,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),Z5172,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),(R Z6477 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z186,Z3596,Z186,Z186⟩,⟨Z984,Z4708,Z984,Z984⟩,⟨(R Z1735 u38 38),Z5397,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2552 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z360,Z3818,Z360,Z360⟩,⟨Z1147,(R (R Z4864 u56 56) u120 120),Z1147,Z1147⟩,⟨(R u102 Z1956 102),Z5580,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2805,Z7326,Z2805,Z2805⟩⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,⟨Z1352,Z5020,Z1352,Z1352⟩,⟨(R (R Z2185 u108 108) u110 110),Z5962,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3051,(R (R Z7459 u16 16) u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,Z7775,(R u65 Z70 65)⟩,⟨(R Z771 u80 80),(R (R Z4499 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,Z5224,Z1553,Z1553⟩,⟨Z2456,(R (R Z6733 u16 16) u80 80),Z2456,Z2456⟩⟩,⟨⟨Z247,Z3647,Z247,Z247⟩,⟨Z1016,Z4751,Z1016,Z1016⟩,⟨(R Z1812 u103 103),Z5443,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3875,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1186,(R (R Z4917 u56 56) u120 120),Z1186,Z1186⟩,⟨(R u39 Z1984 39),Z5642,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2934 113),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z545,Z4202,Z545,Z545⟩,⟨Z1381,Z5066,Z1381,Z1381⟩,⟨Z2230,Z6098,Z2230,Z2230⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7486 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z901,Z4551,Z901,Z901⟩,⟨(R u93 Z1591 93),Z5267,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),(R Z6795 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3719,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u29 Z1044 29),Z4794,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1829,Z5489,Z1829,Z1829⟩,⟨(R Z2652 u60 60),Z7150,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z459,Z4007,Z459,Z459⟩,⟨Z1241,Z4951,Z1241,Z1241⟩,⟨(R u102 Z2069 102),Z5701,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2982,(R (R Z7422 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z564,Z4251,Z564,Z564⟩,⟨Z1416,Z5096,Z1416,Z1416⟩,⟨Z2253,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2253,Z2253⟩,⟨(R Z3263 u125 125),(R (R Z7567 u24 24) u92 92),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R (R Z7642 u24 24) u92 92),(R u65 Z25 65)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4356 u56 56) u120 120),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1483 29),Z5133,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z167,Z3570,Z167,Z167⟩,⟨Z959,(R (R Z4678 u56 56) u120 120),Z959,Z959⟩,⟨(R (R Z1658 u80 80) u92 92),Z5352,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2524 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z334,Z3764,Z334,Z334⟩,⟨Z1122,Z4838,Z1122,Z1122⟩,⟨(R Z1865 u108 108),Z5541,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7294 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z501,Z4082,Z501,Z501⟩,⟨Z1316,Z4996,Z1316,Z1316⟩,⟨Z2152,Z5778,Z2152,Z2152⟩,⟨(R u124 Z3029 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3393,(R Z7699 u92 92),(R u1 Z42 1)⟩,⟨(R (R Z719 u80 80) u110 110),Z4448,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1506 29),(R (R Z5179 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6510 u92 92),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z190,Z3616,Z190,Z190⟩,⟨Z989,Z4733,Z989,Z989⟩,⟨(R u102 Z1750 102),(R (R Z5408 u56 56) u120 120),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2556 113),(R (R Z6971 u24 24) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3843,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1167,(R (R Z4894 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u102 Z1963 102),Z5597,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2831,(R Z7341 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z522,Z4163,Z522,Z522⟩,⟨(R Z1356 u92 92),Z5042,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2191,(R Z5986 u92 92),Z2191,Z2191⟩,⟨(R u124 Z3089 124),(R (R Z7464 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,Z7795,(R u1 Z89 1)⟩,⟨Z776,Z4516,Z776,Z776⟩,⟨(R u29 Z1557 29),Z5234,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2460 u16 16),Z6778,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z264,Z3688,Z264,Z264⟩,⟨Z1022,Z4756,Z1022,Z1022⟩,⟨(R Z1817 u103 103),Z5449,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3883,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1197,Z4926,Z1197,Z1197⟩,⟨(R u39 Z1996 39),Z5653,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2966,(R (R Z7409 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨Z550,Z4214,Z550,Z550⟩,⟨Z1402,Z5073,Z1402,Z1402⟩,⟨(R Z2236 u108 108),Z6114,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3211,(R Z7494 u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z908,Z4568,Z908,Z908⟩,⟨(R u93 Z1595 93),Z5293,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),(R Z6821 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3726,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1076 93),Z4801,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1833,Z5498,Z1833,Z1833⟩,⟨(R u124 Z2663 124),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z472,Z4023,Z472,Z472⟩,⟨(R Z1252 u120 120),Z4961,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2083,(R (R Z5713 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u124 Z2986 124),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z569,Z4262,Z569,Z569⟩,⟨Z1424,Z5103,Z1424,Z1424⟩,⟨(R Z2266 u60 60),(R (R Z6309 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u126 (R u124 Z3291 124) 126),(R Z7579 u92 92),(R u126 (R u124 Z3291 124) 126),(R u126 (R u124 Z3291 124) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3300,Z7599,(R u1 Z7 1)⟩,⟨Z580,Z4295,Z580,Z580⟩,⟨(R Z1438 u60 60),(R (R Z5111 u56 56) u120 120),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2299 45),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z147,Z3531,Z147,Z147⟩,⟨Z924,Z4587,Z924,Z924⟩,⟨(R Z1628 u24 24),Z5302,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2511 113),Z6850,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3737,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1095,Z4813,Z1095,Z1095⟩,⟨Z1838,(R (R Z5517 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u124 Z2674 124),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z486,(R (R Z4034 u56 56) u120 120),Z486,Z486⟩,⟨(R u93 Z1281 93),Z4973,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z5737,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 Z2991 126),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,(R Z7663 u24 24),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z4406 u56 56) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1489 93),Z5142,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6362,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z178,Z3582,Z178,Z178⟩,⟨Z969,Z4692,Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5367,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3794,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1137,Z4848,Z1137,Z1137⟩,⟨(R Z1870 u108 108),Z5566,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u102 Z2770 102),(R (R Z7304 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z506,(R (R Z4107 u56 56) u120 120),Z506,Z506⟩,⟨Z1328,Z5005,Z1328,Z1328⟩,⟨Z2160,(R (R Z5843 u56 56) u120 120),Z2160,Z2160⟩,⟨(R u124 Z3034 124),(R (R Z7452 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3422,Z7747,(R u65 Z63 65)⟩,⟨(R Z745 u16 16),(R (R Z4456 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5197,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2412 109),(R Z6637 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z998,Z4738,Z998,Z998⟩,⟨Z1762,(R (R Z5427 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u49 Z2577 49),Z7039,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z385,Z3852,Z385,Z385⟩,⟨Z1177,Z4906,Z1177,Z1177⟩,⟨(R (R u102 Z1974 102) u110 110),Z5611,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7376,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z533,(R (R Z4174 u56 56) u120 120),Z533,Z533⟩,⟨Z1362,(R (R Z5053 u56 56) u120 120),Z1362,Z1362⟩,⟨Z2205,Z6006,Z2205,Z2205⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3464,(R Z7829 u108 108),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4535,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),Z5251,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R Z6783 u16 16) u80 80),(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩⟩,⟨⟨(R u102 Z277 102),Z3708,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1034,Z4773,Z1034,Z1034⟩,⟨Z1822,Z5459,Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z7099,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3974,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1229,Z4936,Z1229,Z1229⟩,⟨Z2030,Z5662,Z2030,Z2030⟩,⟨(R Z2971 u62 62),(R (R Z7414 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z557,Z4234,Z557,Z557⟩,⟨(R Z1408 u92 92),(R (R Z5084 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2241,(R Z6187 u24 24),Z2241,Z2241⟩,⟨Z3235,(R Z7518 u92 92),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3309 124),(R Z7614 u108 108),(R u1 Z18 1)⟩,⟨(R Z588 u16 16),Z4322,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1470 29),Z5122,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2304 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z160,Z3540,Z160,Z160⟩,⟨Z931,(R (R Z4657 u56 56) u120 120),Z931,Z931⟩,⟨(R (R Z1632 u16 16) u24 24),Z5314,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u113 Z2515 113),Z6862,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z317,Z3756,Z317,Z317⟩,⟨Z1114,(R (R Z4822 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1850,(R (R Z5528 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z492,Z4050,Z492,Z492⟩,⟨(R u93 Z1293 93),Z4984,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R (R Z5743 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3018,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z35,Z3357,(R Z7686 u24 24),Z35⟩,⟨(R u109 (R u93 Z664 93) 109),Z4422,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z5151,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z6398,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z182,Z3591,Z182,Z182⟩,⟨Z979,(R (R Z4696 u56 56) u120 120),Z979,Z979⟩,⟨Z1712,Z5375,Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z353,Z3811,Z353,Z353⟩,⟨Z1144,(R (R Z4855 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z5573 u56 56) u120 120),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2787,Z7314,Z2787,Z2787⟩⟩,⟨⟨Z510,Z4126,Z510,Z510⟩,⟨Z1333,Z5011,Z1333,Z1333⟩,⟨Z2182,(R (R Z5859 u56 56) u120 120),Z2182,Z2182⟩,⟨Z3042,(R (R Z7456 u16 16) u80 80),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3434,Z7767,(R u65 Z67 65)⟩,⟨Z750,Z4495,Z750,Z750⟩,⟨(R u93 Z1534 93),Z5217,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2433 u103 103),Z6694,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1005,Z4745,Z1005,Z1005⟩,⟨Z1799,Z5437,Z1799,Z1799⟩,⟨(R u49 Z2587 49),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z392,Z3861,Z392,Z392⟩,⟨Z1181,Z4914,Z1181,Z1181⟩,⟨(R u39 Z1980 39),(R (R Z5634 u56 56) u120 120),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u113 Z2921 113),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,Z4190,Z542,Z542⟩,⟨Z1370,Z5061,Z1370,Z1370⟩,⟨Z2212,Z6026,Z2212,Z2212⟩,⟨(R u126 Z3195 126),(R (R Z7477 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z883,(R (R Z4539 u56 56) u120 120),Z883,Z883⟩,⟨(R u93 Z1582 93),Z5261,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z285,Z3715,Z285,Z285⟩,⟨(R Z1040 u92 92),Z4783,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1826,(R (R Z5469 u56 56) u120 120),Z1826,Z1826⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7117 u24 24),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4002,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1235,Z4945,Z1235,Z1235⟩,⟨Z2048,Z5692,Z2048,Z2048⟩,⟨(R u124 Z2976 124),(R (R Z7418 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z561,(R (R Z4239 u56 56) u120 120),Z561,Z561⟩,⟨Z1412,Z5090,Z1412,Z1412⟩,⟨Z2247,(R (R Z6294 u16 16) u80 80),Z2247,Z2247⟩,⟨(R Z3259 u125 125),(R Z7546 u108 108),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R (R Z7635 u24 24) u92 92),(R u65 Z22 65)⟩,⟨(R (R Z613 u80 80) u108 108),Z4352,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1475 29),Z5128,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z164,Z3564,Z164,Z164⟩,⟨Z936,Z4671,Z936,Z936⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z5336 u56 56) u120 120),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2519 113),(R Z6868 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z329,Z3761,Z329,Z329⟩,⟨(R Z1119 u24 24),Z4831,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1857,Z5536,Z1857,Z1857⟩,⟨(R Z2731 u125 125),Z7271,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z498,Z4078,Z498,Z498⟩,⟨Z1309,Z4991,Z1309,Z1309⟩,⟨Z2140,(R (R Z5770 u56 56) u120 120),Z2140,Z2140⟩,⟨Z3025,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R Z7691 u92 92),(R u1 Z39 1)⟩,⟨(R Z695 u16 16),Z4431,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),Z5173,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6490 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z187,Z3613,Z187,Z187⟩,⟨Z985,(R (R Z4718 u56 56) u120 120),Z985,Z985⟩,⟨Z1736,(R (R Z5399 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2553 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z366,Z3823,Z366,Z366⟩,⟨Z1148,(R (R Z4885 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u102 Z1957 102),(R (R Z5583 u56 56) u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u39 Z2807 39),(R (R Z7332 u24 24) u92 92),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z518,Z4147,Z518,Z518⟩,⟨Z1353,Z5036,Z1353,Z1353⟩,⟨(R Z2187 u110 110),Z5966,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u124 Z3079 124),(R (R Z7460 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,(R Z7776 u108 108),(R u65 Z71 65)⟩,⟨(R Z772 u80 80),(R (R Z4500 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),Z5228,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2457 u16 16),(R (R Z6749 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z250,Z3649,Z250,Z250⟩,⟨Z1018,Z4753,Z1018,Z1018⟩,⟨(R Z1813 u103 103),Z5444,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3880,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1193,Z4920,Z1193,Z1193⟩,⟨(R u39 Z1987 39),(R (R Z5643 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2939 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z546,Z4207,Z546,Z546⟩,⟨Z1383,Z5068,Z1383,Z1383⟩,⟨Z2232,Z6102,Z2232,Z2232⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z7487 u16 16) u80 80),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z904,Z4564,Z904,Z904⟩,⟨(R u93 Z1592 93),Z5271,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2497 49),Z6805,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3721,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u29 Z1050 29),(R (R Z4795 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1830,(R (R Z5490 u56 56) u120 120),Z1830,Z1830⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7173 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z465,Z4010,Z465,Z465⟩,⟨Z1244,Z4953,Z1244,Z1244⟩,⟨(R u102 Z2071 102),(R (R Z5704 u56 56) u120 120),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u92 92),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z565,Z4252,Z565,Z565⟩,⟨Z1418,Z5097,Z1418,Z1418⟩,⟨Z2255,(R (R (R Z6303 u16 16) u24 24) u80 80),Z2255,Z2255⟩,⟨Z3264,(R Z7570 u24 24),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,(R Z7644 u24 24),(R u65 Z26 65)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4370,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1484 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R (R Z6347 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z172,Z3572,Z172,Z172⟩,⟨Z960,(R (R Z4679 u56 56) u120 120),Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5353,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z3765,Z340,Z340⟩,⟨Z1131,Z4839,Z1131,Z1131⟩,⟨(R Z1866 u108 108),Z5544,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z7295 u16 16) u24 24) u80 80),(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z502,Z4095,Z502,Z502⟩,⟨Z1321,Z4997,Z1321,Z1321⟩,⟨Z2156,(R (R Z5779 u56 56) u120 120),Z2156,Z2156⟩,⟨(R u124 Z3030 124),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3395,(R (R Z7712 u92 92) u108 108),(R u1 Z43 1)⟩,⟨(R (R Z720 u80 80) u110 110),Z4450,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1508 29),Z5182,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6518 u92 92),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z191,Z3617,Z191,Z191⟩,⟨Z991,Z4734,Z991,Z991⟩,⟨(R u102 Z1751 102),(R (R Z5414 u56 56) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2557 113),(R Z6981 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3845,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1169 u24 24),Z4897,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 Z1966 102),Z5598,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7342 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z524,Z4164,Z524,Z524⟩,⟨(R Z1357 u92 92),(R (R Z5043 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2193,Z5990,Z2193,Z2193⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7465 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3458,(R Z7797 u108 108),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4527,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),Z5236,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2461 u16 16),(R (R Z6779 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R Z269 u38 38),Z3691,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1025,Z4757,Z1025,Z1025⟩,⟨Z1818,(R (R Z5450 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3884,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1198,Z4930,Z1198,Z1198⟩,⟨(R u39 Z1998 39),Z5656,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7410 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z551,Z4215,Z551,Z551⟩,⟨Z1403,Z5076,Z1403,Z1403⟩,⟨(R Z2237 u108 108),(R Z6126 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3216,(R (R Z7505 u24 24) u108 108),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z920,Z4572,Z920,Z920⟩,⟨Z1604,(R (R Z5294 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u113 Z2506 113),(R Z6841 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3729,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1077 93),Z4802,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,(R (R Z5499 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2664,(R (R (R Z7191 u16 16) u80 80) u92 92),Z2664,Z2664⟩⟩,⟨⟨Z475,Z4026,Z475,Z475⟩,⟨(R Z1253 u120 120),(R (R Z4962 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u45 Z2084 45),Z5716,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2987 124),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z573,Z4266,Z573,Z573⟩,⟨Z1425,Z5104,Z1425,Z1425⟩,⟨(R Z2267 u60 60),(R (R Z6310 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u126 Z3293 126),(R (R Z7581 u92 92) u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u126 (R u124 Z3302 124) 126),Z7604,(R u1 Z10 1)⟩,⟨Z581,(R (R Z4298 u56 56) u120 120),Z581,Z581⟩,⟨(R Z1439 u60 60),Z5114,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2300 45),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z148,Z3533,Z148,Z148⟩,⟨Z925,Z4588,Z925,Z925⟩,⟨(R Z1629 u16 16),(R (R Z5303 u56 56) u120 120),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2512 113),Z6855,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3738,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1101,Z4815,Z1101,Z1101⟩,⟨Z1845,Z5521,Z1845,Z1845⟩,⟨(R Z2677 u120 120),(R (R Z7198 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z488,(R (R Z4035 u56 56) u120 120),Z488,Z488⟩,⟨(R u93 Z1286 93),(R (R Z4975 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z5738,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,(R (R (R Z7433 u16 16) u24 24) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R Z7664 u24 24),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4407 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z5143,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z6366,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z179,Z3585,Z179,Z179⟩,⟨Z970,(R (R Z4693 u56 56) u120 120),Z970,Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5368,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3797,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1140,Z4849,Z1140,Z1140⟩,⟨Z1871,Z5567,Z1871,Z1871⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R Z7305 u16 16) u80 80),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z507,(R (R Z4108 u56 56) u120 120),Z507,Z507⟩,⟨Z1329,Z5006,Z1329,Z1329⟩,⟨Z2161,(R (R Z5849 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u124 Z3035 124),(R (R Z7453 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,(R Z7748 u108 108),(R u65 Z64 65)⟩,⟨(R Z746 u16 16),Z4470,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),Z5198,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),(R Z6638 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z218,Z3633,Z218,Z218⟩,⟨Z999,Z4740,Z999,Z999⟩,⟨Z1765,Z5430,Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,⟨Z1178,Z4909,Z1178,Z1178⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5613 u56 56) u120 120),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z2839 u103 103),(R Z7382 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z536,(R (R Z4175 u56 56) u120 120),Z536,Z536⟩,⟨Z1365,Z5058,Z1365,Z1365⟩,⟨Z2209,Z6014,Z2209,Z2209⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3465,(R Z7831 u108 108),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4536,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),Z5253,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u110 110),(R (R Z6784 u16 16) u80 80),(R (R (R Z2487 u80 80) u108 108) u110 110),(R (R (R Z2487 u80 80) u108 108) u110 110)⟩⟩,⟨⟨Z281,Z3710,Z281,Z281⟩,⟨(R Z1036 u92 92),Z4777,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1823,(R (R Z5460 u56 56) u120 120),Z1823,Z1823⟩,⟨(R u113 Z2617 113),(R Z7110 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3978,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1230,Z4937,Z1230,Z1230⟩,⟨(R u39 Z2035 39),(R (R Z5668 u56 56) u120 120),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7415 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z558,Z4235,Z558,Z558⟩,⟨(R Z1409 u92 92),Z5087,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2243,Z6218,Z2243,Z2243⟩,⟨Z3237,Z7530,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R Z7617 u108 108),(R u65 Z19 65)⟩,⟨(R Z591 u16 16),Z4326,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1472 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2305 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z161,Z3542,Z161,Z161⟩,⟨Z932,(R (R Z4658 u56 56) u120 120),Z932,Z932⟩,⟨Z1641,(R (R Z5323 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u113 Z2516 113),(R Z6863 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u39 Z318 39),Z3758,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R Z1116 u24 24),Z4825,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1851,Z5531,Z1851,Z1851⟩,⟨(R u113 Z2713 113),Z7214,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z495,Z4062,Z495,Z495⟩,⟨(R u93 Z1299 93),Z4985,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,Z5746,Z2133,Z2133⟩,⟨(R Z3020 u60 60),(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,(R Z7687 u24 24),(R u1 Z36 1)⟩,⟨Z671,Z4426,Z671,Z671⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5153 u56 56) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6406 u92 92),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z184,Z3594,Z184,Z184⟩,⟨Z980,Z4706,Z980,Z980⟩,⟨(R Z1733 u38 38),Z5376,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2550 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z354,Z3813,Z354,Z354⟩,⟨Z1145,Z4858,Z1145,Z1145⟩,⟨(R u102 Z1951 102),Z5576,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u39 Z2801 39),(R Z7320 u24 24),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z511,Z4134,Z511,Z511⟩,⟨Z1341,Z5014,Z1341,Z1341⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z5865 u56 56) u120 120),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3044,(R (R Z7457 u16 16) u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3437,(R Z7769 u108 108),(R u65 Z68 65)⟩,⟨Z767,Z4496,Z767,Z767⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5218 u56 56) u120 120),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2435,Z6706,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z233 65),Z3642,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1009,(R (R Z4747 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1800,(R (R Z5439 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u49 Z2589 49),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z395,Z3866,Z395,Z395⟩,⟨Z1183,Z4915,Z1183,Z1183⟩,⟨(R u39 Z1981 39),Z5637,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2927 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z543,Z4194,Z543,Z543⟩,⟨Z1375,Z5062,Z1375,Z1375⟩,⟨Z2215,(R (R Z6042 u16 16) u80 80),Z2215,Z2215⟩,⟨(R u126 Z3199 126),(R (R Z7481 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z894,(R (R Z4540 u56 56) u120 120),Z894,Z894⟩,⟨(R u93 Z1583 93),Z5263,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2493 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3716,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1041 u92 92),Z4789,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1827,Z5472,Z1827,Z1827⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7120 u92 92),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4003,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1238,Z4947,Z1238,Z1238⟩,⟨(R (R Z2056 u38 38) u56 56),(R (R Z5694 u56 56) u120 120),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u126 Z2978 126),(R (R Z7419 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z562,(R (R Z4240 u56 56) u120 120),Z562,Z562⟩,⟨Z1414,Z5091,Z1414,Z1414⟩,⟨Z2249,(R (R Z6298 u16 16) u80 80),Z2249,Z2249⟩,⟨(R Z3260 u125 125),(R Z7548 u108 108),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,(R (R Z7640 u24 24) u92 92),(R u65 Z23 65)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z4354 u56 56) u120 120),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1476 29),Z5131,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z165,Z3566,Z165,Z165⟩,⟨Z941,Z4672,Z941,Z941⟩,⟨(R Z1656 u80 80),Z5340,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2521 113),Z6882,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z331,Z3762,Z331,Z331⟩,⟨Z1120,(R (R Z4834 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1860,Z5537,Z1860,Z1860⟩,⟨Z2734,(R Z7277 u108 108),Z2734,Z2734⟩⟩,⟨⟨Z499,Z4079,Z499,Z499⟩,⟨Z1310,Z4992,Z1310,Z1310⟩,⟨Z2150,Z5773,Z2150,Z2150⟩,⟨(R u124 Z3026 124),(R (R (R Z7443 u16 16) u80 80) u92 92),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,(R Z7696 u92 92),(R u1 Z40 1)⟩,⟨Z696,Z4443,Z696,Z696⟩,⟨(R u29 Z1503 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),(R Z6498 u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z188,Z3614,Z188,Z188⟩,⟨Z986,(R (R Z4719 u56 56) u120 120),Z986,Z986⟩,⟨(R Z1737 u38 38),Z5402,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2554 113),Z6958,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3830,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1160,Z4888,Z1160,Z1160⟩,⟨(R u102 Z1960 102),Z5591,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2809 u56 56),(R Z7335 u24 24),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z519,Z4152,Z519,Z519⟩,⟨(R Z1354 u92 92),(R (R Z5038 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2188 u108 108) u110 110),Z5974,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u124 Z3080 124),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨Z87,Z3454,(R Z7777 u108 108),Z87⟩,⟨(R Z773 u80 80),Z4511,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),Z5230,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2458 u16 16),Z6763,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z255,Z3680,Z255,Z255⟩,⟨Z1019,Z4754,Z1019,Z1019⟩,⟨(R Z1814 u103 103),Z5447,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z402,Z3881,Z402,Z402⟩,⟨Z1195,Z4922,Z1195,Z1195⟩,⟨(R u39 Z1989 39),Z5646,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2942 u125 125),(R (R Z7407 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z547,Z4210,Z547,Z547⟩,⟨Z1386,(R (R Z5069 u56 56) u120 120),Z1386,Z1386⟩,⟨Z2233,(R (R Z6110 u16 16) u80 80),Z2233,Z2233⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R Z7488 u16 16) u80 80),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z906,Z4566,Z906,Z906⟩,⟨(R u93 Z1593 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2500 49),Z6817,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z290,Z3722,Z290,Z290⟩,⟨(R u29 Z1051 29),Z4798,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1831,Z5493,Z1831,Z1831⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7188 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z466,Z4011,Z466,Z466⟩,⟨(R Z1250 u120 120),Z4954,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2074,Z5710,Z2074,Z2074⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z567,Z4254,Z567,Z567⟩,⟨Z1419,(R (R Z5098 u56 56) u120 120),Z1419,Z1419⟩,⟨Z2257,(R (R (R Z6306 u16 16) u80 80) u92 92),Z2257,Z2257⟩,⟨Z3274,(R Z7576 u24 24),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,(R Z7651 u24 24),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4378,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),Z5137,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6350,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z174,Z3575,Z174,Z174⟩,⟨Z962,(R (R Z4680 u56 56) u120 120),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5356,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z6931,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z3773,Z343,Z343⟩,⟨Z1132,Z4842,Z1132,Z1132⟩,⟨Z1867,Z5545,Z1867,Z1867⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z7296 u16 16) u80 80) u92 92),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z503,Z4098,Z503,Z503⟩,⟨Z1322,(R (R Z4998 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2157,(R (R Z5785 u56 56) u120 120),Z2157,Z2157⟩,⟨(R u124 Z3031 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R (R Z7714 u92 92) u108 108),(R u1 Z44 1)⟩,⟨(R (R Z721 u80 80) u110 110),Z4452,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1527 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z6554,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z192,Z3618,Z192,Z192⟩,⟨Z992,Z4735,Z992,Z992⟩,⟨Z1753,Z5421,Z1753,Z1753⟩,⟨(R u113 Z2558 113),(R Z7021 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3847,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1170 u24 24),(R (R Z4900 u56 56) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u102 Z1969 102),Z5601,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2835 u120 120),(R Z7347 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z529,Z4166,Z529,Z529⟩,⟨Z1358,Z5046,Z1358,Z1358⟩,⟨Z2197,Z5994,Z2197,Z2197⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7466 u16 16) u80 80),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R Z7800 u108 108),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4528,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),Z5242,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2469,(R (R Z6780 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R Z270 u38 38),Z3703,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1027,Z4761,Z1027,Z1027⟩,⟨Z1819,Z5453,Z1819,Z1819⟩,⟨(R u113 Z2613 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,⟨Z1199,Z4931,Z1199,Z1199⟩,⟨(R u39 Z1999 39),Z5657,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R (R Z7411 u16 16) u24 24) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z554,Z4227,Z554,Z554⟩,⟨Z1405,Z5077,Z1405,Z1405⟩,⟨(R Z2238 u108 108),Z6154,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3232,(R Z7511 u24 24),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z139,Z3527,Z139,Z139⟩,⟨Z921,(R (R Z4574 u56 56) u120 120),Z921,Z921⟩,⟨Z1606,Z5297,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6847,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z294,Z3730,Z294,Z294⟩,⟨(R u93 Z1082 93),Z4803,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,Z5502,Z1835,Z1835⟩,⟨(R u124 Z2668 124),(R (R Z7192 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z476,Z4027,Z476,Z476⟩,⟨Z1254,Z4965,Z1254,Z1254⟩,⟨(R u45 Z2089 45),Z5732,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z2988 124),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z574,Z4270,Z574,Z574⟩,⟨Z1427,Z5108,Z1427,Z1427⟩,⟨(R Z2268 u60 60),(R (R Z6311 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u126 Z3294 126),(R Z7587 u92 92),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36323 ok36323)
