import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s13438 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 130856380121176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8117540287063797563540) (lf 3506479) (lf 6442827820)) (node (lf 729109) (lf 1024093) (lf 7516479518) (lf 117655261069358)) (node (lf 135252212498582) (lf 136904835899593) (lf 117655261069379) (lf 9372081008709192351820)) (node (lf 57730333745221) (lf 140204444672215) (lf 1144024264971190302) (lf 891820483057057800))) (node (node (lf 1006706695) (lf 9076770979996205891734) (lf 3342675) (lf 1117009263874179116)) (node (lf 1400995) (lf 12986944728738600517712) (lf 138551552344108) (lf 9371864822732938641460)) (node (lf 499765) (lf 139104127639757) (lf 1144050653250650179) (lf 136347495825504)) (node (lf 15772262603) (lf 1024123) (lf 1135024762163740702) (lf 15972810760))) (node (node (lf 2080497671) (lf 8120967257) (lf 3490145) (lf 1135006070465789998)) (node (lf 57727112241189) (lf 1925283) (lf 954873077803057219) (lf 9298122883533751631926)) (node (lf 1614019) (lf 62129856946257) (lf 136347495268382) (lf 127553751547918)) (node (lf 1062970472097464516) (lf 1148555360443678942) (lf 6442811432) (lf 129753378816036))) (node (node (lf 3691241495) (lf 1810635) (lf 3416479) (lf 1135017065582231598)) (node (lf 12282405043) (lf 15369543845) (lf 112163273048140) (lf 9372062992111659581512)) (node (lf 6912925767) (lf 136905641320629) (lf 954862082686615582) (lf 14496522328)) (node (lf 62128917192777) (lf 3473693) (lf 1135019264605519912) (lf 118760409858116)))) (node (node (node (lf 1204359) (lf 9003002018649834291348) (lf 3522875) (lf 139646432821292)) (node (lf 156136825651220) (lf 1826911) (lf 10939121704) (lf 136347495694382)) (node (lf 991287) (lf 1925227) (lf 10939662432) (lf 1135023662652194900)) (node (lf 48933703852041) (lf 140204310421687) (lf 112157702848542) (lf 13153894408))) (node (node (lf 13355901063) (lf 5973401685) (lf 3359063) (lf 136347495694380)) (node (lf 88255274378863047984037892) (lf 1585320401323098192) (lf 138546786975779) (lf 1135006070466150452)) (node (lf 1024061) (lf 138554371817676) (lf 6442778654) (lf 1135043453861691504)) (node (lf 44535388872717) (lf 14020088513050675216444) (lf 138546787385374) (lf 9932767252))) (node (node (lf 10134659219) (lf 136903762026697) (lf 3309923) (lf 954863182198259758)) (node (lf 7046766629) (lf 7315693637) (lf 109957605818435) (lf 1144014369366736950)) (node (lf 1613893) (lf 1657386792527921232) (lf 100059182383134) (lf 747687708499165220)) (node (lf 5033746447) (lf 3326211) (lf 6442827816) (lf 11140726822))) (node (node (lf 47832447049751) (lf 1826971) (lf 3359103) (lf 112156629106734)) (node (lf 1482805) (lf 16577798375) (lf 1135019264605519939) (lf 9150539935839179931724)) (node (lf 1646665) (lf 139104933028021) (lf 1116991671687872542) (lf 1108015261108060268)) (node (lf 102158438002440724053245970) (lf 3408159) (lf 117654187327528) (lf 1062958370958999622)))) (node (node (node (lf 7158066364012550996100) (lf 103367511432038939215151126) (lf 3195205) (lf 918844280247222316)) (node (lf 1288081174635470870) (lf 6510338079) (lf 10939662376) (lf 138546787516462)) (node (lf 1405189058061565992) (lf 1941613) (lf 136352529055840) (lf 1144030862041284692)) (node (lf 99135754527527676485861384) (lf 2039929) (lf 116554675683358) (lf 118753162035208))) (node (node (lf 9740205152082650513412) (lf 5973401673) (lf 3391835) (lf 1135043453861691436)) (node (lf 1026919682161262724) (lf 1892581) (lf 107214464090164) (lf 900819987475267638)) (node (lf 4228243487) (lf 69826572574767) (lf 98959536521246) (lf 90170355646472)) (node (lf 100344237589254090412032012) (lf 139105000063196) (lf 139646433361950) (lf 129752439291926))) (node (node (lf 172037) (lf 136354006204616) (lf 3482023) (lf 1116992771199516718)) (node (lf 11068532857727317475340) (lf 15906709733) (lf 1117002671837872200) (lf 9371900862525073948744)) (node (lf 97926681115941660810297348) (lf 2007157) (lf 117653515911198) (lf 1062940781927301158)) (node (lf 6510223437) (lf 3514795) (lf 100062001020968) (lf 891820483728162884))) (node (node (lf 117657878806662) (lf 6510321749) (lf 3506559) (lf 1144026463994478638)) (node (lf 134152566751396) (lf 16040911047) (lf 963886874261880899) (lf 9298122895628379537484)) (node (lf 40136939708425) (lf 9150688575524852891828) (lf 954863182198259742) (lf 82468740972552)) (node (lf 64327403610181) (lf 3522847) (lf 136347495694376) (lf 1062968266563715152)))) (node (node (node (lf 4630683653) (lf 135804250415255) (lf 3490125) (lf 1135017065582231596)) (node (lf 352291) (lf 778271) (lf 10939531308) (lf 1144052852273938478)) (node (lf 1007679) (lf 68727060930637) (lf 136347495825475) (lf 1117010363386036310)) (node (lf 118760746303684) (lf 136905775456473) (lf 1144030862041055262) (lf 14496235528))) (node (node (lf 5167751181) (lf 5973385289) (lf 3375457) (lf 963869282075574318)) (node (lf 126456052375714) (lf 1925351) (lf 918834384642531382) (lf 9371864823832450269238)) (node (lf 565315) (lf 139654017663206) (lf 116553870049310) (lf 129752774836232)) (node (lf 1062970472097464516) (lf 14093884496544365527102) (lf 109955994976296) (lf 11006509092))) (node (node (lf 117110136283283) (lf 778323) (lf 3187075) (lf 963880277192015918)) (node (lf 11142112669538808283150) (lf 16443613413) (lf 954875284275494988) (lf 1144024264971386952)) (node (lf 8412670172896167502018) (lf 68727597867061) (lf 138546786975774) (lf 13288562758)) (node (lf 7584096337) (lf 3178765) (lf 1135017065582231592) (lf 1044942872669454404))) (node (node (lf 5972877333) (lf 8389369941) (lf 112155286855710) (lf 1117009263874179118)) (node (lf 3691307031) (lf 15503777959) (lf 1117009263874179139) (lf 1144026463994642508)) (node (lf 57729259986953) (lf 66528440279127) (lf 109957605818398) (lf 1062939679260966920)) (node (lf 102762974726248130400632852) (lf 3391789) (lf 98959536537644) (lf 15838576720))))) (node (node (node (node (node (lf 1106053) (lf 134154915053656) (lf 1106053) (lf 1106053)) (lf 9003002018649834406036) (lf 3277113) (lf 7516569644)) (node (lf 729097) (lf 14832804045) (lf 136347495456798) (lf 1117010363385823278)) (node (lf 8120623157) (lf 1117020816129425608) (lf 1117010363385823299) (lf 963886876006727764)) (node (lf 48933166948361) (lf 140204444672183) (lf 954875276826345502) (lf 107757508788232))) (node (node (lf 1543626759) (lf 9076798002144061472918) (lf 3391829) (lf 117654187327532)) (node (lf 1466531) (lf 1585320401457348696) (lf 98959536537635) (lf 963869283820683316)) (node (lf 8389107765) (lf 139104127590605) (lf 1144052852273938499) (lf 138546787516512)) (node (lf 13758980235) (lf 1040507) (lf 1144031961552699422) (lf 16375513096))) (node (node (lf 3154239495) (lf 119311441764553) (lf 3514795) (lf 1144013269854748718)) (node (lf 2751782921) (lf 1990851) (lf 954873085252239432) (lf 100063075106870)) (node (lf 1630403) (lf 1657386792662171752) (lf 138546786959390) (lf 129752774836238)) (node (lf 129757137707204) (lf 3162371) (lf 7516553256) (lf 130852890460196))) (node (node (lf 5838725143) (lf 2056413) (lf 3473789) (lf 1144024264971190318)) (node (lf 12148170899) (lf 7047274535) (lf 112157702848579) (lf 9372081006510169096264)) (node (lf 5839052807) (lf 139104664576213) (lf 963869282075574302) (lf 1062977065811017832)) (node (lf 1728595) (lf 3490077) (lf 116554675683368) (lf 129755526299716)))) (node (node (node (lf 1597575) (lf 1761367) (lf 3350935) (lf 963869282075574316)) (node (lf 156136825651212) (lf 6510338135) (lf 109964249595944) (lf 138546787385390)) (node (lf 434217) (lf 16040960235) (lf 7516979267) (lf 1144030862041153620)) (node (lf 57729796874249) (lf 140204310323415) (lf 1117004865827602462) (lf 108857020432392))) (node (node (lf 13356032135) (lf 53332287348809) (lf 3424599) (lf 138546787385388)) (node (lf 88255274414891845003001860) (lf 843877) (lf 918833285130903604) (lf 1116991671688364084)) (node (lf 4228309039) (lf 138554371768524) (lf 7516520478) (lf 1144050653250650224)) (node (lf 59928820162573) (lf 14020088513050138345532) (lf 139646433230878) (lf 91269531746326))) (node (node (lf 7748434236364146507923) (lf 119311374647496) (lf 3285391) (lf 963870381587218478)) (node (lf 7046766601) (lf 7852564549) (lf 109964249792584) (lf 918844282663174216)) (node (lf 46734412161093) (lf 7986896979) (lf 109955994992670) (lf 972867689868099620)) (node (lf 7449698319) (lf 3416479) (lf 1135006070465789992) (lf 127554489745446))) (node (node (lf 118209782145171) (lf 1728715) (lf 3383707) (lf 112157702848558)) (node (lf 7852171301) (lf 15638257863) (lf 1135019269370642508) (lf 9371900864724097204300)) (node (lf 44535120453701) (lf 136905641074869) (lf 1135006070465789982) (lf 15973179502)) (node (lf 14430150867) (lf 3440927) (lf 117655261069352) (lf 118760544075846)))) (node (node (node (lf 872488965) (lf 103367511432038939215052822) (lf 3293509) (lf 954873077803057196)) (node (lf 1288081174635470862) (lf 8523604055) (lf 109964249595948) (lf 139646433361966)) (node (lf 516157) (lf 68727060930667) (lf 138546787385411) (lf 9372062998708729348180)) (node (lf 119310502125765) (lf 8121147509) (lf 116555749425182) (lf 127550328799240))) (node (node (lf 2885787659) (lf 53332287332425) (lf 3490139) (lf 819754091852234798)) (node (lf 30239724199943) (lf 1925349) (lf 98963563241524) (lf 900819988549009462)) (node (lf 8523341871) (lf 7584210991) (lf 100059182366750) (lf 91269867290632)) (node (lf 100344827939109294114947084) (lf 1139548161054703836) (lf 1135043453861691422) (lf 8560036937906308562980))) (node (node (lf 434197) (lf 778333) (lf 3277173) (lf 1135007169977434158)) (node (lf 11068532865973856059404) (lf 16443580645) (lf 1135017065582231619) (lf 963880277863219272)) (node (lf 97926681115943859833552900) (lf 68727597867123) (lf 6442827806) (lf 1062957274601717828)) (node (lf 7583965261) (lf 3383707) (lf 918844280247222312) (lf 8560181070686570725444))) (node (node (lf 117659959222418) (lf 6510321741) (lf 112163272884259) (lf 963886874261880878)) (node (lf 134152566751380) (lf 16040911015) (lf 116554675683395) (lf 9371909871923351961676)) (node (lf 57729796874311) (lf 2023543) (lf 100062001020958) (lf 10066509832)) (node (lf 64327403610133) (lf 3260709) (lf 138546787385384) (lf 1098997064119550032)))) (node (node (node (lf 4630814725) (lf 135804116066455) (lf 3539277) (lf 963882476215304236)) (node (lf 417827) (lf 8523603999) (lf 6442999852) (lf 900818887963639860)) (node (lf 11585104751533025017898) (lf 68727060930605) (lf 138551552344176) (lf 1135024762163953750)) (node (lf 127556839325892) (lf 136905641238745) (lf 117654187327518) (lf 1062977062656868360))) (node (node (lf 9887797121270128132100) (lf 8120901717) (lf 3408225) (lf 98962489376814)) (node (lf 126455045701766) (lf 1892547) (lf 100062001127478) (lf 9150539923744552026166)) (node (lf 581699) (lf 16040935654) (lf 117653515894814) (lf 130852286480392)) (node (lf 120960038027460) (lf 140204511772910) (lf 112155286667304) (lf 118758262374436))) (node (node (lf 98966046916740) (lf 12765696389844770111562) (lf 3219847) (lf 109957605818414)) (node (lf 11142328850567594852390) (lf 15906676933) (lf 963882483530252364) (lf 1117002666804641864)) (node (lf 8412634141899923931268) (lf 68727329169461) (lf 139646432821278) (lf 127553751547984)) (node (lf 53331750395977) (lf 3375389) (lf 963882476215304232) (lf 1062957271447371844))) (node (node (lf 188425) (lf 761941) (lf 116553870237726) (lf 1135023662652096558)) (node (lf 100617260679318) (lf 66528037642341) (lf 1144030862041055299) (lf 1117004865827897420)) (node (lf 48933703852101) (lf 66528440148023) (lf 109958679560222) (lf 11006148616)) (node (lf 134704738771141) (lf 3457325) (lf 100059182383148) (lf 1099009158747635792))))) (node (node (node (node (node (lf 1204357) (lf 134156257230956) (lf 1204357) (lf 1204357)) (lf 9002984002601856041108) (lf 3359035) (lf 136347495284780)) (node (lf 1269907) (lf 16980353237) (lf 138546787147806) (lf 1135024762163740718)) (node (lf 450601) (lf 136355080093924) (lf 1117010368419266646) (lf 9150548947436481200212)) (node (lf 57729259970569) (lf 136905775308983) (lf 963882476215304222) (lf 972885277557686280))) (node (node (lf 2617434119) (lf 1777753) (lf 3424597) (lf 1144031961552699436)) (node (lf 1351717) (lf 1585320401457348688) (lf 6442999854) (lf 9298122882434240004148)) (node (lf 499757) (lf 138554371817700) (lf 3087335454) (lf 139646433362016)) (node (lf 1679437) (lf 2072827) (lf 7516979230) (lf 675621313334919188))) (node (node (lf 3154370575) (lf 136903762043093) (lf 3539297) (lf 900819985864507438)) (node (lf 7046766631) (lf 8929278100447367282850) (lf 963880284506996808) (lf 1116992771199860790)) (node (lf 1663171) (lf 1657386792662171728) (lf 139646432804894) (lf 9933119508)) (node (lf 5436399631) (lf 3187075) (lf 138546786959400) (lf 134151425392676))) (node (node (lf 5838659591) (lf 1810587) (lf 3506557) (lf 954875276826345518)) (node (lf 16308936883) (lf 7986798631) (lf 112163273179212) (lf 7896161338824648720460)) (node (lf 1035937878814244998) (lf 139104664576181) (lf 98962489376798) (lf 1071984265065775208)) (node (lf 5839167571) (lf 3522845) (lf 116555749425192) (lf 130855037943876)))) (node (node (node (lf 1597579) (lf 65426781003799) (lf 3547567) (lf 98962489376812)) (node (lf 1288063580368977934) (lf 794719) (lf 112163272884264) (lf 139646433230894)) (node (lf 991285) (lf 15906726091) (lf 13087146080) (lf 1117009263874408532)) (node (lf 57730333745161) (lf 140204310323383) (lf 1135019264605519902) (lf 1044943972181000200))) (node (node (lf 4899020807) (lf 66526963769431) (lf 3490135) (lf 139646433230892)) (node (lf 125356406513826) (lf 942181) (lf 963869282075697204) (lf 1135006070466281524)) (node (lf 4228309023) (lf 1957999) (lf 138546786926622) (lf 1144052852273938544)) (node (lf 59928551661581) (lf 139105000128748) (lf 136347495825438) (lf 10066984982))) (node (node (lf 1220629) (lf 136354006221012) (lf 3408241) (lf 100062001020974)) (node (lf 3154485291) (lf 7852564517) (lf 109958679560259) (lf 9298077857433082495048)) (node (lf 46734143692805) (lf 16577896691) (lf 112155286683678) (lf 11007123492)) (node (lf 12322920488879407054918) (lf 3449251) (lf 918834384642424872) (lf 129753513033766))) (node (node (lf 118209782145159) (lf 1663131) (lf 3408255) (lf 1117004865827602478)) (node (lf 134702322573461) (lf 15638257831) (lf 1144026463994478659) (lf 963882477960216652)) (node (lf 48933166964805) (lf 139104664461493) (lf 1144013269854748702) (lf 16846274670)) (node (lf 14430134419) (lf 3473695) (lf 1135024762163740712) (lf 129755660517446)))) (node (node (node (lf 1409392645) (lf 135804250415303) (lf 3457353) (lf 963880277192015916)) (node (lf 303139) (lf 6376054815) (lf 112163272884268) (lf 1135043453861691438)) (node (lf 499755) (lf 68726792478765) (lf 138551552344160) (lf 9372081013107238862932)) (node (lf 128106595147973) (lf 13872496543863466164312) (lf 1117009263874179102) (lf 655368))) (node (node (lf 3020005387) (lf 66526963769429) (lf 3539291) (lf 918833285130780718)) (node (lf 56628540203047) (lf 1876163) (lf 1135006070465912884) (lf 7896125297933001785398)) (node (lf 8523341855) (lf 7449927727) (lf 109955994976286) (lf 10402529288)) (node (lf 100344827939107644646129676) (lf 14093884496544902529118) (lf 1144050653250650142) (lf 91270471270436))) (node (node (lf 696341) (lf 761939) (lf 3424633) (lf 1144014369366392878)) (node (lf 11068532865973856010252) (lf 15638241477) (lf 1144024264971190339) (lf 963880278936961096)) (node (lf 117111747322053) (lf 68727597867109) (lf 7516569630) (lf 13154345028)) (node (lf 6510223433) (lf 3178761) (lf 109958679560232) (lf 108864805060676))) (node (node (lf 117659959222406) (lf 8389402717) (lf 2953076766) (lf 116554675683374)) (node (lf 134152566636692) (lf 16577781959) (lf 116561319559252) (lf 112157703012428)) (node (lf 44535120453641) (lf 69827109511255) (lf 100063074762782) (lf 747687700647411720)) (node (lf 64327135043605) (lf 3309861) (lf 139646433230888) (lf 14496235600)))) (node (node (node (lf 11074183301) (lf 9076798002144061571270) (lf 3359055) (lf 112156629106732)) (node (lf 1351843) (lf 17114587351) (lf 13087014956) (lf 900818889037381684)) (node (lf 1466523) (lf 62129722466349) (lf 139646433361987) (lf 1144031961552912470)) (node (lf 127557845983428) (lf 136905708437720) (lf 117655261069342) (lf 15570108424))) (node (node (lf 25840603750411) (lf 66526963769417) (lf 3440993) (lf 98963563118638)) (node (lf 2751782949) (lf 1892515) (lf 1135007169977540662) (lf 963870382258569270)) (node (lf 614467) (lf 17047609578) (lf 6442811422) (lf 1269768)) (node (lf 129756131049668) (lf 140204511772894) (lf 116553870049320) (lf 8707908128071660404772))) (node (node (lf 116558232961156) (lf 1827037) (lf 3375485) (lf 109958679560238)) (node (lf 11142328850567594852366) (lf 15906676901) (lf 112161125564492) (lf 1135017065582559304)) (node (lf 1630279) (lf 112434676557187077582258228) (lf 900818886352863262) (lf 129752774836304)) (node (lf 62127843418185) (lf 3391773) (lf 112156629106728) (lf 13153992772))) (node (node (lf 729111) (lf 8389369933) (lf 117653516083230) (lf 1144030862041055278)) (node (lf 135252212596902) (lf 66528037642313) (lf 117654187327555) (lf 1135019264605814860)) (node (lf 57729796874309) (lf 69826975031351) (lf 1117002666804314142) (lf 1044926379994693640)) (node (lf 134704470204565) (lf 3506477) (lf 116553870065708) (lf 15972810832))))) (node (node (node (node (lf 1597573) (lf 9003002017000365523092) (lf 3391803) (lf 138546786975788)) (node (lf 1269899) (lf 16980353229) (lf 139646432993310) (lf 7516979246)) (node (lf 8120623145) (lf 128108541542600) (lf 1135024762163740739) (lf 116555749523540)) (node (lf 57730333810761) (lf 140204310421719) (lf 112156629106718) (lf 1044942872669356040))) (node (node (lf 11208417415) (lf 53332287348821) (lf 3539285) (lf 7516979244)) (node (lf 29140078370853) (lf 1585320401457315920) (lf 13087014958) (lf 98963563479092)) (node (lf 8389107757) (lf 130307833233612) (lf 112155286634526) (lf 1144052852273938528)) (node (lf 59928820162629) (lf 2089211) (lf 136347495694366) (lf 8781388850795878055956))) (node (node (lf 1543675923) (lf 136903762043081) (lf 3162467) (lf 918834384642424878)) (node (lf 2751766537) (lf 1876069) (lf 109957605818403) (lf 1135007169977778230)) (node (lf 1728707) (lf 1657386792662138960) (lf 98959536537630) (lf 1062934734277804054)) (node (lf 7449747471) (lf 3293443) (lf 100059182383144) (lf 1062940778772955174))) (node (node (lf 5838921751) (lf 1827027) (lf 3539325) (lf 963882476215304238)) (node (lf 12282388627) (lf 16040927463) (lf 1117004870861127756) (lf 954875277631717452)) (node (lf 8486466154191170060422) (lf 139104933028053) (lf 98963563118622) (lf 1071986464089030764)) (node (lf 7718232147) (lf 3359007) (lf 1135023662652096552) (lf 1044943972181082182)))) (node (node (node (lf 1597587) (lf 103366625961301253300994070) (lf 3178821) (lf 100062001020972)) (node (lf 1288081172555022350) (lf 8523620447) (lf 13087014952) (lf 136347495825454)) (node (lf 991273) (lf 16040943787) (lf 136347495694403) (lf 1135023662652325972)) (node (lf 99135754527527676485877828) (lf 140204310192311) (lf 1144026463994478622) (lf 13288128520))) (node (node (lf 4899282953) (lf 6510288983) (lf 3359067) (lf 138546787516460)) (node (lf 125355399856260) (lf 106994141370981130044981282) (lf 98962489499700) (lf 1144013269855240244)) (node (lf 8523341879) (lf 8523751535) (lf 3087368222) (lf 10401988616)) (node (lf 100344827939109294114947140) (lf 139105000128732) (lf 138546787516446) (lf 118757322850326))) (node (node (lf 172051) (lf 136354006221000) (lf 3457393) (lf 100063074762798)) (node (lf 11068532865973856059428) (lf 6778560549) (lf 109964249923656) (lf 954873079682203720)) (node (lf 97926681079912863791333380) (lf 9224480056519836713138) (lf 116553870065694) (lf 1044926383417786406)) (node (lf 12322920488879407054862) (lf 3482023) (lf 963870381587218472) (lf 130853024677926))) (node (node (lf 100065692762246) (lf 1810525) (lf 3473791) (lf 1135019264605519918)) (node (lf 99517749035156) (lf 16577847527) (lf 1144026468625399884) (lf 9150548943038434689100)) (node (lf 57729259987013) (lf 139104664330421) (lf 918834384642424862) (lf 81369229328392)) (node (lf 1744981) (lf 3490079) (lf 7516979240) (lf 1044953867785797712)))) (node (node (node (lf 4630618117) (lf 119311441649815) (lf 3457357) (lf 109957605818412)) (node (lf 319523) (lf 1040479) (lf 6442811427) (lf 1144050653250650158)) (node (lf 1007677) (lf 68727060930661) (lf 139646433230915) (lf 1135024762163822678)) (node (lf 128107668906183) (lf 136905775554793) (lf 1135023662652096542) (lf 1044953867785797640))) (node (node (lf 3020005381) (lf 6510288981) (lf 3318163) (lf 954862082686615598)) (node (lf 88859811120682653817520134) (lf 1876131) (lf 1144013269854871604) (lf 918834385984782390)) (node (lf 1597507) (lf 8523735087) (lf 112155286667294) (lf 127553751547912)) (node (lf 130306960629957) (lf 14093884496544902398014) (lf 1144052852273938462) (lf 107763145932836))) (node (node (lf 5704687637) (lf 761931) (lf 3449251) (lf 954873077803057198)) (node (lf 61026049810447) (lf 15638241445) (lf 1144024269602144328) (lf 1135017065582428232)) (node (lf 117111747289221) (lf 68727597867093) (lf 136347495284766) (lf 1062958374113345606)) (node (lf 7583965257) (lf 3211529) (lf 1117002666804314152) (lf 972885277557784644))) (node (node (lf 188437) (lf 794717) (lf 109955995164702) (lf 116555749425198)) (node (lf 1499191) (lf 16577781927) (lf 116555749425219) (lf 1135019264605683788)) (node (lf 48933166964745) (lf 69827109511223) (lf 1135007169977434142) (lf 1044925280483049480)) (node (lf 102762089264516544363790356) (lf 3162407) (lf 138546787516456) (lf 1062977062656868432)))) (node (node (node (lf 13221798021) (lf 9076798002144061571222) (lf 3457359) (lf 116554675683372)) (node (lf 1368227) (lf 12986944728738600517712) (lf 13087146028) (lf 7896125296833490157620)) (node (lf 137450900242586) (lf 68726792233005) (lf 1135043453861691459) (lf 9372081014206750490710)) (node (lf 630859) (lf 1121531563521933528) (lf 1117010363385823262) (lf 15838576648))) (node (node (lf 2080497675) (lf 6510288969) (lf 3473761) (lf 1116991671687872558)) (node (lf 22542605918217) (lf 1925315) (lf 918844288233209928) (lf 963870383332311094)) (node (lf 680003) (lf 17047609574) (lf 7516553246) (lf 129752774836236)) (node (lf 129757137707210) (lf 140204511707358) (lf 117653515894824) (lf 127554355527716))) (node (node (lf 1237015) (lf 1810643) (lf 3391869) (lf 1117002666804314158)) (node (lf 1466419) (lf 16443547813) (lf 112156629106755) (lf 1144024264971518024)) (node (lf 6912811079) (lf 112434676557187076642734132) (lf 918833285130780702) (lf 1062968269717995608)) (node (lf 62128917192781) (lf 3440925) (lf 112157702848552) (lf 8560262135479863541828))) (node (node (lf 172041) (lf 761933) (lf 6442999838) (lf 117654187327534)) (node (lf 135252212596886) (lf 66528037642281) (lf 117660831187030) (lf 1144026463994773580)) (node (lf 44535120437257) (lf 140204444672243) (lf 1135017065582231582) (lf 11140382728)) (node (lf 9003002018649834406084) (lf 3359023) (lf 117653515911212) (lf 129756868477016))))))
set_option maxRecDepth 524288 in
private def p13438 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x56c0ac800302ce091412f40138ea2071c3b380130e8e09b413281bf023a07143ab82f101f200943b180fb105617340d4875280271d4400980211112021401883d707aa10440e28757032a0cfc05b80f700dd065615582e305ca1d8c3b4821b032a10cc3a9408582ea062c0c487570ec6065c3af406f810a07143ab802900dd22260618750910f0a6c04940c181821ee217cc28102520eaa015c02b05f1211614d884508d220b2442c02700f61d1a441c2d1060d1d2e1c0821c8107020c3a54087823a0bb41828835010e0da400e80f2822b0a4408a4087810a021c057809d056a0042440c063011d02ae14280aa90ff00e4045436d83a209cc01c808b10860db216dc2db05b207fa43ec277109921ee14783a304ee0f0a100c1eb048608021b6c27303650d961b2836d05890dde1478377104e0a8a1bbc12f06ed045604980d587ce0a8a068c0d5022a034243cc7d90f2605c43f341f983ca08a40fc487787020bde14e83bc83db0bdc05c404b83da012a06ec0cd008a037243ac33110e704d414d83b890e30b74057486f85020c6c1a183aa90a70134429486d84fa0eaa231c0dd08030fbc2004343819a117423183ff07f6113c06d80cf01820d0a435c0ad05be0b741d94377851e0dda069c0cd01a510ae13e842a8367067c0d9486986d20eba433c25903f121961e382ae86eb0a4c1ba4855852e21521abc46706ad218e091835b075110b6216821090c30a6409a885490bf0cc41dc485d81c203ca422c29b1089216e101826b037d216617980b890af0f8c1dc4855865e0ee21bac375076d214e1a880f2839f067c0e7485187da073a41cc31b081a20e4067484f866e0ee2426c0530111212e0f581fe86af0d5c17a4849880e11c2423c37d076d2116097837786ee0eda421c41707c110b6216847090830b7c056483d80be0dcc07f483585ae02b2415c2d51079054600d82cd10320542018c013004200c2166c0eb05992046167814e859b0b3404a43d981c203fa0adc19502b50be617c80ba85c3000401dc3d90075070e17080ae837b06f413081c288d710e4151446187ca022a22cc2a3078610ea228c0e101dd112617b80ba888707f40784441848208bc38c443788420f6a21ac20104d606ea219c1a9029d059e178816688632034206442f85e602ea0f9c27703e510ae1d0842a81570e9441a4095812a02aa0a9c13902a50ede1d183b6876b0e8c1da440d874220421d4c3a107510eae1d083aa87730e8c1dc43f1881a0fc21f2c40d07c9101e22184068833110c220440b888610621e4c40b07910f1e21b83c6882f114420b441588a210521e1c4610785046e230811a884311ac210400188b20002157c449055d096e21a825a884310bc12d44078866096a1e1c43104b507a621081e88237101c08d4001878600021e3c3c700010f261e4800087630e941d843f7853220aa0dbc141036d05660a081588097021402543bd874e0ef21dfc3a7077d02ee04f80ba8173027c05c40b1813a02c2056c09d015902be04e80ae875f0e941d743ad874a0eb20b3c14302cd0ece1d283b285eb04a41fb415b8282056a10dc2f5043520fe00882bb017520a6177830b0589108e2308422816f025c05b42238446108a0cbc029032d086e0a180290436059a202c28304050c0e147882885d711ac202811a84bf0bac181420985720c12102c20504be082210bc3850441065e1758143032e085a181c2d5060520f60ca830686070654181483b86160cea133c3dd07d1088e230843b0541054609c82cb03e20542110c22104ce088a10fc1eb043d009604b8024842f085c0b34263800601c2012c2e3004a02da03ac26304ba0ef2039c075001201ca195c38307750ca619582b3065120e623183fb88a20fea22ac0cd01b90126024807088a7046c22a845c8813046c206840888970fcc225845288bf038408f4457867e0f52212c457084911361d0844c85cf0b9c182445588d610121e5c45f079610ec15143cd879a11520a7c139029d20de132826d037502a604a80a8906b0dbc1d7483380920172418c28302aa06ea417c3a7053a0e3c1de482d825a0184048482b82620114049442b824e0c7c1d543eb842210ac1f541f3854607cc04443b1850e0ec21bfc1d9065e1ff21a6c3a5075e0ec41a682d905890d3e1d3837f077a099c1a74829854a0ee4413c3e30871056616a8158904b0a0c0df439f86d60e7a411c0e101f90f061d383c08807112c20141b785b606dc0ac4413886e104a0b2c2eb028605921f3c82307cd0fb61e783ec904711ac21c48218506080240fc81b054920760f58206883b11ac20e445b874a0ec2208c45b082110a62358428883f0f7421d43cf879e107a1fcc46107f1206e406843a885b110c216442b879a10aa40cc413086e0fd21ddc3a70775205e1858324902b0f44232444f879e113a408c12510210d661f1845c814704841ac40a18142028c08f43f787420fda1acc3a105020d641d443dd88c20f72409c04d06a2080a408c28106360eaa223c28101110f4e1e9842904210fde14083a8867f11641fb433d867a0ae419f43c5878a111c15743ff88d60ffa407c1eb040511361a283ab089a2036230845e901711ac1f34809812611a623883ef88860fba1f1c46b08d10f461e883e2900f076437dc28d05490aa60ec81d10df50a9e1548253054d) (ReplayFast.packedGroup 6 0x17bc0a887e1034a07bc0a9c7bb1006006c166881902a50546119822b0bca088c2f540eb82a217542f7823f02a203ac3ff831f0b85054607583190ffe0c6403ec8050f821f8c0a8816d0fda086c03e87b081d7174c2ee823f0bbe1ffc18d85ba80630e5c16882d505ae0c041cc82a1075a17642f9823f075a17842ec85f7072207743dc87f10fe61f5c18e80eb029600c422582ac85430c041cb82d1075a0b5416b83990542179c1b3c28306cd0a861d685d90be617b42fb81e1051a09c4150843b07ba0db42e580f5009a022409285c48bdb08ac11985ed0bce088e141884a83f309c4145822303f1214e030812d07c12146140829f10360bd2427c43b101a21363be82f8908f1ce41338090907f0a4c13380ac868b0d14227843e907b09041534839808a214241bc121011120d609980a880d304b40344833824221f2012c2750049038e14780e305451e5e3c2817d0f2d20ae092808a9053027c41f4821851e0a4414585a2903f0f740ac4049902a10aa013c0270091204621d82a487cf0f9c15246e1848208fc370420384d6098410140e390ae10e202cc00501c60164077480f830a1f5a332c27304e21992169c2d305ae03c2054c28f01511ece02e80ee81ab04c41f0408f85220354047477787ba09e21f3c3e701210f8614880d5012103163bb80cb018a0f823bbc777017a031c1f047778f66030c3bb45d7848208fc2eb480984ea09cc2c647c7848208dc2ca478b854a0f9c0494705826204522cdc22f048208dc38240d180720c740688278832b00e418e8194888f0cc4092886e885f042c2f7401384ca1e2c009440b885e102c223435986b20eaa1eac59b07a91ed616888168e930b5c17346cb834e1b2a1bac1350e920dd237ac34f0dee18ac18e8722869f1bd418c834e8deb1bd43134747888e0bd4026874683870db440a81c280df0a1403747ad87ba0a4a3c5c31108b50656069840b03291d1e1a887468147028c3a6477f86820eaa3bec31103791dd63ad826b1061028e1f2846701451d36140829286db048413d805701110d7e096836c86bb0f7404440d781ae0baa156c35f055a0d721d9c74d07651da641980ee8ecf0a6c09a80908ecb0dbc14283b28ec704d444341c18506070413582068ebf03143bf46f5863e1bd22cdc06700c2166a3aec24303d61d6e0aa88208eaf0b641924753853a0f023a8c873026a0a6c40440ef81de03cc057474f85ba0c9226ec1eb04860a0c0aa81fe85730ae4192445789ba138400842df853604d440583e308ad03ce07782df01e51d0606687408e9b03c416e801c8e9311c41f780ac816b0b7440b40b3816a02cc4324499826612623a3c245101d03fe1c180fe8e870f6c1ef83e3084a219c1dc41b9850606e21abc05506ad1d0619983888e7f0f4423843fb826204cc2d543e18eea03243be40d187c20fec06840b7852a02da39ec27b00aa0222362c1050d891cee17683048e7304a42234463826a0a6c23188728e6f05bc3c540fb81c203ea219c129050210ca362c10f0d890b9e18282e705d20eea1abc129088e0f941ab473582660dd2399c46507a20562398c77f018e1ed2397c7af00f61e6207ec0e1070603f235ec85903da0eea30ec29b105909f613e81ab07551436141885a8a130e3c1e04075870601d41d74499852e213a231c4690121115e0b3883d012110ce1d58815010910be18d80cd019d104614081290822022207cc7c901f21eb2208c81505e9102e1fd83e08403055410040bb804e02ea1fec29910590fae0aa81bc87af202c1fb43d58d7a018c2b9401d81e203cc00e80ae871b126424e82c486c3142428682c4869f0c6c30e40e581ca0d841a7436786ce07fa1c4c3f70262118a046c38d071101a6034808c818303043e3438987120b121dbc2f5009a0d44102436d80d20a54048436784d606e219fc31910d90ce620583fc860704a441c42e587460c0a171c12506d90b3e099885e85570a544404293824221320f4c13f03d109e6092819482cf0a6c0b3411d825e0472042c129010909b600d8810838709e4431401f803e070a12fc3bf10520ef2104c861038b209c403419784e6077c152419584fe21fa0b4c27702420904151841f10f9059e09a83b682b704a414083dd101a022442982f482b309e402a812901110476149884681ef0a2c13b82a2816f0fac04840ad852a018c04840a98546209c1db408786d20eb2042c2810115020e18582f1067101be1b383ae8063006c16780a8804b207c1d54013802600c4012806f004a21c400e808505a202dc04182b9106e0c9a041c2d1015a02dc1828369106e0ca2012c02510e202dc0018837010d009639e8025018e020a05bc01f10e1021608e806f01e620d2018c031002500961368265023a021416e8871003a007c05681bb01e60094018c0b700610096012839b041100c60188737018a1cca05bc26d04ca0214438801f0376000c2178087016e056407b80cb0eb50566065876481ef071c0658740816f1cd439781c70e75021e16e80870651021639e80c70e9901be0378731017a1cca037c0c701861d22018c0cb01861d3a012c2d1064d0086177833a80271d7439f87430e7200840098885085d004e3a880c3002500860e387668027071c3b380210062115c009402184da09940df816902ea062c0bf81890eae1d8c3a9875f05aa)) (q (ReplayFast.packedGroup 6 0x1c0a28141037608e40de400b824a1cf2003c01703320b1c0cc82bb056a0c1c15f82b5064e06b40cc87f702861fa40a087db02de0ad4007800b000e003441480af0182122a0d6c21b033208cc0d6421b83320aec15a8306835b124c25f831d099d06660a181410336050c0a08199057e0ad4193821b035a0afc15a832705760eb41cd830485931e5405f87c88437086c00b417387960eaa017c173005d0b1e0e881d5097d0b0e14783b4846308c441942ad86b221ca0d6c1ad0ff108e615f82b504720c9a0d6c1ad0a36128418e84ea85430d14153426b826a038a0cac1250329098618e82e284730a1c192423382860504119887902de05e60bc87828467050c0a087d100ca1f9a103c417087d07fe117806307c106ce3bb843a830b07441524147883e1cf2058c0cd008a0e2202dc1d30365005e16182b505760afc1b084a7002e12c40a3800f000e0cec199848f01621274053805b0f4d01760668302802f123c0ff8017001e001c02e818506d2021c43880f483ff043c2884017802e02ac28a4147809a07fc02984b1028e061207fc0e101fd051e0a0814706de0a141034231883e0a9a0ffc05509e907d621d826083e304cc07141b9904e0a7a0d6c1ad09ca0c7c24f41ad86320c6c24a4185802e14520bbc291025a0f9a032c1850e6d00be0c58780802f005c0178795028601940b5878e80cb05043c4402f802e050c0a081ad005e10ec03282a702fe05d43ea4065830605da017c0170282203403282f9062206f4017848c835b005c017848e80cb050411980650fb9069e11887388093012413c41638132026c08d4017834e005c27a8055034e058c007800700ba1ea20d4c73305f1069e00b82bf05760ad4007800b000e0b0c00681a708ca0f440f882c908ad069e0a2814105f20c440dc801702520afc15d82b5001e002c00382c3001a0ab422b413787d20066070815a802f058c14086fb0032005c0a0884e8033069c00c843b00cb0f744068085035a0be200cc16305021bea00bc1630502005c11c82a505120a8200bc473034e06a409b8141087210ec21483dd101a07d439c808505ea0be426c8019002e0b2c13581ff081e139c112824306a6136c027828b00ca1252150c143028e0a9c152822505160a3c26d874b09dd09b640f843a84d709240ff4239907a139a0d3c16302821f720b1c1a9034e0a04094823902c60a84163826b04d90a861128247049213fc15084f4858f058c15f82bb056a0b0c163846507a20b2613c838c858f04a415f82bb056a0b0c156c33f06c109ae11c816304d60894094828106ae1414150c1e50e7a01541ef842503ed09ae121851106ae13d20b1c2390502058c21d82a082c720340a08162834f06a411c82810282069c135826d054210ec406816385f20c440de821a80cb00d418a8001078a01940b1837904250a86112826084db13d40f884e084d7069c0d48239044a04a4140814103ea10ec13084e10e7a0f94233884c84c30a3415142398282050c0cc423382520f74406827d0109086e0e881d909c907fe1ee880d076e1ce20d4c4cb04360a040a18147035207fc15382a505120a2c14784c509ae08741c0824109a107fe10d8129028210ec1ee880d0e720bd40268351040a07fa0d4c4cb050206a421d828d03a20a8c25f81f1046e130a0d4c12902820f74406808505f209f418881bd097d069e0d481a7086508c640a82f883eb0f74406873903ea0bd2111c351009a104210dc225043612fc1118129099605b4267421b8436088e14684ca84370a040a084cb109e0a8a0ffc73d098507c60a28141050606ea0bbc143028206240bb87d083df049c18d82750755005e1648016829f1cfc24c4017802e053a0eec333066e1b7a0b8c663065e19720a7c1ad029d05b60ef83190049054e19882e482a301143a0414b824e0c6c01240bd852209d43c5403180aa1ce420f803080fb1cc406180bc8063089c07b401b85aa0b4416b8301072e0e6400d803100f9044614882a5104e059a03ec3ad00fa1b7430c8661037a04940ca86cc80fb0eb403e8111037a052c0f081dd0ded052e3dc80c70f2104461d6823f04621c5c1c281050d8d01f61d68723047e0eb4391807d0e1e0d9c37e81db005e1e4203ec3ad0e4608cc0178785029606f437e403180360b5416b8397073201f4018815103e21e8c06387c480fb044403e801b05aa0b4416b8301072e0e6401881530d9e08fc3834153875a0d9c37a8205009a0534018815302a205b40dc817b0d9505460a8878882db09d4152843b07ba1ce20a9c28f051608fc36f83810da902f605e877a829b09ac13081fe812b10bc353407d80360b4416b8095073205341cb830105aa01f418d81530c2e08bc11b86150446184a0a9c23f047208c430f82230c45054606387b6829b01f4180811106360c641a7823f0c21044600d82d105ae0252075c7c1017a1f3204ac79f018e1f0203ec01b05ae0e64018c7bb018e1e6200dc399072e0c0416b82d105aa00c407582c70222006c03e831b0b8208dc03e831b0b8216e42de822b0506212c2df401b834a1f8440181530fc20d6c3dd81a5003602541fa841304da1e640b8807b0fd6086c3d7411187320e5c18082d705a20b5401880eb058e0e442ea85ef04ea05443f0816d0bca05343dd880306b60b341f984030222214c295416d8baa) (q (ReplayFast.packedGroup 6 0xa44203846500ae01e418882f9022e13a40aa840509a607ac1158506822f020c13b8291056e06c203cc08304ee0a4409e813f044a080c15b843b080e119402b882500f20be405fc18509d101e60418277052204f409f825b07ca022c15b843b054a06ac03c812d0972217441984aa80f3020c13b8291027a04fc12d83e5011201e416a407780ae020c148809f04ee04fc09e8523074204a4069825b080e0adc1a2804d07ca119421d822501160bd41d582a504fa0d440f9831109da143427d405781060a4413b8057068a0a8c08c811708760f841ee807680af015c0eb81eb050a089409c829d035e0b6c1d78363077e02c405f821c835f0a1422d413983ae0a1402b80830522027c0fd8521047a135409c804d040213b422d809f01060c440d7851c8273027c05584b702420a140418277027204fc09e808907b610843aa874503fa0eba0fdc06f03af015c0418291013e09dc09d81b7068a0a8c1938761022e1d6421d819307ba094443b873d09f506de04f808306b20d6a02bc08300ae0d9c02b81d7010601bc1b0405783ae020c1488277054610ec1ee8057050a06dc41982f0836f020c13b8345023207fa02bc08304ee0d14148811903ae07fc04182770276015c2818869010e0c9c3ac8761032606da0ebc08304ee0e440eb8227068a09343b041d7810609dc0eb81b50689075e1208082836b0a1409c83af0eaa07ec3b0409f81060a3c13b813f027a21ec21d83a308b2090404f88070a31027e0418277027e04f41d1828f08b208fc11b809f07ca0a4c0da813508ee11ec0418277013e0f94089808b01120134147813f027a21ec21d82a507461164112840708ca01bc3ba81d7021a12d413e84aa83af020c13b809f07ca044c045812f051e04fc09e887b08760a941d1840708ca12f413e84b8836b020c13b813f027a0e8c1478459047e08dc43d843b054a101c232846d077206d426084cd00de0d0417c84d2836b020c13b813f027a21ec21d80f7013e0f9414983a3051e116411b81b50592140425984e309ee074e1b584dc836b020c1478277027e04f443d81b188760612086c36b10b9040e02a834e813f020c13b813f027a0e8c147825a80af13c4256808306da015c1ef8425069d020e04f8517074604fc09e82970106137c13f825b07e20de423f40838106142a069c13f027a0c02041c09f0a2e0cbc081829701a613cc09d813d10aa11bc1e781cd03ae13240aa813902761f540de80830fc9040e04f8517026a11fa069c09f0a2e0e8c23f829b063e126a04fc0d309e6027c27e822901a613cc13d8139027e01540fb842707ca002c24d40d386d2144c069806f0a1d034e1b4851301560434257409f85ee0e3c25d83810a1e0e2c1b48513027204f41c484f304f60e340698103095e027c058849b075a0a1c092831109be00e40da84610835034e279827b094a142c18583690a2604e409e83b109be074c24d812500720c740d8833901a50e3614e83be87130a741b480130a250de61fb84a481bb0ccc09880dc86d30a041d0813f027a0de422e836908410de6285840d09350da614c847e86cf08dc11784f0835f04e409e827303be06bc0cb414d82aa05340dd43658482147a1b0c22f0a050d6e11b824109f10d6611b822f09f621dc2784235845e11f2116c8770905089e1138503046a13c2113c22d044e13e21a7c139027e09c40fb434d90ee141a1a2c13f027a0a4422c4327827204fc09e875508b1004e1428012864b074423f431f827e04f413d84370015071e43981c70ec50c0639c8281086d0bc625688690a050b261d1813f027a0a5c164407780ee022215ac155056a0d440a6883085ab04fc09e825b07e20242164c84910a90b0618c82f880eb0da403a42bd8f3a030c3e542b7827a04fc1e140258252009215ac2830822013421a4239866e0b9210dc2870025077613b8208838b07140604013802608e20d6c01305a9066600982b4817f004c0cc40b1802606b2003c013000d0286009821a813f004c0ee40118026004204ec3370161004e16082bd056e027c04e833b0602028400980bf064a0bc41a082c90f71028618082c1057a0cec24483330ed61db4050430186021242183c31b03b209d4226430384d20efa180c09d013e01f2178c09f013a03aa05fc09f013a1f3c3e180bf0f41004e1d2801281cf21640f683c08097039c02542cb86d60e720bec2cb106502ce0998446811b089c046406582fa019204bc09701650b8e094840a85af076415342d5853a08e611c83be820300ac08042cf87ae10e2009c01301410b36198846285970f7421d80f6858f0a4441642c584820dda15fc291048209d4151420f846e083a15dc0cd08a50ad600383ba839f074c0e7407f856a1dc403f87a4856b01dc03d876e84c70f5c1ed425f845e0a8a11cc1ad077903de11780f6840f0f744068746835f081c0d7423387ba203439c88130751070641c83f681eb03d400f81c0835b0bbc22d830b0359066618582f10331083e13882a2811b0794145820e800f001c046421b800e097a0eec00706c906b6003834c8333001c1624011800e00420b9c275051e05ca0b8c3e3093105be0ee8170800b00141314153893211a41fb414581c20b7a0a1c33701c5050613b80ae81830a3c16740af8266054a00bc06102ed003e0268088801b032c064877a800f) (ReplayFast.packedGroup 6 0x20bc009805700f504061c28101042d01f61488241049d005e118801704a2005c0098231054e10ec40685590582155200bc07d046221dc00b816f047e198a0b7c27305220a9421c83e302de21ca00bc27305220a9421d880d002601f41188877002e051634982c10d31005e1398013046205140fd827305220a9421d880d0582005a0a2c27305220a9421c83e302ce0dcc405876700be004c11883d904e60a44152843b101a005c160814484a308fc2a5423180fa21dc139823100ae08d4057826a80af09cc02b4235847e1602118c2a708760f7403e8877046a088a0fdc8530ca507ce120823f0af90516118864080fb09cc0a282c300fa175a0a2c1f300260a9c21d83dd028a0a741df832d03f608d4121811f054108d616782a683f70a9c21d83dd03f6041406d4145854e10ec1ee81f304e6088c0a2827310a6036a0f9c01304e620bc16182a708760f74111807b028b07cc06a407b854e10ec40683dd0872088c03d814501d908a62db82c10b61088e125826083f710e4405823481770bcc05d41db8a5a0b04295411f86320c742a140db84f217ea03dc2310c820b0431e401380f6004c13980db00de047c0ed81fb044608fc11b865683b708fc114411f81b601bc03d801304e6047c0ed81df04a21b3c32e828f041e20d4099857b08760dcc42983e100aa0f74359805f106e0f6434e411f854e10ec1ee84391016004c19e87fd057a0adc08f42bd84e608e4139832f002d036e03d801304e6036c15e82c384fa1b8409982e502df08fc0b742bd83b6077c12086da84d708fc2bd425183b6077c36f40db80f6004c13981d1057a0944157833d01b609ac00bc2a708720f8c4058555002e08c43b3816700f218f2135c231065e0a9c21c83e304d60b0c2a3839306de1fea06dc0db054d0af600981d1054e10e4405811f08760f7415bc0ed008e0982128c1d104a21fd2159c2370e21098613c8544849709cc14782a508760f7412180af013e14ba121c2790a7d01ee0e8801300f6091c19e806f04e6090c14782a501b61fd41bf82370ced090e03780ed04e60cf414682a50872202c08f83f70666166411b880081db0984349407b80260abc12082730fea090c03d80ec823f092c349407b867a1ff4153843910161e54199821904c201ec3b340ed854e10e41f1880b01da047a130c2610c110abe139828d054a10e440583e305660abc15b855710e61a5a15bc273015e011c2da42b38b5a0fdc34742af8666086414bc2090d2d0866197855a81db0a9c21c83e3101603b410c424b87ee16c210cc43b07ba10e42aa86930cee0db416f80e10c79047e00b80ed87ee12642d840178aaa214c327401383a20a74009882f10ee09cc03f823704821f1c00b86ba80ff0a741de87f504320a741de8387035a09941df82ef002621dc1d2824b10760acc18783ad06e2047c076807e829b0a0c0a6418584e6061201ec28d0079081e094820683f308bc0fc4227808a04520a1c237028506ce0988171808a090408a40e38482038a06dc17108710366146816c80af04c4113404380ae036406d8043066a06ca11cc133047106e60dc849883e304a40b641cf866207c20d7c33104d501f641781cf035e1d2403e427d847e090432f426d801a1e7212dc241046e1ba2127c82d0ca1092e19e802105ed08d629282c70b8d08b614e850880d7163c42986b8809701ac025422b85f216ba114c2370d9d063613a82730cdd06060c681810f05089e02281fc8447077c057421f84da083a102c2cf100d080e0f5821d0052087a100c4dd04461d720fec2910f1506be0d782bc82f321e403281790fa107ee11f82370da107ce03d879483db090411b871283af09c41398582839f21640f68752836f09042cf41b5846e1c0a0d9c14b032506c613a82a5103610aa0d7c0cb0ebd025e18c831b0c35015e02b80968357015c1e4400180ae00020c9c057055d052e02b83c6827b04f42cf413f87ee1a0209ec3f70d0504ee0968061027301544234117824e0c1a081c24f0405034e41986a2817b017c1b983d90c71009e1ec80271045011e14c8333008a0fdc1f681ce807b07640a54023804600f41ee880d008d022e09881d9008a02f2023c05702520a0439c808b067e011c00a82e0813f06cc0cb408387d211b40b3876700f30dcc02f83d880ef0f6c21c845d010a09f41524057813e01dc02b8083046a09041164077810609dc09f813d00f201dc1d0828d08b101e60418277027e04f403c809f01a606d4009828908b1034e04f807901a6027c03c808304ee04fc09d813d08b20c9c3b087590326094443b824a81a7015c04180d3054e10ec211847b0206020a069c2890436015c1928478813f015c04f848680f3027c04181b700de01e4120852080f306dc1428057010606b411a4077890a015e04182770522015c03b8079068a0a8c1d08119087210ec1f0880b07ba017c0318293105a141c25a84bd017f0e3c1ec4079836e015c0418079074202fc1b28057069a01da05fc22f010501e6041822f00ae04f409f808304ee0a44203846501a601e41a882f50a0e07ac15b843b044a01dc1a6851f047a134c3ad80be81a7020c1488277056e10ec03b8057009a034c07b8241069a147a03cc08304ee0a4409e813f04b60fc402b8079024204a425a885d105a12f203cc225040a04f409f808304ee)))) (q (q (ReplayFast.packedGroup 6 0xa7410d80388013031400180ab0162028405b4003818a0384417808100ae03ec1ec84490012000c3d940c5818a183408585c0818b026c062810b0a51031608580ba807300e406240d786de1372069c0a70a5103162c381510cd1026e04d8564802306f40df815703460042034c045066601a42008454817705442e440b181620d7c05440b782a219d2058c1510cfd02be1908323000d02a60a8864c8137054431d404781620ef201cc039008e180204cc60f032a193204bc09901360baa03dc3310559016e0948232807309fc18e803904f2210c02d406b8fb21fbc0c18792803701ec035801b002601cc13b86bd0152025c02487730f5610e4061880b0a4e0b1c2e640a98d6a04142ed409f813e0954429409780ce018c2b7408d811a072422c407b812e01e403580750036004c055825b049a015c397407984ee006c009807b04ee01e434f409784ee004c00d806b012e02a407080490876006c0ad858d033e19ba054c2770026006c035809700f7012421d83dd02ba067c03d409784ee1bc42c28291043e1b9403c869f01c2056c21d82bf05461bbc1128383059501e641983dd0876201c376406b8026006c03c86f3012e08bc13b806a812f01e400d8013012e163c379827701ee07fc21d811307ba1cf414980890dd605bc35040978026006c03c86f30e0209d4024843b07ba203417a873905260d44026885d0d41021e117828f025e0df4043825501510206142836f076501e6040801b012e01e2050c2670015025e04b82770382012421c83e30182153204bc58904ee070203cc01b051e004c13b85850dda01e4377806f0dca08dc0d78666810309dc00d8081038201242c4858d087620342068536810309dc00d80130de216143768129012e0284040873881430a3c1ed83dd07ca0f8c21d846710e61dfc15240978252025c0b9409f825a0dec05b4087823a019c0574079826a09041bb816901520f8435a80790d3d017e19580fd017603fa024c28b04bd0086010833b05e6208a00dc05f013e004c00d8049015609cc117828b054610ec1ee80a10486077c3fa824d10d2021c12e831105420cb41df40a1845e09cc14582a300c6067c05580570f5e093403a80d880af01cc00280e10ed101261948273045e0a2c151843b07ba0124121811f03be1fe2024c27303fe044c0cf822f05160a8c21d83dd00ae05b413c86068037027c02f8049015609cc00980d700ea21a404380e500e6034c12e80a103be039c07c83bd00360b7406285ce81af012405580130b3609340e887f48093004c1468185087210ec40583dd01ae0fdc02440d784f214ea02bc273051608bc151843b101a015c0cf81d10d2206c4301409f8026027c139822f05160a8c21d83dd04f2045c149819f0bf1027e139828d030a10ec06b83dd013d035e21c843b10160f741fb81cc81ab011438240498bfe012434240d3836a1afc429859c817b0cb415040af86fa10b204fc2790bfd01de325882d0aa1017e02f801304e6208403b822f054610ec1ee809f03be03b40cf8222813f16c40cf869280ef208438e809f0c49017e009805f04e60a3c11782a30876070403b81df049501de1ee824280bf0a3c139805f03e208dc120807703be02bc2a881db02ed01de2ce81d702ed017e147827300be077c0cb80af087210ec2a8880b07ba04443b382930179017e14783a304e61674340813500be075c38d80770252202c1f182df0ec621cc06f80d680bf0a3c15180d5106a10ec02f837307ba0f64069417784e6078c030882d02ee202c0ef80770e3507c613981f10b3a077c057855083e309cc42986bf03be02bc32541e38d8207c435f41db8ce601bc34141d7888201bc0da41cd8526158a0e0c13503fd067e09881fe831b0afc40d81ee82df01341b7885c82bb0a4c2af414584821caa08bc29304f214c203bc12904e601da080c333022d036e11e829e81b310e421d880b07ba20b406d407f883e002a009c013020201fc3358671051a076443b866d107a10e4405882f0c8e20b42a6407f8202004c03f826f04ea0364129826f04ae076419981c10b1e06b440440d98dfa06b437f407f8202004c03f88770dfe201c21c880b07ee163a03fc013028a057408080130b16163406c858f048201fa0aec589007a14da0a2c131008a07f408a8241055104060098101028a19ac0ae866500de06320aec2090a990516080814502a6075c0378808828b004c19b813302a60364172410180260404335866d03b220f421c83e310c21532080c49902a611c420c80d9054e09042c540d983b21622048c33101c501ee1498634804b0cdc0ea82e4802707440094017848208dc3104013804a005c009807a80fb08dc120867880f715542ac812901b100960128877002e004c13986fb04e610ec40682390451015e2d7842b0a7d0096009801700ae00941534057887610fc1ee880d089e090c0ed811f06920bfc2d9842b0a81009602b82410b660c64146802480af09042d64017802e004c1398291054a10e421d880b101a015c03d8877048e05143b3805f020220b432782c10ca501ee02b827305220a9421c880b00f601f4112827305220a9421c816f053a08b41c7832d083a202c0cf81cd02ba087411081e300be108408c809082df0904157407b80ae09cc14882a508762034009807b03f610ac42985fa80f7) (q (ReplayFast.packedGroup 6 0xbe418b8313010a00540278129074211d429a853305fa06440c7812b005a057c0ad819301be052c0198408806b01ec0088543006a02c42ca403586ae14e2008c07b002601fc2d685af06ae164c100857b048212040668277051a075406d8851037210e421d835506a616c41ff83dd101a1ce4415822b009a013c00a8035062a00442ba812b008501fe13b801300fe049401e833303b2201c2d9843b087e0f74406844f01120d1c02682fd0eba018203fc03d100e01fc2cb407b80260a1c0d6808100f6004c14381ad03b205042a2407b80260a1c0d6807b010316b406485b080f7004c03d80d70eca07cc03ec31101c901ee14687c704ee04940e782a3028e166203cc5af039e16da03bc1530e2901b611b870e80970a3413b821f0b2607ac12282830096016c2d8846d0931018629a840d0afd015e13a82710b2d014613b820480970a741c081d303d60914101821d02ca0e7a01dc31b024e01ea007c3d708720b5a003c1490ef90016141805a8003001431e8005000e18e4000864104ea012421d880d03de17e2000c0050a8e018c1178001052201bc31b8271041e07940ff808f08720464214808c800f0004002854710ee190c003864104ea0822003c005000d0006002863f048201e40d28547094618f4007863900c600ec3208275057e0634047843b07ba1ce40428041007e000201dc0050a8e027c31983750c86090403c8287075e116c18882d90642076405e8198801f001431e863f0a8e003c320818d0bf1003e002863d000f01e42a38287035a07743214005800a006c07a8007001e00ec1178237009602ec339404b846e08fc00d80f50096015c11b823f003603d402880a701c2056c04140578cfa08043314051846e0b1c1f48095019500ee025827505220a8c01d80190875012e34881dd0d31003e003855b051e006c07a855904ea155410f854f0506201c147821f0a9e10e421d880b0032081c03b80870a91001e00d80f510ee001c007805f0076089405b80c4807709d41488853054617ec32784310875003e00d80f5000e21dc342822f04ee017c0fd400790ee15542ac855104ea012421d880d03de14ba002c0050aae1a3c13b82970036001c13e807d01da0a0c0d682010d29001e00d82770aae0a4442982a300ae194421d80190d29001600d8241001e0a44002803b00960384003869904ee0b7c235403b8076012c07080808097090413b88530c9e082432a403b8522090401d80e104ee0a8c21c843b05be0f74304800b0cf900ee148824104ee214c15180e700fe1922002c01b001e090402b8005000f0afc21d824104ea214c00c80fe8003013c028800100750016120801b001e0a4402b8277054610f41e6843b07ba10e4214880b10a6194c0308607024a20ac0448037006a0134027885d06a20384079805709521a44008868500c60aac020814b000e0f6400280ee800f0dcc003821304220e54184816103ce0bec0c94011850602fc116804b00da0042030c2410522040c151843b07ba214c07f80e102b619ec005860680af0a1c0d680ab0762015c12687af00c6018432580af07b1003e2aa800f0ab200f4297400f84ee1554120828701a6156c14783770546152421d83dd01c6153c1b7852f10ba049400740e38ab609dc39e81130432038a069c3af035a02ac07e83510aa2034c2a7409f80c6090404f410384ea09c433d40ff8ca617ec0c6864e81fb07642aa40f5850e21a2076c241045e1a0a073c6090c0a0b142fd40c982660cdc13b80e2812304cc048409d819210ea008c09d002103960ec83330541032614183dd101a1ce417a80c905f10376033837b07a610e2010c021061e117a06dc28d03aa036a06cc80d07ba04a439c83ab009a0c4407a40d380aa07e2065c6770cf600f42fe40c9809a0d4418881bf07d6040a062c22f046e19ca05dc225016f08bc11f8685056a1962058c28d043d02a611f822f046e1b8c38f81d30e29029e32481d30c890256141820680e301c42b2800300e21aa4353863b0c1a103422e83ff01b901c604a80710216172204ec83b0562205a038c00300e218ac0a885a880e3027429e807100a60b8a04ec3f7013a0fa2050c24902aa20c40d081bd0eae053204ec3dd0e9901d604c80748137026c06380c90f35026e3de80cb0ef1026604c818100d502660bd818703121e1a03ac7970f2101c6069853c805300a4038404784ca09a402383028007000c31380750e4a169404e868680eb000c2f780990e42026c03a81050d85026e00180948133000c08785ee8073038416983050e760ba44114003800600e429e862d02a6180201cc0390aa6026404d8869050e06542c3409b8132000c01c85ab0aa60fec2d381950b0e0a1c19885290136041c2b9409b81c20ecc04083510b2208ec02a80b6813300e400185ab0aa60cc40ca8587050e1594294886b014e0cf43e140398072000c058809b00de21a414380a9013218741f483dd014102a634681950df1026e058809b015218741f78471108a21d434440b7801609ec3a1409981321ada058c0390136038404183dd0016020405b40a1801609e4373409b8006028201cc003014200e414383af1082026c19e832f0176029c3e140a182a21a32004c06308c5000e06280030012183c08285c0801301d4314810f0b81000e00180090ae6041429440098012) (ReplayFast.packedGroup 6 0xa641c180a1010a04ec03d400d801a0132002c00500660c6c0018088800b00cc001808d0112022c09282810536103421981a708ba00dc02780550009025e15882b880e30fdc0194063852a018c09c4001800201c2001c0010005025600083d481270004362409180020fea047c001092d02360008600811700042a9408980021a2a043c0010e450216000864c81070004358408180021b1a03fc0010d9101f6000859080f7000433a407980021c2203bc0010e1501d6000862280df0004369406d80021c5a035c0010af1019e00085a480c30004315405b800214f202bc0010c3d014e000862880a300042f4404d80021722025c0010b8101260008528808f00042e84045800217ca021c0010be9010600085e2807f00042f7403d800217c201ac0010cd100ce000868680630004361402d80021c82012c0010b51008600086d6803b0004393401b80021a3200cc0010c59005e00086d8802b0004263401380021a6a008c0010cb5003e0008616800f01d400c800700d605fc3ef40078316203a002c3e310160e8c09a87630ece21cc0b3809700390006003801b00220014000855b051e09dc419816907ba155c21d820f0546153c112825100de0ad42ac40058022001400d800f0026008413a8017004a158c1008014804b08bc0e785668043004c0078011000a005c2b5827700de159c0488568802f003c0a78832802b00542ae4013801e04cc008800504ee004c0a1856080270a3c41983db07ba0f8c21d80c1041e164a007c011000a006c003856d051a004c2cc800f0b6e09d40be88330b460f74100843b046a0a8a007c011000e0a340098599000a15b40b4800e8027004400280070ada09c410787ad0875004600b801100020a4413b80131065005e0088007000209dc41983dd0876201c349401182a6004413a8005002e001c10286ae8023054c008401784c620ca008c277000e004400b82050e59005e13b8131000e01bc0228205028a0452008c277000e011410282b3002d003e03785b480130cc4004400780220084000801b000a086c1d8829d0622001c2b186a302a2182a003c22f004a003c00386a2804b03942b3400f845e003a010c02510ee09dc0be883307b60f74405843b00410096008801b02fa20cc10d83db05120a744058169027900460028011000209dc0128877005a00c4351808b0ac500c60cf80f70ace10ec40681ef0a6100b62b5819f0d49009613b8025005a00f41028530805b1aac0d98566804b09dc35682050ad500460088877004a20cc1ee843b07b6202c13a817d0043201c09f859c802300940be801b10660f7421d80530146070c0918275100e09d42d68719004208fc008402582fa09dc41983dd0876009443b88070e35009641983dd0876014c0908277100e09dc2d7872904820042010c70d04021b6a00ec1cb008200fc21081ab041a0d2c0f44019844a0262008c29100220a8a009c3db07ba004c408401582660092009c80b07c6071a006c26d018e00343df400581d20012008c35d0875002e169801c800b0014000800700020014005801300be038400d80f5045e09dc024801100f1004e00d8001000a002c07a8015003209d4024843b101a08bc00981cf03de151200cc577010e16da00ac00b041601cc00d80f5002a0dac13b80490876028435e80d90b5e15dc2bf81e101f1005600d800b01ea015c024843b07ba203400a80310b2607bc29c400b800e002a009c575010e16c2005c00b0026006c1058275013a0122009c00b0156006c2d98013015616bc2a180cd04ee03dc092843b087e0f741fc880d089e02240268451014a033c18881d906660d1c17e83eb00c1004e2d981090aed00460ad843a8017004411782770092004c21c843b07c60f7439a859900161512009c5ad039e16d2008c01104ea012421d80190062165408485708023006c008801300ae012421d83dd002b165c005854280270e9c143804708b6008405783ba8023082c126801b045e0a2c039801100ae16cc2cb85770092079406e4011845e0a1c22d87af0622019c0728574800f09dc0cf400580020014003801b0022004c1128051036a1c6c11f82b50da9004e13b80d4802303d413b813100a2110411340078036167429d800702021682003c0f5036e01f41d84005800e00040088015005a089413a801302a60fdc04583e9056607ac002402d84ea035200ac045002604c4148809307de11c400b802d046e090411f8077002a074c05488750db9005600a8630805b004c07a802d01ae054c370402d82a607b200bc13104ee0452008c017002621dc14e821b00220a0c0f5804504ea04c41488093022a0fa4112805a802f09dc009829d0436005c102862e802f004c14e821b10ee04c40b8801582a21ca2008c13104ee004400a8017044d00560228127019a0e84098829101260fa408d80df02b5004613b8131008a04540fe81d900d9001e000801110ee004c07a801504ee001c0e2804b0025001e0098007046a08dc0e98598800f001c2cc8283040e07d2003c15900aa087c1ef83e504b2109423381f7000e0be200ac277002601e411b823f0b2e074c2bf40118002004429f807b0022004c01a82830a8608040f981d9054e10ec1ee880d0e720bd40268351103a15040a481d9054e10ec21f8415088a203417a835306a20f7439c804d10ba))) (q (ReplayFast.packedGroup 4 0x140488003005e004c0118129001d004e021810500fd003e018849908da20340b1840d0025002600b80310722002435e809500e61eac3b980c3002900260028001002e00c4001809100360dac00480a501e2037c010801d001e0062010c0950042008e02281050101008616680490166016a00bc0310002000c002805f002e006e001807900ae01f403b82810075005e070836b021a03c401380a50706002600b806d003a0024012401780ba023c00c80138046016a007c12907420aec2064007800e0674007400d80060094009800c802b0004002803d0096012443b805f0262014403480468027054404440118336006c007c06b0022020c01a8003004200c4406840d001d00460018021050201ac0188015002204c40198017105e01bc41f80ad026e004a019c2810076008a018c0330062041401f403587d20ff2019c0010006019c070808702b60fa4038402d80a60c6c016402f87460e8400e4023866221d42318751004611b200dc01b02f20194017401b82f2006c0bf816b0f19006e3c381750fa500360018060800b0234002801b0002000c019808b001a029400f80d1006a06f405a874f077e0c3412e81ba801b00cc046800301120c6c026800d013603ac17680b900be00e2006c00301120ca404b800d0f6a220c16883bb05ce) (q (ReplayFast.packedGroup 2 0xc4002807d0262010402b800300f20c6c093840d06660d0a000c0090002024c01e8109008d0006000803900b2002c003800f01f600a4008400f8002002c01c802b0021001e00080390022001c10a802b1045002e070801f08861142004c001001221dc002803100360dac122800f01c20e14005839e801f) (ReplayFast.packedGroup 1 0x800d006100060188001000a000c18d805b0262023c0318357006601d401688770031000e0d480018002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13438 : (runProg 6 (evenMask 217) (s13438,get4 s13438 0) p13438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h64 h72 h76 h80 h88 h96 h103
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u72 Z811 72) 80) 96)
  have u112 := (R u96 (R u80 (R u72 Z823 72) 80) 96)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u72 Z1235 72) 88) 96)
  have u86 := (R u96 (R u88 (R u72 Z1241 72) 88) 96)
  have u84 := (R u96 (R u88 (R u72 Z1244 72) 88) 96)
  have u120 := (R u96 (R u88 (R u72 Z1247 72) 88) 96)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u94 := (R u96 (R u88 (R u80 Z1646 80) 88) 96)
  have u128 := (R u96 (R u88 (R u80 Z1652 80) 88) 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s13438 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7829 u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,Z2184,Z3542,(R (R (R Z5426 u86 86) u87 87) u112 112)⟩,⟨(R u28 (R u12 Z581 12) 28),(R u45 (R u14 Z2339 14) 45),(R (R Z4237 u79 79) u120 120),(R (R Z5573 u87 87) u120 120)⟩,⟨(R (R Z1411 u92 92) u95 95),Z2668,(R Z4679 u120 120),Z5816⟩,⟨Z1832,Z3031,(R Z5276 u79 79),(R Z6839 u68 68)⟩⟩,⟨⟨(R u1 Z89 1),Z2239,Z3706,(R Z5491 u86 86)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z2457 u16 16),(R Z4364 u86 86),Z5624⟩,⟨(R u29 (R u14 Z1506 14) 29),Z2768,Z4727,(R (R Z5863 u112 112) u120 120)⟩,⟨(R u109 Z1905 109),(R u45 (R u29 Z3115 29) 45),(R Z5301 u79 79),(R (R (R Z6880 u64 64) u68 68) u128 128)⟩⟩,⟨⟨(R u39 Z318 39),(R u12 Z2261 12),Z3762,(R Z5519 u87 87)⟩,⟨Z993,(R u113 Z2517 113),Z4563,Z5696⟩,⟨(R u113 (R u65 Z1695 65) 113),Z2843,(R (R Z5219 u79 79) u86 86),(R Z6146 u71 71)⟩,⟨(R Z1975 u70 70),(R Z3263 u95 95),(R (R (R Z5322 u84 84) u86 86) u112 112),(R (R Z7560 u64 64) u128 128)⟩⟩,⟨⟨(R u12 Z518 12),(R u109 Z2315 109),Z3875,(R Z5549 u87 87)⟩,⟨(R u93 Z1281 93),(R u113 Z2558 113),(R Z4604 u112 112),Z5787⟩,⟨(R u39 Z1782 39),Z2976,(R Z5240 u79 79),(R (R Z6651 u64 64) u128 128)⟩,⟨Z2047,Z3455,(R Z5388 u84 84),(R (R Z7753 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2188,Z3596,(R (R Z5430 u86 86) u87 87)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z2382,(R (R Z4258 u84 84) u87 87),(R (R Z5578 u87 87) u112 112)⟩,⟨(R u28 (R u12 Z1423 12) 28),Z2681,(R (R Z4694 u112 112) u120 120),(R Z5845 u112 112)⟩,⟨Z1836,Z3038,(R (R Z5281 u79 79) u120 120),(R (R (R Z6847 u64 64) u68 68) u128 128)⟩⟩,⟨⟨(R u65 Z129 65),(R u12 Z2246 12),Z3716,(R (R Z5500 u86 86) u112 112)⟩,⟨Z906,(R (R Z2461 u16 16) u64 64),(R Z4413 u87 87),(R Z5645 u112 112)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z2784 u86 86) u120 120),(R (R (R Z5203 u79 79) u84 84) u112 112),(R Z5869 u120 120)⟩,⟨Z1937,(R Z3181 u64 64),(R (R Z5305 u79 79) u112 112),(R (R (R Z7271 u64 64) u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z2282,Z3773,(R Z5525 u87 87)⟩,⟨(R u28 Z1004 28),(R u49 Z2528 49),(R Z4571 u112 112),(R Z5701 u112 112)⟩,⟨Z1712,(R (R Z2866 u24 24) u64 64),(R (R Z5223 u79 79) u87 87),Z6350⟩,⟨(R u39 Z1990 39),Z3327,(R (R (R Z5335 u84 84) u87 87) u112 112),(R (R (R Z7611 u64 64) u104 104) u128 128)⟩⟩,⟨⟨Z531,(R u109 Z2321 109),Z3880,(R (R Z5554 u87 87) u112 112)⟩,⟨Z1307,(R u113 Z2603 113),Z4615,Z5799⟩,⟨Z1818,Z2985,(R Z5244 u79 79),Z6682⟩,⟨Z2107,Z3462,(R (R Z5403 u84 84) u112 112),(R Z7771 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2212,Z3633,(R Z5464 u86 86)⟩,⟨(R (R Z747 u13 13) u16 16),(R u45 Z2386 45),(R (R Z4298 u84 84) u120 120),(R (R Z5582 u87 87) u120 120)⟩,⟨(R (R u28 Z1435 28) u32 32),Z2734,(R Z4700 u112 112),(R Z5849 u120 120)⟩,⟨Z1844,Z3052,(R (R Z5293 u79 79) u112 112),(R (R Z6856 u68 68) u104 104)⟩⟩,⟨⟨(R Z164 u8 8),(R u12 Z2251 12),Z3735,(R Z5506 u86 86)⟩,⟨(R Z933 u84 84),(R u113 Z2506 113),(R Z4452 u112 112),(R Z5667 u112 112)⟩,⟨(R u29 Z1567 29),Z2796,(R (R Z5209 u79 79) u86 86),(R Z5974 u68 68)⟩,⟨Z1946,(R (R Z3208 u94 94) u128 128),(R (R Z5309 u79 79) u120 120),(R (R Z7391 u64 64) u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R (R Z2294 u76 76) u112 112),Z3830,(R Z5529 u87 87)⟩,⟨(R Z1118 u24 24),(R u113 Z2549 113),Z4580,Z5773⟩,⟨Z1736,Z2946,(R (R Z5229 u79 79) u87 87),Z6430⟩,⟨(R u39 Z2032 39),Z3337,(R (R Z5358 u84 84) u112 112),(R Z7733 u104 104)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R u45 Z2330 45),Z3885,(R Z5558 u87 87)⟩,⟨(R (R Z1355 u92 92) u94 94),(R u113 Z2613 113),Z4651,Z5805⟩,⟨Z1822,Z2996,(R Z5251 u79 79),(R (R Z6771 u68 68) u104 104)⟩,⟨Z2150,Z3467,(R (R Z5409 u84 84) u112 112),(R Z7798 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2225,Z3677,(R Z5471 u86 86)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 (R u39 Z2397 39) 45),(R (R Z4350 u86 86) u112 112),(R Z5586 u87 87)⟩,⟨(R u29 Z1476 29),Z2748,(R Z4711 u120 120),(R Z5857 u120 120)⟩,⟨(R (R Z1866 u68 68) u104 104),Z3086,(R Z5297 u79 79),(R (R (R Z6868 u64 64) u68 68) u128 128)⟩⟩,⟨⟨(R u14 Z267 14),(R u12 Z2257 12),Z3758,(R Z5515 u87 87)⟩,⟨(R (R Z984 u84 84) u87 87),(R u113 Z2511 113),Z4479,Z5679⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z2834 u103 103) u120 120),(R (R Z5215 u79 79) u86 86),(R Z6010 u68 68)⟩,⟨(R Z1971 u104 104),(R Z3235 u64 64),(R (R Z5317 u84 84) u86 86),(R (R (R Z7545 u64 64) u104 104) u128 128)⟩⟩,⟨⟨Z495,(R u45 Z2302 45),Z3866,(R Z5545 u87 87)⟩,⟨(R Z1169 u24 24),(R u113 Z2553 113),Z4596,(R Z5782 u112 112)⟩,⟨Z1759,Z2959,(R (R Z5233 u79 79) u87 87),(R (R Z6599 u64 64) u128 128)⟩,⟨(R u39 Z2038 39),Z3372,(R Z5380 u84 84),(R Z7742 u104 104)⟩⟩,⟨⟨(R u12 Z569 12),(R u45 Z2335 45),(R Z4219 u79 79),(R Z5569 u87 87)⟩,⟨(R u28 Z1368 28),(R u113 Z2617 113),Z4663,(R Z5810 u112 112)⟩,⟨Z1828,Z3007,(R (R Z5272 u79 79) u112 112),(R Z6801 u68 68)⟩,⟨Z2159,Z3528,(R (R Z5418 u86 86) u87 87),(R (R (R Z7811 u64 64) u104 104) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7831 u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,Z2185,Z3585,(R (R (R Z5427 u86 86) u87 87) u120 120)⟩,⟨(R u28 (R u12 Z585 12) 28),(R u109 Z2360 109),(R Z4243 u79 79),(R Z5574 u87 87)⟩,⟨(R u28 Z1417 28),(R Z2675 u120 120),Z4683,(R Z5839 u120 120)⟩,⟨Z1833,Z3032,(R Z5278 u79 79),(R (R Z6840 u68 68) u104 104)⟩⟩,⟨⟨(R u1 Z99 1),Z2240,Z3708,(R (R Z5494 u86 86) u112 112)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z2458 u16 16) u64 64),(R Z4369 u87 87),(R Z5639 u120 120)⟩,⟨(R u29 Z1507 29),Z2777,Z4731,(R (R Z5864 u112 112) u120 120)⟩,⟨(R u109 Z1906 109),(R u45 (R u29 Z3121 29) 45),(R Z5302 u79 79),(R (R (R Z6882 u64 64) u68 68) u128 128)⟩⟩,⟨⟨(R u39 Z319 39),Z2270,Z3763,(R Z5520 u87 87)⟩,⟨(R u28 Z997 28),(R u113 Z2518 113),Z4564,(R (R Z5698 u112 112) u120 120)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z2862 u24 24) u64 64),(R (R Z5220 u79 79) u86 86),(R Z6150 u71 71)⟩,⟨(R (R Z1976 u70 70) u104 104),Z3317,(R (R (R Z5323 u84 84) u86 86) u120 120),(R (R Z7563 u64 64) u128 128)⟩⟩,⟨⟨(R u12 Z519 12),(R u109 Z2316 109),Z3877,(R Z5550 u87 87)⟩,⟨(R u93 Z1286 93),(R u49 Z2579 49),(R Z4607 u120 120),Z5788⟩,⟨(R u39 Z1783 39),Z2978,(R Z5241 u79 79),Z6654⟩,⟨Z2083,Z3456,(R (R Z5398 u84 84) u112 112),(R (R Z7762 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2189,Z3613,(R Z5437 u86 86)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R u45 Z2383 45),(R Z4276 u84 84),(R (R Z5579 u87 87) u112 112)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R u113 Z2708 113),(R (R Z4695 u112 112) u120 120),(R Z5846 u112 112)⟩,⟨Z1837,Z3042,(R Z5282 u79 79),(R (R Z6848 u68 68) u104 104)⟩⟩,⟨⟨(R u65 Z130 65),Z2247,Z3719,(R (R Z5501 u86 86) u112 112)⟩,⟨Z907,(R u49 Z2490 49),Z4435,(R Z5647 u120 120)⟩,⟨(R u29 Z1564 29),(R (R Z2786 u86 86) u120 120),(R (R (R Z5204 u79 79) u84 84) u120 120),(R Z5870 u120 120)⟩,⟨Z1940,(R Z3182 u64 64),(R (R Z5306 u79 79) u112 112),(R (R Z7331 u64 64) u128 128)⟩⟩,⟨⟨Z455,(R (R Z2290 u76 76) u112 112),Z3823,(R Z5526 u87 87)⟩,⟨(R u28 Z1009 28),(R u49 Z2530 49),(R Z4572 u112 112),(R Z5757 u120 120)⟩,⟨Z1723,(R u49 Z2907 49),(R (R Z5225 u79 79) u87 87),Z6374⟩,⟨(R u39 Z1993 39),Z3331,(R Z5350 u84 84),(R (R Z7622 u64 64) u128 128)⟩⟩,⟨⟨Z554,(R u109 Z2322 109),Z3881,(R (R Z5555 u87 87) u120 120)⟩,⟨(R u28 Z1322 28),(R u113 Z2604 113),Z4616,Z5801⟩,⟨Z1819,Z2988,(R Z5245 u79 79),(R (R Z6698 u64 64) u128 128)⟩,⟨(R u109 Z2110 109),Z3463,(R (R Z5404 u84 84) u120 120),(R (R Z7781 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2214,Z3639,(R Z5466 u86 86)⟩,⟨(R (R Z748 u13 13) u16 16),(R u45 Z2394 45),(R Z4332 u86 86),(R (R Z5583 u87 87) u120 120)⟩,⟨(R u29 Z1468 29),Z2736,(R Z4703 u112 112),Z5851⟩,⟨Z1846,(R u28 Z3056 28),(R (R Z5294 u79 79) u120 120),(R (R Z6857 u68 68) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),Z2253,Z3739,(R Z5509 u87 87)⟩,⟨Z953,(R u113 Z2507 113),(R Z4455 u120 120),(R Z5668 u120 120)⟩,⟨(R u29 Z1568 29),(R u39 Z2797 39),(R (R Z5210 u79 79) u86 86),(R Z5978 u68 68)⟩,⟨Z1948,(R Z3209 u94 94),(R Z5310 u79 79),Z7495⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R u45 Z2297 45),Z3847,(R Z5530 u87 87)⟩,⟨(R Z1119 u24 24),(R u113 Z2550 113),Z4583,(R Z5774 u112 112)⟩,⟨Z1737,Z2947,(R (R (R Z5230 u79 79) u87 87) u112 112),Z6550⟩,⟨(R u39 Z2033 39),Z3341,(R Z5373 u84 84),Z7735⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R u45 Z2331 45),Z3938,(R Z5566 u87 87)⟩,⟨(R (R Z1356 u92 92) u94 94),(R u113 Z2614 113),(R Z4655 u112 112),Z5806⟩,⟨Z1824,Z2999,(R (R Z5253 u79 79) u112 112),(R (R (R Z6778 u64 64) u68 68) u128 128)⟩,⟨Z2152,Z3493,(R (R Z5410 u84 84) u112 112),(R Z7800 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2235,Z3679,(R Z5475 u86 86)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 Z2398 45),(R (R Z4351 u86 86) u112 112),(R Z5612 u112 112)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z2749,(R Z4716 u120 120),(R Z5858 u120 120)⟩,⟨(R (R Z1867 u68 68) u104 104),Z3092,(R (R Z5298 u79 79) u112 112),(R Z6869 u68 68)⟩⟩,⟨⟨(R Z270 u8 8),(R u12 Z2258 12),Z3759,(R (R Z5516 u87 87) u112 112)⟩,⟨(R (R Z985 u84 84) u87 87),(R u113 Z2513 113),(R Z4495 u112 112),Z5690⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R Z5216 u79 79) u86 86),(R Z6014 u68 68)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z3259 u95 95) u128 128),(R (R Z5318 u84 84) u86 86),(R (R Z7551 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R u45 (R Z2312 u13 13) 45),Z3868,(R (R Z5546 u87 87) u112 112)⟩,⟨(R Z1170 u24 24),(R u113 Z2554 113),Z4600,(R Z5783 u120 120)⟩,⟨Z1761,Z2965,(R (R Z5234 u79 79) u87 87),(R Z6606 u104 104)⟩,⟨Z2041,Z3451,(R Z5384 u84 84),(R Z7743 u104 104)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R u45 (R u14 Z2336 14) 45),(R Z4227 u79 79),(R Z5570 u87 87)⟩,⟨(R (R Z1407 u92 92) u95 95),Z2639,Z4671,(R Z5811 u120 120)⟩,⟨Z1829,Z3009,(R (R Z5273 u79 79) u120 120),(R (R (R Z6805 u64 64) u68 68) u128 128)⟩,⟨Z2176,Z3531,(R (R Z5419 u86 86) u87 87),(R Z7812 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7847 u64 64) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,Z2186,Z3589,(R (R Z5428 u86 86) u87 87)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u109 Z2361 109),(R Z4247 u79 79),(R Z5575 u87 87)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z2676 u84 84) u120 120),Z4684,Z5840⟩,⟨Z1834,Z3035,(R Z5279 u79 79),(R Z6841 u68 68)⟩⟩,⟨⟨(R u1 Z102 1),Z2242,Z3710,(R Z5498 u86 86)⟩,⟨Z883,(R (R Z2459 u16 16) u64 64),(R (R Z4403 u87 87) u112 112),Z5641⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z2782 u86 86) u120 120),(R (R (R Z5194 u79 79) u84 84) u87 87),(R (R Z5865 u112 112) u120 120)⟩,⟨Z1924,(R u109 (R u93 Z3141 93) 109),(R (R (R Z5303 u79 79) u112 112) u120 120),(R Z7180 u104 104)⟩⟩,⟨⟨(R u39 Z320 39),Z2271,Z3764,(R Z5522 u87 87)⟩,⟨(R u28 Z998 28),(R u113 Z2521 113),Z4568,(R Z5699 u112 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z2864 u24 24) u64 64),(R (R Z5221 u79 79) u86 86),(R (R Z6231 u64 64) u128 128)⟩,⟨(R u39 Z1984 39),Z3318,(R (R Z5325 u84 84) u86 86),(R (R Z7565 u64 64) u128 128)⟩⟩,⟨⟨(R u12 Z521 12),(R u109 Z2317 109),Z3878,(R Z5552 u87 87)⟩,⟨(R u93 Z1287 93),(R u49 Z2590 49),(R Z4608 u120 120),Z5796⟩,⟨(R Z1814 u103 103),Z2979,(R (R Z5242 u79 79) u112 112),Z6658⟩,⟨(R u45 Z2084 45),Z3458,(R (R Z5399 u84 84) u120 120),(R (R Z7765 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2205,Z3620,(R (R Z5438 u86 86) u112 112)⟩,⟨(R (R Z745 u13 13) u16 16),(R u45 (R u39 Z2384 39) 45),(R Z4280 u84 84),(R (R Z5580 u87 87) u112 112)⟩,⟨(R u28 (R u12 Z1429 12) 28),(R u113 Z2713 113),(R (R Z4696 u112 112) u120 120),(R Z5847 u120 120)⟩,⟨Z1838,Z3043,(R Z5283 u79 79),(R Z6850 u68 68)⟩⟩,⟨⟨(R u12 Z150 12),Z2248,Z3722,(R (R Z5502 u86 86) u112 112)⟩,⟨(R (R Z931 u84 84) u86 86),(R u49 Z2492 49),Z4447,(R Z5648 u120 120)⟩,⟨(R u29 Z1565 29),Z2787,(R (R Z5206 u79 79) u84 84),(R Z5871 u120 120)⟩,⟨Z1943,(R (R Z3206 u94 94) u128 128),(R (R Z5307 u79 79) u120 120),(R (R (R Z7376 u64 64) u104 104) u128 128)⟩⟩,⟨⟨Z459,(R (R Z2291 u76 76) u112 112),Z3827,(R (R Z5527 u87 87) u112 112)⟩,⟨(R u29 Z1044 29),(R u49 Z2531 49),(R Z4575 u120 120),Z5759⟩,⟨Z1727,(R u113 Z2921 113),(R (R Z5226 u79 79) u87 87),(R (R Z6398 u64 64) u128 128)⟩,⟨(R u39 Z1998 39),Z3333,(R Z5354 u84 84),(R (R Z7626 u64 64) u128 128)⟩⟩,⟨⟨Z558,(R u109 Z2326 109),Z3882,(R Z5556 u87 87)⟩,⟨Z1343,(R u113 Z2605 113),Z4619,(R Z5803 u120 120)⟩,⟨Z1820,Z2990,(R Z5246 u79 79),(R (R Z6700 u64 64) u128 128)⟩,⟨(R u109 Z2122 109),Z3464,(R Z5406 u84 84),(R (R Z7790 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2223,Z3656,(R Z5467 u86 86)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2395 45),(R Z4336 u86 86),(R Z5584 u87 87)⟩,⟨(R u29 Z1470 29),Z2743,(R Z4704 u112 112),Z5852⟩,⟨Z1847,(R Z3073 u64 64),(R Z5295 u79 79),(R (R (R (R Z6862 u64 64) u68 68) u104 104) u128 128)⟩⟩,⟨⟨(R u14 Z255 14),Z2254,Z3741,(R Z5512 u87 87)⟩,⟨Z954,(R u113 Z2509 113),Z4463,Z5674⟩,⟨(R u29 Z1569 29),(R u39 Z2806 39),(R (R Z5212 u79 79) u86 86),(R (R Z5998 u68 68) u104 104)⟩,⟨Z1949,(R Z3232 u64 64),(R Z5311 u79 79),(R (R Z7500 u64 64) u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R u45 Z2298 45),Z3860,(R Z5531 u87 87)⟩,⟨(R Z1121 u24 24),(R u113 Z2551 113),Z4587,(R Z5775 u120 120)⟩,⟨Z1749,Z2957,(R (R (R Z5231 u79 79) u87 87) u120 120),(R (R Z6567 u64 64) u128 128)⟩,⟨(R u39 Z2035 39),Z3351,(R (R Z5378 u84 84) u120 120),(R (R Z7740 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R u45 Z2332 45),(R (R Z4193 u79 79) u86 86),(R (R Z5567 u87 87) u112 112)⟩,⟨(R (R Z1359 u92 92) u94 94),(R u113 Z2615 113),(R Z4656 u112 112),(R (R Z5807 u112 112) u120 120)⟩,⟨Z1825,Z3005,(R (R Z5254 u79 79) u120 120),(R Z6793 u68 68)⟩,⟨Z2156,Z3495,(R (R Z5411 u84 84) u112 112),(R (R (R Z7802 u64 64) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2236,Z3680,(R (R Z5476 u86 86) u112 112)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2420 109),(R (R Z4352 u86 86) u112 112),(R Z5613 u120 120)⟩,⟨(R u93 Z1494 93),Z2750,(R Z4719 u120 120),(R Z5859 u120 120)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z3101 u92 92) u128 128),(R (R Z5299 u79 79) u120 120),(R (R (R Z6873 u64 64) u68 68) u128 128)⟩⟩,⟨⟨Z314,Z2259,Z3760,(R (R Z5517 u87 87) u120 120)⟩,⟨(R u28 Z991 28),(R u113 Z2514 113),Z4507,(R Z5693 u112 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z5217 u79 79) u86 86) u112 112),(R (R (R Z6026 u64 64) u68 68) u128 128)⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R Z3260 u95 95) u128 128),(R (R Z5320 u84 84) u86 86),Z7552⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R u109 Z2313 109),Z3873,(R (R Z5547 u87 87) u120 120)⟩,⟨(R Z1172 u24 24),(R u113 Z2555 113),(R Z4602 u112 112),(R Z5784 u120 120)⟩,⟨Z1765,Z2969,(R Z5237 u79 79),(R Z6610 u104 104)⟩,⟨Z2042,Z3452,(R (R Z5385 u84 84) u112 112),(R (R (R Z7747 u64 64) u104 104) u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R u45 Z2337 45),(R Z4231 u79 79),(R Z5571 u87 87)⟩,⟨(R (R Z1408 u92 92) u95 95),Z2645,(R Z4675 u112 112),(R Z5812 u120 120)⟩,⟨Z1830,Z3018,(R Z5274 u79 79),(R Z6812 u68 68)⟩,⟨Z2182,Z3533,(R (R Z5424 u86 86) u87 87),(R (R (R Z7814 u64 64) u104 104) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2187,Z3591,(R (R Z5429 u86 86) u87 87)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u109 Z2363 109),(R Z4251 u79 79),(R (R (R Z5577 u87 87) u112 112) u120 120)⟩,⟨(R u28 Z1422 28),(R (R Z2677 u84 84) u120 120),Z4687,(R (R Z5843 u112 112) u120 120)⟩,⟨Z1835,Z3037,(R (R Z5280 u79 79) u112 112),(R Z6842 u68 68)⟩⟩,⟨⟨(R u65 Z128 65),Z2243,Z3715,(R (R (R Z5499 u86 86) u112 112) u120 120)⟩,⟨Z894,(R (R Z2460 u16 16) u64 64),(R (R Z4404 u87 87) u112 112),(R (R Z5643 u112 112) u120 120)⟩,⟨(R u29 Z1509 29),(R (R Z2783 u86 86) u120 120),(R (R Z5199 u79 79) u84 84),(R Z5868 u112 112)⟩,⟨Z1936,(R u109 (R u93 Z3147 93) 109),(R (R Z5304 u79 79) u112 112),Z7211⟩⟩,⟨⟨(R u1 Z408 1),Z2276,Z3765,(R Z5523 u87 87)⟩,⟨(R u28 Z1003 28),Z2522,(R Z4569 u112 112),(R Z5700 u112 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z2865 u24 24) u64 64),(R (R Z5222 u79 79) u87 87),Z6274⟩,⟨(R u39 Z1987 39),Z3325,(R (R Z5328 u84 84) u87 87),(R Z7607 u104 104)⟩⟩,⟨⟨(R u12 Z522 12),(R u109 Z2318 109),Z3879,(R Z5553 u87 87)⟩,⟨(R u93 Z1292 93),(R u113 Z2602 113),Z4612,(R Z5797 u112 112)⟩,⟨Z1815,Z2984,(R (R Z5243 u79 79) u120 120),Z6674⟩,⟨(R u45 Z2095 45),Z3460,(R Z5401 u84 84),(R Z7770 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2211,Z3632,(R (R Z5449 u86 86) u112 112)⟩,⟨(R (R Z746 u13 13) u16 16),(R u45 Z2385 45),(R (R Z4296 u84 84) u112 112),(R (R Z5581 u87 87) u120 120)⟩,⟨(R u28 (R u12 Z1433 12) 28),(R u113 Z2720 113),(R Z4699 u112 112),(R Z5848 u120 120)⟩,⟨Z1839,Z3044,(R Z5284 u79 79),(R (R (R Z6855 u64 64) u68 68) u128 128)⟩⟩,⟨⟨(R u12 Z161 12),(R u12 Z2249 12),Z3733,(R (R Z5504 u86 86) u120 120)⟩,⟨(R (R Z932 u84 84) u86 86),(R u49 Z2505 49),(R Z4451 u112 112),(R Z5649 u120 120)⟩,⟨(R u29 Z1566 29),(R u39 Z2795 39),(R (R (R Z5208 u79 79) u86 86) u87 87),(R (R Z5958 u68 68) u71 71)⟩,⟨Z1945,(R (R Z3207 u94 94) u128 128),(R (R Z5308 u79 79) u120 120),(R (R Z7382 u64 64) u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z2293 u76 76) u112 112),Z3829,(R (R Z5528 u87 87) u120 120)⟩,⟨(R Z1117 u24 24),(R u49 Z2532 49),(R Z4576 u120 120),(R Z5770 u120 120)⟩,⟨Z1735,Z2942,(R (R Z5228 u79 79) u87 87),Z6426⟩,⟨(R u39 Z2001 39),Z3335,(R Z5357 u84 84),(R (R Z7629 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z2329,Z3884,(R Z5557 u87 87)⟩,⟨(R (R Z1354 u92 92) u94 94),(R u113 Z2612 113),Z4620,Z5804⟩,⟨Z1821,Z2991,(R Z5249 u79 79),(R (R Z6756 u68 68) u104 104)⟩,⟨Z2136,Z3465,(R (R (R Z5408 u84 84) u112 112) u120 120),(R Z7797 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2224,Z3675,(R (R Z5468 u86 86) u112 112)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 (R u39 Z2396 39) 45),(R (R Z4349 u86 86) u112 112),(R Z5585 u87 87)⟩,⟨(R u29 Z1472 29),Z2745,(R Z4707 u112 112),(R Z5855 u112 112)⟩,⟨Z1852,Z3080,(R Z5296 u79 79),(R Z6863 u68 68)⟩⟩,⟨⟨(R u14 Z264 14),(R u12 Z2255 12),Z3756,(R Z5514 u87 87)⟩,⟨Z960,(R u113 Z2510 113),Z4467,(R Z5675 u112 112)⟩,⟨Z1659,(R u39 Z2807 39),(R (R Z5213 u79 79) u86 86),(R Z6006 u68 68)⟩,⟨Z1967,(R Z3234 u64 64),(R Z5312 u79 79),(R (R Z7530 u64 64) u128 128)⟩⟩,⟨⟨(R u14 Z478 14),(R u45 Z2299 45),Z3861,(R Z5544 u87 87)⟩,⟨Z1164,(R u113 Z2552 113),Z4588,(R Z5781 u112 112)⟩,⟨Z1756,Z2958,(R (R Z5232 u79 79) u87 87),Z6582⟩,⟨(R u39 Z2036 39),Z3352,(R Z5379 u84 84),(R Z7741 u104 104)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R u45 (R u14 Z2333 14) 45),(R Z4215 u79 79),(R (R Z5568 u87 87) u120 120)⟩,⟨Z1360,(R u113 Z2616 113),(R Z4659 u120 120),(R Z5809 u112 112)⟩,⟨Z1827,Z3006,(R Z5256 u79 79),(R Z6800 u68 68)⟩,⟨Z2158,Z3498,(R (R Z5413 u84 84) u120 120),(R Z7803 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2238,Z3684,(R (R Z5489 u86 86) u112 112)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2456 u64 64),(R (R Z4356 u86 86) u120 120),Z5619⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),Z2754,Z4723,Z5862⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z3102 u92 92),(R Z5300 u79 79),(R (R (R Z6877 u64 64) u68 68) u128 128)⟩⟩,⟨⟨(R u39 Z315 39),(R u12 Z2260 12),Z3761,(R Z5518 u87 87)⟩,⟨Z992,(R u113 Z2516 113),Z4556,(R Z5694 u120 120)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z5218 u79 79) u86 86) u120 120),(R Z6082 u70 70)⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z3261 u95 95) u128 128),(R (R Z5321 u84 84) u86 86),(R (R Z7556 u64 64) u128 128)⟩⟩,⟨⟨Z512,(R u109 Z2314 109),Z3874,(R Z5548 u87 87)⟩,⟨Z1254,(R u113 Z2557 113),(R Z4603 u112 112),(R Z5785 u120 120)⟩,⟨(R u39 Z1771 39),Z2972,(R Z5238 u79 79),Z6634⟩,⟨Z2044,Z3454,(R (R Z5386 u84 84) u120 120),Z7748⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R u45 (R u14 Z2338 14) 45),(R (R Z4235 u79 79) u112 112),(R (R Z5572 u87 87) u112 112)⟩,⟨(R (R Z1409 u92 92) u95 95),Z2646,(R Z4676 u112 112),(R Z5813 u120 120)⟩,⟨Z1831,Z3026,(R Z5275 u79 79),(R (R (R Z6817 u64 64) u68 68) u128 128)⟩,⟨Z2183,Z3536,(R (R Z5425 u86 86) u87 87),(R (R Z7826 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13438 ok13438)
