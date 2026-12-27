import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980549821) (lf 90169349013516) (lf 57349)) (node (lf 88859811084653856798556166) (lf 16644333688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953526449) (lf 123158724870216) (lf 12953526449) (lf 12953526449)) (node (lf 106994141370981130044981282) (lf 9371864829330008408128) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1122313) (lf 3178789) (lf 828759098391986196) (lf 1122313)) (node (lf 61026049777679) (lf 954875276826345507) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 8265006123018195828766) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757368004648) (lf 1130493675550572552) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 44531361898509) (lf 3178833) (lf 7305739406784581795878) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 7527082309176361648144) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750363153) (lf 1144024264971190312) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040960233) (lf 828753601303609382) (lf 16040960233) (lf 16040960233))) (node (node (lf 118208171532423) (lf 3506557) (lf 9003083072441500418116) (lf 118208171532423)) (node (lf 516123) (lf 14227767336) (lf 516123) (lf 516123)) (node (lf 761939) (lf 954858784151945262) (lf 761939) (lf 761939)) (node (lf 69827109511271) (lf 16846323828) (lf 69827109511271) (lf 69827109511271)))) (node (node (node (lf 1204363) (lf 17114833121) (lf 8781478918390379118604) (lf 1204363)) (node (lf 57727112241161) (lf 1144003926154002462) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 17046683726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 8265060189303468556360) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3408175) (lf 91269531746326) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 100065222246416) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772246155) (lf 9371900839435329765406) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 1130534357481406472) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940489) (lf 3318163) (lf 882806693846089784) (lf 9731940489)) (node (lf 93696104703966975552176150) (lf 864770298527350800) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7718215763) (lf 1008923970718318632) (lf 7718215763) (lf 7718215763)) (node (lf 1712305) (lf 138001998282822) (lf 1712305) (lf 1712305))) (node (node (lf 1269899) (lf 918841536031588368) (lf 130857722298476) (lf 1269899)) (node (lf 1400987) (lf 136350985551916) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 7379562419573154644020) (lf 1728715) (lf 1728715)) (node (lf 136905775308983) (lf 8559928836122088685576) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 9463472261) (lf 3195139) (lf 792723703900438542) (lf 9463472261)) (node (lf 15772000427) (lf 139651063988264) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 783713199668396062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 1135019264605536332) (lf 15906676901) (lf 15906676901))) (node (node (lf 774698310208405636) (lf 3440955) (lf 8560036937906308562980) (lf 774698310208405636)) (node (lf 3557187603) (lf 7379409277394614468624) (lf 3557187603) (lf 3557187603)) (node (lf 130306155323589) (lf 954858784151683112) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944442740780) (lf 138000521609230) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 15839133804) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 1143993478645661712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470319301) (lf 9298059827641410191404) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329415253) (lf 1130538758749208632) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1843345) (lf 12080021539) (lf 1843345) (lf 1843345)) (node (lf 16980091053) (lf 105565196386356) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 1144013269854961716) (lf 16980353237) (lf 16980353237)) (node (lf 66528440393785) (lf 11812274184) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 2617368583) (lf 3457297) (lf 7674674275065304383502) (lf 2617368583)) (node (lf 130303739125925) (lf 900818892459933748) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453701) (lf 7527055295275178770462) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1135043453861691470) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789794823) (lf 3342661) (lf 9002902910864219226148) (lf 43432789794823)) (node (lf 93089501971846011145191444) (lf 1116971880478474256) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 61028197556239) (lf 1116992771199516712) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 1130538756467507222) (lf 1957999) (lf 1957999))) (node (node (lf 10256777031044682629126) (lf 3211639) (lf 127555697705016) (lf 10256777031044682629126)) (node (lf 106115288719541) (lf 112160789856286) (lf 106115288719541) (lf 106115288719541)) (node (lf 12617996332616565440534) (lf 7379562416274619760686) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905641205973) (lf 1044943975603830854) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88255274414891845003001860) (lf 13691805772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 123157516910646) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 9371864823832450269238) (lf 14967038111) (lf 14967038111)) (node (lf 136905641238713) (lf 127552476479496) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 548871) (lf 14093884496544902529118) (lf 7674593209172499939340) (lf 548871)) (node (lf 127005875364007) (lf 16912449603) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 13690847308) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1135012667535769664) (lf 1876163) (lf 1876163))) (node (node (lf 9731907719) (lf 3162407) (lf 108861583835156) (lf 9731907719)) (node (lf 11142328850567594852366) (lf 139651063988302) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595131529) (lf 7822338308443889827870) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016103) (lf 138000521560072) (lf 16712016103) (lf 16712016103))) (node (node (lf 10035389073414974177288) (lf 3195219) (lf 8707691956389057855526) (lf 10035389073414974177288)) (node (lf 9002857885867424645268) (lf 9297969740255699828752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396644407632502259728) (lf 1008918473160097832) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958097) (lf 1130517866820010022) (lf 1958097) (lf 1958097))) (node (node (lf 10134659209) (lf 3408255) (lf 129755660517446) (lf 10134659209)) (node (lf 1564861) (lf 16912449576) (lf 1564861) (lf 1564861)) (node (lf 778267) (lf 1135002771931119662) (lf 778267) (lf 778267)) (node (lf 69826975260759) (lf 1130537662458789992) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1597587) (lf 2089185) (lf 127552744914956) (lf 1597587)) (node (lf 57728185999369) (lf 98966985670696) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840344261) (lf 138552693194836) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 1117002666804363336) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217674763) (lf 3375413) (lf 9076626829067826954262) (lf 42334217674763)) (node (lf 106114751783085) (lf 9664315408) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388872717) (lf 9371954882630858309662) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 1130504670935449612) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11879456905) (lf 3473761) (lf 1062950678941237304) (lf 11879456905)) (node (lf 105015777091751) (lf 900799095546380304) (lf 105015777091751) (lf 105015777091751)) (node (lf 102158438002440724053245970) (lf 1135043453861691432) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896947) (lf 127555161251944) (lf 7986896947) (lf 7986896947))) (node (node (lf 10551960982613777399830) (lf 1134996725959720976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 100067235512366) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 8265006135112823734324) (lf 1663131) (lf 1663131)) (node (lf 140204310323415) (lf 90169080578056) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 8560027918612425900046) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 819750800632234030) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 900806791724859422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 8265105227498765598796) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891447050372) (lf 3375425) (lf 11812503588) (lf 918828891447050372)) (node (lf 16308936883) (lf 8264852992934283558928) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 819754091852234792) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 1130531059349127182) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12147925139) (lf 3244397) (lf 1099005864239333480) (lf 12147925139)) (node (lf 31339772813353) (lf 9150593946049359642640) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470204565) (lf 9298167914032467279916) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306044981) (lf 1130517868833275972) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 319523) (lf 12215148598) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 116560312827956) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 9371954894725486215220) (lf 6510338135) (lf 6510338135)) (node (lf 13872496543863466164280) (lf 7231952413996934955016) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 4765048839) (lf 3277077) (lf 107761669537806) (lf 4765048839)) (node (lf 103915728511117) (lf 900827140072210486) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453641) (lf 9297942726354516951070) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 9371954912317672259668) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387271) (lf 3260743) (lf 130852890460196) (lf 96216999387271)) (node (lf 134702591025331) (lf 9150359758868735950864) (lf 134702591025331) (lf 134702591025331)) (node (lf 100949364644900102929465358) (lf 918839882200645672) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438291503) (lf 1130504672546062372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 3375481) (lf 135252279214136) (lf 10671546515)) (node (lf 16711622839) (lf 123155906297886) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 7896071250339426730030) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 1130537660177088582) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125905692565637) (lf 1597518) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325167) (lf 109964048269376) (lf 17114325167) (lf 17114325167)) (node (lf 193520556818524) (lf 9150593966940080570422) (lf 193520556818524) (lf 193520556818524)) (node (lf 1024123) (lf 792711609138135052) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1138821) (lf 115457101795695841518534718) (lf 11812306956) (lf 1138821)) (node (lf 1035923583015338118) (lf 17047249022) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630403) (lf 136353133035596) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 9371900858127027437632) (lf 1892547) (lf 1892547))) (node (node (lf 13490069641) (lf 3326247) (lf 130851816718356) (lf 13490069641)) (node (lf 131403519221927) (lf 1117015865977405536) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044945627757707400) (lf 954849988058923038) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241481) (lf 1130517864806744072) (lf 15638241481) (lf 15638241481))) (node (node (lf 79724190736521) (lf 3408215) (lf 108862791794726) (lf 79724190736521)) (node (lf 65424767508519) (lf 819734302253563920) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912724066449) (lf 116553870327848) (lf 114912724066449) (lf 114912724066449)) (node (lf 15906709713) (lf 1130533259983028262) (lf 15906709713) (lf 15906709713))) (node (node (lf 1515669) (lf 3539327) (lf 129756331606096) (lf 1515669)) (node (lf 2056381) (lf 100067101294636) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 9150593962542034059310) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 792710509358055432) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483101701) (lf 16980582625) (lf 135249326424076) (lf 2483101701)) (node (lf 10920940896786378424328) (lf 109964249595944) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 125907571875973) (lf 138552827412566) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 8265105225299742343240) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797105876965343236) (lf 3408183) (lf 127553416003606) (lf 9887797105876965343236)) (node (lf 11879702673) (lf 136349106503696) (lf 11879702673) (lf 11879702673)) (node (lf 100344237589254090412032012) (lf 900814488306286632) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 59930564993069) (lf 16845471756) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7674638247921714299016) (lf 3162467) (lf 936856486444400708) (lf 7674638247921714299016)) (node (lf 135801968418983) (lf 9371846788543219826704) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309215443) (lf 7084360466799689891884) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 138005085290612) (lf 16443662515) (lf 16443662515))) (node (node (lf 14966579351) (lf 13087522846) (lf 14966579351) (lf 14966579351)) (node (lf 4094074925) (lf 11677581358) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 7822320306140008218676) (lf 6510321741) (lf 6510321741)) (node (lf 9372063017957968363734) (lf 792724803009429512) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 91268994875406) (lf 13221666949)) (node (lf 11068316684945203691532) (lf 107214061289518) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127007083520135) (lf 1144001175226744862) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274567) (lf 9372062994310682837068) (lf 7047274567) (lf 7047274567))) (node (node (lf 17043571204103) (lf 3506497) (lf 101166076067876) (lf 17043571204103)) (node (lf 8929043885775664726162) (lf 783705503087001616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707800064226900869260) (lf 1008905279020367912) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 1130504671472320532) (lf 16980484301) (lf 16980484301))) (node (node (lf 14295408773) (lf 3211631) (lf 7674728341350577111096) (lf 14295408773)) (node (lf 66524279136297) (lf 9372080975723843518480) (lf 66524279136297) (lf 66524279136297)) (node (lf 1098995421161226388) (lf 8264952088618760306734) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 112434528969722038816768052) (lf 1130531062973005892) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1368227) (lf 12886237248) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 138550545711156) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 864791189248278582) (lf 6376054863) (lf 6376054863)) (node (lf 16712130805) (lf 8560117987306438590472) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 13355786375) (lf 3293463) (lf 127552879132686) (lf 13355786375)) (node (lf 6936768500368374268044) (lf 105564055650368) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 9150395795362336374814) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 9372063005305799114848) (lf 16577781927) (lf 16577781927))) (node (node (lf 6420178585566483398790) (lf 3195211) (lf 8781695104366632828964) (lf 6420178585566483398790)) (node (lf 103916265447589) (lf 6715398548333900709904) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750412365) (lf 1116998268757737512) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718443) (lf 1044925283906158628) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282224791) (lf 3539321) (lf 108864805060676) (lf 12282224791)) (node (lf 1116998273120780468) (lf 11543085096) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804116066455) (lf 9371810776238875213870) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618513076) (lf 1130531063778312272) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1026915284114751620) (lf 14362001443) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702584) (lf 117660629778496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305041) (lf 900825483825446976) (lf 15101305041) (lf 15101305041)) (node (lf 2089211) (lf 7674512144379207122956) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138823) (lf 17114718399) (lf 7674674273965792755724) (lf 1138823)) (node (lf 22542605918217) (lf 918841536971112478) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 14362001486) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 9371954901322555981888) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3440941) (lf 7231862349700968775702) (lf 9597722763)) (node (lf 131403384971407) (lf 9664004112) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302231115) (lf 1134993975838097438) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 16845438984) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316511015049) (lf 3359067) (lf 129753513033766) (lf 97316511015049)) (node (lf 65424633159703) (lf 9297978747454954586128) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027399313) (lf 139646433083432) (lf 14027399313) (lf 14027399313)) (node (lf 15906513073) (lf 101166881374235) (lf 15906513073) (lf 15906513073))) (node (node (lf 253979) (lf 734173610343907344) (lf 129757942218856) (lf 253979)) (node (lf 2056383) (lf 11543363628) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 7379517383576880857140) (lf 1827027) (lf 1827027)) (node (lf 140204444672215) (lf 6051171642093026263048) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 4630618117) (lf 2040033) (lf 6789077437138304417806) (lf 4630618117)) (node (lf 7181017131) (lf 13086867496) (lf 7181017131) (lf 7181017131)) (node (lf 8412670172896167502018) (lf 139653010145376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 9372062992111659581512) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743109) (lf 3277113) (lf 135249997512726) (lf 95117487743109)) (node (lf 12953460881) (lf 6346391609265000529936) (lf 12953460881) (lf 12953460881)) (node (lf 114912724082829) (lf 810743593928343592) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 1130537656284774412) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5570224147) (lf 3342691) (lf 13960085584) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 9371864802941729341456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 9150404810258172526636) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 1044936279022436408) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1581215) (lf 11543273516) (lf 1581215) (lf 1581215)) (node (lf 12953559213) (lf 136351119769646) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 8265060178308352278580) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957162926262) (lf 8707610875103090622472) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1543577607) (lf 3326217) (lf 936845489046421518) (lf 1543577607)) (node (lf 11068532865973856010252) (lf 1116988376039227438) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1035937878814244998) (lf 9297933719155262193694) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 1144031961552699470) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863553039) (lf 3195205) (lf 9002839860469435924516) (lf 43433863553039)) (node (lf 31339638464533) (lf 900799095143464976) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028331806791) (lf 900819985864507432) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127590573) (lf 1130494776001740822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1237015) (lf 3342703) (lf 108863999754296) (lf 1237015)) (node (lf 66524816023593) (lf 98966650126366) (lf 66524816023593) (lf 66524816023593)) (node (lf 47834326425623) (lf 819750794927980590) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576181) (lf 1130538759554515012) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29140078370853) (lf 13423370312) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 112162400469046) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 8265042165009354391606) (lf 6375989279) (lf 6375989279)) (node (lf 16712130745) (lf 7674737322161552801800) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 82473304375316) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 109956397858851) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 9371765731446508404766) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500738633) (lf 1130480481410842632) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 783713206245908614) (lf 3490125) (lf 936845490657034278) (lf 783713206245908614)) (node (lf 134702859460773) (lf 9371729694952907980816) (lf 134702859460773) (lf 134702859460773)) (node (lf 53331750412305) (lf 954873077803057192) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718383) (lf 1130537657895387172) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429905047) (lf 3391869) (lf 129755526299716) (lf 14429905047)) (node (lf 499739) (lf 12885426216) (lf 499739) (lf 499739)) (node (lf 1108003719927611542) (lf 9298059828740921819182) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298276040562678857908) (lf 15570526312) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 30239724216359) (lf 15033172003) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223028280) (lf 139650862661696) (lf 175926223028280) (lf 175926223028280)) (node (lf 876645) (lf 918839882334961728) (lf 876645) (lf 876645)) (node (lf 14020088513050675347516) (lf 6125057699778824273932) (lf 14020088513050675347516) (lf 14020088513050675347516)))))) (node (node (node (node (node (lf 155653) (lf 9335178535360133824700) (lf 8560027917512914272268) (lf 155653)) (node (lf 88859811120682653817520134) (lf 16643981379) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581241) (lf 136352864600136) (lf 1581241) (lf 1581241)) (node (lf 1892581) (lf 954868679756595264) (lf 1892581) (lf 1892581))) (node (node (lf 40134926016521) (lf 3195173) (lf 11812372500) (lf 40134926016521)) (node (lf 11142112669538808283150) (lf 123156241842254) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147913) (lf 9150449838557864919070) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 747682759421771784) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361898505) (lf 3211601) (lf 7674674288259443916838) (lf 44531361898505)) (node (lf 9002857885867424759956) (lf 810727102998806544) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396644407632502292552) (lf 112155421147176) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1958125) (lf 1130504672680280102) (lf 1958125) (lf 1958125))) (node (node (lf 118209782210711) (lf 3539325) (lf 114362497499206) (lf 118209782210711)) (node (lf 1007679) (lf 14362001448) (lf 1007679) (lf 1007679)) (node (lf 761931) (lf 963865983540903982) (lf 761931) (lf 761931)) (node (lf 69827109511255) (lf 16846340214) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 1335435) (lf 17114833089) (lf 107761535320076) (lf 1335435)) (node (lf 31338833158153) (lf 1144021518340046878) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 117661971955796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 9298077857433082495048) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 3457327) (lf 828759098526203926) (lf 13624500363)) (node (lf 8781505959783715651726) (lf 105562780467216) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1053954476615417994) (lf 9298122870339612098590) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726059) (lf 1130538755527983112) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316510998665) (lf 3375457) (lf 936849889374634040) (lf 97316510998665)) (node (lf 93696104730989123407757334) (lf 9150449830861283524624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5704933395) (lf 1117015860944044072) (lf 5704933395) (lf 5704933395)) (node (lf 1071986469257216176) (lf 138002669371472) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1302559) (lf 107212048023568) (lf 135256305746036) (lf 1302559)) (node (lf 2056363) (lf 138550008840236) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 7527136372163099492404) (lf 2056403) (lf 2056403)) (node (lf 140204310421719) (lf 6125057697579801018376) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 6789140487533087719438) (lf 10000343173)) (node (lf 11745452171) (lf 810742501865848876) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 810734797835272222) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1144026463994495052) (lf 16443547845) (lf 16443547845))) (node (node (lf 918813498284261508) (lf 3506491) (lf 8707610890496253411364) (lf 918813498284261508)) (node (lf 7717953587) (lf 7526983229984559317008) (lf 7717953587) (lf 7717953587)) (node (lf 114912724033677) (lf 1008901980485435432) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 1130511268139532302) (lf 15906726093) (lf 15906726093))) (node (node (lf 1220629) (lf 3342697) (lf 15973351534) (lf 1220629)) (node (lf 9076653868811560468630) (lf 9150539902853831098384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 117112149942421) (lf 8265060173910305767468) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329415221) (lf 891820488761327684) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1843393) (lf 12080930868) (lf 1843393) (lf 1843393)) (node (lf 1135012671898681516) (lf 109963242962996) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980353229) (lf 8265096207105371308084) (lf 16980353229) (lf 16980353229)) (node (lf 66528440295481) (lf 1044931879700856840) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4764852231) (lf 3490065) (lf 101164599672846) (lf 4764852231)) (node (lf 103915728511141) (lf 1008905283517022260) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259987013) (lf 783713201815928862) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1144052852273938510) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863667727) (lf 3162439) (lf 114360215797796) (lf 43433863667727)) (node (lf 93091568025198314593337380) (lf 1143993478645350416) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028197523471) (lf 1135007169977434152) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438324303) (lf 747687708499165220) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10256777044239291965458) (lf 3252619) (lf 129754720993336) (lf 10256777044239291965458)) (node (lf 12416639157) (lf 10603839518) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672278) (lf 7527136368864564609070) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641205941) (lf 1130531063107223622) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88255274414894044026257412) (lf 639011) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 136351656640566) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 1008906378532208694) (lf 17114587295) (lf 17114587295)) (node (lf 16712016057) (lf 129751499767816) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 286739) (lf 14093884496544902529086) (lf 91268860657676) (lf 286739)) (node (lf 127005338427527) (lf 16913031292) (lf 127005338427527) (lf 127005338427527)) (node (lf 614467) (lf 116561923440716) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1144019866924728384) (lf 1876131) (lf 1876131))) (node (node (lf 13490004103) (lf 3211559) (lf 114359142055956) (lf 13490004103)) (node (lf 11142328850567594819598) (lf 1008923975214694486) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044949476249747652) (lf 8265060166213724373022) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257865) (lf 828747552714588168) (lf 15638257865) (lf 15638257865))) (node (node (lf 1225023080250851340) (lf 3375445) (lf 8781478932684030279718) (lf 1225023080250851340)) (node (lf 1499191) (lf 7084369458605781860368) (lf 1499191) (lf 1499191)) (node (lf 12396644407632368042000) (lf 1117004865827602472) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958065) (lf 16845684774) (lf 1958065) (lf 1958065))) (node (node (lf 1237129) (lf 3441023) (lf 130855172161606) (lf 1237129)) (node (lf 1548467) (lf 17046683688) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 8265096203806836424750) (lf 680011) (lf 680011)) (node (lf 69826975260727) (lf 1130538761970434152) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 7158066364012550996100) (lf 2089153) (lf 129751768203276) (lf 7158066364012550996100)) (node (lf 10920724715757726105608) (lf 107214463729704) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 112713432342661) (lf 139652204838996) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 1135017065582280776) (lf 7852630117) (lf 7852630117))) (node (node (lf 42332338626565) (lf 3391797) (lf 107762206408726) (lf 42332338626565)) (node (lf 97318524526737) (lf 116557896908816) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928820162573) (lf 9298275992726942973982) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 1130511268005314572) (lf 1941613) (lf 1941613))) (node (node (lf 14026940553) (lf 3490145) (lf 1071957878195994680) (lf 14026940553)) (node (lf 135802505339063) (lf 7822320286348798918672) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430150867) (lf 1144050653250650152) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395719213236274) (lf 138004279984232) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10551960982613777399822) (lf 1144003925214478352) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 105564793733166) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 9150449850652492824628) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323383) (lf 8560027915313891016712) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 8781388847497343172622) (lf 11074117765)) (node (lf 1417261) (lf 864786796906020910) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 86866653413406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 9150593979034708475980) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401540) (lf 3408193) (lf 1044931881579905060) (lf 918828891648401540)) (node (lf 12282388627) (lf 9150296708473952649232) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 864790088797028392) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1130534357884059662) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295408787) (lf 3260781) (lf 1099008063262589036) (lf 14295408787)) (node (lf 66524279136309) (lf 9371954874934276915216) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269653364932) (lf 9371954890327439704108) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528305913909) (lf 13154607172) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 352291) (lf 12214362166) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 117659824472116) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 9298276004821570879540) (lf 6510338127) (lf 6510338127)) (node (lf 1693419988264583224) (lf 7305739390291907379208) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 9597689991) (lf 3162391) (lf 108861181181966) (lf 9597689991)) (node (lf 103915460010125) (lf 100066497511478) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259986953) (lf 9371729702649489375262) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 9150593984532266614870) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938927759) (lf 3293511) (lf 134151425392676) (lf 96217938927759)) (node (lf 99517816152213) (lf 9297933711458680799248) (lf 99517816152213) (lf 99517816152213)) (node (lf 100949364644900102929432590) (lf 105558351282216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 891802896575283236) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282159251) (lf 3424633) (lf 8707908139066776682552) (lf 12282159251)) (node (lf 12953526453) (lf 136350046027806) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164759) (lf 8265006131814288850990) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664330421) (lf 13959913552) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125906229436549) (lf 14228414548) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 112163071557696) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 9371954895824997842998) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1040507) (lf 6789041407241773760524) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204357) (lf 17114783983) (lf 1098975075497836556) (lf 1204357)) (node (lf 1035927981061849222) (lf 89620801191966) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663171) (lf 138552156323916) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 8265105220901695832128) (lf 1892515) (lf 1892515))) (node (node (lf 900799099506311300) (lf 3457321) (lf 134150351650836) (lf 900799099506311300)) (node (lf 131403519221903) (lf 1144037461594194016) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044949476249747592) (lf 963857187447881758) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16712016073) (lf 9127026696) (lf 16712016073) (lf 16712016073))) (node (node (lf 9731956877) (lf 3424599) (lf 114360350015526) (lf 9731956877)) (node (lf 65424767508503) (lf 7822239221555506102288) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206733) (lf 123151745400872) (lf 15101206733) (lf 15101206733)) (node (lf 15906709681) (lf 1130534359494672422) (lf 15906709681) (lf 15906709681))) (node (node (lf 12416360585) (lf 10939924496) (lf 130855843250256) (lf 12416360585)) (node (lf 1564851) (lf 105564659515436) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 9298167915131978907694) (lf 1810635) (lf 1810635)) (node (lf 113038991888536552793096246) (lf 6789032397843495747592) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 4630585349) (lf 16980582593) (lf 81373390077966) (lf 4630585349)) (node (lf 1400875) (lf 112161125400616) (lf 1400875) (lf 1400875)) (node (lf 125908377247941) (lf 139652339056726) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 9150593976835685220424) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743115) (lf 3424567) (lf 129752439291926) (lf 95117487743115)) (node (lf 106114751766673) (lf 138548129792016) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827885064449117683724) (lf 94563234840616) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792429645) (lf 1130531059214909452) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1204243) (lf 3195235) (lf 13154779204) (lf 1204243)) (node (lf 135801968418967) (lf 918813494055895056) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430134419) (lf 8264952087519248678956) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 138005219508342) (lf 16577880275) (lf 16577880275))) (node (node (lf 12819095695) (lf 1335336) (lf 12819095695) (lf 12819095695)) (node (lf 8389107765) (lf 116559910174766) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 8265042163909842763828) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968363702) (lf 6789149491433807593480) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 8560036925811680657422) (lf 13221798021)) (node (lf 11068532865973856059428) (lf 1008901980485435427) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 127008023044231) (lf 7527046288075924013086) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 9372081008709192351820) (lf 7047274535) (lf 7047274535))) (node (node (lf 43431850270727) (lf 3522881) (lf 8560118002699601379364) (lf 43431850270727)) (node (lf 1482805) (lf 810727101253877776) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 1116991671687872552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484269) (lf 1130511268542185492) (lf 16980484269) (lf 16980484269))) (node (node (lf 14295670933) (lf 3244399) (lf 107764488110136) (lf 14295670933)) (node (lf 35737953542185) (lf 10603528222) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002017000365523092) (lf 9150395804158429397038) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641320661) (lf 1130533261996294212) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1400995) (lf 12885450816) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 139650057355316) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 7822284278442500816950) (lf 8523604055) (lf 8523604055)) (node (lf 136905775554793) (lf 8707691939896383438856) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10134610055) (lf 3326231) (lf 129751902421006) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 1008911880586788928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874249) (lf 9297969747952281223198) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 9372081019704308629600) (lf 15503777959) (lf 15503777959))) (node (node (lf 711647915559436422) (lf 3244363) (lf 9003056033251550101540) (lf 711647915559436422)) (node (lf 101716973625493) (lf 7084333429808762830864) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523155985) (lf 1144019866924613672) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943791) (lf 1130531060825522212) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429708439) (lf 3187075) (lf 114362363281476) (lf 14429708439)) (node (lf 516157) (lf 11677319208) (lf 516157) (lf 516157)) (node (lf 1108007568553951430) (lf 7527172397661583638574) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618382004) (lf 1130533262801600592) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1026919682161262724) (lf 14362632278) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441187619047702584) (lf 123158187999296) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843421) (lf 8265042170506912530496) (lf 1843421) (lf 1843421)) (node (lf 2056435) (lf 81373255860236) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204359) (lf 9408965512754617893054) (lf 101164465455116) (lf 1204359)) (node (lf 57727112241189) (lf 963877533244899358) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042086981) (lf 15033172046) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990819) (lf 9298276011418640646208) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3457325) (lf 90170020102166) (lf 11476770955)) (node (lf 131403384938639) (lf 94567664025616) (lf 131403384938639) (lf 131403384938639)) (node (lf 99740291179273090748661770) (lf 1144001175227056158) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960523) (lf 1044920334828765192) (lf 7449960523) (lf 7449960523))) (node (node (lf 114908697059465) (lf 3391835) (lf 130853024677926) (lf 114908697059465)) (node (lf 93694038668630720082395158) (lf 9371765723749927010320) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229187940496) (lf 1008922871206674472) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1908945) (lf 101166882185272) (lf 1908945) (lf 1908945))) (node (node (lf 221203) (lf 878288798419763216) (lf 130857453863016) (lf 221203)) (node (lf 1466539) (lf 116559775957036) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 819754093462863924) (lf 1827019) (lf 1827019)) (node (lf 140204444672183) (lf 6124958618387998687240) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 2483200005) (lf 2040001) (lf 82472901722126) (lf 2483200005)) (node (lf 7181033515) (lf 116561319460904) (lf 7181033515) (lf 7181033515)) (node (lf 7822338331541218279556) (lf 138555109113976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 963882476215320652) (lf 15638241445) (lf 15638241445))) (node (node (lf 112709673787525) (lf 3309881) (lf 792724804888477732) (lf 112709673787525)) (node (lf 864788446912544912) (lf 6641539514444890226704) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886871749) (lf 864786790262095912) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845590604) (lf 1130538755796418572) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14161191059) (lf 3178857) (lf 1044949474571255888) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 954842291477528592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 8265006130714777223212) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1130531062167699512) (lf 2007157) (lf 2007157))) (node (node (lf 1843359) (lf 13087637548) (lf 1843359) (lf 1843359)) (node (lf 16980123837) (lf 138550143057966) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 9298077846437966217268) (lf 15101305045) (lf 15101305045)) (node (lf 9372058511608756486326) (lf 9002758780282980319240) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617319431) (lf 3326221) (lf 11812323342) (lf 2617319431)) (node (lf 97318390292645) (lf 1144009973803499566) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466154191170060422) (lf 9371720695450234617886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 1117015860944044110) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750411) (lf 3227973) (lf 107763145932836) (lf 25840603750411)) (node (lf 64325255864357) (lf 918813493921382416) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523106831) (lf 918834384642424872) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307497500845) (lf 138000521674774) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836371475) (lf 3482023) (lf 8560181064089500958776) (lf 47830836371475)) (node (lf 11511056563710617616424) (lf 100066161770526) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 65426781003799) (lf 8264961095818015064110) (lf 65426781003799) (lf 65426781003799)) (node (lf 134706483601589) (lf 936857584546742342) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29140078338053) (lf 13690830883) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575607) (lf 12214452278) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 9150485880549023481910) (lf 8523603999) (lf 8523603999)) (node (lf 136905775456441) (lf 108860778528776) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13355901063) (lf 3473695) (lf 7305649324896429572116) (lf 13355901063)) (node (lf 8707709976289488437388) (lf 109964249645128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 864777995108745246) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731139051561) (lf 1130481580922486792) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 783713206178758790) (lf 3359055) (lf 11812519974) (lf 783713206178758790)) (node (lf 134702859460757) (lf 6715425569931664982032) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750395977) (lf 963880277192015912) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 1130538757407031332) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488019) (lf 3416479) (lf 130855037943876) (lf 100615985488019)) (node (lf 1007677) (lf 13422362664) (lf 1007677) (lf 1007677)) (node (lf 1108007568553853078) (lf 918829986730311726) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 16846225512) (lf 2023543) (lf 2023543))) (node (node (lf 56628003282983) (lf 15033720928) (lf 56628003282983) (lf 56628003282983)) (node (lf 175926223011896) (lf 112163608428616) (lf 175926223011896) (lf 175926223011896)) (node (lf 942181) (lf 7822338327135587500096) (lf 942181) (lf 942181)) (node (lf 14020088513050675216444) (lf 792723703766220812) (lf 14020088513050675216444) (lf 14020088513050675216444)))))) (node (node (node (node (node (lf 286725) (lf 2089087) (lf 792724803277864972) (lf 286725)) (node (lf 88859811120685952352403462) (lf 16644595832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581233) (lf 138551887888456) (lf 1581233) (lf 1581233)) (node (lf 1925349) (lf 1008911876090347584) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605864921497911300) (lf 3227941) (lf 101165002326036) (lf 79791760605864921497911300)) (node (lf 11142328850567594852390) (lf 136350381572174) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107132035269) (lf 9371810767442782191646) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751456828358694338600) (lf 1130494775062216712) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 44531361882121) (lf 3244369) (lf 101166210285606) (lf 44531361882121)) (node (lf 9002839869819446395028) (lf 7822230214356251344912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396576851988690042896) (lf 954875276826345512) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958121) (lf 1130511269750145062) (lf 1958121) (lf 1958121))) (node (node (lf 7896026205551422750854) (lf 3359103) (lf 8560226107782356140102) (lf 7896026205551422750854)) (node (lf 417835) (lf 15033172008) (lf 417835) (lf 417835)) (node (lf 1007709) (lf 1008901980485697582) (lf 1007709) (lf 1007709)) (node (lf 69827109511223) (lf 1130533264412213352) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 1597579) (lf 2089209) (lf 108861046964236) (lf 1597579)) (node (lf 57728185999397) (lf 94568939094056) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943859833552900) (lf 123159530176596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 954873077803106376) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 3506479) (lf 11812388886) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 109960827043856) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 9371909846634584522782) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1130494775330652172) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 3408225) (lf 12349472824) (lf 114908697043081)) (node (lf 101717107957927) (lf 9371810759746200797200) (lf 101717107957927) (lf 101717107957927)) (node (lf 7718232147) (lf 1135030259721961512) (lf 7718232147) (lf 7718232147)) (node (lf 7986913395) (lf 1441947) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551816850382935736334) (lf 954852740864573456) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056347) (lf 139649520484396) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 864790089736650804) (lf 1728667) (lf 1728667)) (node (lf 140204310421687) (lf 792723703497785352) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074084997) (lf 3260675) (lf 7305649321597894688782) (lf 11074084997)) (node (lf 15772016811) (lf 918841537910636588) (lf 15772016811) (lf 15772016811)) (node (lf 47834058006599) (lf 819741997224230942) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 8265096220299510841420) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046280383705464964) (lf 3522875) (lf 9002758795676143108132) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 711647911196475408) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301325) (lf 1135002771930857512) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726061) (lf 1130512367651176462) (lf 15906726061) (lf 15906726061))) (node (node (lf 1243022085866012676) (lf 3178861) (lf 16376004724) (lf 1243022085866012676)) (node (lf 1515577) (lf 9298113855443775946768) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 1008900880974069804) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867093) (lf 1130512371275055172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 123158188507280) (lf 12080144436) (lf 123158188507280) (lf 123158188507280)) (node (lf 1564735) (lf 112162266251316) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471756) (lf 9150593965840568942644) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 66528306077753) (lf 1071953477465128968) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2617434119) (lf 3522833) (lf 8560117990604973473806) (lf 2617434119)) (node (lf 97318390243469) (lf 1116991674574110772) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 8264925058224903012382) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 9150593983432754987092) (lf 15638257863) (lf 15638257863))) (node (node (lf 81605370723237347941498886) (lf 3211591) (lf 127554355527716) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337364) (lf 6641602564839673528336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929465414) (lf 1144014369366392872) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324271) (lf 1130494776941264932) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10256777044238822162438) (lf 3309943) (lf 130854232637496) (lf 10256777044238822162438)) (node (lf 136901614297269) (lf 116558836432926) (lf 136901614297269) (lf 136901614297269)) (node (lf 12618104422856248573974) (lf 864786791201767470) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641074869) (lf 1130533262130511942) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 99517413499013) (lf 1335374) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 138550679928886) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 1116992771199713334) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933496) (lf 8707908112678497615880) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902398014) (lf 828759097855115276) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 17046986878) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 680003) (lf 117661435084876) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 9150539929242110165056) (lf 1925351) (lf 1925351))) (node (node (lf 9731907717) (lf 3260711) (lf 127553281785876) (lf 9731907717)) (node (lf 97318524510351) (lf 1144031966183538774) (lf 97318524510351) (lf 97318524510351)) (node (lf 936859236700815496) (lf 9150503881753393463326) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136904835915977) (lf 1130511267736879112) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1225023080250851336) (lf 3391829) (lf 9002839861568947552294) (lf 1225023080250851336)) (node (lf 31339772796967) (lf 7379517363785671557136) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 1135019264605519912) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040730801) (lf 1044926383417786406) (lf 16040730801) (lf 16040730801))) (node (node (lf 1515671) (lf 3473791) (lf 134153707094086) (lf 1515671)) (node (lf 1548459) (lf 95669054717996) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 9150539919346505515054) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 65428660084791) (lf 1130537662727225452) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1089541) (lf 17114603713) (lf 130851279847436) (lf 1089541)) (node (lf 10920940896786378440740) (lf 105564055535656) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 125908377215173) (lf 123159664394326) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 1144024264971239496) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217707533) (lf 3424565) (lf 108861718052886) (lf 42334217707533)) (node (lf 11879702701) (lf 117657408552976) (lf 11879702701) (lf 11879702701)) (node (lf 59928551661581) (lf 9372062969021915398174) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 1130512367516958732) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 114910844559497) (lf 3514795) (lf 1098979475960266808) (lf 114910844559497)) (node (lf 135802102669479) (lf 9150485859658302554128) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309199059) (lf 1144052852273938472) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 138004548419692) (lf 16577896691) (lf 16577896691))) (node (node (lf 86441664369572064459407374) (lf 10940039198) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 109962840309806) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 9298023803242437673012) (lf 1810525) (lf 1810525)) (node (lf 140204310192311) (lf 8707601867903835865096) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 792724803412082702) (lf 13221601413)) (node (lf 59926403964965) (lf 900815587817930787) (lf 59926403964965) (lf 59926403964965)) (node (lf 127008023060679) (lf 1008893184392364062) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 9298167931624653324364) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3440961) (lf 1098975077108449316) (lf 1171471)) (node (lf 16308953267) (lf 9297870661063897497616) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 900818886352863272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 1130493676355878932) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136283283) (lf 3309933) (lf 1099009162774216814) (lf 117110136283283)) (node (lf 35737953558569) (lf 9298275985030361579536) (lf 35737953558569) (lf 35737953558569)) (node (lf 990909030104334484) (lf 9372080991117006307372) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329300533) (lf 16845930564) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 417827) (lf 13087719478) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 123157382692916) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 7379562420672666271798) (lf 8523620447) (lf 8523620447)) (node (lf 1693419988264484920) (lf 7674674271766769500168) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 10134560903) (lf 3211543) (lf 114358739402766) (lf 10134560903)) (node (lf 130304812884133) (lf 1008906383028650038) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874309) (lf 7822230222052832739358) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 9371954913417183887446) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911371) (lf 3342663) (lf 135250937036836) (lf 96217938911371)) (node (lf 134702322573477) (lf 9371720687753653223440) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712209) (lf 954868679756480552) (lf 1712209) (lf 1712209)) (node (lf 13503584176538450182190) (lf 1130512369127571492) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14429642899) (lf 3449251) (lf 9003056044246666379320) (lf 14429642899)) (node (lf 136902151184565) (lf 138549069316126) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804653068487) (lf 9150449847353957941294) (lf 135804653068487) (lf 135804653068487)) (node (lf 134705544077493) (lf 16846028880) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 810742502000967812) (lf 14227767363) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9371810785588483047582) (lf 12885540928) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 193520556818512) (lf 9372062982216054931510) (lf 193520556818512) (lf 193520556818512)) (node (lf 1007731) (lf 78074720927756) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1335429) (lf 17114783967) (lf 7231952416195958210572) (lf 1335429)) (node (lf 8486322024707295297670) (lf 864780749256523806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 139651667968076) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 9150593972437638709312) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3375405) (lf 6125057705276382412822) (lf 1138699)) (node (lf 96218744414351) (lf 1144037463741677664) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249731208) (lf 1008893184392675358) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117020816129425608) (lf 10402988040) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 97316511015053) (lf 3490135) (lf 8560226090190170095654) (lf 97316511015053)) (node (lf 65424633258007) (lf 8264961079325340647440) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432081) (lf 136347495546920) (lf 14027432081) (lf 14027432081)) (node (lf 1941713) (lf 1130537658029604902) (lf 1941713) (lf 1941713))) (node (node (lf 1515657) (lf 9664225296) (lf 134154378182736) (lf 1515657)) (node (lf 1564843) (lf 109962706092076) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 9371954891426951331886) (lf 2056413) (lf 2056413)) (node (lf 136905775538391) (lf 7674476113383164837896) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 1409392645) (lf 2072801) (lf 6124994650483552600078) (lf 1409392645)) (node (lf 3154485291) (lf 112163272884264) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 136354475212896) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 9298167929425630068808) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787531) (lf 3178809) (lf 130851950936086) (lf 112709673787531)) (node (lf 12953460909) (lf 139647641436176) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939109294114947084) (lf 1008900880973791272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429613) (lf 1130533258238197772) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1543675923) (lf 3228003) (lf 936857585956028486) (lf 1543675923)) (node (lf 135802505322663) (lf 9150503874056812068880) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309182611) (lf 9297969755648862617644) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 1130511270958104632) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140077751713934) (lf 1597480) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 117659421818926) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 9150485879449511854132) (lf 6241820749) (lf 6241820749)) (node (lf 9372063017957968232630) (lf 91268592222216) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 9076545759876487626766) (lf 7231862348606289805445)) (node (lf 11068532857727317475340) (lf 1008901984982138926) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1035945575462789314) (lf 774706002561171486) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986864231) (lf 1117009263874179150) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603766799) (lf 3547567) (lf 8707691955289546227748) (lf 25840603766799)) (node (lf 31339638579237) (lf 819734300642836496) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854107422429315212) (lf 1135006070465789992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 16845537300) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136283269) (lf 3285391) (lf 8560172056890246201400) (lf 117110136283269)) (node (lf 66524816023605) (lf 94568603549726) (lf 66524816023605) (lf 66524816023605)) (node (lf 1098999269653250196) (lf 7084369475098456277038) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641320629) (lf 1130534361507938372) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1466531) (lf 13087801408) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 105565330604086) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 8265006136212335362102) (lf 6376054815) (lf 6376054815)) (node (lf 136905775554745) (lf 7674728314962298044424) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 130851414065166) (lf 11208351879)) (node (lf 8707655931444491223180) (lf 1144019869408149568) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12101532530700077023240) (lf 8264961087021922041886) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9076870068535266164902) (lf 137997836312584) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783705509597364358) (lf 3293515) (lf 9003083054849314373668) (lf 783705509597364358)) (node (lf 134702591025317) (lf 9150368766067990708240) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750412361) (lf 918844280247222312) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718439) (lf 1130533259848810532) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282159239) (lf 3219847) (lf 8560226106682844512324) (lf 12282159239)) (node (lf 499763) (lf 12080021544) (lf 499763) (lf 499763)) (node (lf 999917328870719638) (lf 900815588220796974) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150688575524852891828) (lf 1130534362313244752) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8412526040113556504708) (lf 14362001475) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 136352327729216) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843409) (lf 9150485886046581620800) (lf 1843409) (lf 1843409)) (node (lf 2056427) (lf 7674521151578461880332) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335431) (lf 17114833145) (lf 8560117989505461846028) (lf 1335431)) (node (lf 31338833174537) (lf 1008895937332641822) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412128261) (lf 16643981390) (lf 46734412128261) (lf 46734412128261)) (node (lf 1597603) (lf 9372062987713613070400) (lf 1597603) (lf 1597603))) (node (node (lf 13624254603) (lf 3506477) (lf 8560027923010472411158) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 95667175669776) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772262603) (lf 9150539910550412492830) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 1130531058946473992) (lf 7449960491) (lf 7449960491))) (node (node (lf 11879456911) (lf 3490139) (lf 8707908129171172032550) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 7379562399781945344016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728595) (lf 1117009263874179112) (lf 1728595) (lf 1728595)) (node (lf 1908913) (lf 138001058758712) (lf 1908913) (lf 1908913))) (node (node (lf 1302683) (lf 774708755769425936) (lf 134155988795496) (lf 1302683)) (node (lf 1466523) (lf 117659287601196) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 7822239241346715402292) (lf 2056415) (lf 2056415)) (node (lf 136905775440087) (lf 792711608869699592) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 4630683653) (lf 1144052860462039232) (lf 9076473702282449567758) (lf 4630683653)) (node (lf 11745468587) (lf 123156241842216) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 139654620758136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1008918473160114252) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552868493) (lf 3359035) (lf 6789149506826970382372) (lf 112711552868493)) (node (lf 1466419) (lf 6715326490739862650896) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 900815587817930792) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429720636300764741676) (lf 1130493675953225742) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013723795) (lf 3211625) (lf 1062963873080770640) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1116971880478785552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262509879364) (lf 900814488709169196) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867123) (lf 1130533261190987832) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12953313425) (lf 11678277678) (lf 12953313425) (lf 12953313425)) (node (lf 12685058221) (lf 139649654702126) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 1008905279020580916) (lf 15101305037) (lf 15101305037)) (node (lf 2039929) (lf 828759097586679816) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4764803079) (lf 3326223) (lf 1044931880103510030) (lf 4764803079)) (node (lf 97318390292621) (lf 819754099167117364) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575395639430) (lf 6715398556030482104350) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 1135030259721961550) (lf 7986798631) (lf 7986798631))) (node (node (lf 43432789794827) (lf 3260741) (lf 108862657576996) (lf 43432789794827)) (node (lf 64325255864341) (lf 79170072018960) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028331806735) (lf 100060793061416) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 1130512368188047382) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447049751) (lf 3359091) (lf 114361557975096) (lf 47832447049751)) (node (lf 11511308769138242404404) (lf 105563719991326) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 65426780905495) (lf 9150404811357684154414) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028053) (lf 1130517868967493702) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 55528894341157) (lf 13691543628) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 116560447045686) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 9371846809433940754486) (lf 15101321431) (lf 15101321431)) (node (lf 16712114409) (lf 114358336749576) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 90169885884436) (lf 13356032135)) (node (lf 1433647) (lf 1117002671837872200) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 7822284265248361283614) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 1130485978969063432) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187857) (lf 3457359) (lf 1044931881714122790) (lf 1187857)) (node (lf 134702322458773) (lf 7084360451406527102992) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535388905489) (lf 1117002666804314152) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773452463) (lf 96768164585510) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171532435) (lf 3441021) (lf 134153572876356) (lf 118208171532435)) (node (lf 516147) (lf 13690830888) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 8265060175009817395246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827109511283) (lf 16846258284) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 30239724199943) (lf 15033172035) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581247) (lf 13422411848) (lf 1581247) (lf 1581247)) (node (lf 827459) (lf 8265060184905422045248) (lf 827459) (lf 827459)) (node (lf 14020088513050138345532) (lf 6789140486433576091660) (lf 14020088513050138345532) (lf 14020088513050138345532)))))) (node (node (node (node (node (lf 155655) (lf 69826975227967) (lf 6789149493632830849036) (lf 155655)) (node (lf 100617059360903) (lf 16912769148) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 139651399532616) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1116998268757852224) (lf 1990885) (lf 1990885))) (node (node (lf 9740205152082650513412) (lf 3309861) (lf 107762072190996) (lf 9740205152082650513412)) (node (lf 11142328842320922066958) (lf 139648916504654) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912455598217) (lf 8265042151815214858270) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757367775272) (lf 96767426232328) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1224988445433233416) (lf 3342673) (lf 8560118003799113007142) (lf 1224988445433233416)) (node (lf 9002857884217955877012) (lf 9150395787665754980368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396644407632502292496) (lf 963882476215304232) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040927409) (lf 1130512369261789222) (lf 16040927409) (lf 16040927409))) (node (node (lf 1237141) (lf 3383707) (lf 127556637229126) (lf 1237141)) (node (lf 94905178124558540946620442) (lf 16643981352) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761883) (lf 1116988373153202222) (lf 761883) (lf 761883)) (node (lf 66528440148023) (lf 1130534363923857512) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1335443) (lf 17114800321) (lf 114358605185036) (lf 1335443)) (node (lf 57727112224777) (lf 95668450738216) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 136353669906516) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 963880277192065096) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3522863) (lf 101165136543766) (lf 1155085)) (node (lf 8781505959233624260750) (lf 112159850332176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 9150593953745941037086) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 138000521592844) (lf 16040943787) (lf 16040943787))) (node (node (lf 11879456909) (lf 3440993) (lf 1044936280431722552) (lf 11879456909)) (node (lf 135802102669491) (lf 7527172381168909221904) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839151123) (lf 1144037459110920232) (lf 5839151123) (lf 5839151123)) (node (lf 7986896979) (lf 2056368) (lf 7986896979) (lf 7986896979))) (node (node (lf 10551960965571011592206) (lf 1116982327450206224) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150015983770) (lf 98967723868206) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 7822284277342989189172) (lf 2056395) (lf 2056395)) (node (lf 135805995245751) (lf 6789140484234552836104) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 90169483231246) (lf 13221568645)) (node (lf 15771984011) (lf 1008900885470511148) (lf 15771984011) (lf 15771984011)) (node (lf 98531217785703672605851654) (lf 864777994169024542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 9298113888429124780108) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891648401546) (lf 3350935) (lf 828759099465728036) (lf 918828891648401546)) (node (lf 12148170899) (lf 7822131135164449013776) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 1144009971319816232) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 1130517865209397262) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182981059645083369476) (lf 3195245) (lf 16510222454) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 9371900831738748370960) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510330671253) (lf 9150593961442522431532) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867061) (lf 936856485035114564) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 303139) (lf 13087703092) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 12080234548) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 9298167918430513791028) (lf 1826911) (lf 1826911)) (node (lf 1693419988264583272) (lf 1098975075229401096) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 4764917767) (lf 3195157) (lf 9076626824669780443150) (lf 4764917767)) (node (lf 130304007577765) (lf 864791194952532022) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874311) (lf 9150368773764572102686) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 9298167936022699835476) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387275) (lf 3227975) (lf 129753378816036) (lf 96216999387275)) (node (lf 101716973740197) (lf 774698305979777040) (lf 101716973740197) (lf 101716973740197)) (node (lf 100948774286038799349235726) (lf 900825483422728232) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438291535) (lf 138000521789476) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10256777044239291965446) (lf 3342711) (lf 134152767569976) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 117658348077086) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164807) (lf 7822284274044454305838) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461525) (lf 1130534361642156102) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 125906229502117) (lf 639043) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 139650191573046) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 8265096208204882935862) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056315) (lf 9003056017858387312648) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1106053) (lf 14093884496544365527102) (lf 936845488912203788) (lf 1106053)) (node (lf 1035927981531652258) (lf 17046683715) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1614019) (lf 123158993305676) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 9298113881832055013440) (lf 1990887) (lf 1990887))) (node (node (lf 13490004101) (lf 3309863) (lf 129752305074196) (lf 13490004101)) (node (lf 97318524477583) (lf 1117015863829921888) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560226109437932765320) (lf 9298077834343338311710) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712016101) (lf 1130512367248523272) (lf 16712016101) (lf 16712016101))) (node (node (lf 1225023080250834952) (lf 3359063) (lf 107763280150566) (lf 1225023080250834952)) (node (lf 31339772698647) (lf 7527091316375616405520) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432137) (lf 1144026463994478632) (lf 14027432137) (lf 14027432137)) (node (lf 1941737) (lf 1130531060959739942) (lf 1941737) (lf 1941737))) (node (node (lf 1220745) (lf 3506559) (lf 127557308317776) (lf 1220745)) (node (lf 1548443) (lf 98967589650476) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 9150548926545760272430) (lf 1827037) (lf 1827037)) (node (lf 69826975162455) (lf 6051162634893771505672) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1409359877) (lf 2072825) (lf 134149814779916) (lf 1409359877)) (node (lf 10920940896786378440712) (lf 109955995164712) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 117111478853765) (lf 136353804124246) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 9150539933640156676168) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217674757) (lf 3359031) (lf 114359276273686) (lf 42334217674757)) (node (lf 12953460911) (lf 123154966773776) (lf 12953460911) (lf 12953460911)) (node (lf 100344827939109294114947140) (lf 810742494416699432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478765) (lf 10403020812) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14027202705) (lf 3539297) (lf 1107986675215024184) (lf 14027202705)) (node (lf 135802102669463) (lf 9298059812248247402512) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916691) (lf 8264925065921484406828) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 138004682637422) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671546511) (lf 10603749406) (lf 10671546511) (lf 10671546511)) (node (lf 8389140541) (lf 112161863598126) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 900818886755680308) (lf 6510321749) (lf 6510321749)) (node (lf 135805189939383) (lf 9002749773083725561864) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 6789149494732342476814) (lf 11074183301)) (node (lf 59926403915789) (lf 95668451000366) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 1116979577059868702) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 9371954907919625748556) (lf 7986815079) (lf 7986815079))) (node (node (lf 17043571204107) (lf 3473729) (lf 7305739405685070168100) (lf 17043571204107)) (node (lf 16308920467) (lf 9371657637358869921808) (lf 16308920467) (lf 16308920467)) (node (lf 8117504253868195217548) (lf 954862082686615592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 138000521658388) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925125) (lf 3162479) (lf 7305793459875714990136) (lf 12147925125)) (node (lf 66524816023607) (lf 9372062961325334003728) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098999269653364884) (lf 7084360467899201519662) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329169461) (lf 1044942876092203076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1351843) (lf 12885426211) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 136351522422836) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 7527136373262611120182) (lf 6510338079) (lf 6510338079)) (node (lf 1693419988130267192) (lf 101164197019656) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 11208302727) (lf 3277079) (lf 9002947934765865107470) (lf 11208302727)) (node (lf 130303739076749) (lf 1144021519950659638) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 8264952079822667284510) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 9298276029010826690656) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911367) (lf 3457353) (lf 8707908128071660404772) (lf 96217938911367)) (node (lf 134702322573461) (lf 6641611572038928285712) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523156041) (lf 1008911876090232872) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503516619794991923246) (lf 16845668388) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671546503) (lf 3506553) (lf 7674737355146901635140) (lf 10671546503)) (node (lf 16711622837) (lf 139648580960286) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 9298023799943902789678) (lf 122609976533143) (lf 122609976533143)) (node (lf 9298276040563618513108) (lf 1044949473161969744) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1026919682631049378) (lf 14228676692) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1581121) (lf 116561118134336) (lf 1581121) (lf 1581121)) (node (lf 193520556802128) (lf 7527172407557188288576) (lf 193520556802128) (lf 193520556802128)) (node (lf 2072827) (lf 792714907673067532) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1597573) (lf 17114718431) (lf 7305739392490930634764) (lf 1597573)) (node (lf 31338833174565) (lf 900827138461597726) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 14227767374) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 9298167925027583557696) (lf 1925315) (lf 1925315))) (node (node (lf 5033287691) (lf 3391789) (lf 6789140491931134230550) (lf 5033287691)) (node (lf 131403384971431) (lf 86871082516496) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 1116979577060179998) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 9127813128) (lf 1925227) (lf 1925227))) (node (node (lf 9731956873) (lf 3539287) (lf 127554489745446) (lf 9731956873)) (node (lf 65425170161703) (lf 9150404794865009737744) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101206729) (lf 138546787237928) (lf 15101206729) (lf 15101206729)) (node (lf 1941681) (lf 1130538757541249062) (lf 1941681) (lf 1941681))) (node (node (lf 101165137297544) (lf 13087408144) (lf 135253889826896) (lf 101165137297544)) (node (lf 1564827) (lf 112161729380396) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 9372062977818008420398) (lf 1810587) (lf 1810587)) (node (lf 136905775538359) (lf 76974940848136) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 2483134469) (lf 2072769) (lf 792716007318929422) (lf 2483134469)) (node (lf 3020251147) (lf 10939383848) (lf 3020251147) (lf 3020251147)) (node (lf 125908377182341) (lf 138553498501216) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443580645) (lf 9371954905720602493000) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835723) (lf 3211577) (lf 134150485868566) (lf 112711552835723)) (node (lf 11879686289) (lf 711647908646338576) (lf 11879686289) (lf 11879686289)) (node (lf 100344827939109294114897932) (lf 1116987273641295912) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930162339885) (lf 1130534357749841932) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 3422740499) (lf 3309923) (lf 13288996934) (lf 3422740499)) (node (lf 135801968320663) (lf 9298077826646756917264) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929188018558074372242) (lf 8264961094718503436332) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 16845832248) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302673) (lf 11544059948) (lf 1302673) (lf 1302673)) (node (lf 12953559221) (lf 123156980039726) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 918833285265195060) (lf 8389369941) (lf 8389369941)) (node (lf 9150697582724241866934) (lf 8560036922513145774088) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1006706695) (lf 3293449) (lf 828759097989333006) (lf 1006706695)) (node (lf 11068532865973856059404) (lf 1116988373152940067) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 963880284776317062) (lf 8264916051025648255006) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 1144030862041055310) (lf 7449927751) (lf 7449927751))) (node (node (lf 43432789811215) (lf 3178821) (lf 8781478931584518651940) (lf 43432789811215)) (node (lf 64324987412517) (lf 864770297587630096) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898083468) (lf 864791188308672552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 1130537656821645332) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087049461892) (lf 3309935) (lf 7674737348549831868472) (lf 954862087049461892)) (node (lf 66524279119913) (lf 95668115193886) (lf 66524279119913) (lf 66524279119913)) (node (lf 1761367) (lf 7379517380278345973806) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 1130537660042870852) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1351717) (lf 13422362691) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 109963377180726) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 9371810780636921724982) (lf 8523604047) (lf 8523604047)) (node (lf 16712130793) (lf 107761266884616) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 134149948997646) (lf 13355835527)) (node (lf 8707709976289488486540) (lf 918844288233209928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12101532530700077006856) (lf 9150404802561591132190) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1908841) (lf 138004682096667) (lf 1908841) (lf 1908841))) (node (node (lf 783713206245908618) (lf 3391821) (lf 828759099599945766) (lf 783713206245908618)) (node (lf 103915996881045) (lf 9297942718657935556624) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523123217) (lf 109956397858856) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911023) (lf 1130534359360454692) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642887) (lf 3375485) (lf 127556503011396) (lf 14429642887)) (node (lf 499755) (lf 12214255656) (lf 499755) (lf 499755)) (node (lf 1108007568553951382) (lf 8265042160611307880494) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298262528114529304756) (lf 1130537660848177232) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368103) (lf 14362894422) (lf 1368103) (lf 1368103)) (node (lf 175926223028284) (lf 138551351017536) (lf 175926223028284) (lf 175926223028284)) (node (lf 843877) (lf 9371846814931498893376) (lf 843877) (lf 843877)) (node (lf 2072701) (lf 82472767504396) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597575) (lf 2089213) (lf 8707691942095406694412) (lf 1597575)) (node (lf 57728185999399) (lf 1008913529518686238) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943860034904130) (lf 16912449614) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 918844280381472840) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3359023) (lf 9076536757075279380502) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 98965710602256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 9298113863140357341214) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 1130533257969762312) (lf 16040960235) (lf 16040960235))) (node (node (lf 14026940559) (lf 3539291) (lf 9003056034351061729318) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 7527136352371890192400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167571) (lf 1135023662652096552) (lf 5839167571) (lf 5839167571)) (node (lf 15638077617) (lf 138001864065092) (lf 15638077617) (lf 15638077617))) (node (node (lf 1269907) (lf 810737552788455440) (lf 135255500439656) (lf 1269907)) (node (lf 2056371) (lf 123156845821996) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 8264961099116549947444) (lf 1826971) (lf 1826971)) (node (lf 136905775440055) (lf 6789041405042750504968) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 6125057700878335901710) (lf 4630814725)) (node (lf 11611234443) (lf 139648916504616) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 139654889193596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1117004865827618892) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835717) (lf 3391803) (lf 91270471270436) (lf 112711552835717)) (node (lf 3691421747) (lf 7084261372214724771856) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871693) (lf 95662746484776) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845393964) (lf 96767426281486) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 14161207443) (lf 3228009) (lf 15570698344) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1134986279256702992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509879316) (lf 8265042159511796252716) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528306159669) (lf 1130537659237564472) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1581201) (lf 13087653934) (lf 1581201) (lf 1581201)) (node (lf 16980091061) (lf 100067638165556) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 1116991671688085556) (lf 14832804045) (lf 14832804045)) (node (lf 66528440393833) (lf 936845488643768328) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1543626759) (lf 3375377) (lf 1107982274886811662) (lf 1543626759)) (node (lf 95119232770189) (lf 864790095440904244) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646665) (lf 7084333437505344225310) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1144037459110920270) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750407) (lf 3293509) (lf 8781541981979301953572) (lf 25840603750407)) (node (lf 64324987297813) (lf 1008885487810969616) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028197556295) (lf 1008906378532012072) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298226494919463764140) (lf 16845553686) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10256632915856606773254) (lf 3277173) (lf 8560226100085774745656) (lf 10256632915856606773254)) (node (lf 11511308765289750364200) (lf 109961766567966) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12618104422856248672326) (lf 9371765740242601426990) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104933028021) (lf 16845946950) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88255274378863047984037892) (lf 13690830915) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 117659958689846) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 8265060179407863906358) (lf 17114587351) (lf 17114587351)) (node (lf 16712114361) (lf 8560226073697495678984) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 7305658333200028598407) (lf 3522847) (lf 91269397528596) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 112163272900684) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035271) (lf 7896071241543333707806) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757368004680) (lf 738675560167014408) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9346855575561) (lf 3539279) (lf 1098975077242667046) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 7379508356586416799760) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750395921) (lf 1135017065582231592) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712696983726) (lf 138000521805862) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782145171) (lf 3473789) (lf 135253084520516) (lf 118209782145171)) (node (lf 516139) (lf 639016) (lf 516139) (lf 516139)) (node (lf 778333) (lf 9150503890549486485550) (lf 778333) (lf 778333)) (node (lf 66528440377399) (lf 16846274670) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 88859811120685952419553314) (lf 15033983072) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581245) (lf 117661166649416) (lf 1581245) (lf 1581245)) (node (lf 843811) (lf 9298077853035035983936) (lf 843811) (lf 843811)) (node (lf 16980549869) (lf 7305649320498383061004) (lf 16980549869) (lf 16980549869)))))))
set_option maxRecDepth 524288 in
private def p38182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104423e92988af315e42cc857aa44f01f491353018a5615da97fc72d0c86187a97cd2f902c9471e20791c6a5fb012495c52fb86324bc24a1c8c712861a0297cc86f11d1196e32d855d08914bde970805d25eb250404388579242215a1a0c66f00e2116a19fc33f07260d023f0c6370fc21a5245ac1c711694bce3b782c90ee54bc60e492f08d0f0724188821f04064a8434352f18ca6019410152ef8e5a1f543db445588221152976c1c9026a0c3c101816512ab2234437c95510dd0c2603b8458860b0c241c58304a41b01f490652eb82e617842bb4d319a6a36b41da8d309a6b0ebc1d583ad1a694ba60e7804b03d94b9e1e585cf24f91de606b80d918811dce3bc86070ee54b963f485b9015a4a0c35c825725c725fc44dc95b1135383e3a3874b1c1d4b863288684a5bf08d414452dd8c8e07d22a1c5430b554b6e04c80c0a5b31cb43b852d78e5a190c3b8432b86560c9c1d352d587c20ce2969c61b00554b3e9679062a5974b2c8c752d183be406a967d0710f8a41da8e1c2890fd6470a966c8c71285077e81787c5205100de0e38037049e077a965d1950f8a4572964c09901e14b1e04c80c48f731fc43f7883c8f6b1ed430787b8a58b074410ac671042912de1ee84b6a58703d411f809904f14b0620785bb0b7a1102462c991070e235446248b392da22ca95fc66910261eca95ec27304f608fc06152bb8f661ec419b8574a573026406152b78a5a1ce295ac09901e549b6936913ea567074c11f802aa5630c4410152af803a187a956c65f088f102422351a3a3461f148b452ab881201a4224495f92aa257a954c2c5074d4a9e3e09160a54b0744336861ea5474a8c584874516094a8e3a3874b16894a8607c893aa53f238c4804985930a261c485525b8036496a94ecf310f7e3cca94dc47308ce3a3a79fc23d05393b5e79f82d91dad4a66023843ea52f187c3f987330b554a561c388c9130e22f24bcc3c907e5212e4bc884b12fb24942f4496b92fa1f2c426c84d12d54a4e1d787f88843101c21048e392e6238a3fcc7e90ff11cbe3f9872ea523101c313846d08411cbe39785aa916b0b64314803b03c122261af888912e622d2947c23d013e03c2946c4990b6212c2065c1730bc206d2063c0c70022032a93ed27d0bd14a2e2df8427099d4a260cc83d501c606aa928c3c924a14a1e3b387570c3d4a163f5878310114a0e1da86b90ff94a061d785b30b9249fe2f5927d87ee49ee495892d11a112de11e82a9054512ce2598583096d49e62d785e6a4ef1fbc2e0875d100521e62b1891310f149d60e780450c8a0bd40f9484380a210ea014c5330052006c2bb85750cde1162420c00d10862102939c6a50945117603d845ca4e317ac407926fa35e248a22ec4110ae219bc22e526da24a1f0c8a3526b87d2206a934c6390871499e31481dea4cb19cc931c1d10421151619e8577058a14ac0ab45418a8215142d552618bca071292fc1d10cce084292ec2ed0fc9496e01080f2a4b30b341d352578b7e134a92ac7650fc9494e162833aa4a30ebc1fb524fa2ba463c3e19196916f220c45b524d9822492e0568ba090371fc440d48b992aa22e2924c40f039e014c01552478a5616aa922c2ed05f20e9a921c63f098e10e2920d23b0d0948fe4ba8866929f25cc4a7523d876e071291dc883127948e632380530879237e49088de841b0744106488392ea220a23fc47f246f199491940a58342029291ac0a101e5115e2088456a467104422c52318cd619cc14f522f81fa0712913c411244d48861c682a290eb488443a522d8dc20a8a915c84f10f5215642a8874a383074410948fda38223f2914c7f1042a19b4338881aa44f19cc22c52258ce2084a911c1d1042948864c38922a43f052c0a8802aa43b08f4151521b8b7e153290cc41108b9485e90385eaa42b1044339845ca42707443398214a4171b5490552118a56154a47dc98711f521a64aa88689293258c4a4520f8e5a1dba46cc97511b148363398212921f261c487520b8a1e1342427c84f11f9225e4bd889690ab2154904c9230bd5481e8dd8924922b24b448a4913909a244a902cb6f03722fe2901c5c309a948061dc91e8a3ff23644ba893ca3fb06740d080f2a3f71d1c1d987faa3f322b44b6897c915326144c388a8a3ef08f414f51f58c061eca8f9c6690f6547c68d78976a3df0d0c8f6c39b054d47ae0e981d5074d47a611e8276a3cf22244b988d6a3cb127c2d551e38fde0f0436e8802a3c301ac049801101e5477e4278861021547768e483f290c72344085885190a2218a6a0c3af075a35028edc8cb115725ec45551d9882610542d551d7817e079413c51d585ce47328e9c2c5239947461d78c04a39f035c2ec91b6a39b08f41de83a6a3971fa41aa874707e61fe48e4d1bb1195355e1e483c71aad471e321843e81f325cc44440f781ee006407c51c591920fca498c99111a70fcc429c85311a5229e42988a6907f20fc4988600a38746fc40751c192b626328dfc98d1147256c451489f930e227a8dec52b0a9d46ee4bd8978a37301ac07951b783320f2c1fb81ab236b23248d9c98710e946c64c7887d925a21f28d7c987130946b61de8272a3570fdc8d4c985130e23228d3c5cb0b9e325a1fdc5cb0bd50fe61fd837307f146960cc85cf079606a22f7c49d099917b62f7857f0bd9) (ReplayFast.packedGroup 6 0x43424b6d09d212e426484f90950c4e01844b6536f8c4e25b24c3d22900e2261c86d846d21c925864b09046a6db0da419f49619ffe25848719369a6d24dae26d90dca6d340040808b29025243229b1c06f01254c4686890e5043e42fa870c549238d3ffe03884568d0f1f0c343496192c2411a4b9c071130d25864b0806f00e2022400e8047262218e421f843d0b7e103c0c58fff0cc225cc38084d30b421a9430f8753031e153a7ffd0e3200204047ff50df95ba13d456f4fff831e06547ff90df0cc61f4c4b950dfa1a20cfc86e84db217e4c1c588496192c2432283dc5e303693ffe86883051ffe136c800907d21d604049b14fff9ffe41ec86f90e1020213749b1c2dd160525860238960a623438c988807125194cbe24f80a49dd73bac77685aaa3df0f848f75311a1c6115c9465307861e0c4484f45f7884217dc22352ffa5ca189c01e893d11b2108a97bc651088d4b963138682920f22444834509a53e142295dd2ad260e4b72958c4a925214a9e31f843ca097136c26c904aa51b437423390e4a50b432c10f90baa5070a44933c66d24c548a686e846121b522f634c88bca3f719cc22d49878cca116a29bd1d90a6d25ee33892ba8d0f194c343497588d64bda4b6c6532561258e32b932e8bf7019c2fd495d876a4b924adc1d1245124e62079368926f01d49b14935881e4bfa496c7bf254d24ae0e3926692431fa4941491f8ba64a1248ec4f1251906960cc81a4835706640d541e3838e078a0f0c1c703c1107e203841e884b101c21241ad833206b20d4c1990351069e0cc81a6840b0724102444988121122100c1c9040107fe0e481fe90171fac40548118fd62042406c7eb101920263f5880892371fa48fd47fb8fd21fea225c40908951ff63f487fc901f1fac40748d58fa24c4243fc8d510fd219646a886491e724b447948f9925a24aa463c92d11f12126463884890bb231c42e485b918e216a42cc8c710b1230649088c0908f248442348eb924223aa438c92110e123be4ad88ee9127256c449486192b62182456c96d115923c64bd88f0908b25ec42248f792f623da395c9870e5523d64c388f4915f261c457449b92c6126a482c963120914a64ba8528918725d4461472b92ba1caa300c9390c01246649b8600921324d4300458d923e163247ac9190b1923ce48e858c91e3246c2c64529921214a224dc8f30935230e478849a918323d424d438791860e1a45fc8c1070d211645f8386801b21140064847908e0032424c84900194cde32f806909b6111a985c063266d4b76034930a868310441a0430988220c2295bc1cf25b918be3f992b6806f18bc01b52ad80d24ab2065c19d019549ce2099272a513176494448b5844a22d2421c40f1085490e2079242a4d3103c9344141833e050239cc7f30e7109260e98248841f074410744a38826128a0fac1cf03e907ce0e781f283df073c0f741f1839e07c221dc40f0875110620784408d531fd4354445b8822116a168c1d505a107b60e781ec836b06740da48038fde200a21ec40f087910e62078438a67f19bc99f521380fa484a91cc40f2471478e2e191e2a6d3130c21e53678a5615ca9b2c16900554d8e08c809284f70bbc1d3421180de0744147821084eb09d41c6827aa6c311f4919535f81b6057a9aec66f24654d6e0389232a6b319ac91945fd8c7e17f28e9c3e123a5224646388908cb7087c32d5357893e134a192c325074d4d5600880f4a68f19a49a352a1a5421a0a9a9c5df24d509a610f8268a563087c3e192b125421a1294cd2990d054d4624a9232a69f07441968671041d084e0e88212a69b14f4492890d92f62432912c1a30389151e338832d25dd14de39785ab027e14da09dc13b0b55150e2a38542866f01e40e8833724494d2e0e482810401108e203842284070724101465b8392194c32d5349877e0e9a9a3c8130f61085603c81d1066e0852988c63d26214d1603b9218842719c4109534380fa48529a0d1ff25c14b3642c92cd0d054c8e2b69322a67f104403d857108b54cf634c89338dde18044a8897512654bb603292eca67716fc2a752718b9a49c23c9c6550f25259e1ed833c928f25d44a349618252024a4a9c96312a522f63778891118e2562439c987117a0e1a3c9c6990f2625844b38975118e24cc43986010016059299cc8c710e5051e16e853b028d4cde32b84e3088d4cd61df82fe8cbb019432e92ec88b31044332848308b148360e8920c8aab1e8419f45518aa216442aa53338f4215e221fc40f087d4cc62d0859b0ae54c961cd829ca62f0e3414e497389124c5a4b2c16511ae21ae4b9886a8cb70c3c10145fd881e013499245fb8bfa17ec2fb855d0cb60c4c47589650f254cbe27186eea5630724958532d8d321af2433c97510ce0512995c13502c94ca6308861300554c1e98388eaa64f06bc95a5325899610f2264c4c9097a16aa991c5670b554c8604c80f4a63f0124061531d86620cd41d3531b92ea24cc30049659242259298cc66508f64c5e31c8694a62b026408a80f4a627072402d92b18cba4ac2109c32d04254c4639687ff0edd4c3e12283a6a61b072432e831904054c2e0e4865f04054bc602881969287250c4484269861e1f1416e888925e10976134825d074d4c2646c88e4a60f248444753058b361332981c6150dfd4a66471893a8af7)) (q (ReplayFast.packedGroup 6 0x51a628f88f49bb71eb4a344d999bb636d41a78d989bb70d541a38ddaa8270d54a09547f93162032a3ec6eb051151ee1f99479a3522032a3bd12d27be431aa3ac89f050551ce338820ea8e316cc48d546f846a2572a36c533028106b62ed83d90f2206b2a35c075041951a60bc833ca8cf0f642ed880e85ab0b544395465915a0b8aa31c64103e1229e14488a709d123163f58785057e231440641ad82ba20448d881aca45b0334916545fa8be0a22a30c64103dd517e43e88a4a8bb07e4141545b870a0b8aa2cc89f05114f9e2e693e6a8af08d412b54558b72248225ac4990969514e3bd8342a8a3081c96a544f8f4a1eaca26c6cf0d8a187aa25c3cd2837174ca0d5449879a2032a23c35312f151161d9874f0ff5261628f87830a7e2614406543d817250f2a21c23d05560fa4151544186a60fcaa1fd0e9067d50f6059802aa877166c26954398c7e10faa1bd1dd0ff550d63bd8159067d50ce2ed93e8a8630fcc8e487fca85f168426944af893212baa16c1530a9d50ae0fb831ca3f30ecc8fc87faa853190c21e54278cda083aa12c6f907d20a7c03a82a2a84746bc40754218a5e0502a0fc21921f950764298970a8371e0c406541984e2505e32081f2a82b14ac2ba54138e961f2aa08c91b1785503e0fc831ca81b01d40154db18e8a1d1c6d8540b91f2179aa04c6d5280f02f413b522ba45613a2971d2e304a550161ec880d280746c40d554018bae12649fd53ff8dd6203a8fcd1f905c94ff68dd891aa7f7203c47e84e8a7f30e6c13953f78a56152a9fac39504e54fce2db87450ff54fc68f887faa7df1f2c426898a918f231c4c748f391e6263a9f6c3dd054515962228564a7d71e4440653e987a64f9e3c2880c914f229c47f4915922a263a9f2c66f26b54f8e3bd880ca7c3231c4c053df8c8a07ba9eec4a30b554f6e02781eca7b305643bd833ca7af18ec0f753d583de07b4301800f24c54f4e03d8456a7a30f8419282a6a79f18ec9e6c04503e10d7e9cf82db06bd4f2e32f8200a6931dd43b782c5269143ae03a90ea9143194c02d84d704060afc1e7884511420a229e4c07726b14916008809f248a07ca874c07521d12256439889504ad4f1e46483f6a6134c2495653af8c8e4eba9e2c85701094e9e02793a6a787003c0f953c18c8e014c9bf53bfa4c6474c8e053bd86c60cf2488c9110abd4eee026843aa773191c0298440a4e7027493952cd8ca211ac018862925991a9e3538248a76f00c404353b58c2a18143ba53b3809e0bf49cc53b185ea07ca9d7c053087d4b369668084a75b00442515315851e4c52993c113264d4eae14084d6888f193426c8446a1c301448704939809a24e29d4c11325b54e9e31d93a585e607ca9cfc2db273d4e8e03d9236a74318cc210539f8c6207829cec15306054a6624e86a8916f0b1419e435f916e0d7a3f0c66508f61f8212dc25b074d111e94c8446a73710848ff8682a73319140f95397807e118c0f0923b25c14e5616283e106794e4e2a593918b1e15da9c7c60324654e361de91e8a71702f4268538982a646f29c3c16d02814e16022806f27014e0e31d81f0a703199c31d937fa382498c0f991d303e14df632381f2a6f70e5413b5379808e121c04953418c8e07c2985c26503e111660388458a57701140f6529180e248da911c0710906024a458c0470912024a26bc6530442080218fc8b1063d1346268859309ad485636a8722a1db189c9a09098a1d70a6c3369222a1d30a6c933509fa576426a0bdc02b02f603c2823c3e3067914d629a87350281360e328893d12762364471929109e6111a481c40503890d061a090469203248c2f443419b0606541a045f7807212a42fb46978bd223c449245f78a0a240c48088d911c617da2fdc2c505fd0d0684f806f242a110c87184db03a20d0422f848b0316439486890e92136194498588e711c6254c49d85fb0f861f1487690eb0ce2498c49a827d0d2e1bba2fdc6510cfe17e42fd86ef21da09f49afc67124c54cde2a48300a623091430f52838fa21c0c3245215a13e01bc90a90dca1d3432494190e8a563026c124509fa08e42fc1a0909f0912120c22f90e321ba4cdc86d509f8682438c22f8195031642fc95884db2622434484f909aa563062c0ca845f00c24c4486890e521364ac49af5377894e4a42958c30f25614d7e86e847d21b54cde99b88ed112223a4437865f081201840e481950316063c868909b20fa0c3c01e8135040a4d7c42453758c4619fa9b9c63f08814dc633592188cb7019432d536f8b7615329b5c72d0fa24d1a9b4c5bd09994ac6329820301f224ec9725285829a050284cc03925611f6e33187db0d290d0682390c921323ffc942834102420654020936321ba018c871936921a242fc18793370cbe23b4448820505021c1c87453698316426a942d28500de0d04020812101254aee2ae90eca50b06547ff90990316411c87190d121364dac85f9311061e4aec86e509f861e4aea84ecdf906b238fa84cd0e31ffe4a346c1c71d219135666c1815d1ab1261e5818b3d06aa2c824b9c1d10cda470401582cb0281258694290c68683411c8718961130e0d044b99368a12f16fc2a685a1099d0d068718961130e0d049b4509580de4a0a4b6c90511b50d068718961130e062c038834123f606544b6805f21b6439487690bf26de) (q (ReplayFast.packedGroup 6 0x1eda442d51f060d096e38e825a902f2524442425b838a55941de87f1033a178c1f5825b0e420634a7781b48f9b55941b7881729c21a44345871b0f99346e1d391eb0482187a3e6c6770f9a03dcab847cd868a0fe4466884d119646ec464889f0fe206742f183eb10361dec0c681b5019a55cc0ca91392aa208cc11f80f500ee12343e6956d084e41ec6c58de72ad2346a3e6c7cd1cb555461de95509cb7396c2798e4aaae70ef43f882c50f4a0e9c11f82411ec203d2ab7c07912b5538639184ed2aca0d141fc88cf10c255bca709571a0b655aeab58d8501ae3192ab7c5e307d6206c9a7818d036a03340868b85227e088487d556d9b22348c6f495698792517240cc1e704e9205e38287091032205cab481c4aad7035406c8c94aad355941de87f1033a06340ca81b529de124c1738077074e559e11f80f48ef31de46895565877a1fc41f486f9055a08f48fb942504e60b9c10991cd0b3e206aa77d2c329de01ac961425b877a0b9c12d5563809a1102399c7330c3d55860358386aabf1254245807124315576037820ca3ab08f41de8f2523aa09c2aadc3850509556621384ccaaaf027c124555581ae17640d5555383ca09d2aa8c2732a9f0b9c1d3554d8bc60fac40d554b85ce09e2aa4c7a50c3d551e05684b589e612d2a8dc6b92a355516056810aaa87090494c5541878e4772a9fc5d5035554f61e581aaaa771bec94c495d875e51544ae898306fe54e642983f6aa6f0f8c1d3553584821aa2a99c34507f14c2e025930aaa6313342d0854caa5f05742ea81a8aa5b1684266552b884e54a60a98550aa4f0b140b8833caa4b10a43245523884e1542a90c61f0f3e082419d551f873609e2a8ec2eb04f11d063a0931a8f3f1e5c3cf861eaa3702b412b55198102043a144c2892a2f227c4645515877a0ab40f394e7847a09caa57c6f30dee187a922c1a124894a0e3eb92829b0711846c145f788c217da938c7eb24e1111e2338446a92b194ca735493875e52ba9cbc5cb292543b631993969eb7119c8764f4f8c9a4dd2318c6311eb53d0e7a18f4e9bb70f946ed54098bae5252a02c5db28094eae15b9408a59b089c96647ed80b64eaa395c7ed0e5514a620685288937102c24d48c38816230a460c40b118154362ed950ca7d70f4c9f5531580ea4c529d0c03f27414f2e03493caa96b1914a5a54458b6e5112a89c63b03e5472e1d791caa347468c3df87c322cd4d060299340a3f701f48fd52b780a64adaa88c3d9236646bc2ed950d03521dec0ac8576a8b7516c128550f9306214c928550d87b220329f5c5d327d5542e3cb879f296554261d683f0aa0f176c8d991af03520c4c4064eb18b9a17a2757ceb11d5e16aa43cc879035154161a683f8a87f178c1f5881b06d205c4a1f8386aa0717a4a80d26f101953fe3b2942ca9fb49ec2f554fb82e20f8c19c540d853e0a8c04c940ca9f30ef49fc8300a0f70ebc9f9438787d641ea186c3c7046a0fc41c3830d0505131e25d84c70b554bf631e94c88647044c97e432186460df419044d780b6135a9e0c64104da07c2957c67123814a86037867127813ca60cf81a11e513d6e16f81e0888f01a42234201a542080207dc07301f53d1e0c585769e873d0c7ad84631e8d3dbe03a80f09ec3007c9574f3982264ad2794c1cf009600aa786c62708413b8e23c8ee29de3485c3fe4ee3898248e274dcf2904523c6a745c04b1ec1257e02994f48ea3257c3a84e839de23a6c741821f1d1539fe7718e7f1d353c063d683429de33dbc7804ee39dc63c3410c8ef09dc708841138ee29e033ce41108f009cff3a0c10d8e7e9edf08a410e8f0c9e9f3d3c7b74f618c8209bc0f84d598916024a631c28109c635646314f4f9e9e3d82a7bc04529e953460cf81a129a153d61339462a76319149d854f387420e3c0d080c3018e012c1394125824a53c60208092a9df01dc24954eda76207cca75c2f30a9d53a62ed81aaa973013ca5c54e78c46088434154e58cfe47fc84c54e380d647f2a70c51901ed537e38b8f24a4cb01f493254dd9136233aa6dc4dd155153660ce81c4a9af4a248e2d1b3238953563cc8572a9a7197c97654d18c12182c01554c38c7e011c24394c29e87119c2368f42a99f0da40bc87a106793d3e2308f4ea99b05e40cb54cb8c2a1b7a966c05d2599532634f92a4a98f103c2088490a98b079413852d3833e068430c92d2a987130421e5329833e068499454c18c1a1b7aa5fc311199152f63338694a977173c8c254b9833e06840f881cf0c1200aaa5bc3cb07e952d617a81eea9671b0c366861ea96310542088574a95f16cca1854ad8bc21e840c1857686370f1c18d83f5295722cc46654a98fea1a942d554a78a1e10ac24a418182fa060401554a58a1e1b442e1852b084e522c2a585ef250d528e295854ca943090c151549f8eb21da430f549d8b9a4f9ca4dd26f0bd1525611a80d92929526630786030ee9525e24a848d0cca4862a4ac3d70dd6470a9f3c3d327cd524e06b84f90356524643a85eca91f17b4085886590ca24baa46c083021d522e3459489889a122aa43c5a10b3615da8c2c1ab04b321d42f4425584b20ddc12a51758b9a173c6424fdfa2ea3f7c2329184a90b01bc15354838d42128a861cfad21de088486142a580ee15f2150c2a5072a0a82490c5b1242e2482a40c6d10999) (ReplayFast.packedGroup 6 0x2e14885834d03f21dec3f285790e3a484c87b422ba4a2233c44988cb237623248d783bd21d60ebc07e85892202567caa38303060a0e4c0eb8e372a2e2f849f58d2103f208aaa8bc0cb02e6065ca3ac06b012508ae7188d21069a08aa71bcdeb1c6e349c1a681f90457020c1155101a1d644022c4d251119646ec46491af077a531c87583af0fd20b4c07e8a9122021a4cacf83030fca0af43bd880b101a1bac2c4887304fe378c45795b5063944063fb883ca1d7440437090eb245e0b14a7d817103ee0e1c0668bb707920a2ca8b9250a1d748bc8759100a6430ef41d382ff03ca4aca8efc1e70ec60c12880d58922020b146ed91df2b7e0ebc1fb8bb7119246cc99051df858a53ec0b881f7070e03345db9475173d4406ac480fd245e0ef41629100913b477c43d48518216214444e558981fa0714ac495d4abb7036460d55d597c22edcaa694c7075e0fdc464877b22162e12ae5c169284156e627b844509cd56b61f89595a36a06a2885c8af113e07e41a6910aa6432da49908c2c8463020c33e8230ab13306c06c8bb6ab0f0e1413f831caaff0f540d55573833e0b1c8e6557181de56b2aa3c1e5029e0c129f0d45527c2551aa9fd05728d643da990c0d507aa54fa880c3e50fe20674a7d8171074e0e1c11f807501e92a469908bcd18722a44ae581c5104a4404a6383af07ee232c8dd95712b11440641290eb2b721c5c38e8721220255a6ab995691a4555ce1ac834d1bd14406aa694c7075e0fdc46591bb119222bc44f9101176e55cc337957f091555ceaa6877b2b0e0e1c0668be1170a07e4885d40f070a0a0a880c3eb0bc655344ad8b852ae619bc5db8be103f2442c88191012baa136471e5573aa9a0fac0ce87f1077a47ac2f19587070e56543db957304821aa4a7783a70b421284175857501ea01c40cb55d9970a575e1ac8c34abab13cc60d55b987d6178caa6895b170a30d45f08bb706b256e2addc50f242943ae1f585e321d61c2cadd55d383ca4ae2ac3c17302de062cac35573877a55cc0f394eeab2b0ef41f5819d0fe20b2439683a706060c0411f81532772565407a55d18e761feaae7c2790e2e09c2ae6c3bd0d9e079c13c55cbab960712a3ac3c924a208d4a3a88c8ab970b14a7d83e502e20cf43d583872b8301d493155998ede0c0aabac2ad2a2a5662548ca912b8230e41d78bcd2aea52c41fb88c9236657265b49555183555d637c83e9075e5534aba8b9f12ba2f841e383f7119646ecac4d57d181e054ca9584270b7e143c90d873b0b421fe435584ccaaeb0ab411e91f70ce254c2ab4c34f19bd2a46ae08c3926422f3454881c4a78f06ac8ead1b3278d2a46ae48a9123aa260c42983f906b22e128ead5c915221be4aa69569058a0ebc83d94fb02e207441c3829523aa562439d87f90d5630944ff953b0eda55228ead57506b24752ac6c42709a12a464ae86f92a9a1e943d582c5151e2a44725958d0a1e53ec0b88387051e0a54391953b0d225522ae4d569173d571e18295c5a6821542ab4c2c50df20fa43f882ad047a4734ab4942523f9570e8da81aaab83209461c55478b721ae4aa355bf87920f2c63255bd877a0e6c1758270ab2b022cabd959492b708544ad8075070d43ae875895b00f206d2addcbe1176e56cc5c255b983f243daadbc66d00f2498aadacde3069a344aad9c1f9069a43daad8c39b071a0e8498855af87360e3418055ad81da00aaad5c60b0c120e6c1c6824306060c0402795a9829200aaad3c2c90e71569616495a386020c0c02781f0ab431cec3f2559f8e761d943fd85b7184956763fe959baa72260a9a9c79926a5566611e83bd23ee0a8c9c6827303a2026403a94f303ca4dfc8e686112b2f0b1c01555958bc605bc0da5591877a47348f582c90c3d4c869908bf2ab1716fc213952d0a95517e94483d528bd4c865e693212b221aac1b7958aab27028404c84ceab231aac1d7834507f2232c8dd87fd2b1f16e4607558d951e2a44a59558b875e0d141fc88cb23761fe439d9589aa5655f2aa4c7ab2a91561e90c8492ab0b21444685531853e55dc151532198722f3412d9531264155b624e849f049154c61a288250e420fe446591bb2ada55f42df842702a654c2ac1c3e90fe21eac3d29310aaff109cabed57f186955b61a29574a62347ac98883a6a9630f2c1e38c74a64330e45e6825b29620d141b18825031a0654abe9575038a178c1f583872ada12342688077264156060259382aadb0ebca6383f1119646ec464889f036a55d406684272ada55fe83d8c24aafb143caba556daada364411a8d46a98f0f24a6354b198722f3412d94b1038955ee03b8490aaf301d4109557780ea4702a58c6f907d20d142f1882524d606340da80ef04260a7c1cd838d03a609141b18195032255d428787230d221a2cabb87b72962187aabbc72d0f460c1c9a09496aaeb0fe44658c0f2ae346eca2a8b9ea3ab32d44ae8d0884b72fcc12d871723a9531e1e38d5aa3ab1c0ca6391d52ad255c2a63d5650e1e1c541de8f250fe20fac8f585e3298e206aab9cf610c3e009407a54c7832a531c3378492aad30fa490e51d58fe203dc1f4823d23aa509495a5565831a0e1aa63c195298e124ca2680770f464862aa8c2c9074d1f3620784110915096e12d87cca9c303540d541a582ba069272dcd9101aa329a6c5c6070c06)))) (q (q (ReplayFast.packedGroup 6 0x1bee2318fd884b703c415481b9047a0a748fb80fd143a096c00f801d00d620ac382960f1d06349a12dc6fb23fa096a37dc23d077a1fc407991fd256a009413881e70df5287611e829d23ee2a5450e8a1f189a1c14b0794e31d052a561ec960a90230b1419c425b952a2a4cb0740f1845603c412d836b1021096e1158ebf2c4603c46b58f9d06de30dc07e883d04b637cc041819506c61de46ea4f9d84563afc6774f1b80da558275fc36b01e13a6e248851a8ef307e47d840f1ac3a03c4b1181b90ef1396e7ce8fe9020a41623bcc3bd01fa41743bc82c5206e0cf45c2867124c601d472d871b1e3655ac75f8f9d20ae41641d38223020a410412f8fe89cb755ac7ce8e5b20ad3a1e74d8e86a06f0b1482e83bd00f2061c0b5926305fe2e14308866703ca4acc99483a71dfb3a2478e82291e551de60fb820f28e60834a35866700f23bf466f8779206e54fc189905e9dfb55ac77e505daaba01bc1629588a09b3e747c881011f7d3f163b783009e373a2476081031e453bf67ce953f1cb708a482e40f1976e396cb1181b901fa0b1419c818b06760ef40ba818702f205ac17f830326d62e140788f1d21ee44ac1408f1a81e3079c07e962b01e23f1477e904d2642035450f4fc5843a3e741408fc481e34914078562b9dfe08747444e5bac46396c5db56278cc6206a72dc1b92c4e396ab14c7852809396e41d905b0ef2035472d8c7503f20d4487b562781fa06e407b481186c635ac9a7820d28d6375403c836f1c2a572470987871022320406a815d207920466b58dd5079e07dc4ad88111c3158967cc8f9f044a3e82ae0c6712b81588e202961cabcf17541ec93eb02ba579ab10c3d72835587e17583a6ab13498c33891bf83160cf2408ce050dd6175cac491bf102158761158bf2ac372184086528f808209c27b7cf2523a53afe0d08f6f1d7d3c6e78d928f20ad4c861de83a72642053c959528f874e01cc947560b847a0a748fb80cd0dc2582ca745619aa62585e333829eac2b01bc9af561385460a74336961180de4702b07d5150de61bdca5787f32b2158368088fc101fe416a962c06f258908ae1f7822aac1746c4a3346fb87d21beab04c2bd060d581e1f391ccaa2b1b3ca8a560587ce1be4afb9530ab131bacac455f18f4257b60c1833cab9351cc909820d00f215e2ac4c0d9051555d61628e3723a61fccb0253e3875e1fea360c7ad10351afe46483f8845755d4af6822b068a0d8c1b783cd0d8257c2115d5ed045655d4ac495df079a20bc1fb88c9236646bc35f82c527c65722af9c77b2a195626aba95892bd9577e1d68b9eab1356245db5575845620bcaba95ed06c6577aabac22b01fa55d4af6822b2bbe57641e683f9119246cc8d782c5077e1fbc5db8c3529c2506cb0387590ed257cc5b45607858a0efc3f7830103ce2da461694fb07c657cc06580750c1e498aaefd569079a0fe4360c8c9235e1afe61a8be10f0a577c40645f98d8217e435f5575a9b208f41df87ef0da60ab4a8a8273271a073c0f281c507ce473416482ed23c655d40618025295d5466a8c8196ac0b0b148e983e10fea5482361c6c32531580e3b2960182a60c12a8fc3bd2a3e0bfa823c2c506c6411a37ec69309251bee37e86fb2b2157fe36a8274abfb01cc035819689fb13f4a46428383f208d414155fb87c206740b894fb074e0a541c355f98baa46daafbc3e90dfa0a7ca13c6712a99256e1f585e3284e256caa655f5872a09e2115c22b186d57ce0ce817129f60f8c1d3833d0ce209047b09262abe354245cf55ef8daa09caaf6c22b186e575e40f8c38a7ff1b843bd954c9017175c9ff422b8456202c1b78345075e0f341fa88c9235e0d8c61a8be12bbe4fa2548c04d0a99202e07e82d3152208ac1b1836f18722e1460095d710160334ab255eb830a065aaf2c3cb2aa9576e9068578aa2f05dc2278578901752c41d78be118022da460d80d72a2d08ae11583af2bb60f3440582c52bca0fdaaf4d50d2bcf46c40d455e587c223248d991af2bca2da42ed93d9aa1a4f640d455e5919246bc9f155e3a75e57862c885a109a9577e2eb8c1a9017576c1e6822b075e03f41fb88c9119646bc8dd880b038a0f341d783f7119246bc5f093eb185a0f9c06580cd1836175c40693e90ef630d48808c012a2f2e1427b9516abbb054c16395caabb703f41698a912bb630e441295dd18022e145b48c1b01ae575aaeec171070e03345c28c012baf020c60d84f7021a218446795d707f1576e61c80fd038a0ebc412956907f22e14467886118022f840418c1b09ee576c0868721019a3ef40c58386abb7020c07e83c7069a545c7e680cd2bab062c1c381c4ab3f0754acb54c7879a531a916d467245a53a2a1dc0cd05454f8e1f0817118360cf42eb93e2a1d7163ca1d480b8e76567c3fd8c350afe4fa45f0422b976e08ac875880aab6b1fd412083a69c6f0ef40f387630601202e1e483af07ee23248d991af1872202cab58e3690170b141f18171067a1dec40586eb183508ae1158bb6a9c3176ca70422b845643ac61c9589973e502460d557d8dc21c8aa8bc34d01060fc4ac2810ca98f25dc4c19365aa0e234a880c6930fc908ae115922e9c6f53a45b4422b84562eda2c4c16f26c908aeaed8bb7298e43ac1d792511192232c8d791bb0456054c61c8be12afa4facacf8c2d02e6) (q (ReplayFast.packedGroup 6 0x413e827904304364192b77c6430eed5bb60ec90c6827b04f4b75c73505a15aae2eb80d92d55556e0fc83512ab6503ab74c19916d15a26b448988adcf17042a556e5a39225e2b71c76527395b864aa8204a9c30f5ca7056df8bc24c02145c3e105155b769ef946125d24adcb6dd3db2ccd370e3a28dc2adb30eac1d68d32adaf0eac1fb56d5875e1ff2b69c5310b555b463ca879d28994a5e3379296ad9f0f441ec8deaad9b08d41d88844ad571bacb5556cb82860b9216bc897108a0b5c12956c9857e0f1cb2f94ab06395b1e1a391c4ad8b0f041d356c38c864d22b60d1e30dba204c3d49543250d5afe010801b01e95af63cc9300ad774b5c2a756b98e96399ab5bc7310ee15ad631e84d4ad471eb498047378e6e14cc1684de9acbe287e3c28a1e9b3f37a46d496a31b3d37a6b5a96a31bd15ad670a834b1ba95ace15f82e2ac8b0f34b22431b857e0c6a91dd23b0d010c6e1a3831aad63008400980c2a7f746cc8d7922c928b0eacb5341678b0615fc9fd4163928a21ac003c167000e058ab57c1710b8606742f0852b26021ebc2d5849d250d5ab63ae91e2a3b70afc1a391daad57126427984e8ad5301040615691ad222322b53c3cd2d4b0d541fa48c58f0a2312b51c347069e37126f4c3551bd151961e383cd1bd5218e43183f8917f519445f56a1898e152aa15c171070d23161e9834b057e06642ed950d280a23144c580cd046622cca15829c8e931cb43d946c187ca1b0239fc73f0e921802b4fc6650c3d5a7600780f4aad70f8cab5569b8e5a52643d956998bc2060c980543f87925422353c52f0a5a0b4214cc2990d4d1e6e3cd943ead2f0b2c1d356958096544ab49c18f09295a468d994e8ad1f01140f9428ba36646bc9ec839b24590a1e145837f050d5a363d081790aaa49942bc558d8a1e5632b45c22320914a2eb2785a125155a2645582e2ad0f01140cb522d87b248b2a97c3d12a5d5a163018770ad0746bc3bd9448ad031b84a98537d80a64df28edc3f123b60b8ab3fc6370ee159f61198872a0c341846cf83531ba941861a4834d1b511d863b0861e9f9b09dc139804b273139b6025804905fd39ae7358e710f0e39b2735c7850f2239aa50fca1f119103fe80c8fcd01fe4182b3dc3ad04a5095e1d68256ac3b0f1c3c285d728f20fe2078c0f12c3959e695a807700d6123ab3bd06d204e03fc7ee56758606013c18040c58032003c0625673804a005c06056718bb60f640d4566f877e1dac2e08802acdb063cb31566b80824d8aa74c3d929d103c641b80f0acd310d40aa921aaccf16fc26a85a10aa5599602384d0acc74c3c02282fea743117c9d040f1ac3a10140785661889a124ab2fc3c707e1597612687f8acb71dec88056598c7618dc1825657879a175c1fa91a927d103c6b0e836b01e1595637080cd0541594e30a860d0f6d5946295964f884e486a89ac445226959360f58304ac9719c43db56498f0a591e06b9404ac8b24c4407563983a6074414f55ab848603caa71c5df1035500ea3383d90bb6500aa5cc2a3053e01d495a5451844e3ef2987c2ff2c5e07c275fc06b256903c6b0e81b901e1228e3fa930e81e330dc41580f10dc230e45b48c1b07b2519c8d8955481e320ecb1c82c529c6228c1ee83b701e220ac5c28ebf06060c04ad18187031e18eca288efd297256ac1d34ebf876a0b14451873b186a27ec61c89ff16d23afc9ec820912ee51549f987f9181e3094355876d0eb6187c1229298ac7306e4b1c56438a5616fc213854aac7320ec415963916d2035c60d5641a48e01e414e563f87a25552b1ec3d30bb6543418a81a8ac7358e461c940516d155463f99550ac7701240258304ac7330d45f087851871491e151829d0cda4702826c5bf248d1a9e04f86a69cb7413472d80ff0206403ab1bc72d23ea1dba48ac9150abd58d629985aaabdb0b141f195ecac6746a4b18c3ad07ed57c61f195f0a7b3176c1ec91b3235e4f62b17c2ff0c8a0c0aa9bc2c52a6d58b62799544ac570c0432095a2aadb55b41d3562781020432a3ec5c30da2200a50fd1af2a19228eb0e8a1f176e0f5c0788b9f046a06e45b494e110f6228ca3e8c1aac470f341fb555787ae555ab07c23504a1582e2f081b4abd31e6c19e547d87ae0364a3e55a7894e4e82ac4c5bf099955ae2f081830369558633787b2aaaf202c6a2553f8ce21ecaa71c0f1173d3ede11290fc9f67555c1d34fa39f663e8c1128fb68d871bc4361541f8b1e15329b5c5a30b2a15327cfc1051f3d4ca63309626a64313cc957c0d9021549163c3851f10f3175443c5035a06a432ca0f8fc2a06b40d411082272175417e10c9008a0bb175c9fd4817902e078a49fc949127d4166035806f053941060ba9450a06f0e6c176827281e303c4b0e50359f4a086c7d84fe988824ee4026827081e320dc0784fd9877a07949474f9d9e4a0e9a75fc5db07b20b1419d88110ef60564af4422b8af201bc95740f1845603c45f94a1da09e0c4c81a425b8a621e543aa95a681e30ff4b0e836b01e20aa412d81d1143a0824a8a89ff1ede1fcc3fa861e943b287450fc82b1871287607882a903722e1441d825b03a208f450e801f00ea01bc15187051d0e583a50ec2a923821bdc33884b7019a287c1ec94e910fa263c50e4a1f989a31d465383510f0a44ba50ecc3528662f8212dc36b04b5) (ReplayFast.packedGroup 6 0x9949a052ab8cbe4aaa8f3d1e7040951e61e685d328f25db2bf4c5cd28165122bf3c38907164cfc8fd8338afcb438c7ee822322b9164e2d085930a955f8e2ee9414a9e35e84a78442591be1092bcac5cd2f295f862df854aafbf16ec8de554b877a0e6caa55691ad220fe2beec5cd075e0f342f58923124a24bc8d791bb10a651243fd83f50ef61cec1a287e48f830ebc7589503124a24bc8dd885327c61f041fa57db858a0d8c9ce496b92d64f8abc0c75f2f2d2006bc08801105e2ac2bebc3ab2f9d2006beb8aa310025f561fc83591531200640097d4afb35f54b1857d7906e5e02bead6fb11a15f4e0ec90e2afa30d54bc657cf8bda49ecb53575fa4de17b2a3dc3cd28f5200655484ed0b5e2aac4c989972f025d7c2d684f5154a529421386d12e961684268809d155a5f3c1e080c1009220042a957cf8da259bc54f9277103e20dc5588ab515465f361d5835512611b1e3639298af970f64a0d56a587565a92832c5c90bd1410e8329042af930f5ca8153c3841e083430193c2834b0f440d2566b824659aaae5c14b2b9554ee122953aab1f16ccac7480b87ae202a318c03b0c61228611088a0861b2294186540dac725032a2dc3b128b526162e9898482f701cc0bd57c7885e4a1401557c587a63552be1d50f28a9508e2e694230bd1357e1e683c9078e357abe0d76f2e625efe7eb846d1fc15ef618090e105fd5eee5f2949d187d5ee61da87faaf6f16cc505533382f24ccaae2c1530eca5714b014c518b9a173c62857b5a98e5152bd9d4551725580e1b79602af63006400780c8a70f05249c357af9f7e086487c57ad8b622df2bd5c5cd0b9e172465257a98c861102bd3c0d52e055e962e685cf159d55fe06a957eaf470b14acc57a18032003c0605723ae4617aaab1c6730c3d132e2659562a2b70cdc2b94fcb848e1aa27e4cfc908c63f2a8aad15508ca456abcfd13f1f8208a48924885910a10eabced76f2ee15e6e2e6927eaee33f5cbb88fe0af3316842c9854eaf2f0efc401540ba816263abcad5010bd5508ea118922af271734a24579187260e24180468780b61a1abc7c5cd079a49fabc6c5ed2f1749ec1fc578987ae49c2ae9c3bd04e6574c13b5787a06a3eac7958e8904423bfabc2c3cd24e15e0e9f38be4af0316cc559577f8b663012bbec39b058a54c2bbdc4ff0a022fea9fcc0c303ca4fe473652858a5e4a12bb4c52f03095d7e2d88aa68c5f0b243174b0d961a5d14baf9768961b2cb4598949d16195de62389172aa6f0674a9b57778da659babbad3af04ca1342bb9c3bd03ca551c81b82feaedf5dbc8bb8465230d5dc62318fdaaedf11ac23891709bf716c42d78dfaaedb0ebcb11576ba75e1342bb4cb3909f62cc2bb3c1590af14e1e2999386aecb05e4408571f8452463ab80d71f2e022b62bb1d2390872210c3218304aec33efc10e90f8aebf13eca4e8b0eaebb18dc31d8300ae8b5d14596575b8c7210fabacd1b52c615d5e1d68ba0aeab0f34acd5753a14e45a418c9104981716c42d78c0a910b014c44257518f0a2f7a81bc3bd206d5d3e1df949f1005540e2e69502ae9b432487d82191f815d2e2e184cca997181ca6557498fbe0c1a4bac7c512e95d1e2e78855034d5d1627d8b34ae8702ec0155285858e4a12ba0c3d519755cfe32093cca70f0b1c9c354c18c065302b9ec3cb07ed5cee023843cae7316cc2d88c128c5f1d6c31757378b6616c459b4def89fe37ba68dc3bd1a355cd629887a30aed5cce2d985af185156a602495a8ae63460c8c7846b1fb95cbe31f8438aac718fcab1572d87260e24183572b8b9e485ab94c3ad075e2e8ab93c0712e4b0114049572390ea06a212cc5cf04b206a2ae1c0ad16c1553e1e595c2a1830114a3a4fab85e2553a7d1cfab220e430410d82271f45441e7d58229043e3e8a860cfa7044242f27d5cfab2182085c1118fa2a183441c10c8fd09f57434c860821d1f555c860d78196ae3f140427d8adaae3b5c74b8f821b044e3ed2b8fcfa9044242fab8ed0e51fc2086488b571b8c861dba442c3bd009a014444254f987360e3418350fd877a079c31b827329f20e6c0c883069f635c6c87b90fd04523ec2b8dd71b1f86087c7de571b844208748935719858e05240a0571782e615d2b8ac07300ea2042647c5b30b62323a6ffc5b30b6237fa711c5011c45565e8f59597074d5c4e8e483f8ae23183c301876e9f8b073c0ea8fc4ab370ebcacd93e29f8b186c3058fc4ae1f41ec1d791dcae1b46eca2a570ba282404412790c8ae13173c1e597078bd621d40d55705a20a458410d822121a201147e751c5a38a06aab81c3d5297531661e492512c6231626b9c50109fe35cab80c4ff19e9503e1e7940eadff16cc2d885af1c8d46162e783cb23091de60418778adfb0c0c3969599ac5e5662b7dc8f90bd925a64b4890f0abd2bae1d683af15d55be62e4855ea45b46bc8d9823d05560f8491647618036003c0ab47538ea61d82498c3cd1262506ab7bc3cd079632a266fc19d19be06d2b7ad34128c25b2e97484d0ad731cecb6550618c8a1dc26e1cdc32d72371a6e1c7471b85337e09e83a68667418466f8cd1068e33ba09ec33302795a76008969cade7065481a56f18022003c079568b83e6006c30382d08e67476439985aaac4b0d4c1ab8e14a0cb5894114968aa087410c83282272c49))) (q (ReplayFast.packedGroup 6 0x1ab667182f3111a1fd43f786ad1ea6190436f82671e3d1ab60a18ce305e63d24446835b0fea1fcc3f787f1039e1aac51a8f510ca2188c341893b0f1a28c467f8cf50d7212ac6588eab04ca1c8c51c8d99254a3d643568f0494730d6c2ca87ef0b4619140f3855319ca3d5a3c6ca3519b51ab647180f90812072496e92ab0f1a1e4441f8d2d0d5a343a51ac2f319c60d6c0e7863b146a3d243fa87f31462187c3308f5509b233da51acf490fea1fcc345861f0e0a3d5426c8a3885e7338c446835b0fea1fcc0e78a3b05e618ec4ba84a719ea28d476e42f394760bcc01e814319c622341ad85950b46343432285531a0a19446c18f770a764bfa6c1d37723fe3ad2682cf711f12129c29d8d049a1b28ec31682f3007a338c1ad8d0d0ca21a0c49e88d926ee3db2686ca3b0c5a0bcc01e8ce3111a110c1ad8f71094e33d4210848f11b601144a481f104964cb47c3870b1e5528ee6718f6d06b6073c51d86450c4a1ef468687f50fe63dec34486931462187a686c5a70b3a16542d18f5b19f33df47458eae94770bcc0a1936b19c6110c1ad8a3b0cee122c67c853b1f0128ee179814326d6338c446844306b63ae46c1853b19f228ec2458d0d0fea1fcc0e78e8b0c823acc76ec68b0c3d3ae62548b7c85e716542d18ed52766152c1794eb58ca24b926c1cf8d1d163ae2179c2f312eb338c7b6468d8072603a179ced50d1a129c254897505e5343631d8d079a0e3ad24bac04f0c7625d47458d07a6163cb24baceb529ea3a9a179c4a9094e4ecc1ad82f319b633e420d841d031e25d47548eb91d6639e43e2805d2ff225046c193c492eb4ecc7458f3d1f0a3e344ba8e9e99b7338c221848a85e74ecc671844306b61fbc66e82f30c823b747c6468d9daa338c446868d1a09261626c8d028d1b338c44687ef1a1a16dc3f88d0f146a0d6c67a84430fea1fcc2ce8399073e168c0e7848b0c764e9c30f86670d1a198c19d8d0b0ae6336c3a28d0707a6261276ec48b19c9189632286249db719149d982f526d61dda767c3370fc9137e26f88f49b33238c07c87f50fe61fc45188d010c3e19c43348f051eaa4ab437593ca99cb33fc67c874f1999338e3908f2699c31e2c98d4cdd809e4e92631c7bd0f7e18947c048b99d9e4ecc7984889843a4c4a312c7f30fde4ecc9b5876e86b7117c312835b111248e4c05488d8b4e16542678e8b09992226444888d2b020994793488d8b4e16544469341099e1c4426a488d8746169c1c885950daa134c38f8276911322241ad86251e823d8a444c35b0c4a3a642358f5e8ea34a6c748846b1eb90d6e312804506b6544c9be8751300e3d8a3a8c62506b64df402295130ea2118c7bd4751b00e3d421adc62508be0d6c79387510afb19e491c435b8c4a0d6c2be8f630e3e3c822becce100da189476e806f1e0e01ac76280890b3a0e641cf8c63036a0d1410f830f06722b5462280d719b90d6e67082d3073201ac2ce806d036a01bc3f787f1073e15f4631834506723c2c76f830f043e196c4448ce319ca311444687c307b222e4a86835b13220ebca9c4c638c4a117c2ca85a3300e3cdc9d7927529d515f62be871f1ef515f6670839900d6167403681b500de18941d1839f0b460a746cc8f2b0cc619841a1857d1e5e3b0477f8c631db53666670801f0fea1fcc0e7861f0c763dea670c04508be024c095845f008a024c31283a307221d449a093ab2471252e7af8f7b08ce530a3a8cf4d1ebe11847b6462588be169c2ca98150c4a3a64b9387511e4e53dc096812309a648e4c044751ae4e5a7c7a892391e5604b433cc5a70b2a257cbf584d28c4b604cc0a845f08e618946708679045208843a892271e091d4620884430fea169c1d2859d0b2a073c02993410c8e4df4bff9239275e092cab1929705a619ac25285391e123c0c78b8f1327624cb478a894b0e4a1d42670c7bd1e9a33843df98031b323e02670c59d0822073c2ca87f50b4e0e943238681a52e3e0a33dc7bd0f861efc79a8d991ead19e67a697ff0cd63dfcbff864b0d0248e42529341049624f44a3932d0cf23dcc4af8f228cf33b8c7be4625b02a1044221845f0fea169c1d2859d0b2a073c310867b0c4619e4ab192971e123d341cc839f26fa4ebc31282f50eca0cec79b8f8306223382c0ad81308e2117c2368e992e4e3db40968f26b0273decb4fc1cf0c765a7abeec03326ed558e3fa87f30822558a3a0c9470e821aeaab0c5b32fb93da63f987f10ce21ec26fac7f30fe255826ccc7f30fde3662312c6230c4a3e347bb8ee31ed1368603b80f49b330bd48304a7d9b3237346d0834b1be929a653e878514d15a7e3fa87f308225a7a963c04b04ca045496358118fea169c1d2859d0b2a3d647a28411252d603e25684209e133c247828f071dc63c42c06c6230d013d067bd846b1d313b863c88f411e2e0c3c770580b9d323d7c2328f4cb0133d342368f6cb00f3d7c2318f4cb00b1fd43f8866b0dfd600e3e18f36b00319ac79757ff8fea1fcc0e7840f0c8e187aa61cf7d29863db2bfec6270c4a3d5ab92c06f2e495fee32197deaff3189c23192e0afef194c34257f58fa64b62100c65304011f061e685b30f815fce2d78eb0afe30f2c2e7927eafdf035c27c9708873b0d3cb2f4145826a00f40a24397873a0e5c19c57ed861e2972444c88925b91096212894cafd7) (q (ReplayFast.packedGroup 6 0x46848c4907309b20a0452843298b425622192d1470aba4292042c3290649015e02b810308e6021233dc6290d0519e6295941f282919d639090c88bef1dacbed457d8fa218f43ff92d88a0b1534a14854e89831f14669435f8f8a0d7a242d13b044a448a203c4612612569a1adc69912c50bce01f8422806719bc49a4005800a00cc7b6402f81e22b7a002c0052682130420393b31daa00149be82f51e6e5ffc325835b2472121c24284791d323dec7af802f04520174043885712821a0c31182f289830e8c1c884c309821c8413b4407800a101c3238cdd0b2a168c2a78504880f00142038505a75e143c9dc441f8f8a3e02203c00526fa0e441cf939c852711342b940c5b0063e0a019c00500663df44af8f26806700cc793406389b613647654033806613b400297ff0c8e0d6c3fa87f3039e15f4bf5867900c61224b4f86611d1e39e475084ab09b21ab2031c00526820ab406284ed0cf24ee42be97ff07320e7c0318493052619c48df955c852713b4002857d018a124c33c93b900c64df41c8839f05265b8c2ce83990fe20e7c2d1818b06720c8e2ba87b48527001406297ff0e1619d2062c00509da15f4019847d1d3100ce35584ed000a5ffc9be86472682103c1ad87f50b4e0e942ce83990b2a1fc41cf81cf010200cc2be97eb0cf20adc15a868b2772124c0319563252e0cec92a80c50956041459a8b0f16662ce456d8b1f03270d44b0e40c59d663a9475d86871d5100ce27680052ffe00ccb4f866b0e4500ce00297ff06b616743f885a300661984331868b0d1215cc0628e291c4e38b43c18f32818b3cbc26c8f208067001404084ed2ffe4df41ad84930e4619b40198b7a80c7001432380530b2a168ca76403381020e8c1d283992f0e3bf2002ca3900665a7c002808112ea13b424a9226806700cc78f897500c60d6c0028a392d3e00cc79597dd11b224f42fb403380c628e4b4f8005010225d4276888d06b603147a88f0f006618b425381c900b6108446b88e110b2064c042821d1e7622e47c4870b1f0e0c8c32c829286473b2478783a307323e1c153828109ba35ea149cf510c5a101c276807705263e1c34c883f0e4a3e2c337935085270a4cc02419394725a7c002897509da223408181051d924b1c75940c580c600144ba84ed111a0d6c3fa87f10c4603147828221292a28d449d827d01f2064c2558eab26164b1c3018ec30fda1bfc7aa419394725a7c002808112ea13b4446835b083d03164ba8063000a0d6cbee88d9127a525478540639efa018c4ba84ed111a3a2c1918a3b12ea13b4446867a80c700140408a392d3e25d4276849514725a7c002897509da22341ad8cf500c60c8c7c28221244e3c42031ca392d3e00140e78f2b1e5a088432095631dfd001603180052d3e3c8400280632d3e3a3c9e7824b1e8a18ec4ba84ed111a0d6c191930b1eca3ab431684a70d1a236c4a4932d0e0e3d9a002c97509da018c0028e8f1ec6011434080c51d5a064c0948d588327018c2828f6500d6064c76240c58d0201144ba84ed111a048c13280c51ab1064e4ba80631e8a0d6c84c88db120a064c3858f668d03018c790462589ba3b12282c06312ea13b444683231e41001600285050c4a3df4208897509da22343fa87f3039e190419198010c3d18964ba84ed111a18947a9867b86463c7a312c64d12ea0d6c31386250cfe24f446c90990b4e16742ca85a319f118963de862508221fd42d383a50b3a16540e78f7d1f0219043df86808a0b00144ba84ed111a3e141918f2a800b0014793870b1efd107e24a8cf4800b3a640028f4c8327137428240058cf619147bd85a30b2a152c4ba84a7080e1934311869909da22341ad87ef1f02001420f8a811c8e235c46c883f127a1cf49ba4005894e101c32686230d320d6c29d8ed503263cdc3e28f4f127a23643a0800526ed19ee7bd804512ea1b8435584ed03e219ec13287228cf701140f8824b0c4625d4031835b039e251cc088eab0cf612ac7a7893f2659251e02281f10496167420881cf0b2a1fd42d383a5252e1934311897506b6129c996894d128e237c49e909926ea318c75d4a3980c63d7a51ac22100b6080245cc7f30fde3b6a3c6c7d91be917dea4a8efe85e70bcc38c8f7c85e71c54796406392ea1e34382878d0e060bcc7a68063094e3cb2179c70b0f19018e3c6870b1e561e3438580631e9a338c446835b0fde194431382f31d82136c4c28e4111ca23ac46c89411e1a107c33f803d0e8a22e2179d0e91d4e3bfc02582f319c6110c1108e8900d604446ac40638f1a3d341798a3500c60d6c3f9870b1e5a3cac760862d0d1a17dc87488d70f7a3bfc4718221043e4aac7448f1d0aae49d49a3929c946b1c0c3c645f78ca2189ca72406380c6136c08085f68f1b3dfc671888d1e9a1e3451c8f4d1d16338c4468323146a28ee2548ea6946b1364671888d08860d6c51a4a3999c622347a6878d09b23d34671888d08860d6c7be84a7146b122c70f4a3187ae16cca81478d89b218ec1ad87f50fe6073c35684a709521c3c68346ad9c3e29fc76e45058956040428243238fea1fbc32082670dbd0bce671888d06b60bcc7a486ad1da64ecc51a8f510ca25ff43c68eab0d0624ec471898506463b0a4c2c06309b64bda3c6c2f30d5a3b4c0278ce31e92223478f94f51ea612ac38589851ea9) (ReplayFast.packedGroup 6 0x432c7e18223224d005e0e189ff002e16cc41b8a0a802f06fc4cb8701038627fc765801709da070c4ff85cf0bd6248c8d994e1137e0abc1ee91b329d203340de8611003e4fec150839b23820d9c9ec461792c21fb410b8fb68c1349bc93c44138b9a1724546440fa42e246a00bc1bf038627fc2a9840f002e59cc30b84d10d56104c26785ad106e17a44928a0b2376182230bc5cd151118263fe83b51375005e00b89468257093c89e4017906e005c01280c90c3218743e693cf21c61c7430b86090dbe103c89e900f025644c230ec411081e123230cc45f038627fc208840f09161cf430e86170c1218644d086ad09fe268a75dc3d70dd6036482e4eb5837203ca6ccc84b0ff9268627884f9134129fe1d18eba94f7138c7634a77af5e438a3f6d0f70436449a1a0c119068106f64af86e1037a3b2c3f68d992f0a27543f68ecb037a1b8475a47ed837a1fb453b8a7f09f629ea53bc4f109ea29da3f6c73d037a1fb44d084f113451fb60de84ff0fd93b4e8af915108c6455a544c5cb15113ad60dc8eb49d97154c5084e2787a649c2696c5e50a3527660f98272837b06f43848d2c837b154c50881bd0dc2282c2d99271079a0f644ea8701837226c20dec413081e13b46968701099a389c2d685531422173450586e113b22754a1183d9037a26c24ecc3cd101e46a4bb647018e0213b4208840f13d213d424589d89d870f2cb184ec1814e04c275dc00504e5288e2e685cf14453ae600283a307220aa4139412d855204b275acd9924e20f644d84eb3875e49f251cc5b3147127be2d789ee9d5b11ac7ea4ce386d2338a755c3cb272d154e4128552942f048c50b4d0587d23412723c3550e8e1dec4b54a39875e5fc24f0d27b07e927361e483f68aa728147238ead13ee3aac492892f2376214c759881f14160ebc83d891b27c60e744f789c70e7627340a997db0aa60ef451c89e09d6716cc40f8a0a9d5b3ab472385df1d6528ee27685ad14763662759c411082a15d43468159234a26c2756ca051c8e103c43b91bb103e282c2d9907b12364f8c4f789c70e7654a2755d0650bda16b46cc84ed14765eda754c5cb1d4b13c42f54e8ba7fa2492723c82b13a9390610c90e28aa7103c20a85bf0aa5389e4cb84f913d136662d889e09b0700149bf4d7b87c6549a6acc7652a5134b62e18a3a99b7054c66d4cdd99ba45547e84d0f86aa1d1c1d7891b11a747e44c1837d11a51c6626a8719099d343611a80e328bd341e1aa83f89a0b1be41514cf98da6539a67ad1c9296d33960f8830495030edc5404ce3858a0f94af44cdd9f9211ac238914e99b7103c20a876b0b82154a658c74518c70ebca1b4adf87664774a224a81858a0d841814a6f89e2248241fc3d728451a1e1e695028b8f1a1c4ea871113fe209c4a381bf0372171c2d98a11107e265c4d885eb07b2248c8d9955513d120fe208840f107d29460ac877b0af129164e68a1127d627da515c925237651124dac35307f120fe276869309151a1e343871113fe27dc2d985c9107e234447c85e8907f26d41d7883f0fff0d34b2f45c78b8e17342e785c90ffd20fe4e6976d075e28443cd973d13611a1e522883f12be1a1c508495f8e2227fa343c95f0d0e0d1c1a68a2a8d0f17342d983c7075e048c2088413081e1054b2f94931192234435591b3235e23e4a2485eb0ef613b42b992eb0af2163c0ac84cd234a1a1c49f8a1692bf17342d983af0246104420a836f12be4f8c39d8a512cbe23248d991af28921dec97585790fca05648d28693142d29461a689b4948313fc2f5495f88224ccc41f89771306214c4af8a45069a29041e391af082a1734a8394490ef64bac4d84a4588224ccc4e6495facbe0fd41e68a6e8e7b104420785190e791c4638881c313a91c464148a11079a251c4af8693140a26d44f483590bae1c444c8885307ea0ebc41a8a0a8e23257c4a38693140a0f3420884152892506c3bd871113ed08be4678893045d28ee209840f290128e6a2a89ba946b0aa4900495f881e10444a385f50915251e09189d88e2317742b94325864a44da340c5dd0ae904b61ee8f3e8257093c51a4123802e182409181f1003e251c22f80930822103c15b913702562912091c017003e117c4a380930822048c09491368247005c00f845f128e024c207812312be04b489f84632265048e00b801f08be251c049840f02461a040948a448d03117c00b801f128e024c2078125025a1c4428a8275202244cc51a91408247117c00b801f128e024c0918125025a1c44b854123928e007c2078a39148a0ac408c81230e0e1c4c92f8a3b049e1a02522d13908c244ca51dd02708c2408a51cc411081e48a48714a35895a29124afc95f22e6118c8c7495f88ce11848bb49478822103c4a3895f0e365dba50dd6fb130128668998465226d257e4a3871b12bd266e2ef85aa929b1d744a64963823e0a824afc411081e5dc24a6c40f082a5b9a41fc5df107d251e208840f128e3f5c7ed84611fb9251e208840f128e11a42379170928f1044207917308ca460a49fc411081e1a4c04884908df711c437d48e186c65d9245cc1cb039a2112446c2ad2719216606b94e8907f104420a94d48fff104420a8a1b29aa288a3f6c4f914fd1d061e683f48e7b0244246468d8bc25c5a343c99b09fe2862203c4d9080d1a0688c84112322))))) (q (q (q (ReplayFast.packedGroup 6 0x3e432d8ede89af47c4a86441f883e3cda200c23b001209fc5bd40639e4e1c84004823b04fe00141c8859d07320e7c2009809080a04a402394750316063c19c81b505fe3cdc0e2883906b6018c39e4401801208ec793827f07320e7c200883919fa062c06283390645100613f800507220e7c202818b031e1ee420082ff0fa2018c666427f800a135c13f8ee889af0014112821f1dc9111e32992ec864716743f885a31bea0c8a200c7f11a020e641cf833919b216742d185771dc233ea1adc7f30b2a1fbc2d187710ee6190c2a643178fa21dcc96b854c84ff089410d8f02847724fc7bd42019e6e0b6c7c041fd873e0e6419d8f371e163e0c10b94be82f71f74b3f4063800a018c7748ef905ba3b32031ced705b60b7c768405b800a3b9c753824f1e59015e333961080133c9c39080050ea20024314862308023b9a004c17b00c60d6c3128751040207f4004805b0616001402b823b12762504471885704fe4edc77d427f80b600143f887d90f1a1ed42ab92ab276e3bb211dc6530d05015e3a8806306b618940bd820103fa00243f88057127a5fdc3c28d0080af09fc11d875100c60d6c312817b040207f400486530392220c02b931a84ff018c312875102f60804517423b80c618943a8817b040207f43f8878b1a01078694a83f280af018c1ad86250ea205ec10081fd00121fc46808653000a1f9c3c286851276250407c885709ae1b9411d8f751dee39dc01881e11256015c1d888a080130c2c10080051dca3c4c77f81c70c5209fc326867b0012017449e8f070f1a3c5c18b931b0d321c5c78843178fe21c943bf878b1e2a1f7c71c4201800a08841138ee483fb05ec3a8862500c60d6c00282011dee3c4c329805b03f908060bd87510c4a00143268201062d100638b8ef4862f1d440bd862500c609fc02c818d1db109fe0028ee50062193497a867a8403016c10180f9127608047738717292a3bd2100c64d03fb080c07c893b0cf505ee00b81950ea21894031835b068a00143f38e891d223a147508e811cea10040e486530c52086c33d8447127a24ec74788d9110603e44a789371cf601dc4e380a7013204541008009000201940f0892b1cfa0ec499f8ea303fa07fc13f831704fa4b240c1871708b63a7c30995a702f6013474643178fce1fc46ee8dcd100e1b941f9931b11921ca443941fd876200240e481fd062e0afc34e8ce10dd91a7634e8699112908060028e810436194c33d893d1106271c08a8077127603e43148201040609f4185878d25923a8c97d81af1cf9271e0028e811cf200dc38b8e9e926f0a0403082008ea324fc3a8893f00c600147798f0f04322dec312c93f0c49239eb6688ca8c4b18947bd4751832a3a72312c19509c73a642398f6c80c7018c1adc70b1e4d018e49f8751068a3c9c200922700c63dc47c38f630c4a136474e89c7262a27dc7644063927e3c9c91384010ea20d14002806321c63d747ba835b044e3a44b35893714f6271a1adc7f11a0233dc37584e3197a0a3c7634063927e3c9c91384010ea20d1400287f10c4a2754204865113d24c540318e2d14f233dc38b89ef13fe3a0474f8e7b0c521a644c288e511ce23ac98d895312820d6c33f827d0efa4d3c75149ff800a089c75e89f78206049c59449ef800a3bdc1138ea093d300144e384d91dee3a8475b81052599275600285a70b3a16543f885a31d1e3bac7b382271a0233dc37584dd197a0a3c7624625acd6271c49b80630c4a3d9a49bc06f126e04641479354938f00141d185a7072216543f787f11c5a38ac6f887172b9e35041e684d31a7a0fcc70f970d11951d4691381950ea23dc474e84691ec5268e14d86fe932f1f7c3b8493f8e3a3c9a39eccc919960d3c66943fb89f20fea388d251236a53821efc3df29c5154e1cd838d05fd09560ec82548827005c05a97428823005c32094c886eb0dd42089027094e408a208c4ab095a45ca1bad191205612a48bc40178e2227fc2a9801682470dd41fa4017802e268c50883cd0e2227fc2098a232892540c4c788f9132e5eda00bc017127e28443bd8411024629a2208c73d082205e42bc49bf901646c4944495f86c64e5239ec0170826285c4d18a11079a1c444ff841314461cf4a2494051316263c48988f913ee540c2f685812df2136c4f4473d93ee24fc50887831409005e3888413002e1cf40e2494786b20fe249fc7110826005c4a3893f038925361b4828a8e030eaca2044138826257a2e3c3cd24f9105627a97ce8827104c2f28701033a268c5088415140a1f0450587ef0b8247642f089f72f9a336c4e344158826171c4a68a0a8827268c0dd89bf082a28441e689ff082627bc7589503124624bc3bd91af10a627dc52289b107c605c45028369116e5b5c4e344158822105434649bf83761c024ddc3e302e20d8c45b49b18f06512208fc11f2885137e2e987eb0a3e16bc2f38923235e243c40688090abe0e0426f49a3802e27524d0c8c9296d265e7588a3b0bd925861e685cd0fdb16cc75947cd847a0aac15147018aa627fa356d1b3235e4694528944886c31baca1141bd875e4b9a012c3db06c1007e1ee82a923ed005e00b81bf038627fc2a981b91362265c50889bf29c221f44c7880b13d1005e0df8017037a007c0128eb5096d18762e68a408c33502c9f3436186c222da308c4050806) (ReplayFast.packedGroup 6 0x40147c882191ff50ffe0e981d507fe3e7267cd0cd21fe08647e34ce1940e1d1c5004cd988da4e6a646c7d70675312610e90ba9697431c7de821921ed25fe0e881cf21c6402480c8ff51fe20b64bf6489b83a607541dc8f9c84af25fc4c1889b10a6095c1bf83f28fab16ec29591bd0faa15da5a4c34707f12c3e0dd89ac94cf593c9194937936e02b44ee47b1a13e43721a4c34906a6299a2aac1790aa91e2e2ef96bc8d3f0ab467c46618c26074430d81d506720cfc1f287b08b2b173c2ed85d91cbd138eaa783f888230e2419c43df8df2206a175c76b271109be0568ba4803f3c9400f40498b3e16942b9401f89c60f74ab9823d076e47acaa8801f009246b40f3804b0dda1f9a024c3dd076e012400f826f060a08f4aa8863d07be1c0c17581b91e710f7e151878b053909c66ee9246803f138c8e983dd047a0edcaa891eb271a09c432084110b2a007c1ef459782ba2a8200fc1e50c820f749c0801f0d3e198449b45959416483400f44af821a21942f543df87ba0edc11e827103ca138c8e6841112e6474c92380e707be070c0c5809323d655cc49c80cd05da4e3432086ab2aa220ec41588370dda56ec38a8751003e122c33884170af212bc2ca97390b2e2b2627c877f89fe30222cbc5970efe2b0e56284f115851dfe1e894ba8b2f2c442788b0e8b2b03c45648b4b162a39aca0244afa5961dfcb9c97ab0bd6248c49288f70b2a325c2578c8c8b2b46cc67081ab07a237b21efc4e307ba0edc8f5823d04e20794ab991d30822491c49c91cd05da4e343209551009216543c59577241a19c41ef871509265e7c2cb43df87be57aa2cbc715019a1f942cb86d50f1b10f4be045979a023364624962919f916569c68703003d10461db823d07ba554402482eb2bfa1042175c4b700ea007a024c23d09c60edc1ee80492b7a3e72024c4e307ba55cc11e80490fce1c141ee823d0b2a46b41db84e305d60e9c3c68b49009255cc3f387090b2d2d2603b807d0539165e11e8595235a0edc1ee84e305d60e9c3c68597169216a4266905903ce01242498153087d2d261ee823d0b2a46b41db84e305d60e9c0d081bf27f11dfe0788b488c2318443bf822528a11dfe7d28229218d16561ee84e3047a0124ab98df489c70edc1cf87ef0fe6001418084e314fe18f42ca883b0edd16561db839f000a0bfc1ee83a309c609c4736814d1c3d138e0df83b7073e001417f83010fea0e8c2d387f30b2a0f7471c8063018e0a8c14e84e30efe190c38484cc9c7320ec71c4e75854658e449c4e39876e0e7c00282ff06021fcc3f7818f02a61dbcbae863d1dfa016e02d8b709c3f00141d18a7f04e237d638187e69bbb006400780c29b33356491c96029a83054cbef4d3d858a0d8c1814d1b87964754abf4cfb8ba213dc22284ea99c30e4c1cd93fa8d8f09143634cdb8a0217b2666c5b10796332e35c8a50999346d49444cbd8c6e483a657c85910eb21d41fd4a8d90ca0432544c5c913ed29ee053810882fb14cc0be857694f31ea43d1841e94d3173cabf4a51875e5672425c5cd0b5e212ca224411847a10423e6c23d0f9a0aac208c29d23d21044138426d8e8e0d544b5426184c209b41d34a458cc61cd420f4a3b811e022c0154a2f88ce140c94f92f6944718341b282c50c1e180c3944a17a6825cfc2684a1180ee115a505c69f0cd6107a3bbc72f0a821dda502c4d1256e438a4ffc3af2e7927de2d785e893df0e7c3f78391000a0bfc3bb49e98bba4d9a4eac16b02ea104a4e3c5cf2e452616350809d0945005e00b97c692f7005c68d4975802e5d3a4b9c0172b3d253e00b95969297005cad44753802e1d4a49fc0172d8124f600b96ae8b13005c2c4493b802e5b4249cc0172ae124de00b95909257005c98848e3802e56c2450c0172ae9225600b95489103005ca274807802e560a3f3c01728191e7e00b950a8f1b005c794478b802e53223bfc01725f91d4600b944c8e53005ca9046ed802e52ba34ec0170f3d060600b81808d0b005c90f467b802e5292325c017296518a600b949e8c4b005ca1e461f802e25ca284c0172565138e00b92a488d7005c943441f802e187a015c01700551006919860d09450bce15882a084ff119c2848984847708ec83a84db231508ee26c84dd20d50806038936083fb18a492088b4818b16cc2e68d9880c701249d4403f808e10ea01bd35f067a0832004c03f006e018c11d8009000a0e441cf8eef1e6e18a411281fd1ebe0314970893d110622d476a90e106020804666403f806e018c11d80091e9a489c0028eef007e3cdc11286290fe61fbc7af80c521da4b841698201127a236417985390eee18f47be937712e903163f9859d0fe2168c3de897b018907f69138062806f018c11d8401001208ec0318f3703fa1cec20f80051dde089491386771ebe19447a0894b006e220c49e980c806f3d7c33b8f41000a3bbc2d3859d0b2a168c01b827f1d5d07f679b8f8103fa1006913980684ff59ac79341fd802e001477782250c5207443fa87f30c86438430f8ed50c9619c445a80c52475018e11d800904fe018c20084e31e163cdc0fe8e99000a0e8c2d383910b3a16541cf85a308e23bbc7c08f4d0c86438438a893905fe3b547be82791d5e0b641278cae83fb3a64002839f07221cec180827f08d63bbc7af803104024e7c0fe8881267e)) (q (ReplayFast.packedGroup 6 0x291e06689b328ce1b845bf80e316e60bcc15886d1105e145433d94bd0e45290e5bd8a3f89ea17b2519c2cd0e7128364538b7f1d562832514c35509c5283641b8b7893e717b493797ca93c30a2c46449dd96e23b0c5bc48a78b662e22274c3c90afe160c27488a711fe0ddca9c49c993c217a24e1c3cb2e8125fe165816b25a924de1e086dd280d226e05e95fe8e3f1fbcb624713939252da386c3cb2d8e54ba34fc5cb24fd101e1e0869e832720d407e87ef080e0f040c991eb29b2101444d419387fa0f1438683e707c624dc4bf84070782074c0e786d304f220bc0538a0d0e26292c5248a2714b2064c52747138e2626344c8886110a61c7c5388a372a0a29aa389c80b0e2524de41a8a6d12fe2a4c0788a6314e60eac1a383f1119246bc49b49b781aa5c224bfc823080e0f0473c870c880f03f400a80230182101a49bca831016295238fc4f9255d1c4e53593e71509186e0c8854c880f1c7c3898407106a07440ea86d1103e20bc30d966f13a2290c49b8a4714c62a4c5418a8f0bae5024b5397cd06aa587452a88c9151629b41f391af0306514ca244937880e1b4430d966f0e261c7c40f89d1148620bc50685cd079a0fdc4f988c90bc205ccb4193008c3720bc20385c30da2207c38f80fd106a1c4ca6c87ef03a6075430d83bf074e0f9c50689b713ca50244de461b906a182c30d877510060ea44e889fb141a279450089c309f25f3a38fc70d0e2710141b6440794521014203470d906a48ba203c713080e28a441a80fd038a207c49b89dd01fa0aec1f381d103a616c427f871f12fe1c3415380cd021621844f2892907f525fe0e881cf1f2a417c871471f945a32c41e68a3e8e2720d44fd4407945203f449b89b3032a063c670818b080a074400a801d03aa073c15d92d50692401c7fe821b203a1c4c38f92230e0e22c480f897f202e4084203901486930d2452f834d14b928a6665818f032a3384514893703a2073c7fd9005042e4032514c1cf144a28cc51480ad1ff63fbc16c900c99c307540e79334999724dc68089b2996328f45168a25146628fc1d685b12f352c3eb79861694cf0f841a149f393a228044e189f32f9a2832503c5b314a127ae1b4968c8c031d343a186008aab0d341fa44db86d2155213fc4db04fd272646491b3235e3a42388c3470cc30ebcaa087fa85cb009c172883913f50b9650382e512c22832172c825004f19844e483c714020d3c1728e470f0a28340138e8085cb19844e48a01069e281c1e386130c361ecc013970f13d5009e6588a07140219844e483af039e009c0d18b0f073a27ec46585b323763a7c48d873b2c02270a013c0270cc22724500834f140e0ebc305861b135a1c443b889c319c20afc74789fb2fbe050c17288ab11960e72388c9ad004e32c450086611392281c0e78153060a1cec38889fb0a56177c1a78a07078e0ebc309801d199615fc2dc95ad13ba05645334e47996219844e48a01069e45a2013ccb10cc22724500834f0c260074013861b13e61edc3c38e47030a397c4d64e478cc22724500834f1962184c30d87b713e61e1c72383ef03465534587883c9c8f1c2c8974cb1940e280433089c9075e184c30d8cb113e61edc3c3839d119246cc8d7889f115e54bc9f589ad141a178c1f5954d0dc219844e483c71366556c1ef89bc92d716dc3a2896a996306346584ccb869e281c1e383af073a3a0446597df23765742658ca070cc232c44fd85b31c8e16cc50089c903aa073c388873b0e8a27ac0a98307077a26dc29589c9078e4cec66589dc8e230ebc3888e9e9963281c309860b003a186c2ee8cb10b6e16e474689eb13ba1dc40a9852b14cf299ca0a4cb18cc22724500834f140e0f1c7238cb10e76318a658cd41196227aa723c6611392280450383af1386246c388c98310a60e72330ca070c16186c7508a010cc227cc0bc8e47135a0f2c735877113860d546708e8f13f61c446318e8d8b6e27ac0c897de8e23281c7508a011c8e26b433089f302f239ac4e18e8f13f607440ea8ddb25aa28344de87111d1939ae0e881d5039e0d8c40883891cd53a3e2d98cf5875e0d5467a891a9c8f19844f98a071d4207440ea94fb03763a3c1a2836313f628344e185b3079a33846314661940e3a8450081d103aa19844d694fb037605c41f1836313f60d0c4e185b31c8d19865038ea1140219841b189c319c23abc4fd97cd10522832757c5b31d4f3a7c751d20720c919862ea8557140e3a841d78ea30cc13a8650381d106d215544f981d529f626b42ea83af1d423a8e0ac83cb23aa06a2750c1d103aa0ce419f83e50ef651e45064e9f8b664f8a74ec5cf13ed39e60ce8e789d3305749224e91a9d25954a334e8f87c607440ea81831e013a360e089929d1346eca384e858b6617a2740c9eb2e1e281a521c3ab075a290a73ec7cb283a0fe273dc5b32b3539e63f883eb23d529d61f283e1142b285453a8a4b137e29c26facdf5229539de1e597d89cdb2324b184e5f82ba42a216fc2df21010db61fe836c835b1bac07181ac87ff143caac436d87fe0db441d860b0c361fbc3b889c319c23cc21b6c3ff072207540e78e5f1cda0db43ee83009cdb0ffc1c887ef03aa073c1b58e6b85fe054c7e24e5f87fe26cc0e881cf1e563b9c10d8efe9c73121c2a84df5a026093c8664c4998923e92680c1d1039e) (q (ReplayFast.packedGroup 6 0x56155801494cb20d45324a87875e52da532ca0914ca0ebc0e08a87132a46dc06b89e6950f17644f34a798f5a15e24ffc85313fd29d60488196922f127c1a4487f881a10240ae8561122e21fca9748798f0e0f440ae887894cb070c4e944e98bc25052100c66f04010dde06c83c909f2172c274927f07f60ddca2c892294c71d6c0c9402f805e2b5c4538cbb19d626946794a618cf606d252dcb3709e22cfa0f0c3cd0fd608d41d681e0947b08f41c582cb04e63a64025802a9477388c7264a239d022d62510c9a50b063aea505c23d055a3f32500c3cf28b927562dc861c93a3102c20688f093671a4c287849493535e4440849a79b863714732874f1cdd26961eb84f9133f1bac938499d8daa28d24ccc3c924fd25d62d8861c90a302b411a88511491252e1d6978e927f090c052493d842e4c1a49dc93b1f9e0864868493b842e08747d44939809e544a49ac39323d922c608c94748f9b18f43508192802b00543e648a1802a28ea44ac01513a9220600a8a0a9063005453c479f802a288a209c015082500ce00a8032802f005400b4753802a25d2399c0150e651d4600a894a8e5300543a946ed802a24fa34ec0151279162600a85888d0b005449d467b802a24e2325c015114118a600a88948c4b00544404613802a1e7a305c0150ea111ae00a8728883f0054376436d802a1a720c0c01503010d2600a868485cb005433d42df802a192a0eac0150c51074e00a862483a3005449a41cf802a11aa0c9c015083d00ae00a802a804f0194986402380a64ec200ec6ab2af900561b68015004600741df82e48047008c5109124803b00541c4836d07de008c0e889b3039e288430b81d506b20d4c1a48c8d14c900561b6802303a226cc0e78a210c2e182c01381d30fba00540c9899f06a62744863912d031e0b7a00ac02303a226cc0e78a210c2e074c3ee80270c160db400e80151332267c4d4835313a22b7c458818f0aa2269200ac02303a226cc0e78a210c2e074c3ee836d1062009c3058015003a1c6c349809314ee2744531850114c1074e0e981931479074e0e781d3004607444d98a210c2e1c3c13980270c160db44d3899f133a0d64b7640278c160db401181d11366073c510861703aa0c043ee80268c170db401181d11366073c51086170c26182c0ea8a5b06021f7434a809116960d645004a5b86da008c0e889b3039e288430b86130c16296c34a80911dae2d2a52dc82f147b0b941b649d19366008c0e881cf169633e416d8c4886db008c1b689d0946f054c5164a21832a2882516c3ff0b42593a513c1d928b528963758d0c944326cc01181d1039e5d3250ac4f52269284e2d88a0d87565e3a4fdc5b30b9613d420749bd8f3255324c9c3d72385009e4c9802680473b1c76c81b71d8e008c51b8a3d0b960ae451682b1144e0f2415b8a25075a284c07193c6935b13d493f40239d8e3b5476487ef05720ac40e8801503a600740e780230e3a20d4417881f1da239fc5068fa3135a0efc1b183ed129d26b676382b913f606340e881d506e226b41c483430ef626f24fdcec705720ac450a49bd87f227ec46491b3235e5e4c4de49ad8fde47ac4d68ec7057229d24decec705622a1c52d9289144126b61fc88c9236626b476382b113793b2676382b91d9127966649250865f0cbc1b849ad93ca4a244d6483190620b9276cc1c11d8d3b5e1a9835914c93b560948ec69da306dc7634ecd876a515435c92e29d97035c2ec84e29d930b944e84ec79d8e10144e84ec793260b92762c3c91d7b1d1cacd4e798b660fea4d5d3f12f9526661e683cb135639e44cc4eb7a36646bcb3894352a19264e0c98992969707440e78b4a9d6b4d0402785509d6748348ad4eaf8b86200a4b9c1e512e5360e03780450c8a360a755c2cb28d907f611281fc9d4311e418447978f2e0b3419e458d8b7212642c64e99855a47a2135c26b04be4c72746c13506260592740cb6d288a2d92735c2751cbf4df42684485890a438a3e6c3e1047a0a7410387ef07821f34312819f2d2d1f361e087ef07c208f479292590f99391e1aa89c89963177c6584767af5a16bc3b38b80825704ac807476787de1d9a535c3ab14d5297e1d58a5e9a030f3c88543ff8b7e0ffa4f7c7f313dd0986002826099c30f4474c49b18b9a26c2665c19d2c0d1bee23686fa996305e4b514a93800a4a82547c0052701226e15b889a948b0754522417d8bc205f21efc3e907bd2a2e2dd93f68bef0efc2fb4a858c6e5fd2471c39511c526160029384897f12fc4c24a838c765a3a53fc39114fd29ce365954294e3001477442d787620b5a186c8d1061929b61e7955a927b1fbc49e472987c21ca2535c3472d91297e1e391da94bb1fc4afd4a59829e5dca442d72f110929561c9977c84cf099cbba46358c6a43f218dc3ab0635293e1a7961c94971744adc4a49876a546a27ec0ad09f922861b288a0948f0f3cac34a43800a3eaa506c345220d27761b796e291c70e8c4714767914e277446491b3235e1d9c4178b83114e2e1cbe5881f171527761e58a4b170e27748f1876b2d4a2dd23b3c52b0796229c2bf85ad035206ac0ac8a0d0ece10cc2a54a0d914e26cc506880116fe29245c58a47131e23e433d8a4294971d748f189dc9493229c5248b7325122dfa524c5df1366292440993009493177c93586c714f1) (ReplayFast.packedGroup 6 0x3cec60684ff12962e720eecbf11e820f344028875155a0f043698f3b1c763becbc289230dc246cc0ee8407055a08f474c804b25720a8c1f38f1683bb3cec4db882f0b9a20142f5978f124624bc0ee91af10a65e4c1fc877b1e460d146bd4f4190ea3cfe40f8c32936f38ec4db41dd87562f2a0edc1db03ba3c9a4dbcf3b176a26dc5b34f3d875a473a006c86f00193cee2d88c0c9e6f50ec0d54f358a361c8a799c6ab1e63531cb6a4f29a63a1cd4b25487590ea30c2520ca692366248c2e785b1148121d643a81c31e513cbe6ee92b49e5b10d42a84f2b814e516a794c875155a06ec5f883af1832473c5b34b83883212c243acb8307de21d2780c357144d2e0e5c18c2c9def182ca5c8e9897072fc45568b83075e16cc6198c1909f25e3a5c1cbf1155a20947808c2f07f20d645c149f1ae2a559a43ac87517e230b45568ef71e562ab413e81b91e5220ac5b38b9d13e224cc6194ef7955a3bdc795c4f918313bde41d801f03723bda794c82b2f553bde2d98b672e563bda793c84712313a2e74583fa90eb2fc40dc8c2d155a2ed42d98c1910ea2d9a791cc2f2ea230ca790c5eb222a440c49482292c3521d643a8a6890ab173c42a8a6889e713cc06b889c9e3f1434ac54477882e11da4a9c6ef12a6242278ec7f324b13c5e5b3955518311806619880b18310de61bc86008e7f0de439f400d86f20032424c37910911e4e1bc879292130de4484491986f2246278ac3792635211e1bc884690830de44204f13885e1542788c6892a61292611a8a489e1f0f9c0ce86d5077a08f41569515111a554453f80bf083e55cc73a489d913a53a2786c48b0cde557a785c6d52b190b5e8dd87e92daa4a4c2c382d69df70fec77d4f09847a0ab41f3819d0fe2178c41283df0df257dc1d391f70e6a4c743db4f078dc25912144c3c9046a0a24a844f058b62252a781c6292a993c062d988d111f20fec60c4eff857e503a47ed6ab11fa202a71dc4f909fe38ea77bcef7185d3bee2f585cd1cb13be627c8a20989331243fd493386f20ed41ec85b30bd649c44918925236646bc8dd88592a1a5ee43fe87250caa18ac35789329def246c5e54ef5a5620e9a779d1af2be53bbe1f3817106d21e5c104833d147b182c51e4eed8dd613c4a004eeba7e647c49f34ee98b9a13c424c928901c61bac9154ee386de477a770d27b12893b5e1e683ad2356202a6edd3f3240e27da532c4f10dd65e12507c9231d0928261e597592511280e39d933a93fb0f643f58199236646bcb1e887293eb1decad049ed83da4f7c75a49e7875e4fa48d4839c93bf08f41f091d3152a554453f82090c15275e1bc85db07b20eac1fb88c9235e203c4068655236653a473d8a0714721d0c3a684dd2679007e154836b003d274e1ca93d893970564012442b8856525a4dcc66f1371271639d91009373486422e89b380ee0e1a3cac79d0f2a064a4d7c3e50f4a206a4cac52b0bc615da48ac7ad07bd244e2f0818103692446120823f27b923c63b2952a91a7596cbc9487f9f463ec415b93408ebb109c4d94415870e13a403b80a10cf603d2206c3af0b66234c74f440b8b9629ba204d6e528a90e0e3f7852b0eba5a8493b437994ca27f41bc85b3141216bc4f685b113be10241c189f50816274c4dc89e70da20b94417966f13ae280c20a89c4881729944fe83790b6620dc504437986f221fc4e9437994ca27f420485cd0fd6103420583cd0d2e0de493e487f91e2066443f48f194ca27f420485cd1dc5102653289fd141e10244d788f1103e2822478c5cf11e110264f3840914ca27f427c899488130e0c4fa8a6513fa17b449188fb081224061f580ca881303344f38409081615862e584e687070e0c4e9856110ff06e44d745619dd629944fe85c9033215845078ee1120115860cc838313a63bac53289fd0b92103420586970fd2208c504438394ca27f42e4856110fe272c7758911141e0f947748a090796103420482590bd20e0c0ac8923068a243cb7c877b122924463f589128ac33bac53289fd135e1584507891111a223e47584995836e26522b0ceeb14ca27f476b8a0907d617242068409070617a41a28923121e5be42b0877b02b20c4c4e58915903a22dc5018355138924464d78eeb14ca27f42ab8a0f1bb61fac1e68911140624543bd89cb02e20da41f188b72dae2712775ca6513fa16cc5048eeb106e274a775ca6513fa16cc5048557105e280c40f8dda9daf17243f4840d08163b5a48ac5d3081a10243c8891527d53ba63f489129daf0ebc34b838124f923c60cc840b081a1fa42d988f1124a3a12489c40d0816066434b49118b92103420496f91222244c1c0947e93730eac1d689c51dae26e21c1c40d081617a41c1892306f60de447a4ea38b663a8c48d4ee78e76478a1c1c40d081627241c083830d2d3b9624491869dc71fac206840b0d2d3b86206840b0fd6174c47a4911881a10244884edfa8ce1374a744edd893a064a6edca0f1bb627d276dc5dd26013b661a4802b086a153276bc76b23c53b5602691c69da3003c21e4ec990a625124e8c66f061124464e889109d8f18142514ebba3ba5152740c42f2945388e0c187ad2dbd376e1e6840d0812174c3c189152835343616295f094cb06ec5324cf9858a0d8c6ed4a6594ca26ba646c34f2e1d312639d87fd0d56562a5a5c5ef039d)))) (q (q (ReplayFast.packedGroup 6 0xa40be80bf14c107a60b986d50bc20024390847503d205f223ac1730bc24bac2ba879d0fb24f949198761032d07a605384b9017e131480f81570bda24a4497886110a654cca8c417dabc609d2003c82f000e05cc0be80072e6620945fc85cd0bd6248c8d780cb13a216442d081e9047a0ab4704909f26661dec7a241e9819a5ccc5fc85cd0bd624948dd8d4f0daa134c053948e82fb5ccc4128bf90b9a17ac49291bb124646bc0d183c507ce49c44068d4f0dc21dec23a92150af2099c91390e32226009c10d918e800f001c1f1956b299e05f4999400782e6178400389d10a6214cc44483e7055a2984704909f0d0a1f5c3918e6b083e07a453e92829113274429980cd02e65a740ab85ed125e214ca99819701022a32003c8251b6205cc0d180cb07ce001c2bc87d90fa21f5c857918f2e6245748ca818f258a407484544758daa0e541c4871d0d1e39ac4ec4007a44e110c2ab85ed215e444c494892f11de214ca99915d202a001c438888f0cb6463c23a87d7111127460b985e125d627442ba50c786e257f26d8d7331b6142ee21f85ee9ac337c46038a211ac1009e8578557232e15e47a79227000e444c438888f004d05f691384db0612183c3ce817d05a142a65068c2aa13f06bc2bc505f8b9a171a7e1cc291236309a717c04b257137be6f785ed124a24347178bc09b6b36d46d085ec9c5f302c5f78bf517562fa45f5874b2f92106429e877b0a3a4baa6dac92f10a62f4c5de905f187936c66038d57941a2f0a6a9d2a31f8529f69dd8274854b302c53e85010bda2494493892f2376213442982a51aa62f44a098c3a9aa70ebc92893f3288a354a152cc2927c649441528d8c94fb29f48e88d5707ea232c8dd8c0527c636c471794451b6935ce27f885494775ce451d8def17f229ae2e68d7294775ce453585cd2892263c4c888f910a628ec2f54a6b977a2f4c5c58be703f229aa6b9c5eb1efa5402676c17325d63f243f285312dde13323bccced0ef2374a51dc5e509fe28ec9288d729cd702fc7355099885e12427e1cfc31685417e1e496a4a0572a7c3a58ab0a0432404ab587b2a03f067cb1a4955a63e065a444d0af0aae15e48cb92130626444c00389551111407613491128db31b6405b802a93330eac4cc50198b9e172c56250178c16064c0f3951ea02b444c187915c9e9f42bc2bc91970632489c8894e0f87965a9257dcacb2e1e2b324b8c9711e9e2b4a4b8c353069a2bea4b7c7210e363ec23e7c7cf12de25c447c88531c1d386e385954c9c1f0fe42f485cb164138362e797069b03035406b8d80993b15e4aa693c9070d31c66388c9c9b57451439091949b3b362406b8c68854b246c1d78745073a36720c0c27704ea08fc0f381e50326060428489130a620a926d3cda71b56386c3a78e0c9b4f383c6d687451b4d1b1636286cf1062403e381954ca0131bc43545007814e2472802d3331ff7489c26d4ff5879a248c9b2892e9fe32d1459b8b2f083213ec8b94d0d86ca34327f7c47d032d3f7e563944515753f565328af6933f2c7c5908f7d15e613c44cf4fd18b962d027e7c7470e213f262c893909f8b2c945a88b4f20f62d1a7e1cb4d0e9e2c1a7dbc6a903253eae27897089f532b1c55f8acb20f62b327d2c39b2a393e560f395af2b993e4616283428db7143c24946cb8db61b2c0c946d98db200aa7c6c5b30b5e2d127b0c7af0f4e3d827c5d51326fa124256bcae315a22b5c56e8ad9114e1bac27a97848ebf1d7c8f14f89858a1ebc4bd4f879c1603646b84a8d951a17b27c2c7450a7d3e0e03b85789f0311049dc86390c7e53ba7bfc7d10fb20c0a756c0052c3d35566b693e71aa91bee7ef86fb1d5a45ba7bec3d72f893deeae7839b2e92154a721c509014938b628084f91c59368627c84ff1c8529861f38a6090cb4df49cc854a821f17b4432810e8eaf113c24587d70af1073e3f785e10a565b7c27487570b5619bc3d981cf2ad612846d046c9adbe1b2493b4401880216aa7bbd4a914e53dd629587290f2a3dce21997e08db3142499746c98db21b243ca4def8a0237ba7a2c79d2d022022704d227279247da6a7cd4f1e8a3be47048e029ee30b2c19c47398a621ce27b6c3592f153d9e70393e71ba13d960bc895e93ff27fc4c14d9b9b3636fc5a48de49b370f34b5293e71b353d560bb8f549ec73be46484f5d8e9e5d5274cc6d31d313826a228e088e3f0b2c38f4d6f888615e26a7d6ff1ade353c6b38f5d1ac53d7e1d7978e9bf313e427f8df8991316bc2d88c889c7f13e427f8e3e9ebb5114903861c804b05e40124f5b8a5616fca7f4c718e9e1d146384f5980e215e277bc2ad047a177c1f486f907be1e8c3d48ef69eaf1be49a94f5582da00aa7a9c44f09193d463a593e70f0a0d2c9f7460989e218244054eed95e60f5459080e31dd93d3e1a38ad49ddb2bcc5928b1f1dda2c827a4c07700553d166d18d4f11fa36927a0c1b903b93cfe43a883703b93cee20f82090541077643a883503b9299e1048a669e2f1d2c3e74efb81ae138a556c20723dd07760ee8c2c8337066c16081e083bb07745f88f41079a2ab45ce963111a223e44028c189c7756341ff8a2d2f42245a402c4f90bd9077643a81dd155a20144db81c4900b201479f49b7a3c6101c1e086d11d32012c7879398900b2ed477c8c1883bb2fc45568f4103ba) (q (ReplayFast.packedGroup 6 0x35c0d387df097216c41728bea834f035c2e58293124646cc42c81a717f205643c5429387f639e42d88bf72d5a2faa0b1c6ed0b9613e42f0819d000e1b2429584eb039e058c5fa87df0fde17042d584970e522fe41728beb0b623a9449191af11f64f9c1498bd48e53073c00384eb0d921bb40b1881f0fbd058e2e584f90bc214ac1c194ad17ee058c5ea8e790766248c49291af11f646ec3fd873b2c862fac24c882517f228841e98e2717562034370823d07ce0ab43bd82a30ae6033450d46ed839e2fb2364c1cf0d922fb42e584f917de2d742d780d7097332bc1fd8e0d2e8e2fe449183d102b2177c47d84b917a91b2636481cf17da13e43ef881f17f228843228baa8d93073c2758bed17de16bc1fd8925237651144178bf689d7073c5e04293aad6060c0668a1b09d1073e0038293039e13e427f8c1d178e302468388cb09d646ec60b947105ca307a275c5af119623448dd88f928e23ac43648c1e839f17940e781c489731eb427586c0839f0674149800709721ca43ba86ed11fe0f042e081730da619140e7880291ff14ac2e5868d25d6110c337877b147655ac0668ac10b0616cc2738c3b187e3b2447f4ac187f6248c49291af23765e4c61f891b187928ee3bd87492c865ce41fd8923125e46bc429979316922f9a376c7750a561ca425c85cb0bc206743f889011c46033451d85c10b56125c34692eb08861bb427388ff109e214c4948b4907f616c45ec4a3b9202033400387751c4614ac39484b90b960a4c51d86c50d1a110c27384970b0612641ff8c1118263f3c5ec4a3b91fe213c4298929169239e45f247758e5212e42f0829314762b0457f85af07f624bc4298775144225143228bb88eeb1dd41fc4aff8bc228ec6158a210c8a2eca560c2930bc212e4394881f147529f61a98355170d29ee3d6833e94775ccc1fd8925124e24bc8dd884d10a63f0ca228c3b06aa5a944a2874b0f960f2461f877b07be2eea50dc4430ac11ca625c8293179e1ca45e8881f17a628843228ba693ff0d645ba47298b960ebc73c8ddb125e2f24429852b073a1f049758bbf0f5a2f4a25cc293183a2f1c25c8c1f2fae1b2640f8c20897316cc50d891a8527001c14984ed09f213fc25c8bc716c630241d5882f183e16cc4ff8c49288a305a25cc4ff09f213b45e38c09104a308425c8c17105e5ccc7ae8c1e89731b542f0819d0a56562c21385bf1eee522c39442938bca0a4c0e24383878205cc3644293800e0e0c41781638b5a17840ce97332e7214acb218f7702c60a4c3944383800e12e41c1882f07f6172c51d8a7b141a30fa53dc3fb125e214c5a4892523765114854852b295a29ec5f34a3b924623ec51d43838bc2067453e85ad0b6616c42d78c1f18120e0c60b4a7d94fa307c40e8a0d184129f64128c2114f71a4cab044b98bca12e40e24a3b9202033451d44b98bc2067425c85ad0b6616c42d78bd1178a2f241c1c3c1070512e65e38007105e0fec4978853124a46ec49188fb235e172c5e8925127c62e9c39d83e70196033451d84b917a528ee0b987992a9a13ae2bc86e1088613aa25cc3cd2a66596c4064007800e2a8c00388b10971276656084f51589245629594ac91632a9427a8aa891132bfc27a8b028973179491280071112200454f8a9715622aa41d583550b962724beb83c7156a2a840c184b89113001c4008a9f152e2aa42e585eb125e214c5a48aa10f4255ac7fd909e90c7177c48a47df97822fdc5fa8bed28e2481c73c479d8f3a1f662d98bf68f3b2d746578bec8c6f16bc5f740078bca001c0e245f981aa3592152c1632dbd001e003852b0bca17e415289d1120220f2152c0070bf214ac2f0819d104a52b44e892eb01961dec1f382a5147517e60ce86d30b820f044178803103e05cc32281ce854b16fc7bb81638f3a3dd2003c475000d00a67b38a211aa9001e31b80070bda2fa44948861005219140b983c10da6068c40f87df23c652649da81630e421c6c3ec81d12d361e9c81080cd13a20c240be976f14f5058e25287f70496155c8579191054a17e418581628fbf37bc5fc46378052191431b4775987a0d545e9464587820f9c4db84071d3238bc06546378bca001c014881f07821b4c31b851b23c61c84a4c87d92d361e9c8108775019a2744b5f969d0c8a05f40ab92c3014e57f41a288628fb352640b992eb0af214c41848775019619149fa4637800e00a440f817307821b4c3ec956b13a25a742c885a10a62200c3ba9499276a471c31b83090dfe5d2c3918c0b116236d4b988d568fb30a9460585ed1b6a248c49791af10a628346cd8a21174d0a968f185c32d36521cba58ed509a500a600387730bca0a946d3802923290a9600385e5054a00a641e851b005205cc48084b913a25afcb4e81570daa1c840be80b7218e00aa152c00702e6179415287d910790a960038173033a00243bc86c512020fac64e84b913a25a743bd87370b22168415284d3099a097421f8639102648523ecc2ad047a12e4b0247798bca20f225cc7ad1939001e003847589f207a62808bfc800f20bcb998825000e179428d81e917f217342f58923235e2fa401486d50e4211d4299817d016e02fc261802b02ae27ac2e681731efa20343bd8579244e01c40cb87df097236ac262d0830a7644ca25cc7791acd00a60b986d50bc20f9c15680cb13a2) (ReplayFast.packedGroup 6 0x7143c58006804f17940e28173000e4e1c2f094d9077a1ca4013823d2a2a0ab41f38a610c8a032caa8814f2ba6107c3b786c523ee34f4906953f0af1060600385e5270e0714480954d2d3a4ae437a8180910b07143f886c50e4225ea013c5e5000e221401384ed0e5207140b981cf10021ee438a87210e1225cc3bd897b2fd22ad24bdd4d9038a0ef448083eb0f461ea4b4e95d3257a0e6c0f3897a92e755347e494870af220f4bcb844d2a6a0752442cd2d004f1ca42f281c502e6073c40080070f72009c31a883d110a1dec4b94a1b967213c45a049f1900225ce3438ab491ff19bc3318492910b1b4c40083bd1f92521c2bc9797089a075412095370d52357c3709423156918d60e2938729b20ef448083eb0d8a5a7495c8f81291606043d18635110a18143489693202d22163d18813077a20c44bd82411f4a573c35495fd014225ca31ac1952a9612544bd871d0c69060636283eb0bc20ef4aa68e1b0de20602013c7290bca07140e78801000e23fc41e80270ef61a1c5988b47167213ec20c91730f9f10e43218884804f1b4c0e785e5038a1ca40b981a31002001c7e497970f9e22c42bc9227067e45740138f4f06b22c5a3e7c73b0af2489c1a2819505ea27c4ba297012e3a19dc3e749f18af2489c88980271c823f7247fc9010d8a5a7421d92b90eaf0dd455347298bca07140b98007270e17841b78729047a0ab41f38a610196053c7ec97208e5320bc2f28825039e200439484ed0a361a4c47f8b3f166e3f545a84729800e17940e2836f104a20bc2e294d9039e20043948757220227c439d8a5b1d3e260447c8aa91d522a9a3abc69302e60dbc9c385e1077a1f44aa38a1b01964ae47c08f950eae122c3ca802b0ace1fd405085aa94371f441b783932f223dfc9dc969293e31794003836f038a096c0b981cf100215e48809487089a1d8c305819304821aa4370978515691ca6003836f104a20bc0e797631fe222c400480070bca07140b994d9039e1ca4065969d257227444f887d70ace5584a3a97c1166127c61b79387077a15e403b8509246e0e9c92e95ce8e53073c39487d711ff558455a4729800e17941b783931c6e0e540e28d0d1abe20bc12d8173039e0ef42bc9487244e2b5c39488ff0d123ec4b9384848d131c3c3448fb691ff1c74ad08e7a8e531c0c38593591bba09da0e7c0070bca073c3ba872882c7204c0b148d38eda3dca3efc52b0ae601ec98047758b7e14ac3ba81c48e5317940e28007039e14ac1de819d0bc21ca411e9515055a0f9caa8841f05460a7cae9860b0ce219cc2b94729839e1ca400397770bca20f43c5c52b25d605cc274866f270e0ef448086c50f465a7403b92c30a1210540f3900903251dd60ce85e11eee14ac0a9817325d6486c99d803309d11ca62f281c5039e001c376c52b02a635641b7817325d613a4364c201032d13ae1e683c718f10dde6488c9920f6325a143d3ff050d0a4e3328578839f17940e284eb039e001c2f08f0f05260ddc36487ef0e5216bc1fd8923125e46bc42986ec8e5330ac77c8bb28d935ccc1fd8923124a24bc8d791bb10a61b221bbc81f2e660fec492892f2376214c3ba8bbb06ee0fe437086c10ea50a4e787875f104a5ccc14944eb8bca071427581cf18160fec49291bb124646bc00383bd033a1ca411e83e72a2a0ab4aa8841f053e0a8cae986ab0da61b1430596d5187e30ec10497828e53073c60583fb09d624bc42989252376248c8d780070eea1e2c36487ef0ddb0fe41de83450dda1ca477c979317721e145d4478b903e30ec3bfc94717111dd692893e317721d145d9475398760d3c5f246edaa6e0f8c4f8956a89d717940e28007039e302c1fd892910c213e4412882f0c3a302c149c3fb125e214c1498ef909d518761f3938706de05cc065867b019a053cb138196839f17940e286ed0c3a073c4978853124a46ec003819d182e307483d8c1f07f21fbc8f187690eb20d141a78bdb02e60b141f18f8906791bb62f281c5181618740e789252376248c8d78007182e307483d8c1f103e3084bc9949d0ef61bb45ed4729987a0d3c5f346ed858a0f8c0c193bc8d930a4cbc9877b0d922ee45d9907b17751b2692883f918760d14a4e95ed17c918762f281c5000e073c686892f10a62f6ca828b7e89d70a4cbb68bba85272ef49288c3e839f073c2d78c16839f073c1498c168973170c3a942939d3a2d8a0e7c293039e001c60b84b92fe6308225ccc1d1e1e207c5d88c1f07920e0e3a2959a85271dfc2f641cf800e073cb99875f1815073e2f281c5039e001c1498c090ebe209460f8c211e1e2ec4928836f2eaa232439d91af11a50a4e30e8825184107a68d49250839f07a42f6416394e620c2003c1631546179400381c4834f172c24c84f109cd001e0d38293000e073c0b18383156212e455984eb125e214c5a489451542388c55a44eb8b96200475282e5154d12e62e588011236343c4c0814311f2594425c4383834e0a4c2e58007039e14ac0b18801070652b45598aa10e222d2439d88d12c8623e425ccea5154d0a4e0b18aa8839f058c55485cb034e073c5588aab06aa5e2c4fb41cf8bca071400381a702c62aa4349882f10022aac4128ab515661d3cab0871109da13c45508173154e1e841b494870daa33b20d3ca9f02c7001c0e786c902c62fb42e584f916ba))) (q (ReplayFast.packedGroup 6 0x229c62f8b369973001c20181b30d7a20ac41b81b918f211d4598cb31224531e64538b3718f2327627c850119ed31e64538c5f90aa2d4a59bccbf198e32bc6204b3192762cc489d86670d2a18ec87182231f7d2cc61148fbe964f1ebc19f4aff8a621eca579c66f0e912b5e11f80a480db01b40389414958349b471f4a6b8f4e064a4cfc531133d085610a857492f746ec4bd4a3389f213fc6db49dd889e01fa4d2d22727ca0cfa0bfc17f1d55267e3d38a3292f750446014973862e153a489ca351c5e09ca20cc0d50831008601080132d7e244a49dd76122452216892913f043e43ea40bc7f30d9629fa3e7c48b0f3a124a133c7cf04ce088c10e90be8f9f24ec882479d808e5ea23c5d0e30f16089410b91148f17457c10d91028e6f457410b91128ddb4e8c2b946c58df62dea35ec83b000d1a16154823d0772506451a46458852122a31ac0f70372001a0b1c5a502c5187611e905901260114947441981ae36221b0ccc1198a511465c426792763ed20d9c405000d05f678e86ca82c7168c39b83a6805f036406a8c9680530ecc5fb40278e8a2fd200bc0e31c19001e00385e5004e00bca8a9777002e20f42ef83df02c600a200bc825000e00bcbbb80170dda2a8c3ce8bf880530ab411e83bd1dee00a4682402f802e2a8c01380070bca00bc78781c4805f009c156802f047a005c00383bd0bca302c0be87b9107a3a643698ddd29e6574c8e99247078a0f9c8ba8df90bd6248c8d991af17f23d9caaa8b5c83031c54a45860a82fb005c6fc8007004e17942f6892910c218740e240318bc205cc530402f804e08f400383bd0bbe545415683df1dee34140b180298d8a574a013c017000e0ef42f280272eee054c0178801005220f45928f5b0eca34f44cf402f800e009c0a99777002e0ef42f28029107a3d6c3b289dd06de3b8cb9c8d991bf234f4880979907361a4c3bd86850f2a51cc01786a90e1229aa014c007004e17943c581c4804f005c018802710022bcc5928b2107ae0d82013c5e5036600c441e86d30f72001c0be85c323c61d643b48029038a143c9c3819d004e099c3a4866f11fe1a3445085a1016e134a014c017021206cc2f68927109a248c8d785e5006220f4003817d23c61da43ac873b0f720714a6c81810ef6099c0148e1d1bee1f1c33e8cf2830305cc41e91e30eb2170c2bc9487158105f62f281b3006220f43698017000e302c6fc817d0bda248c8d991af175606045fc8a6900525f244d281790ef625cc63d41819bf21b84bc48bf882fb005c6fc80070f9e35845d585e50a36302c8b981c502fa1decbe48e11083238020bec1731e9e411c56b4031802e2a8c00385e5030200c40e286d51202009c4bd81628063005c08481810daa001c67c83bd0bca0714480895b019a274432285671026058c31081e725863c6c018410989f214046f840318daa1294169824b0bda24a443080310e421c6c0be971d014e130c673976f021100c68c890e323263f7434c86bd0062205a0c0caff0bca06cc3dc80070302221431a4aff800e33e400b8df91756179428d80070f9e005c8b981c515ae1b14480895b2d3a4ae4889837503f233a20d9c017000e209457f8b2715e62c9459089bf157e06cc5984a6b94d635c47058f871bae172c0fc8f2095ff001c4179733104a005c57f8b27905e209400b8bf92e662eac4d28bec95ff2c94776899f1a1a2afa175c5c105d52b5e6e98dcf083237322fccad70bf231ea56bc0d701b2317a547c48b008e124a4f8c2a1151e1c8a3bacb2709e22ca23afc5912a591ca65548a9d25122a5a364c1532ca1073e24984910e2a1c849dc8275009a4af200bc5e5038a073c0038173270e17845308017017e08f400383bd02e64e1c2f08a6103ca573a0e7c7750ef61ca40e789f084cf0f8c7c441b38daa05cc9c385e10fae099c2ba85910b4206cc287849309a602dc45041b382e6178413385750b42164468686d52b92179457f87d706de1d7ca6c83bd15ae06cc364947512de3e8c9d784cc8d9305cc065807f0726063c7bf41b382e64e1c1de8b370a12024c0d992c31d5a065a133cd0d0daa57242f28aff0fae4e1c0b9836f0ebe53641de8267089e2cdc284802b03664b0c05b849f1d5a1b249054267a7ca2b5c4b78fa304ce3ec23bac0170e5217940038775038a05cc9758fc9290e15e42988b31004e2b06560883c804f05cc7e494870daa143ca8b84d3004e2cda560d1e30ed21b545608453166e5a7407a843f016e480a59bd387077a032c36c839523ad2cc60b98579290e3f2497586d5270e2bfc598850f2a2e134c01386d8966314c436a93871662180c229843f0db203d405b95e096630dbc1848ac101960e4c71b4aff877a079405f814f1ef52b0636a8193246629cc007870921751ca62f28007002e07140e7890119f2256c3944a3b9f462a62394ca210d8a1914394897b1061288612086c292f7143c1de81e708521a449618f1b09291ca64e885a10b2219143d483090d8a0ef40b181e725863c6c0f385e50e521c6cb8e8a988e53133431c971d15b2437cb9846458d8a05cc64e8fc9290e545c28784d3004f02dc07a40178bca07140b98007270e1784013852b02a64c042ba866f0c8a0f9c53080cb0022003c18488a1002e065c2a8936b05d2332a322c5e5038a009c00386ed0c8a5ddc41e46458bca) (q (ReplayFast.packedGroup 6 0x2bbe1e483cb18c12b9e1e483cd079631aa567d1a927cd2b0e2d983af13912b061d78c129437368450d441d8b622eba20dc41d08363c9a4cec3c91339005e1ea8016957753f41fa4a3d8f0a5e524cec6b9140d234e1e496308e5302b499046fbaf662fda204c3af08111b26a05880a8d0b10bc02a46198b9a1862304c5b31ebd114e2e6860887fb0aec72d426196661ae4573412d963e13c4590401d803a5912021c4a11f95006eb9480291a61001e003804307ba0aa411e801b077220ac0dc83fd133a1b5405b8eb929721c141308367009204b495a90591f622b8c54a8ab6809308f402442618372267411e83dd055252e438480bf016e3d541dc86d504e63ae400f883b08a6496c0f9937d0c0e1d4413044538e0a1c2437b899d017e0aa41dc823d0daa09cc75c801f07ba04b4b08937d08a648341d3848f1e862a921fec0070086007c0dc8837105620ec1ee82a9047a006c1dc8f250d0a0d9c0bc8f1d164e182c75c891304e60e9c096906106624df41fe852b27251a16003804305523c940dc801f07ba08f41dc86c924b65bc470f83a705a2181c307868487fb5cdcbd28ab507fa17a2342c23d0d0a54c2364c00700860aa4792801f07ba08f41dc84b70e0628f451a82730096114a360caa90d7b13c45534453ad16491a135c5df0d821eb413543fd924624949fd91bb19d9010e00d80070e522aec415815303720ff402186c908a62b0c50d854d96622a72229c0070e522aec0a983fd0086572400d81b9056a0dac4158cc52032200429585eb1276248c8d98af115825e543bd818b1f9215e423e854c87fb0dac1ed817911c20b1467381968087006c00381b90e52200435e82b507722aec1b5882b159e054c662938701ee14ac56095c900861b5499d88d314b240dc36c82ff07fa05dc229972718be15e43bd86fb2f2a13b490a40438036001c40086bd10562c340038abb2b92006c0dc8801056a0dac4158acf1582331449d97950086062c049877b1eb12aee00d8007106e06e435e882b10022aec567caf9159e2bbcb814abba0322aea577caf9159e038c5a04abb8bd2248c49291b323762aec5778cc7137e2cfca388b0295df2bd457b947115dd2aee5658abb28e22b3267bcad10dd62b7249dc96f12752b061e98ac099cf01bc01b47298036001c41b81b919ce5e947c6872895e32bc457c4043808a010a676cfdf159933a68d1919c8087010c2a98fd899cf20ac0034ccb95ea038c59e4cc795ea4a2459e4cc595a22b7457189bf156d1ca639485e898a327acae44b31937e2aa257fd08d043e41fa578cb4125122b3a560c3d715e11ca649191b30e5125ee82d81031f81114e7d8807f08a61a52223c21f088d211e0c5818f28da1b6240bcaff0af100be0178d8701ae319a37dd1f30cd24c0a138d0f9043644ea087c3db1e39034606880cf108d006e003810f047a0aa41ee81b904e22674a5c8271000e043c4ce80b7017e3d5415483b9047a1b541398eb9106e20ac35e801b003e06e41ee829b0e121c1492d92b520b201dc0f9937d0c0e1d44b3c826106ce3ec44538c51193a17ac37d892512f633fa130c23d257e0b442bb85a5074d006e00f83dd055208f41dc84b7025a19b440b899d0daa02fc05b827303e6181c00d8049840e09847ce401ba48e483400d82d1257e01241d346c59eaa065a138c007021e0f74154823d07723c94138836702f23c7459386c50c16244a362c10f04e2001c1b38179164e0aa4792823d07720f7400f81b90d7a12dc0968207105620dc38487050e0628f4b9c82731f9a0cc49be86c515824b2c7e48495234e063c2f594a3124624948dd8c3d0516288a362d77b0c3a48cc59886c4966f4b2c5c3468583e61c0c1394271800e043c138801f03723cbcb78868484e3001c08782a907ba08f425b870304e228d2593c209164d244e154823d0772244a51ec3dd047a0ee41d387031d7109ae14d833e84c30b341048a3c839f1d2c64f412581b2312a087c26b09da049400383b90bca10141fe8b37037203dc28781cf0102063c0c5810f04c1073e287871b080610141dc896f0c224994ae481cf1d3605e49be8153032d29e693295c9133705e453c46358fe2266a135c63504d52a0e22686630af11d462c7930484d7049400383b9080a100c1fe882b166e09ac56486d50ea2062c047808b031e1b642999387198209cc0f98a830c06181437f92148ea31b5453f8e5b016e02fc7aa819719721c14348868b14e6064c29887510af215d439a87a70b3e0e9cae4825f04cd1d46932844f0ea25a541334cb99f62499424942618116023c7928cb91982573c13b8005282e0984aa882ed129e06040529799277133061cd81410a112cde59b84f916fd2cde0038837105606e459b410f814e043a65cc08b011e16842998e43114131e636e91e3276609d2442c5df0d81079e29884c68367181c8fa41258366079c65c871b000e20dc41581b9080631e4660812500de2212660c5e50e36146c36a82752e4a221265cc47504d5317e38792910af2198c34a86070c761ecc139827500820e6c9b1833884d706cc89c41e78366002400383b90bca100c1fe8cb909da146c36a882b106e1c6c3848a7303722cdc4b786111d0e079c05f80b71eaa4994ae4826b0af1079e13b839b2b9205e419e8037032e3d849d981e70c8e1d84af097e0966f) (ReplayFast.packedGroup 6 0x4a3487148a99c6a34fc6d98dd91aee37cc3f488e68c370644b5d861a8efb315c76a8d2e84ff434c13f90ce8ed334946778cd11986348c1e491ca8d6302e4aa94037806e0ce233bc1a31c7a36e44798d7c815302a41e086d3056e19dc8f1889b27561454120938b0d625ddc0ea93af0d1656ec335809109251ac6054867711361b4c28a938b00a64e648f14677837e2fcc0db8b6901520adc33b877d1bde20bc5a080a7080e5ddc9dc95d70d624e1c6c48089186a2f843c2950d181e309460d88c71801022604485191ea51ac6aeb80a90cee20bc0db96e92eee30d42ed83cd181e30946168e9b183519de41780a90efa101c0eb80151b3e06dc33b85c117e602a4578873b2bae1da463a8ca7192a31bc2eb86b08ed32f845e695d70bb602a4578873b186a1ac61d587852d6622a4a24467781521df40db80151b3e101c0eb8bf316d22f34aeb8c350756176c5f08c250f0a0afc3a596892891094e3da87490cde13a2119c5c11cb102a65cf81b7106e2fccaeb80a9077e094ca3e87590ed2170c368978104662f8433b8b69186a2edc158841f024508ceaeb83cd075a02a412985c30da25e045b48c351b8a08cc3588bb69b8b575c1e680a9077e094ca3e873b0b861b44bc08c35185a1e0ca0d898b109a57643e540a9905e02a2129c1bf17e6094c60740a981522e7a548d2b72d950326bd880c906922a426c2c0e7294110466618ee51b090e2e1c5841085970b2c0a5942086834aec1a040a9837e02a233bcf1717c102a65e681b71b8a02a4368881f17e619dc61a4ee589ba5f4a33bcc390a2a2da45db82b10bb60d541d88ee52c8a1c4c46786e103ee224c5c2872303b219dc11640a997e602a46074dc5836e37145f94ee5986a251461c44ef981e306c2778c00944b28947024ee3989a28946894ed581c63512209c41319913b26288958a9d5305641aa8b1e9bd307646264dc59daa2da24bcc3f312f20f346ca4d378a22109ca4b4cc989a2134c21a849f005507361f78ec9039a371236bc6d7097127e611a88d329ba59ea4f0d325068523ce1d58cc91d5121164058c948f031e0c9f796208efb3bcc5db881f18721ac64df8c1a84a720bc054c0a91dca0ac41298d371a8e577c771834f103e352c2ed8f070245094e0548ef317c2575c1d695691bd230d2054c82f1dca06dcb7495df103e5bdcaeb8b69186a176c0548bcd0bee30942da8233185a23cc24c8c1a84673d943bd8b851e425432057c9e107e902a6aeb81b716d22e7cb7495df103e5bdc15883550bb627e43f583e1128a2c7c46488cb236646bc9fd8897170a53a4a86823303b2017c3c0877d108a094c12882c10d6e1ac405480af1e4d3b967728bb69e4346a474f4f1d80560d2465e4f17986a55a43c2943f119246bca868ef29def06dc6374ee59dca3bce0db8b689dcb207c7728b9e9ddb19f478b4ee59dca30e2775d0e309564352772ca2518353b8e0db8c569dab30d460d83551c17382c9444d659de635924e9c39b13a53b26b1283551a450b5611a82d49d730f9492988b72b6e206a756c149029e00aa755c089032d3aa6a5b83f5079231920e6c35919a1072e0e581cd10e526ae3a383b31355231e4638b829d4b147c7c2493186b224c274fc35907e53a6e24c8e9a9327176c4c942d59d9a0b544bb4e9d8ba251a25c1c5b5093213bc5c14e9b8b6a23ca4c9c6eb01c6264a74cc5bb0a9d277e1de89de8247176c1e58785069e5014a2480cd1316264415088b310a607dc091831c9d1334044648e8787921552508ca1108a93a061ac970e91e71fac28f88f3283539d61d697b49cd70d4ca5b430da512038c43e830c91cf0f241a382bf11ce50fa50fca1f128939661e088032cde3f32508ca111cb11c7e11e83e10e3d39663358e43a44e0a82720c4950cca1232717c853150d389e2d996d49c3f090c0154e0ba36a50fa704c5cb24f61f523f1c7e32e39380608e83869bf30aac3f883e92ae608f41de8d05284a039c79281d3298a253a00bc4f1002d37de1218d609be30e6c1c683029bdf1fbc7b74de187560764b3d838505c1375e3c184de98ef13c43644c5da7d63174b108c769ba713c45d84dcfa7d62d6a6e6cd6d1c3a202c7034601ac4218026dbc5c90b963962633cc670dd6325a325c64b1b6b0e947b74db1879a0f1c6f04acf959e0e726d5c3ad172d368674489249b370ed47754d8983a62d026c3c4ff124135968d791b32ce23a440ac95da9ac30f849544d5f8b9632626acc0e701d200aa024c0050091355e1d78b6c9aab3b0c5c74d4f98d62d8a696c3ad16a9005600a81131681343e2e6940b1011343627d84f109fe2ca2683c4fb09e22ff267fc4fb09e238aa676c5cb19cf0ed46ed4aed96a251545764cd9815a2d5264dc5cb0b9a326a40cd2272ecd1b3e367881882ab1db40aa964c842b08542b94cc798424a245b7426f84de2ad265ec5c11d0131ae2e587d4825b37e40964a658b6229922c6c7e90b191f562d88ea48c2317743ea4147807a051a201c4030c210bde17b8eac98c305447964c5f88fa3b92014c3ab005113ae1e584ea96830f0474c4b33800e3cfa3e9c7d319791e7e1f0879e80e701cc99347778c861dda186c3ad0619095e1d682569663189c66c4611880a184258fc3cb2b591ab62e686ac961b0f9c73a435f844a0d7a57cd77717892bc61e086d31005)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20041e483af065a2cca195c2d1166620942e483c90fda30fc77c8c1e85a30b44195432d8b9249f2195c82507922bac1fb8ab5119246bc4058aa885a30b441f78d31139a23248d783c9104a0fbc5e88bd3140e18242e6880f0d5613b428086e117861a4c15d872285a3209416842d7ae525ccc93e42d185a20b5c18fd729139a232c44b8c3f174a292460a42d785a20f24b9489cd11a223e416b8875151230fc615928102a61d94a918e2c85af5ca44e688d111f23d6cb9983fb18410b4616b88751df21734b9489cd119246bc9f597930ef60dbc6bd82d10b662f92168c36f079249fc28082d085af0dbc2f081732e52273446491af2f261dec98082d5ae5217341e4973324fe14044e688c9235e5e4c3bd8ef905a3307c5fe89c52b350a162e481dc84ff145405e86d51cbe226a12ac2bf079e5b3418f42398f561e9416f822283f70afc1d888cb03f622acb5942378a321252116c519092508762df8ed883f71fa446488cb10e646ecb2e41ef8a2a5bd2097c6e30dce3c5208cd0e328c2281208ac221207d02c60df80b1022a068c77b4115823202c60db80b11902045470c82b71a760ac45128d6a8163045415882b7016232d46618ee31a4d02c605482b71a6a0454158835312f223248d780b11ce6364c4058e5c816304541a982b101520adc69a8979119246bc6a58353022a5bdc3f482b101520adc69a8979119e224c46588971192227c8d7812f0a2a129407e81d9016208d4b0782d7014e1aac35786b5140a07bc0fd8845195107ee0cc88b92d9a27941618507120a24220f7c1fb050a193411640b186a60454b7b82b101520adc69a8979119623248d7812f0a2a129407e8a531b2a3194a8694670caa02c43558a91235e519c1a982b1025e14542089690816346ec455889706a60b5c6f082550ff208e411b803506f2216c0584115825e045466882d1022a046615880a918e904565c282b1025e145415b80a905a2087469d8d6b1c2e32040ec83b1046a1fa40cc83d50e2e2a4487188250e3a1c2cb128e1502321d1c1f28885117e0d0415e827f03de20548758e05022a2254071904b0686499482241ef87ca1fc44d7881b0f560cb473f81ef0ee6265c111860507864ac419542d18a2a0adc70081291c361c5c38e833715223e8c412832e843b0d4c05482b71a6a0ac409785150e2e2a4410e8d491b260764a1f88cb119a225c426960f014e43ac412870b023239bc4d783e510361dec3d594130446399a10ec12f0a2a0adc38b8a9106a6209438e870b02322e7c44283e5025e145415b8a9106a602a469a81d9068209fc10e83c9287e2b7c46588cd112e2134b0780a721d6134440d89af25ae1dec3d5832d044639946e187c9218a08847d7422389a2495c2198edc82331c7441282b1025e145415b80fd06e204647d1946b0ef90466385871d0562145415b81192aba231a10ec2b1176d083e6bb81ef9f5e43cc11090c4825f06dc38e812905620ae415b80a9025e07bc6928cb519a234246268cc313861fa41d9945503320b520f7c1ef044608947f041ef9a460d4c6e38d331b7232546a8412f8e42083c09782b7056202a415c88f3043a1e34b7b8d3507e623248d787e314e209fc95b81ef03da4f5430386030c0a00440098e83049220f416880a9001e27ac24a845b19ba16e2168c3ed05a21da23f1c1d91a9509fe1588fa324ca03f48698fa721c609fc86787170e16410c02e90d7022a13647fe8eeb145d083e094871d057204bc6d8820e8f1b34ec0ec8d22841f0ac43f1926505720adc054820f041a180c007872109261e344544db186d236c2691cd3b1a4637f26d8c0a910791f8e3f180a9057204bc1b4883c8fc71c5c15882b9056e04bc05487e30e4207b49ef92e9256e0d144798eb506ea39346fe8db115be39123f1c0a9056e0ae41588345043a1f8c1b84d4b9a5e555c6a54db38026003c0c24255a8ae09546a8421d9a4a32d46778d090812330a097c129025e1c7438b8e1b05620ae415b8e011b8a0cdc054821d1b6604f419b83eb033a1fc40548fa303de07b4302801104921da61e183a6843b087441287689b8b04bc0c68e009b67349465a86b91a1135de6bb821b044e3eea6bbd11f04323f9a097c1bf025d08766bb821d043e08a47dc421da23a08747f24d9f9b3e36cc11182251fc936ce7e9822722d5367e86a90ef04523eb2097c127025d1df67d1904324ca09fc0ec877c9aef45ac7e98221221134febdf8fdc990f014421e46779fc6466411091188b7338d469f8d771c425f0c6f9412f8e3a04bc33b82b1056e02a46cf92b703de07b495d8603001e20943b48db3015258949a8848f19ba38d46438e331c4237cc2dc8cf49b3f04a46cf4db39b52073447948c7a09e1df40ec90d7118e42f26cfc677104a0ac405482b70ed23e8c93280fd023a410c3be8c752c4a076413fc27f21c5348e6b58e17192b08d47664769996a1da468448f39b8e34cc6dc8d51081236a233bc71d0ced231e14084108cef1c2c094812f192a0ac415b871701522094442818d068a31d433b8b9f0ed2231c95b8374918f07644799265269e231c24987b11c611da669286b90ed123ce0ec88f3218612ac7fc900304423e3a637cc571bd231ba454cc87033222a264ac82506e119de64586771bf931d66e38dbd1aa236a44f28c6e91e7438c0ec8bcc918f) (ReplayFast.packedGroup 6 0x23c6696927c91872b1c7b18ca090bb16bc5b2483f8da259bc40f8c7d190a16bc41f881f190a1bac63d48338b6630c2365ca39183d14f62d985af193d12ce5f689bf17f110764228c30845b0a145ae40e5974e02ae055828501ca10741168b57037e16cc54e8bbd195e2ec220ec0e5104e02aa116c8331775056ea438fc90af2134c22686ca81cb08b40ad80e486e7053c0cb422d850a2d5a0dec69304590396055882f177502ae5dc81bd037e0a1405581bd16ae107425983b7166616cc8328923236654bc49291bb153a2ea4bed873b0ff60dcc07244b39666001c1b585b320ca249448685cf076e1fdc5d988f3135e3a941b982c502860964b7e89ca883b0a1405581bd171a2d5c20e8b570b9e16cc54e85e9076e16cc4918925236646ecbdc873b2fb62ea4b1f8bb0883b2e342e783b511e1008e295938702a60ef428a93ab11361b542df921b267608fc0f2841300463d5475542778b664b9a0dec28501562d5c0adc5b3037a2eaa055c0ab106e2eea072d397176102ae142827716ae2eec4ad841d1b1e02ac2d885af1afe0fb46c640ab94ae0f2c2e781990bd2461412c892500be056c0ae88f7121a357440f85f71b2e36343f595032846147c3c787890d2e025c34d84e10dde25444ac88c310823c5442e841b01ca14f427f80ab0c5612ca20ec9c5083a0fb44e149c592b60f2c40f8bb5063e2ef24d7c9af1769256e6b68d6912b6248c8328a890b62359c1f68d6292b746bcbe5881f1ae109de1428b5717762ee440f82eb0b9e2eac4e185e91246249447b895b138a27545de82b70da60bac1df938717662ea41b189d3275609dc8d68baf014e074c9dc8bb101122e0c5d649d587960bac4e185cf0bd224bc429963117192716a4e8bbc92b7270c003895a938716bc5d9495b8b9e256c2f449af976633845d4499da4f63b0a4adc92f10a6256a4cbd40b2f9525e61d685af25cd256e7618b8c908b16cc0de4285908a0a140dc8baa91e72ee4478cddb1765183e3079684908b211414288c783722f0245fc7210e3a1e2a0fed0e3232645748c7908b0c9a07f244ac44523052226444850109f236ba422c1b7108921464dc93712a9921160dc8285108a21440ee8825117e207c5fa85c915462fb45ea8bf716f213e406c87870b66225490448bf858a0d8c0b889bb29f657041c34851904a06e448080cd02e64e1c00385e30fe2067440f969d115e1054826812d15462fdc5c9885117d522be5fb8bed17262fd46768bee908b06dc42248a997da13d45f44895915e227c1a88a6d148e2802422c2851089216e80a90ae908b06e45518bf9108a2fac47e8bec908b21145fc85cd17ea2a8c42d800717e258844c788f9112a0fb45f78bed09f249e244acbf517f22fc43c18a3117ed216e5fc881b154521164178bf915462fdc40d8007065e2fc45ea93eb131e23e442289d517d521161978bd527d62634427879117da1bac27c80d909be33ec5f788f117d1206e5c9940917d91fe66248bee8fdb1e0c5f147e3835e4a123e4cc1d27d22f6a3c6c5cb09ea179a3c0c5a72ad91df68dd8c48850b06dc142414d817a1b54bb5889a827f4a140a6813f26751ca660497c317311c96b9c97290792304c60f869f89e21a7a208cc1f1dae2e8a1bcc3eb2ad622143d6818321d23e42168c34d17150a161428ba705a20a1454e42d1850a0b441bc841116662ee440f977717622ef45d984f91bad10465dc881f171a2ec45de84f9149e252c5d485af0bee2eca1bcc28505a22ee45dd8bb11cf224bc429894716e50a161428a9f06f20a145e38ef9103e2f4a1bcc285153e0a141f78379166634c44e688d111f21044357c5b317a110461fd8bc686f317241e487ed17a10a1614282d108220f241bc85cb1551141e1e483790b9a3f42208c3ef000e07742e488010bd224bc42997d515610de6400927d075a2a6a18fc7832a050a161428b33063e0b441e4881f06f2141c5648ee70821141ebc685ed06b2248c8d7941b1715104627c8c210f020d645bf4379983a3be461e4285863e0b442838285082217dc564978d0bda0d3c4948bdb17b22e444308728850b0f241f797571c7e16e41bc927f05d60a122dcc5b11821141e18f83ed0823207c28385af0822305a283c3c909d249f41d68b991df22e92274c5cd0b963082208cef918550fb61df876b28f90de6bab836d139a234447c83fb18390db62d78c2686832d34574899d16690c7e168831f15660f241a0836d16650d0655983af10020fbc1e483f71cf6281c46488cb11a21cec47d91bb11f22ac43e0838320ca07740b98341070e33e44ad80cd1556054c0b9852b09d24cec2a88443263209849a081a705762c3c56d436d8b920ebc400927c86833f1457681530a564cec59c431f87920b4418f8b330b921fb461d8c1f09f25e341ac8b88863f0f24168972907ee234447c83410b6639e460e8383182e0fbc1e4972907ee234447c83410b6639e460e906503ba05cc3e08e7b0e76054c29584e90aa24cec9a09319063e29e415d9601161e0d1465984091a050d064028c1e865730fc73c8c2085a320bc168832b174d0cbe1de836f033a0f8c1628d7b1c6e56d41b6432b953a20945dd8bbd06de0f342e685b32b36281cbb686090e7618ac464850109f246bc40797930d321dec32a87250dde44044a88a4d1e290b4619582d11566)) (q (ReplayFast.packedGroup 6 0x1b5c3688759083e1b1c0c9846b05d20bd41d3828d052a2b64391866305252b66276871b12772c3c484446b8da20f9c06580ef01da3ab49c3803102e611ac0cb80412cc9219e3918667127511ae36b83bf28fa1d6420f83e7019603bc0768ead02e61c84433953f08d60a7a484c5ed117324bc429879e90cf1c841df947d0eb21b5c20f86c703260f9c06580ef01da3ab40b981970af2598c1cd92308f3f2ddc5bc8b7117160f4cb18449b8ac22dfa03fc18f00fe3ab20b0c13500b20584433886c88d70e6cb31819686cb107c16283650f3e11ac16f88e32531025e0cc85e9124646cc49283d92846540ca74967111721a6432a87890ab6242434b84e1012e126a563c6f90b7e177c93587a30f520b7ca9d88310eda10cc9084ac58e8a2f8a55cd34129f101fe105807e816b090c073849f016a0292548cc312a5e2f92115d20d0455295e338857892b30fa440987a314ad1b5e30186050dad02ee2cd858f0176256253cc2c51ac2001418045938b7e5f842c984cd0a5a0b7a538c5cd1b6d1f8e3f1867a94db4d0c7d84a6388d2461a4bdc97b227129662c8942e94af238ca984a5387360e345244a4d87360e34b3a4a49aeba568a523ce1f248d28e65598a3189f2307a517c3b70e0a4fb4150839b048a199cbae81928213042458e4a25acea05545314a0795aa4fac57141d587ce067445181d5060527662f28c9d13b1280ebdd8c3a93b3437c56c49d58536509cabb49d38b9a34624e5ce971d261a5a23fca8308fe205e40b8574938b0aac11e83bd298925660988047099d1aee03d8850884b18b434c84250d75230e29596688f77181c30187ba8e4b02f47854023804a008c41b81bf10e90c363928b6e804b008c01281bf06191b3e5c8949d17410c3614280e50d9e06fc186472596aa2db45b58b651b362d6a186c007106e2a5c5aa946f16d9009601181bf004903ee60a8c11293a2f62012c0e501f6008c4158007106e1c94ae285cf061a55fc8d9887d1246263c195880b2a1a1f243bd80248e4b20ec41b80070e491e5610f92ec8e4b5ccc2e797a70d932acc5558a9b19ce2ac2186c54d156903ee01180e5050a03ea16bc50113b103ee16b81bf104e03ec54b42d7837e2d8441586c9106e14f40038c9b061a0b5c2f483b5124a376c8dd88c32f7214ac0a98a028d9320dc5b646b18b9a13d436445079bb62d92186cacb195a3be464b42d79572315477c8c5a81f72d8c77c8b6e804703ec072828500460b5c5b342d585aa30c216bc5b1002e3062011c0fb0046303207dc02301ca0a1407d850705ae16c41b786b1002e0c3400382b713d631445bf95b317b50c36417830c8d9f16c400b8d7315511ac6412869f96de29945b1450785ae2d742d8822c85af2d844128241981226fc60a415b86de1d946cc81530d26024428c8a75220215c424940fb81f6056c07282d704811076be1872485af16c400b85cf0bd224bc4298b7f128e3072120c0fb01ca008c16b824086ef46cc9448c0884830394b9c824085af0bac605824187aa52ec0718c0882b7008c0ad82eb1bfe03ec5f580e5045b005c5f6415b8046039407d8dfb06ed03ee14280e5004608b40ad80fb191e09041d783c90d3e2d8a120c023050a2d820adcb6d01f7207c1758c890792326c2f48923125e46bc4298b6f2846202c63389471895008e0ad802301ca0a1412080fb08390b5661787c1186503ee0ee851507da0efca3e881f0da20b5c9d580bd056e09d416a823f18f20bd4048813101f6065a16bc95b12b109065f8815b84820b5c12d882f004603949c38f5b02b60c36412972913d60c344f28c21173208d446988c913fa2f6a186cc1f137e28246a6424185ae039401188250965056e1de8b330daa4eac05e82b70d621b3c2848515048205dc16a879502b50b5e16b802301ca1794283830d107926be07180d5167d0c36072802305ae141c2ef938719f20c341de8b330daa4eac05e82b714421ac436785090a2a20c40bb951726020b52186c9af033216142d98c1f17ca0c345d149afae524b9a283c81f07da141c4adc5af185626fc60b4507903e5e9c8c280cd0a0e14544ac80bd056e0b54048813092b3173c2f4892f10a6234c8c288f381c62e62283c0070a0d20fe1d692e685af008c072883f0ef20f541f688f30b5e0b5a4a8c9bf1c3923ce70189bf1c2120fe01180e5103e1b163ec837787aa0b5ea5d80e317d907961ca838927562cca011c0e5050a008c0f28c7f105e328c92888c9235e324c40588251949079614280e500463d6c14280e503ca008a16ac14d1665079614280e516ba20bc0f28515104a4e1c1b7837705aa0b5a1bbc8c9235e0ddc4058b6286ef23248d98cc685af234c5aa42d5877a1b549d580bd056e1b3c0a68a590a1209043ca951683cb001c62c88c9104a46bc5b7880b06de0b54562402396ce0b5c2958b5d03ca054c99d873b06ee008c599437786ee14f62d98b6c86ef0f2473d8d5f11e10b5e0f28b5d06ee14549c3853d05ae0ef436a93ab113602f415b86cf029a4e2c11f82412492545c3bd88310d0e2dba16bc3c905ae14f41e485cb192232641c191a686ef001c62c88cb11a246ec47c8fa9100a0dda0f2c83f0da259bc42e83bf28fa1b44b37881f11e6145464d890d2756226c0a6823f05fa079417a80910d8924361e488f091e70f240038b6f0b9a) (q (ReplayFast.packedGroup 6 0x524040818f2cda0e343bc87bd2be257140ee8a712e6606c41829341008a4f3c9e697252abe188422f84ed0e421c242f58b0d0546143c49189250266050406691af121e46ec28e96f90ac6019c0af8871128222ec0fe8a8d15da2ce20fec8092f26195c1ae867f22c106c602b801303721de43e889ba8293004c4dd82c506c605c496a904100ae06e41f3819d099a57c43cb95c52686065c0a4814f1d5a298433d82430b36167417b80a50362031cb9987d706ca184ca928649098607f42e1973083fb2a9423a8be9180e252c5ca41b185f609ea03fc17306e600c2009c4cd06de004c149807f04ce01fc00984cd052657141b780c700ae06e41f381fd0292053c0c3867b14c20ba42cd95af014a3ab40d8871d0e0a3c420d8c2e90bca29c41f387e50f761104176851b03625e7421597390bd65f9445c42ed892a1244390870908a254c20fec36f07ce5c840cb8df12c821c2c38e8ecf054d06c61f38457241a115433580ef054d01fe266836f00fe063c3b193cd0aa657144f780130f3a062c0dc8057052607743aa87bd2e720f9c0ce87d10fba107c0d8845f011e022c17680ed129e0ea417781fd143604b41e6832c85df1c84240832485db491c1538721241a1f3a0d8ca7103ba179428d8fff0f621094b9c85eb03fa22e47698225231d01fe26687550ec6004c1498a7103720dbc02b973907ce06743ee81b10292053c0c382fb05de0bf433d8a61114616740c983a704863ab403f820b08a23e8c45c97010bd506c626687630eaa179402b81b9083e1f7400995c505261cec2e2836f0f7a5ce41f3819d2e42065c4f781b10a6e0bb42a99641054e1c8490687cf08725e7426781fc85db0f9c0ce82f905da07c445193ac85270dbc02b9739018e06e41f3817301960a4c01880cd029e5c840ea8047008a020439d87d10fba15e49ad920d298211fc267ca1b025a5decbaa8a5a88ff179428d878b08d72a341ba8ada88575dec3ba41b582a6571a009c4cd00260a4c1b781b504cf063c182804505d106d60da8057099a5714b998013052629c40dc836f0bd222e41748267241a0584bf286fd0b850ba60f893830f761f920dac4cd00260dbc0a78a4d2c760c149a083e7032e5c84b2087210e2e1342009c1b900ae13341b787652e66133c53880130ec607c43aa83e70bd222e4215818b031e154c0da841f012651d4a4241b58372015c1b787630eaa1d9439d81dd14e25ccc2f488b90856022c22f81f10aa627bc49291bb124646bc3de83e7033a1f443ee846b083e07f40da80ed129e0ea43fd8a3116a24fac58c41b587ce584c0da82a70e2e48343a8823b082e0ba423f8b3a885707c4133920d0fba10ac20f81612f3e471cbe097e5051e11d411d8b2888571f7436d4013829e003c0098011099a133c0dc836f085606bcb9088a1008e010422b81dd0fa211ac2688717064910ae0a784cd06de0f9c215818b008e011402081b50aa6163c2cd87192c2510ae26684cf06de053c0cb81b900ae29c43b297330bd210ac9e9892f10a607743aa87630e760f9c3ee841f0d8e0134025979d0aa62a94b20879f08ea1c84bf246c7924646bc36387210e2e134420b934105d222e4bf2847504762cea363d60d2f3e281a215c00f0a1e10aa267c36f07ce05cc0658031029e07540cb89d129e2011c2c885a12bc21c542674031a70e00c2346c5b3187519de0a7819703aa43041824599884e593c94585992f42525c0c5808f14c1170e23a88b0899b015c0dc877889735774461803083ab023c0cb40578fde0efc02b82c502e20d8c820953725aa090c1048ead03a9015e417805685270dbc2f08173270e29840a796870609015e0dc805703ba0a4c2668a1b025a17245648801293612e2266c29300ae06e40ee85ed11721334b3787170e2a44e22aec3f917d113364978853124646bc60584cd27d62f544a3894b1a71133661e894717f112e69f589b1162d0a4e0dc805703ba0efca3e85c307da1b4439d829309da12e42d7851f05d2105c26884cd2f42125c24f80c10082105c27681dd0b92272ca4b846f08ea2a9225cc47f10022d0c589949d168d11fe27c8c1685d316bc544851f26990a4e0dc80570da20efca3e87590dae107c36384b90f6a07741f38909052606340ca82f508d63f748cb90af21c60ba4113855d036a463c8c187e10ea10a4e149818b031e598c176846b232e42bc871855d0e6e4d0c8c1446b8a1e1c845088324852705848ae88671fba1c74b8f41618e421c6cbcf405783720bac1498c0b00ae0d140ca8161143604b41e685cd13920eb4367421395922a620b0c21305a64e1c018802d07ce032c07780ed1d5a05cc2ab81a302c10ba61df87ef07ce067417482f5074e0a3414a8a7682c3422c85781611fb9015e149821307ce032c07780ed1d5a4e1c01881730372065c450804500ae1096686977b154d015e871890922ba1cdc112828f00ae44ea109c2eb1816031c9c38031005a0f9c06580ef01da3ab40b985e1077e1fdc0dc85e509da146c23f88a1032e24ec2358721100616447e4868d042611e4384871513a619dc899901122861314256842490071c544014221a1fe3f1c110914893a71c848a2446b88d62a6249dc4ed077e1fbc0dc83e7033a0ba417a83a7051a0a5449d446b917217ac1fd89d285270f9c0658173077e1fbc0dc819d28fa) (ReplayFast.packedGroup 6 0x3f409942938026179441381c484f72e946578b9884cf5fbc6578bf8808b03f402242218f423d92022c02700262db441d8b5d12c220945b74027808a009a084c5cb16c500c62d98ba2804f00c40848013004e2a5c5518ab302a60dac40085cf0bd224948dd827b153501fe2e786c88063009c0a981090062004c03f83b706d6598c162822104ce2f941e8828da72e307a133c5cf02a60dac2d985e9124a46ec133827b83e25ee2133c5b302a60edc1b59663058a0e6c1ee8b9107a252ec066827a8443004c29e8031004e054c084807f076e0dacb3182c516d62d6ca4e882b16dd01fe0a980810fb22d742e78bf70bd2249449491bb11de2e4c1da8d872f721ff45f58b7917ea1cec355952329e22fa4b33867d0a0211da013c2210b9e042401897330bd2248c8d991af004e30ec5fb836b00fe0f7413382c519f24f6461f4267ae6620ac501407f90ea5f2c61f87f115220dac1db82c500fe598a013c2210b9e5ccc2f4892523760424018802704ce0dac1db966d07360c2cb9983d1297603341ee827b855e584a133c3dd06d60edc2e797330bd224948dd892304ce5ee439d827b058a2a04180800500fd09ee5628bdc84cf2e4416293d92cc62e943f8807e804f2e4cbdc802717dd0886018810900262d741db836b04420b14b36422190560c320fed7b916a904261f7810883e31cecae3418599b2570c6294155ae522c7a018c03106d604220a7c3d102ba21e42c0825880b748348e08667092500c60188045802600ce2f28837038900c608483dd00661794009923d02660abc0aa803102a6053c0c3805b04423ec44b7870503fa0a84b1b8f830089016e09987b510ea06149068324808b0abc1ee8ead23fa090c17b84030e0a5862018c2af247a0f740cb805b02ee4e1c01895c70eda1d6c20f80452c82291c1508a2f048a230c906909904cd01161ee96f101e64c3c0f8824314aa585c2014031808a3ec438280312b560a82110d20d0af258dca9f86072b4907f614f839b14a658ac391412ba1c6493c0958cb683d7483452b91c082ab00cc09988a716ee2e2ca4e8b8680b736cc9878393058e0552022c04523820e6c37b80308067042416285e5002648f415781eb02a6061c03f895f25aa168c2ce83a50fe60e8c3fa800904123da42ba8a79032600cc31e87d3092a3bf428780c700b507ae162904107c2004c69e85fb032e58bc98793411e4a05e4b7888a303d61d6c79d8a2483d75c4490c81fd2f3e07aa0fec71b091a1a520f5d79d09222dea03fc2c5208201fc75641859f624e0cba641559b66061498795fd00f24c92099c82b0213179400981c4808b4c3c022830280af015c5c3407f834237da022d711001e4702018d5310546180cb8896f119c9004e0db8013104a004c03f81b90bca575440f81b90026052403f8f1b032a020406680ed1d5a04240b98379006207543d48041008e01149f289d12c2219dc2a986790fa6483c31e95e12c0a04cc45f812d1a1a5dec59a83592e0904ce2f2851b02650426009807f1e3603b475680cd0292065404081091b1627549e683050aa61cb490787b72bba57dc33d88a10e2e1c840208047212e04cc21288be826727642354109837207742e4801300fe3c6c0768ead0bca05241f381950fe20674162817125aa04cc3d287ab052a0a6c14783a9021257743f188a1008a055431486950d865ce428d87230d5606c42128484836327647788b88821307742e4877b2e660424b9283050e7617a44928927237621343fd8b89180a30ec0a0c67d0f8d0426b9982c50b92033404788a125b6050408483050e764d243e9863d0c86578439184ed0bd624940d8892882135ccc2e48081279e5cfc39184ed095e1b2203fc013103e004c03f956500fe004c0a481fd07ce03b407795791d5a0424aee867b03d6088425c852b018e1a144e842218bc6362c4dc821326521f6c9778f1284275c7484c85e513b22decbce9731086a146a0f5c2f51d69042607780ed1d5a01fc009814903fa1fc408480310f461ea40f582130fa61c74a7c96048427004c3f8807f021200c40dc81490f461ea40f580ef01da3ab4abc80cd03fa084c919971d13b22decbce82210e425cc2110c7a92c0a256432194f8842705243d487a30df20d14a5380c700aa10c4418895911c61c5c39086a90926125c221971d042608841fc88ae8443232447d849a83d70f9c0ce82f105ce07ac4954109802603bc0768ead00fe05240fe8d8b241e04243ed871b0e3a525c55c96048213004c0a481fd1b16483c03f89b901de03b47569579021253e4b02872109260884b98971d13b10886b8e8b7a821306e4009814903fa362c90781dd0b9201fc4dc80ef01da3ab4abc83450ef60f9c0ce8a4326820a34bce849116f609ec0848221165e2cb44b58b2a844313e411084c51c4909eeb9985eb125e214c2ae42678dbe3cd203fc01304ce0e1c0c381b900fe07740a481fd2ca6178c1f3833704f60e6c1c685531be24c3cb7e93410e762894994866f2f3a1244bbf8be91d4e301213dc6f9054d099e07680ef1d5a5c820fec2c502e20d8c82083872e4203b475641b1a37621840d887fb171106c62e481b118221b24925810a836322bc1ac978c8293178c1ef4133858a297202bcb77069e2de2009c013058a0b4c1b1817125aa08244dd877b0616015c0dc83e70346)))) (q (q (ReplayFast.packedGroup 6 0x2f1a091d3cd060904861688be6812f238c3544045875a3a7a018c7910fd9004e04b804500620b4c0098285015720bc29e409785a602ac04b80450026008c2e4828505d1045e34989f4815720ec0184097808a0b4c08b4045808a00c404b95c52e65025e090809702460b4c00980ab07aa00c401185c9297609642f480e302b205744978ce310a6234c6e841218242025e091804505a6004c0558023027e17242f48925125e46ec42988d317ee2fe437d87e9076a031435a8096827f00c4009813f07b60b1416980ab06de008c2e497a70bd2248c9ec81bf156904fe169801301560f5401197a704b205740df8aa08243209c0184045905e00c609f82d300260a1402280310a7a008c0559065125e214c4698b5d05a6004c0118285008a00c429e9065124a46ec0908153029e2a0439d81fd16d9053e0df82d30026008c0558285008a00c429e90651246227c09f823516b62a5c5a98b6301b22802022c0450b62048401882d300260a141f68b60808b04fc16980310026008c2e48285015617a44978853008a0b1a09fc2d30062045e009828516a901161698013050a00c409085f7004617242f48923235e31740f84031827e16cc022811705a6004c05587d90062234c46491b32512307a09fc2d30026008c2e485e9125e214c05583d52976038c02281171732234c362404585a6045c00980ab008a06fc2d983d5051a2002022c1bf05a6004c01185c90bd224948dd80ab07aa52ec07197a7076e048408b80452fb61cec54d97b9167d045e0da82d3024204fcb3786ab0bee1dac1df801301560f540cc81530046155c2c28117029e08d446983ad13f2232443981d72c11053e5c8814f174106d61698121027e17dc00980ab07aa008c2e485e904b224bc0ae8853036a234c5ea41b5824217dc5c8413f86d604843b581b482430b4c00982850046172409f812104f72d945b58b5519ce2db2090c13f2e6604841698013015604fc01185c90bd2249449791bb10a609ec61d884517e909ee13d88d3115d09ee5d18b9b20f62e4a090c1bf05a604fcb998120827f0b4c00980230b920a14055813f04f621744868b5c85d302ac2f482e7925e214c163c8d316b909ee169801300460a1409f80ab16ca2dac5448923235e58840f8c82316dd04fe1698013015620dc09f85af0c6e2e6c46988c9236605569448c16827f0b4c0098023106e02ac1ea85c9297617a4071892f10a6048c4698bec82470b4c00980ab07aa23cca5d408d811a09640ae8be3063e2f9a090c01301560f54a5d97a701c62aa2046c5810b5e0db443c8bdc808b0f5412c97a70b2d009e2d4878080270114ae2808d008a054c0098121004e2d545b583ad024614f45b687c116de2d8c2e58a6f16c216fc563851516ce4194492892f2376214c3fd87fd073a1cec3558b5b058a0d8c820813e82472dac2fb8b5b159e207c5b74121811a004c01381bf16b9023602295c5008a09ec0a9808d079604841b181230b6607c4acd412386c617dc1588c3b17120d6489241218246048414a88450119048613d8045011a0484091852b108a0eb42e78c3b17ca1d4c5678155187e138c0ac86f90bbe03342ba920d05e50a5661d8be5029e30c2091c08d02420eb413d82b1008a173c0a983bf0ed659bc38183cb2b8e15441a29341296e53e418388c9072646cc79b4121811a0f2c13d82b1008a173c0a98ba102422e8c50787c123662e940d583e90df2033417982a307360e34122812317220d8c1048a25261d048e022827b056202345d0812117461f045d28b992e52173c50791b3234a054c1ce815d11a22e7447c8ac705cd0486b3785f7103e1c0c5c8812317490236022827b037e048416285f706c6410404687d917262fdc5f883b520ca24948dd94550ff61ff45f5873b0d5616fc28a813f827e104a090c27b056201140df85cf02a62e4c08b82eb0fb22fdc2f48923124a35948dd8bf928aa2b1c5f5411797ea2f540a78bf0811b4e1c0a982c506c60f8482081791eca2c9cae381970f4e1db4090808d0252045c471819300560a8c35280a484f70114ae28026808b004c14a8b55008a20bc13d429b87b20c7a13dc5cf052a2e6c4fb892f10a62e8413d8b93128e2dc214ac04500260a5442e8013106e2d7440f829385262dba14ac045105e0a541e583ad008a0a6c613881f18562b3c5ee82c506c60f849ec8b8111923a7a14dc979052b011441788370c6e207c5fc8bf507b2540ca4e82590ef62f540ac895e84f706fc0134045802609ec5aa827b008a5ccc14a829b15362e940df82b117265ca43e08ba106de0b1c75842e78faa2e5a163c9231fea0a2c5c8429b852a173c13d882b17362e4cb948ddb104a2e8214acba304f70114009827b16da2d9454b81bf16ba0a544b08b6e852b2db41da8b630b96376c4128b6a852717341e688f084f70114b9985cf0bd224948dd827b0fd20ed4bdc87fd28aa1cec3158293037e0a541b792e70562173c2f48923235e46cc4128bf907b2540cb3880971d221dec0ac8bf10af244049134295876a173c14a8bf51bb62fba14ac3b525cd0a4eb9985cf008a09ec1da86c910764b9c551427b956606fc41f8bf684cf489c3564133aa1a59c4748877b1031011609980452e6603f4013827b01fa0a4a099c0450b9e5ccc2f4892f10a603f40138ec3026620ec1338bec8267) (q (ReplayFast.packedGroup 6 0xbbc09642a58bc205cc980819d0a5615d42e087ef264619bc4e880770142128c1a48615197a1ecc165802a8197032c29585e102e615d42df89d100ee03d4213850f2b25094e0b9960b078a5e52065c52b0bc205cc2ba83e70196274403b80ed05a1057e0dc81b700c600040ee8119076e057c1d281a38bc205cc980852b0aea06743f785c12646068cab582cb13a201dc0508f1c834717840b99301033a14ac2ba85c10fde4c8c33780c704a61ecc2a7854b0c0e18540a8814b087a08042518a6108f202841fe415f80c60edc41783a480c706e408c81b70002057c2df801303ba17840b9852b0aea4c040d1956b0596274403b84272c9e590c10e80630d3a4b6424f96b48347046400081b703ba17840b993010a56057c2f282532c862744b05838928fa20f20afcf41028316fc0ce85e102e614ac2ba9301054a1fd424e932281a728cc0698da31b4a4f846d640d3929618242d88dba8003034c0008ac9036e034c36080018002034c5cb8ba50b6206e40098b8f141a2e4a000c1b9000104beb9c85c91826103c608400185da06dc06980c70b92046429c81a3002605041bc82fb0fd60fb4185817105fa2fac4e78bf50b6202b44ba8783063e248c49289291a1e0e0447b886117da126425a891d0dc61b9c47a86b70a4a149c097891910da237c18184230002057c7fb430389fa2de217ed7cd0b72252a17dc30317f10bb60dc80d30b920bb4417973905e2361c60a894b17d50bc65fb894b187d0bb60db82fb156905065e28bc11e0a2f4a069c0d3077e2e940a084f9173105060098b8f06ba5f345d0882f0c122e8a069c1b9077e004c06984f9178e050427c8bed2f9a307408c882f076213e428084ed036e0f34b1888cb237628e42d98c4917f905061df82f101a7172400983d105da0fa406985b3081e252c5fa40d387d204640db83bf00260f4417685c903460fb418582fd17ee273c5fa86d10f0617b471d8923124e2fa48d788fb121e213448f8bed088a159437186e70abe162c2938a4b01a6057c5bc93390e7e05021f6c3ed2ebe0ba21f6d7cd058e2f8a1f4c119036e0efc00983d105da0ec42e483e90b66252c2f58925125246ec43087fd2f721aac39d8e3b18c22fa45bc81ed291a076433a80a714090fa641782fd17ed0bb65fc83030b9220bc61f85b305da17aa1e8cbd317820f34b18928111922f448d7882f13622f3a1dfc1b715360efc1e883b7037206dc2ab811900262a8c1bc82c7154205c416582ef09da22c43ae818f0b310f460db8013153d0efe1db81b905f7004c0db85c9100217ac4978853077e0bec55143bf9002252c57e43b7836e2ad21d4c8010b922a7c558840f15650e965d28c21182a4f8461f4379956a2a7c55197cd15610dae18f8b3c86cb5f3460e4303afa230f217ec3cd2fb10b461a4964e84d73044a2a8ba082c702443ae413f80262b945818b0108162c2208cc11905fa04fc08c82d102c62e6c1428c271766234c46591bb28e20c0a0b1c13f023206dc5cd8aab1766305c46988d111f20fec4179732827f046417e81b705a204640b18013120204fc1b28173179209ac60b84f92f190d960098801160a2d0c40f8863168a4a8c3888b1282c7046416881b700263d040b18bc9184e3a8c181c81f1851058e41282d0827f06e440e83c306d5046618181b9002604fc5e08b93036e2a8c1688901019a16bc5f685cb09f2523c0568118827f06dc18182d112020334009813f050a0d940b183790b5e0dcc1fd8bb1183a3b1460f4379903e0b421b9c3ab125e214c1fc89cd06aa2ee20b1c1b907d620743cc89bd07864bac14c879b02c50d96142801315362a741e488d31192227c96f86e1137a5534442902b15621dec0fe8e7c827f06dc16885af060606e4480817306ca04fc009881f07860dac13583f9119623448dd88f9288a0fec60f436b87d61e6c9a987990532058c975426b868a09ac0fe413f80262e3c5e3813f075a172c1fd927f125e0f1c4298bbf07f20d1413543659552172c40f8f570d910d760dc8b92865b28ac5d1411982322faa181c30305a206dc0dc8013118e0774544892523765114186c81f17ed0c0e0db83ef03ba2a244978853124a46ec181944516920b444da83f906aa2e1c3cd881d17c90c0e0db83ef03ba2a24497885305a2004c5c79631078e2efc3cd8bcf0603251c5ba42f79ade1582168c2d105ee0bf60dc8bee85ef0b4461581b715562e6c1e6963111a223e44028c1685a30bdc16881b705fa06e45fc881b17550bf60dc8aa285df2ad454d8aa91dae2a72168c5af036e004c1f381b905de077406584e905a20bdc55185af17da0fec494886109f22e4c06681192a8a2faa08ccbed07f624a443084f91726004c5bc81d9095e042c04180a717d2143c08c42f7802606dc2d781b905a20eac27485c705ed0bee4da8a9885ef2ad461083fb05db24bc42982ec85eb2ad4178c4f918410bbe0dc85af036e068c0098a89124a46ec168944505de48145518bed17ee13e426f8783105e2fd2177c013036e16bc0dc82d1075617242e38013036e16bc0dc8a89125e214c16882ed936a2e2a168cbc105a22e3a174cbf927d62f52168cbd3027e252a163d3eb23522d220fec34706aa2f8a0f8cbf1176a30cc5ce8ed71831075e5598bbb2812307a0dacdd3175d053e60a8c211706301a09fca9f09f2) (ReplayFast.packedGroup 6 0x18dc2f48923235e46cc40f8bf929d2519c5f684dd00e905560008b5c827708b45d5412f81ea004c09d812f171e2e5c1d58b9918d624bc5b888531cd504be2e7813b181604ba09dc13b0796173c5cd85af0bd2004c5c78925125e46ec42994452d4a2e8c4178ba082770f2c09d883f0b5e5ccc0aa88c92d4a057e417836c82ab46cc0aa91b3234a05648d786d10a2a0f2c2e782b1105e207c6138c2b2f9a203c4068e9118461b843bd86ad290e1c8c913847b2e9505560aa8bb2827f20bc60f413d83321fac4fe88730582059209dc01312f22f22097c99d0bd103d600080f501dd04ae1e580132c622e3a08cc3e5068503d642e8b630b9617a402ac92f10a60152077c00100262d62069c0010525027e1d592e680eb2e4c28a81ef2fa62de202ac9b516a500860ab819f027500060dc805500020fac2f187f1036e04640ce801300ea24040b98cb10a5615d4010969d132a01dc20a96eb01ea18d404f85c10ed101d602a828500ea00040db8f4102be034c09688251592296c751834115e9034e03a81b700023d040af8055050a20942e497390bd624948dd812f06e61bea065d24d1561015603a80010bc606dc08c801302be006cb9c80cb01da03bc1a4882500aa04b40698173196214ac2ba89d102565c8423e85510e762b2452d89712e261fea069c075036e0154000882502be3d045648a5b027e015e7518ab080ab00042f18825019603bc08c80ed0692033403a815f002601540b98cb10a5615d44e88443027a065422c847d090207ac95d878b0aa21cec02b80d2827b01540658119000232c441280ef01da0d2400983712e41034eb9c80130036034c2f585cb17da0fe446591bb0ff6307a069d7390026006c491892511f646ec3fd8c1f034e304a02ac001104a178c1ef80cb01de0464076834902be004c1e187f1033a01540698195011e22842c492bb2b960b2c167839b1e52594c6c587712c0a291471c88bf166d034e0778851104a03b41a4972101a6525c217858900560b2c1b840d3904a178c1ef87210e3642642c4802b2b960b2c167839b2bee1eda02ac1b70002209437c85e307be032c077811901da0d24066807502be004c1e180c707d6179428d8055010206540698d8b14ba4aec049839b0662011c14f8717117e11aa069d2d92e76154202ac1b700ea000441285e307be032c077811901da0d240af80130786031c1f587f1033a5c840d7812b05961eac3d283270cf624ac21b855120c20152065c07502be5ce400983c300020fac2f187f1036e04642f289012baa0e1c7a08171030e1aec1ef88250ef6337c6c592d9048615442c4842f01a65dec09680cb1111034e2f2851b0b925ce406380130bd6249449791bb10a6034c6028bc3081e09aa069d1832cee1114069412b80260dc2065d74504da296a03ac1b9023206dc00080750196240203ac1b700023d041f585e30232004c0b7815f078601d4276850109f2209409e82850256109c71d86cd201e3c3496c93290b2504f641284ed0b7e0fac2f187f105e20522095ce2b1d4638a203ac01302be0f0c0db80011e8217241f585e30fe204640ce81a3050a209409589b9027a0e1cb5f969d25b60a943d587a504720b7c390850f02d20b44af08191031e5f840318a8500ea3ec4bce88a71712103c67e4169800204640db969d25b608e4390828500264adc21986290d86091c07a871b00ea2c3c0d8413d802604640db800102be0f0c0d1812b104a0a147a085c90b7e0fac2f187f1033a17940b88169027a55bcb298d8b054a1e041d395d50e6609240c69329002207d47d181b1914e2de41b985ea825720942df83eb0bc61fc40ce954d1c361c2437a86f10e061c1417683872d7e5a7496d82991992088c2689257140a0e9c03a8731256e5e6413881910255068e009815f078600041f585e30fe206dc08c814913722094129838701da03bc1a48261150a1cb496b90610afa38ec16894f125b65c842a3821282df00041f587f1036e04640ce80131002057c00d83c3034613b417782fb02de0e1cb5f969d104a0bf20b7c013023206dc0008f410b920fac2f187f1033a05c40b781692ade018c296818d03162094b2987b705da4ca447f86ab0e2e3ec40d842fd854a4b6c11c42fb80260464000815f03460bbc27683c30b7e0fac2f187f1104a0bc6129838701da03bc1a4826125ae15f4194831685df068c276801302be0f0c0db80011e8204641f585e30fe255340a48e1b0dea1bc43818e3b08aa0c94176c5bf033a05c40b7816900c633243538ef485a3578490d42a5aca65bac7d941a38002004c0af81b703463d02130c5bf0a9e1544297843514c1094e0ce817102de04f46c583a725b2090c1a48f2d0b11068e41283a882bf207c0004151830e05440a58a6081a72c845818b491621018e2df85ab093e0872000c1b9023200040db81dd0bc205cc980806302be068c1298ac92e721dec2e680130bd65fa413089250f4246ec5fa8b9301a651c41784261afd25e541e98bd484a7018c08c8001036e07740d197390026006c2f0817326021dec0af825314b604b4bc9898923761ff435e826084a7018c08c8001036e07740d185e102e64c043bd815f2e725fa455141a3823200040db81dd00c6094c41781a284a7046400081b703ba17840b993010ef6018c0af8801105e0a94b05825307ce))) (q (ReplayFast.packedGroup 6 0x232400996d71aa901ee000810900f600040098825103e04f413d407b80022d545b7807b045a2d5a03dc1a701e9006e0488d36802f00042f281c50036173c03d801701ba004c5e08b9317da0ec409c8beb14de0c3209ccbed0b9e145440f8bf70fb204e45d5812f25122fa43be88768273145440f87d917ee1be417981af01c322a441285eb1b422fd203dc01b00f6000400b917501ba2e4c5f58bf917da0f643f585b1033214e463584f1093229bc4918e0d2f2a23d45fb91b3235e038439396710ab604e4294882f10da2fd49f3816480f7000400b807b16ba12cc5d54155a36646bc76f407b81ba02d400b8013178201ec5fa8075028605cc5fb8ea317e1050e28a8091084e39042df86d116963b2203ac01300ea2f0204fd3e717a901ee0098017178203740b18075915201d200dc00116ba005e0a1809f003601ec0aa85b10b9e06d400b8b99103e10720dac1b5171a248440f8bba82ab2e5c5d788d306ee23220a1c01b00f600045aa8b6116ae0b9c6a7409f803601ec04f81550d2620bc0a1812b2e72084c5d88729183d084e00b84f1177a55845dd41438002050a0aac00102a9076e2d8801718d63b845dc419b96c21a7c5ab4155802613a408c829901b60eac09585b103e104ae1208bae81b703944df8bc6819316c400b401b80f6037400980c9103e006c412881f2e720004009813d0b9e066c06d40c9813e037403d8001002603240aa8119025608e40b78c6b183e30743e08c2082df304c60a87c11821055606480010286173c13e80db02aa05bc6358c1f199a2e620b7c2b112462674109894d1749055660989db13ae30520a1cc9b16aa2d845b18a6f16d903261588519012204c42e0882f02560eac00980010232173c1588239028631ac60e82611842306450f83550a562f6cb2280c907c21b846c24143875630546088acf2f9a0d545ec8c0d2c8a0f8429586e129420322095c013000204640098bc7171e2f144ce8c6a82332d645b08b6f16c62dac704894481a7489c179409f80f6034c04f882f2e7204aa06dc013171e2f145e38a6f17a1027e06d809f0b6216e45fd8c0904d6305204fc09f01b70f2c2e78013171e2f145e783ad0b6227fc4e440d3800205a4069407b81ba004c28a80db103e006c0aa816f03b602442138163034606bca4b8495091a39042c9807b0d221cec54287712d6e14b4b2781430232091c14a81fd0819091e00980e5178e27945e841db82de207c2e7801303b620940f081f10b661a345dd8293183d07c61e585cf0bd227244918355236630749448bb883c303945e3825317a1076e5d68bfd13ca30120b7c81f0002004c0b78163027905be000853d16ae2d8c5af83c90b9626b20aac01301ba145406d881f0036000415886f9054205540b781af8122109c0d19343091905be15888250df20a84009922702de0f2c2e781af033620cc34685df1d5250520d8c159163d06be5e58bc717862f442ef941509ea16cc0ac89c682df05bc0d7819b8796173c53e89c882df173c0098b8f17a226747424155904a207c09ec53d16b22db45b587471d461c440b740db848e06c406d80dc81bf055407240db8b9e145400980df02c60a6406d80e517723a3cbe68bbb05ca07c206fc5cf002609dc14c80db053e2eb206dc0130b9e0a640cc800115ce26fc5cc8c1d178e278c1d6823511a63a3cbe683551192232c2718c1f03e22c7c0cd964503c2225c45580df01b61b44295813d0dd21b94161951126721cfc0ed8f2b21d50a7e0728bb104d62ee214ccbbd17a6308461e829381c628a213bc82f04e2004c00d829304ee1042149c961177509c65de8c21180e30fc129c5b3025d091e0d8800116aa2d5c5b7822d9dae2d8a0d8c0dd016a14540d88091084e05cc24a848d26861c1417941b181ba004c0d382b10a2a06c41238253172a301c5e18bff18060eb41164253834e094c1d582b104e208e42f684f518423074116c94506aa08b211cc3cb047224ba138cc33183230bc135c4f52fad094e0098b8f178e13d473b42478562004c2ab8a11048e301c5e197cd1805091e009824704a609861b28c2084a70ac450a424797a62f1c5e784f513e508e642996a51d862e820d8c0dd0026069c28a882f003606c2116c8c904ce1c4a109c92f10a608b20facff50bd506c60d881f50b6620cc61f8c1f200a2f947fa8a3f2efd07d62e780130bd224bc42981f5200a084c116cb491d862e42109c99d171d07d67618b9c83630ac42ab8a11036206be2d9977f035e307a0d8c2b10aae28442e785e9125e214c0d881af1d862e520d8cec3173106be27a8894834f00045b1800116de004c5ac80b501a614f44178b6b2fae5f3427a8b6702e62d7a0d1c0910a22109c24687f10a56177cb288173089e052c031c1a100c505ce04884270a225944246844f069105be5b38cb116b505a62d88b6082ab2ed4be68bb88257173c2f4892f10a6027c095413b80022d52097c3d501c613d470640dd825e2fbc09781550c6e05a45f5813b025e05a40aa85cf0c6e17a44928beb23761bec49191af23660ac440f8bf907b253a4b3894672a063a440ac805f0ef619543f589cf124a23dc49185cf03322fb424c84f101ba1b8c74e88f517e2148c29085790836489c25880910a323b020b4c12f02aa173c31b85e9124a46ec0098bc1288a2fdc0098bc10b9e) (q (ReplayFast.packedGroup 6 0xa961e5835507560a92167c7bd04c217b4be684f5180d0b0600082b7036e07d41e58295045a155c01180db06aa0b042d882cb84fe04aa160c3ab07960a9627489c8852b0f2c46489232d4a036c01189470ece4192116c7bd236646bc1658601198d07d6004800116be2d8c5b784f50bda5f5c49191af10164f9c16b8b5683372d4c5b18f6d0f19059e0b382a50581059e27d85b109d20b3c1688c1d16c608b401197d701b503ee11e82b702de00540cd8c0b01f5053e2d8800102ce08f427482b703ea30f46108b8b16de1e341ac83cb124a2b0c47b8c3f1682066c053814f185507d627d85b109d200040fa8c1d16c618642f3829517b507d627d85b1000208f427482b703ea2d0400a819b014e179c49288f71706309c30c8bdc852b48b449141f589f616c427480010bce248c14a8b6b187607d4172d22d17c50a562d884fb09d2179c49183ef0012000415b8619052a0b5c91687c12f750b5e5ad8f6f16b10a562d889fb0529066e369823282cf0abc0cd8baf182a30245b083d709ea1ac437580e302cd066e157819b05820a940df8bf8854b16c40df82a485a316c463b42c1837e2eaa0cdc2af09f616c416782d705a20b0435880db03363074116802285af30840978b6e85a30abc27d82cf0b62000416880db2eee0a7c3588b6285a313ec50942cf81ca2ee4beb8bbc85972ee45de941b17690b0627d85b109d2179c493892f109a214c16082c317162dfc2298b8085870eaca2342c197722dcc5d983551dd90abe5d68bfd16be03245fd42a58d622fb214fc27102560a7c5fe84fb0d950a7e7748c6b01ca2eec5b9892f06a638ba14cd73917ee304c5b68fab183d0a560148bf7171233fc1e68353157507d61d781f485270ebc7984237847a0adc14185b3178a2fac5608c0917f62d8432584f5046e17aa0d3c6d51136069c05e888c85072f4460983bd275509ee00081b709d220bc0df82b717f230fc6038c2116de16cc27a85eb125e214c5438121971604841a9864b17a5036e0db8b5901b62f4a13bc353015d09ae2768c48846f3fd45ec421d928e2dfa031c0630439056e7ad815a83df16fc209407f8d1e01fa0ebc3cf0505053628a814c834f09fc0f740b981722712012c5570049050e0cf871e80470b4c0114109855a3bba077cf2513e101fe3828688802f16dc1c140018002005c0098b8f04d62e8c13b8ba128e2260447c81bf153639e45cc400181de005c11b8109000220ac2d985cf00fe361c60a89db1592069a03fc5cf154e29bc5544001802e20ac03f80010a1e04241da85b31892260447c8977046e005c71d86cd0fee09dc07785cf002617ac83288752c865adc8d785cf05ea0554a8687c902f21dec1b38966821308dc13b80ef002e004c41b8109105630fa084c83717a230ec1d88ab3183e28e40eb885913e60f7415788c5236621d45f2892302f2050a000c237002604240008aa5178609dc6019471130223e473c8bfc800309dc08485b3046e03bc2e7801304f6249449491bb10c20a4c280800112362e1c041810d048f035c60e4001821216cc0098017046e1fdc000882b048d0a4e54f891b156109ee2f585011161042600b8109106e3012084c277002608dc1358bd1156630ec5c485010bda07644948893021104e637087e681df08dc000807f04d62db4077827b002627b454b8b5316c60a4c0ec84f902710a4e54b8b6327c22d8213dc017105600045af8013000208dc5ac829304d614f45b6891b04f62602149c00104ee2daa13dc0010a7a23e464d82d70bd504ee95b94b528c24ba4b6d407f827601fc5cd413b80fe04ec13585cf00262e3c19689f6827701fc09d422d8b9e265a03fc27700fe005c009822d106e5ccc6138bc918523a2c60b422d80fe08dc555407f84ee09ac03f827b076208b4a22898111f20a4c2e78e791bb63072149c017000220ac4258b6e845b08dc135827700fe09ec2d78017000217945b685cf13ee5e9c491882b1776240c116427b8002004c13d83b516b2173c6ed8bce84f7004c5e8407f84d601fc13bc83b002d09ae41b8016845b08b461f8367051501fe11b800100fe2a5a129d20510962db2123cbd1153e2f0c4e08b5917a614040d34241a40a373c5b34239a21e45dc32d90aa846f06fc00b423197922f4c26b93f2845b30fc6148be51ea230ea0dac63d0ee106be3498236834f173c42a89328037173400d41738796173c723416b8b92391a0b1c69b0dde23044ab414387b2035c27c955507f6501443d85830ef6213c17b41398a1e438a084c3570461039e6df94451ca9038672b874f1b8103766248e2c80eb531ca22405594562a2200dc3cd1391005e00b800124c1005e000805516ba173c5c9801b17d6005c40f8bf714de2fb200bc05517f2000402a8b5d07b2006c5f585b1002e03345f684f11c19006e02a801300ea2fe440f8bf70fb200045ae85cf1782038402a8bed0026005c5c9807517f2207c5fb87d90a2a2f041d8800116ba006c5d5928910ee46ec084401b81ce03a441288af0692594400d4075800201545ae8017019a004c5e08b93076201d4a7491b3124621dc8dd85150b9e03743ec8bf7021351143fc40dd828627dc5f7407b82d60b2a02ac0dd000201ec5b0800100262d645b1805518d501ee000926101ba01ea07acbe5288a2f7206ec5cf002e03341e581ab2366) (ReplayFast.packedGroup 6 0x381a012c3c902d5008e2ef9300803b35e44df8e2a802b00040db81bf002a00745ae8bed004620945fa40238b9e008c4fb8c6b17de2fac392881f013d008e15b8923124a46cc8dd9289175608f46fc8d051782044ca388b4117ed007600a81bf036e000415b881f003a08f46fc88251a0a033401183cb0b9e06ac8d981a7141e0a62011cb6316da04f45b585cb075e141a00ec015104a0094000801d002a207c01881bf036e008a018d7330e4a5ce2011c031004630744f28c3a80470f2c011827f01123a3c5e280c9178d022660f80e3053100c65dc80e51d1e2eea012c015036e20945b58b6316ae172c1e4881f16da2d4c1ac8ac2803b00540db8001056e007411e8df9104a34140668113168200942e783cb035646cc46480310b661a34b528bd0806306dc00a8001003a37e441282b7047a34140898b41004a03348c2402596d62d7c5b18b6d13f62d6200ec015036e00742d9881f0a7a5dfc60f8bbb251213d4a48401d802a209400e8031004a30740978c02804b007400a802500620f2c40f80890047008c83294bb125e038c429821c811307845e1403181ca00961d581f0803b06dc5b5819b16bd005600a81bf036e000415b801d17da2fd45fc8b5d137e20bc1ec8bab0fb200940488519035e105c01881a717d500c62788c6b01123832012c1bf003a00545fa882f0fb22fe40db8b5d17da26fc5d583d909d2000445485eb1c1a5e549388923019a1dec37091b3235e48b4179967105d2489c0ac857917e1007600a81b700020adc012801d011a00c411e8119126e1c94b9940318b6204ac392895b138500760128519012200540db8001056e007461e8c2116de06bc20b80310156069c60a40ab89e231acb848089924a033447b9007026100c600e8015187a20bc61f81b716de30844f28bbc803b000405981a7003a02cc05580250a3202442748001056e00c441786fd035e1a4c0448bc50c960dbc5be920d10fd02263498091035e000415b80fb011213c46359561124630c49168d64811308f415b8bc718320ef4a8a815b1fd100c600e8001016608f405583cd004a146400a82b7183a30445e780bd09e231ac1de951501720ebcb8497852f2a248c61d80cd0dc248b4369966f080e03bc0188f231fd2022200ec00105a609fc1d580b30156009428c84e9002a000405e882f0d26007406d8c132ac20554464874106a62df200ec3ab00020adc60f814d17b60d1c00e8292829b0eac1e6836904ee2dfa06dc4f118d655844918ff5245a2f9205ecc1d182231ac4918ff505c902ce05580250a32024400a8001056e02cc06d80e52bce26fc5ed8b7f183a0da43498cb8816702ac00082d305960eac05583cd004a146400a8001056e02cc417869304262ec460f950f2daa1aac39186e12356519a059c1db183902ae00a81b716d620bc4b08b6c804b005405980ab029e02cc05585b30b6216b40008167004a1b5405e8515029a495c2d0816f047a2d0414141678166005400082d304fe0466b9c882f0b7102ae00a81b701562daa059c015016604640a7cc3d04f620bc1384119800204640b380db034e04640b380db09d200540df81b70002053c608882f046d053e08c816701b602cc1e584e900020adc68385eb2e125e14bca8923019a1b843bd91b305424694913815902d20ebc0a7882f0af230c20a7c015036e053c601416980020adc0b440db8046036a0b3c119016613a400081670daa02f428a814d24ae16fc2d080fb02df005406d80e529fe26fc60e4167816613a400080fb025606dc1578167105e0a7a0b4c5eb2e125e144918ff5019a1b8491682a104ce2f7a08cc3ab25ce02ca07dd5e70fd60f2c0cc8687297609642f494230ab6248c34b922d09c22f6a059c015036e2dac5af8b6316de20bc27a860916d900962d8973915f2302a00ac1bf036e000415b84e9002a2fb45fc8b5d137e2eac11e8025124627dc6358bef17d61c9449b809f97d21f643c64025a35e48b404f40158f7a06dc000816f023200542d885b3011a0094168823d050502360fa8168802b04640b78519012213a43de81b700020adc0b981990796009411e80b318422f4c1de93ab171630541ac84f118d61264b848923124a24bc06691b311ee214c09891a5150e52dc0538159187e0dec2589777002a23d420b808d0a3a30ccb8c808903a502ce00081b702de04640b98025047a0f2c28c80910f7a0adc18f81e5077a545405c93ab01f608b49c38d59026202cc0e98f5513ba082c03e80892a2e081c3d9881708821d24296858f285908b660c82d509e20054791979483cb1f041e587bd178e2f44168801509e228f45df4025879604640db8295045a009406d417396de2d641e6831f0f82008c5b38b6d034e101c1759387277202246c4411982de146404884e90f7a06dc00082b705a60eac1aa81730b6204641e591c5019a04c405e8c1502565f340f24119823207d6392885c82e70d541d581b702e6006c5b7416f8f7a06dc00082b703ea0b0411e82a502de16c42d982d1050505be00082c10f7a0b3c16881a702dd0b4611e82b7126e03ea167c1b70f7a1294167814f180d0b3e2528001056e06dc0fa82c10f7a3ac4a4e8923245a053c5eb42a5847a0f2c15b8e8f2d4a234447c82cf054a16c40f28c15126e30fa0f2c3cb2d4a232411e82b7143e4fec91681e517b1))))) (q (q (q (ReplayFast.packedGroup 6 0x2d24902401b8036015400e8001037200942e482a906ce02fc06285b31d4617a4491828b10762daa062cab316da0f6414640bf804a015c61f8ea3107630f200dc01d000202fc02a80cf06d2006c4b080c481b703b408440c5855a44941a98b888037006c02a80bf018a033c1b4801d000208f42e6802907c22fdc3ec85e9124a46ec3fd873b055a2fb45bc84f901b60b7489c9083031e058206dd15d0e120584151818f00d64de42a840cf804a033cbe689611875033e07d8bf6818b02fc02a8ab312c22a8a05fc05500ae2fe461f801d000200942e48ea31d0a30f44978853055a007402b812107f102e6491892f235e214c08c82e880670f042e0803280ab000400d85c1078200cc00e401b81725ccc02a85cd0bd224948dd8923235e006c07a93eb0049006e02a80b92e66009400d80012e6617342f48923003a02fc5f7836705520a2c0dc8b64817f000400e805710962fdc1b382a9051606e412940558172015c6158c3f00aa009205cc02501b602e41d597cd02be417a05cc0db003a02fc06280b90002129413e8bef136e033c5ae40db81b603bc05f8001029e17242f4892f10a6007402b89b7105e2dbc7078c3c81df02fc00e805717f203161dd8001047a478c36e82a91f9902fe05f8c0b01de21d4062811300370eac00d8353170201545c4411381de302c05f88750b9217a449280c5124646bc9f591bb025e044c07a412f817e21d45f7805517ed044e05f8875018a46ec00e800106ce0aa414581b91445031602b80c5187d03be60580ef0b9a17a44978853022604661d59622822703bc60585cd0bd2248c8d7802527d6044c60580ef0b9a17a40128923235e000400e83e1047a050c41b8b41105e0ab42038bf5009604e448f411397aa0074000823d181617342f4892307ba0aa49fd91af017e015c0dc824081df302c02b80250b9217a44978853106e04ac4178c3d128e015c5c540e5aca25ae4b214089855a277a019c6d314162bc200ec01d004b000400a8b32803b00740dc80e5002a155c01980ef0112009400e828517622eec27c85b314190226012882f011103be0128a9c81cb00940894033975600960728033004a3be407e801d050a000459980ef075604bc46588d1237623e44ba8cdb151204642d98609182e30241358bfc823303f400e8285004a3be40008b3300ae04fc13040ef9df22fb2019c0b9003a0a141d580250002005459980ef02320154555880107ae2aa4375880b0d6249c44c480331549046600e8285004a00540008b332f9a2ac44178ab281df00545548a65154d03760b8936c817300545514025803a06e400a80011666172405c801d050a00941d985b300ae04ac07789cd1332232c27691bb01ba00540008b33018b015408c40b9803a0a1401285b30fee015c00a80bf10ea1724072812b14362662012c025003a0a1402b8001002a031405c8c3f003a0a1402b96ad187a0bd4be840b987560f2459985c9029e49f2012c01d050a015c00a80b900022ccc2e480c507560094077899909fe394c4178e5081df005407740e583720072062c01d037204aa05cc0570b62305200ec015003900ce276877c803b00cc00e8b568067007401980b91df22d8a05cc01d152d00ce09e801d829a00cc2e780011666054400e80e502260f645dd85b3076632bc0aa80c5237625d466d85eb09da2ebc6248d74803b05440008b33029a00cc5348a41236621f4491898f19b6058c4df97cb003a16ccbd3401d8002304c36a8e61017200720b1ca692366248c02b832a82b7015c61f41558b9e25f20a8c54d01dd03161d987eb0b9e06644918925235e072c8dd880f101a03143fd878f0f121a643a68952829b053406d882f106e155c0448112829b000401985cf166620dc4179777029a054453480d510fa50144c7878302aa346c1d58bce82ab015c6e64151966620dc4179777029a26fc1ea880106d505362e7805701de04ac68d83ab17a504ae02b8bf8806700cc0a6812b01b505360a680332e665e9a0a6ca9d01de26fc59d803301de0004b998b33029a2a2449788531566494441d8aa2829f015c2d78c2a829b0f5418f8ab0827b015c5b7412f87562732067c3d90fd6173c0cc85af0a3e32bca8194bb28461a5c3c780cf02c504ae0728bbb00aa2eca08cc0571855044e02b8bbc81df2ad402bc0570226004c1de8015000e03bc78482848227044c02b881f104a00543578bcf00022ccc832892f10a60c02089c05710562f0202bc82500ad02f656680bd18d102ce20c80b280af207c02b40ef802a20ac93040bf800e000202bc0ef10560054000800703ba3a8c2e485b30226015c0958c1109fe17ac4978853136a2e1a02bc113023203bc41580150002001c0ee80551d460ecc2d98057184e307473c97ef124a24bc5b591bb10a6178c0a487fd0ff62d24355873b17c654ec0b8807b0c5205445308433017e599a02bc0ef1056005402b412b81de20ac02bc001000e015c0ee4119822603bc41580150002001c0ee8ea3177217241d985b3079249f2089c0ef10560054000800703ba03ee7518bf481df30ec00a80ef14725f42077c82b17ed037e11e82a9077228d4792817c81b72ccc00040c99b3a02f606c80d5193102e63ae83ff145a022c48b40b3935e2bda055c6910a1e191204fc2ad23ed02368dd8e268113037c5d5403192a2) (ReplayFast.packedGroup 6 0x57d215ac6291d710ace9dc83070c7e0c02155c1c1036e0aac0b4827f02fa0acc0f080a913ca0b0214ac2d502ce0f5413b429386c65332137c3a11221082ea1c843b238e3aba0faca191f8107960fa8b55037607920fac1e504de2a6c1058ba5105a0a545c983cb03ea0fda105c1e503862e4c2ed826f15360a4c5d08b7106b2082a14ac1e5105a2084b948b92852720e40f2426f83820792105cefb173107d646491b32bca2e6207ac0f500ad07be1378c14839b0e7c00282fe837b0a4c3c282948027004c16741a9812206f43498a6c833b0ee415a95ee8037072c18680a906b207bc1ac830d036e0f8415883450036218c37c801f041636140fa82c51bf2175482081fb1d5a39b48d981ab035203340ac8d05116e0e341d0962f100d006e1ac81b707c20d140e682c5033a07d49ec801b1cda07ea186c1e1039a0c0e00a81ae8603014422042fd85360d44130400180020bee1d79430842707ec1ac821285ef26fc0be42f582d20bc64f2817c85df059c9448172844308844f542ed8912011c21f42118ce60842000c0012b7d073600081cc85d7000427740b1800202c2054c00101510ba600089a685cf000419942e580025ba216ec0012d9d0b5e000946485ab0004a5842d1800255a2167c00116290b2e0008d2e8583000461b42b7800238f2157c0011c950aa6000850a854b00046ad429f8002377a14dc0011ba90a660008de6852b00047324293800239a2146c00118590a160008e4885070004709427f80022da213dc001191509de0008c8084e30004653426b8002385a133c0011bf909860008e1484b300046994257800236e212ac0011b51094e0008dc88483000462b423780023512116c0011a8508760008d3a842700046a3420b800234820fdc001196907d60008c4c83e3000467741ef800234920f2c001173d07860008bf283b7000461c41d38002303a0e7c0011849072e0008c34835f0004557419d8002349a0cdc0011a110666000850282fb000460d4173800238120b7c0011a2505ae0008d7c82d300045db4167800235aa0b1c0011b21057e0008dbc82b7000470c41558002393a0a8c0011ce5053e0008e70829b00046ca413f844a087c862413da23e43cc10b916c80d701acabd413b8bea1252088c7730e71026604c81112d5104e62ba935d0aed04be3f987f5032504b65b880ad16f904ae1c4937a824300045f040138002004c6ad411980022e12082c00117e603a600081c1015230dc00fc00103822f3400f81c1036e00041d78c2d16d21c345f0401f800207045e68001003e0da40e080b1170a0d4c89240278002300200fc0010242000408c8105038204ac0db800101520424013800129620d5461b8be10e8e007a013c00101520424013800106aa30dc5b48c2507962b7a013c109004e000403d8355016202a41258c3716d21d1c1e586f9170a076463191cb28ee563c355813b0a2a07bc39190cd02ea03a45428aac804f00041aa80a9025a009c00096e9186e2da45f08bb70fd21e1c0ae8254825b0004adf800106aa30dc56f8c24804f00041f295bf2dd2092c05483c300020d5405483ad049630dc5db87e90e8e102411a943f181e472c46488cb0a2a1aac439889711560af40139257014e289c5c2412b838204140db800102565f3461c412b80025bdc6e496332835041600081050241044eac78ebc820b00040828113038230da089c113000207045cf81b700022da467a827f2b1d04860e08c34823307046164113800207045e6410980022f32082c001038202a207dc5952a7903d607a8c6d0e8a31ca07ac747039d039e1e583f71192232c8d991bb2bca039c73040f199d21cec49691a3233d03be69f80ef231e11bc8bb40ef88e65de2076cfbd2246041480640db8206415a067c00118dd03161848e42817f0004b6c40b98172347c3a38cce81731d143a58cd4811b23243804089aa6a064a043c5b718c5015e6388caa80670f841039325208100961e3801f87660fcc631858703f5007635c80ad04ae515200ac00101e1004e0008deb1bc623f46ef400788be021a000c01f01720004019801d00263c3c11e82ad002a0f9c0ce83bd2aa2545420f82a32ba61b4cb9c86ab000e022401285c900ae2b24bf485eb0f2224940468be480af02e400f83cd0066067400e83e70002004c11e8f0f055a00541de95512a2a107c15195d30da61aac003808915662a64550834d2925007e0008033003a004c787823d055a00541f3819d077a5544a8a841f0546574c3699739000e022401285c9003e015c09685eb124646bc17440b9800200cc00e80131e1e08f4156801507ce06741de95512a2a107c15195d30da65ce435580250b92015c50d85eb124a46ec05c8e2702b502e60008013003a007c0954089877a0cbca9b817106c626ec7b488108067000400a8013003a007c930401b855a36d40444001804a006c02b8bd3000220dc0dc86af10762d6414d8bce8003006c02b8bd3178200044b08bd08003015c00d8bd317820f340128001003a20bc5e7831f0b5e00cc5e44055840e036a00dc01500aa006c01285c9003a000411e80bf01720f7415480c50b6617a449191af27f64fac0dc8b5a818b06e406240b9817e00942e48057019e16cc05c85e8819f2fdc1638be4817f00942e4805717ce30fc2d985e9124624bc8d988532a5e)) (q (ReplayFast.packedGroup 6 0xd8c0098169037a0a54177816703e10bbe13f94d702f90b4616882fd03e10a7e1629341266e17ea14dc0b105560a6a0b9c99302e50a6eae281ce83af0a540cd8267053e05ac13d82850baa0574aca8e8682cf087414d827702ce05cc07181d7114a21f417742fd85a20bf21c8c1a1033e22821c3c3cb1d96305c60e970f183d0e161c28bed2c8e2fe21c2c6bf23665444af28c20870746348ca832722f90e062dd8504811b09fc10683cb23660232106c20d04fd0dfe22f867e86fb117c34142a988be0aa21bdc45f08450de622f842086ef117c224419988be0662013c471004d020e041802686e713dc013436d88de009a1b5c46d004d0d5623480268697119c013434388ca009a194c463004d0c9e2308026863b11cc01343198cfa009a082c653020909be1d1826e803f0fbc00f40e987de03a2030c061068507361c881cc85db18e417640af87b202ba18bc12f0e6502f631c8c86816702cc05e412d825a2a62183c5b7039d0bde177827685cf0b040b482f104fd0b76980852b0dd9049609282dd207a0c3c83342dd86220c5a092ca1d20a9018e29587df260205b403140d581aa049462040d581aa035c65f42d7a90616aa166ca5921d6134c2bb849d14d5040e2b4856f098d036e89180db1f7903fe07f81031f3e3faa14cc02f19962b2a141ca83291103be0778495004d09ce054830284d716842998ad70055097e222802684b31b3416f812f2da5079e0f382de8207040c0808f9283a3124c0e840bb83c259140ed40b5816a02ec0154255821207840ed97cd039508fe24797c1004d02860508f4884670f2400b422d83ca08cc1958b7d045a2faa119caa3153208b60ec8a5e84132a7c1958bc4830b061454b41f5af3a009a0e8c307004d06760fa8027804e07440ce8be90386009a103d3af2f7906760ce8c071052009a0cec19d04122d7a0cec207033a5db2104c1bb004d07a60f4880a840f070401341d1906a30120cec8c923662a94af28bfc82c30f34194411b887a5fec21d410fa38e190c0e88541093a10f2082c65b043e250a06fc1bf020a0f8415887091b0a043c06f82071d5a0b141b182b10e12046c0b081188237046c9109662823f06fc082410f856202a428c81bf001206dc28a8f6f01d20984135827705060954ac789ab02b61be408f40df8e12258a024c049105606fc0af822c809320ac0ed8233047a06e40df890307b606bc1dc827f152a08240248f25021e182c48984b70dc2500c06b817c8093082411e83db0772067406f80b7009108ce0b481db03720bdc13f422d9076072a0b7c1bf035d057e09087bd035e00540b7830d017e004c116874704a60954b2b815e845b1ef40b78013061a076c0f089e70afe19820b7c1b90f7a06bc00a827f0242076c084829905ba287c15f834b2a1a50140f0898b01aa22cc0b48405063a0f7446281f707622a540f240e7819e035c0b7815f03b208da02bc057184e1d3c61d405780ae070c174405785d2039c0dd805681cf372c6d383af05d207040738b06841b57940be411182f21e9c1669301022107e609081f902d106f61d783b50439004e1608837045a005400980bf82120eac0f04013845a0054084822d058202fc12b8015023206f417382ad02d2078409087ff043223243bd91b303c20ab40be95e5105e09fc70d8012837b08b416080bf002a0b9c07e82570da606f413a8b4105ae4df49e18259225244842568326837b1b4c1e08ddd2d6206f42038273041a08fc28496a9009a40d4173882f0e360dc489191292242129c19341bd85ce1b4c9be804b04be4e640f982330c0e180c417881f02ae1ecc1b89081225e4484896853b03790b5e8068259905e0dc212bc837002a079405681d282c7095c0568258817f08b416080bf106e48ba05fc82f103e005441b835505ce02fc4db83f9119246bc0be816303b502fe16b82e7017e0fc446491af0242076c18c878503950a6609081cb0f0a076a0dec1bd05310d5641b81e0817f02fc0f04319901a175c0be414981fa052218bc3192071004e07e817d0026072c52781da845b0b0405481ae82930cac1aa822c81d706e40f0879b02920c5c160801502121dec075830d03961d1c73e431781d606ba152c2ad2439058e40582a5149e058a183d731060e0c5c7ed435781720d5c694436598761d2c61443578fee02e468e874f19a50b861f089e084a346cc4d040ad82120dcc128835703c204640ec83b11132225c1b588ad1196073c056836d05c102b608c81d9094a092c07e80c7015a0d921b9c35703c204640ec83b104a2226444b88ad11960b8c1b6c37d2a110dae07e84a50496031c056811903b2092c1b5425181fa0d5c0f0811903b20ec4252824b018e02b4128837f070a1c0446588ab05c2516c1b281cf06d727b480043658a7640049a0902286af07841ab835d86a604621abc01502110d560d780ad03a50d0e32c934a86832f543c28bf886670cac5f5432fae1e2aca196ca8b00a25f7a0a6c14d02ce0f5c0ad414d879a0f240a6432b815a0792194c3ad1d750c9e133816b2b660a7a18fd6a912a9086e02392f080ff521c03f87e484330eac74394ab1dfd00c664180311ad9045608a8fa120a608648244115822a3e6c10d8f98822b089c08a431788ce3f82183c47314c50c066238cbb19d626fc67942d5a21a086c09e42cf8712) (q (ReplayFast.packedGroup 6 0x232c0e991b3235e46ec28a9445039e06dc295807b04fe54440be80fb28ce543476b80cd0dc21dec0b48aad016901e605681c500f2076c41782c1015a078400e812100fe0a34a3c877b02e20da406e80d30e7644043f291fb0e3a0c92069c01d024205c41f180ad03c206bc41782c100fe0a34a3c877b06d20cf415e976d119646eca2281cf01ba25740e988c9079a1fac16983ad04965d5494985870d5621cc71d824d23f65b743d8407f815a078448a81cf060e3d7203cc0ad03c206bc0ed83cd003a04841d681cb061a5f341f9828d1196233c44b88ab10c201d40c1956b0bc203340be80790bae58b40b4947b03a61dec08c930103b2073cb87874b05823c0417186d1014e0af453385770af2296475095e080eb02b40e2402585a6047a00ec30b002602b40f0807503960d3c012827f003a06bc1e383ad073a5c3c46488cb039e46cc8d791bb2a5e50cca2a828d03b6074c2ef81a302fa17644f28b1f035605a40ac80cd0df2034ca0a407581ca0c1c05681e101fa2094012827f075a076c03a836f04b60b94a6387fb0e76039c2ed87e9078e2c7ca3d8a8702b21dec18a88c92cfa01fa072c075015a078407e8825004a09fc0ed8f5b1cea074a03ac109015a07841a382bf01fa2094012827f075a076c172801d035e00043f4830b1692239c03a8e751192232c0b481d3236646bc45580e5026503f6412802504fe0a34af381da804b00740db81ae803b02b40f0801502122d2446491b3041a005408480ad03c20d1c1e38adf039e00740e98025104a042407e81410519009605681e1004a072a07ec0ad03c20b1c0ed40258e8e0092073c34d023102b60b780fd015a20ec0a840ad906e0b04202804903ca04640df8367060604240ec80ad01ce4adc9ed93df0e9e15440e7410d8d7626cc428410b8e8e17440eb80a50ef6097c13687cb0b0225a2073d0c927ae4aec9ef94771f8e08a48a440cf87124c5a056c1d92191029602e883b00ba145c0248519035e143c12b805d0a2e012428c81af0a1e101418181b90292031c27680a520260ba44f690c901ce033c44e882b029d029628785170a3206bc0a4830300ba101427693df2192039c067889d0149017628b850f03a6146428b805d03c206541a28303035e02b408c81e502fa042408580a7021a05a416188c9236623ec10696ab03b6075c390877b04320484a1586250f561eb4b4e8275268a3e2a086c5170a3206bc181850f00ba078405681e50216029c1a282ad16820b04ac79533119246cc106814d03b60f3417d86ab095a09d49be9132821704240be811909da08d40b481bd0215017628b81e10a2e143c0e985170a3206bc08c8303017e04241a9805d04fe0944106405d8a2e143c28c81af02c60c0c084817d00ba004c090958f078e2d2475e88c9039646bc41281db0bae5d5408b944880bb046408483530292029c0b8805d0e42075c312912904ea12b49be912080bb0c2c084835302fa126405f84ed03b60f342eb83f11192233c42991af11f62184b558169055a2d040de8f1921460b0482e84e7021a563c5288ebd0d665d542c6944900ba1d0c2ac879282c7145c28c8303035e143c119821302c6066c05681fa84270874056826682c7145c28c83030a1e06bc1198163018e0d4c10942338a2e146418181af0a1e046411981e102fa074c0848169046b4c84ac282c28467146428b8119060606bc27682330217042c42f88612366233c15681e102120834380814d079a076a119c5190a2e046418181af037b0ab411e80cd1a0a02fc0f0817d0212076c06b83530bae09fc0de86e10175084e390900c83e31a6478a41d78e125532044c60b011106f61f382a482eb1504b8d4173811e022c423416b866e07aa0b3d4e91a31057e836906b069641c20add02920460ca48124155afbe5da474c4151839620ac0af4075839e01d4090414f829e094c3a38150814316ec2959415014216aa0a6c23d103e341407596048263042416381208253396c09881ae80c3137432c8061050222f2093c8350fa504762fa81d0816325b40cc40a59056076a03cc1db281205f2022cb3515d21ae45a6400181520b04158816905560ae400081b700f2011413b823304e101160de83d5008a005c0e5404584c201149f94079857201e40db8235104a029413b817302b5029603c81b702fa282413f407985560792022c98310a625dc8d9827d24a20bda000c1cf036e0aac14d82b9016202a40b381190562000403c80a5008a0874165821304825ca4a6b8236814b053467c829480f30abc1338dab02d609ec577835929ae0ada000c2ab05360ae40b381190562000403c814d03ca0114157826702aa0a146d58930808b02a416094551306214c0f080450395000600982d1037a563c0eb81e50d7200040f04079825202c40a982ab02320d8cae380b106c601ec0a982b105561db403c851914ea04740ba9497268210bc2a9802b03e2049c05241f18b36128415a40798eda0f941628079053e4c3c008800f047e3ae43d5869508b607c211fc7f10b3e0e9c22b82490c1a1a540f8c721047d01e63b683e5058a0be40f88815067622dc932807924be1c840e841f19d725f9c3d586951f461c849af8ed1047d059e094829b055602c415c82b10e2e1c74054883d0f7228dc0a9851502ce07440cb93d3267e177c0314167868a) (ReplayFast.packedGroup 6 0x6c1a280bb1aa60e1407a40bb841e2de454c83f9119202ec7658b528177312ca888d188153070c0e080ef002a1ebc3d68079200a05e415680bb077a098c1c583450c3602a205dc079133e40140bc80bf058a0d8c05d8206817f4df41678279073609bc19c8223068a02a6017820f06020fe446491b315320354837837301aa059c625402f9b4e354c1ab8ae7005e0452024c0490152101409440bd8ace00543d79233061215b43d69227200a1c7405e8129009302a40df80492f4102a641e80a9038902f62f9800900f21c7438780bd001e5d6c00940bd82f2153c5458191017a18e41cb84c9059901e60bc8009000217742fa80791db602eca0a87a70f5e4f94919800f017e20d40bd40bf81de043c012c0251d2901e60008835000217d406c85dd0376002480281790ee65c44069818f26b602fc3408579071e0ef417c85a10a6223543e9817500f21d7c06391e102be1d5c0ad810100ea438a069d0050ee60d8c00085f502f2065c87080ef01a61f4c2bc40dd808e082a06cc1c10001034e9138127067d03261b181c1031e34f418283892e4a238205fc363058a02ec0bc82930bf607041109725067e20d4b7e40bb8bba0d8c0bc8153282a269414940b58e3a004a057cb25073a2c6a056c3c7191902ae1958c0880bb331c5de402f80ba00ba053c8290001027e0e18000811b174c1e691ab2891020e16a90d880ff499410a407b8b7a4d5a03cd19122f20c9c8c44075849e079202ec0c90bf25c3c6c08b6480ab4ad491a84d4809745cc7ee8343230500967b5831d1ef1008e2fa80ee803f0d945e8401d869a0d645f1401b8c0a10cc251401593a255aa009d13322720db47e04001803e0054009801b03ca00046fc80ad03c202a41734001803e0074056801504fe05f40098001003607940ed80250c961ee47b7401f821202b40f0835d021202b40f0801301d2007c0b4801504fe0f2c0be80a905820ebca6b401f803a005413f80ad03c2004c05482c1075e000400d81e510c6069c0ed958f003e33d40e5401f86d202ba00ec0ad03c2004c05482c1024205f400a827f0bb200740e5801f13ce076a00fc119003a072c05681e1002a09fc1e5801301520b0400d81e5003e05a40d38df90226042200fc0ad03c2005413f83cb002602a416083af003a04840e5834f07e623248d98e81039e007c0be80e31a0206943bd80230519007e00980a9015a00740f082c1075e04840e5834f02fa005413f85d90361007600e80ad03c2004c05482c1075e0484025801f1322214c073965e803f02b40f0801301520b041d7817d002a09fc2ec882503b60f2c000801b03ca203c37081a700ba1a4cac78f330e45007605681e1002602a416083af0242005413f801d051a20940ed8001003e056402580552a1a1dec1898579244e1c4a02ac1191322214c00a827f015a078400980a905820ebc1e58554809705f400a827f104a076c012c9bf02d1007e09080ad03c2004c05482c1075e05f400a827f0bb204641a68b1e803b20940ed80ad03c2004c05482c102fa005413f85d90002006c0f2855727d61e440ae81ad003e262c4c6898f02d20dbc459884f10fa069408c80cd069a0c840fb82f3034e06a4370817d03a6126412f82eb09c900560db8013815a007400981af0582076c00a80bf0212006c0f281e102fa07a42eb8169004a0484098834716920a34a3d80bb1192232c3bd86e1236646ec106944507ce17840e7809f03ee4c040ac831a804b02b40f081af002a0424012808d02310096012801d03b6004c16080ad03c206bc0be81e902d20f8400d81e50bae005405f810902320d4ca3d80bb0ef61b8404f80550549009600e81db02fa175c0568013058207841e681af002a02fc08481cb061a09544a2970f28f60a3446481cf0ef646ccb4c820c802700740ed80ad035e005405f8109003607940f087f702fa175c009882f03960c344a280bb11921b8437591b302d2083411e814316820ab4203804b1619007603a80ad03c206bc00a810902320074090942b0036079403f882502d2072c1e4881f0582044c51080251e061c1438590e92d3a07cc5874025803a04840d78015021202b40f0807f02d20f2408c8353103e0b0456f81cf1c460a3441281cb23961aac08983f9119e2184a1580cd0c0e180c0be810d0216088c05381070156020a00ec025003a05a400d81e5055a0532012c0ad03c206bc00a8109169223248d9820c803b05f405681e1035e00540848b491192227c8d980d9041a046405681e1035e09f41858015017e3a240fc8286803700940848303004a042400e8121036e09fc1b18001015a09cc00d81db05820784bb688c905160bd200dc0ad03c20094084801d02420c0c03c816906c606dc13f83cb10c60a3400083ad0df2209400d80df2bf244ac89184dd02f901e60db827f015a0784012810904e60bc4160402580f2007409080ad03c201ec0b4886300fe09fc01280b5035d01fea15881f01d501ee05681e1079201e400e812100f606bc03f827f016b3cf40be407f803a048403c80ad03c20f2403d83ad104a50ac0e5830d019a0fd414488cd0dc22134aa6881f0ef60b043a387ca80f70b4c05681e1015203a416088251962072c1838ebc80f302b40f0835d003a048405681e105a601e4074817901520b0400081db079a0eb41fa81611192)))) (q (q (ReplayFast.packedGroup 6 0xbca5382df25a6079a017c195031a049c08e80ef0c7e04bc0e8808300f2064406f809f01b2038c0178363241a01fc06394cb0dbe4d04a6f88810d421a8c0ba80e72e5a1104b7882a70576048203fc0e30c160ef4298811f059215dc3a480e7056500be0ca818d024e0474077863f025e0744041807903220d1406f809f01b2038c1b8937d0222029c3058881032606d406383c30d46039ca6f808508825bc438b93d11cb600bc55a807f19ee4532093c18d0322065406f80d900261c3c041802503a203bc03c80e3024e038407e852b01ce0c8c4b9866f0eb61f342a0412781de17f401281d101c650e4b9792430daa12ec38b82590ce65bc4090ce5b00fe2a6208fc0e32e69047654196608137031c04d91ac823719bcb8880f0823301248b99171069645da024c04923060ca48c74049864e0dac8c340018092000201bc0370001008e0118000806700cc00040218042000200dc01b0001045e78f800080f701ec0004115afc60002089c6810001043e1c08000821b4dbc000410b82aa0002084d3690001041e196800081fb3b6c00040fb8c22000207acd41000103ae4f4800081d32a2c00040e7afbe0002072d2c10001038e2ee800081c316ec00040df8376000206ec5130001034e2868000819717cc00040c98be20002062c5bd0001030e2fa8000811b1e0c04640bf8cca031205ec0010b762192035c06b2569028624881f481230474000408780021774050407f81de4d0481a404fa6fa24e407740498a661a0201bc0a50916159c2f988390bba16ac002807e804705e40098023106a029441c85dd2a2e15e4a43833f0aee0704932853307c200ac2a2819708fa00dc38b82ad051e1d7c063893e806f05e419f857924ca3d943b980f100ae4512019c5dd002605e43488a830e1e1c140198579290e0cfc2bb92650a62238c7db40338e0a1c3c009817915061a4441a81bb0f4e1f4c0c9804300661a042d085330d5254d4450839b072a0e34122819714921d8401b40338e1e1c1402180a5038220e441a844f08f6116407981970be63ab42f78939063e09d472d81e51aa637d2010c1790026029441a8033004629ec0e181bb0382012407b8723057600840438091032e277405e804f02ae0b3c7b840bda70e238436c93b9059d0246045847d04d61a02043c021106a05e453d801303860704052803300921c8c15d85f3067e1e9c1c584db0bba122c09d84d10ace063c13782792f46013a010c83502f2004c0e181c1014a00cc0248723057606ec07b833f0f5e1e9c26d8265004229cc0c984292a4a04ec3b982c502e5008641a81790026070c0e080a50066012439182bb04ca008c19f87af0f4e0e5c26d80c32d62010c04e819300fe5ea44d4802102ae3fba03fc5f3014a20d4245813b0c924c8c0c781cd0ee501260e081790026008c19f87af0f4e0b7c30580c70091008e047821b004501260bc833f11aa1e9c3d7860b05be20a40e1946313524dcc048403382f20cfc3d787a707160e5c4148013010602940248033058a2384acc83990dfe1a942f9818f26460742024c5dd0a5616eca5486fe806705e419f839701061dcc01980219052004c0e180a5151e0082019c7af105217742b386ff0be652a2010c013010620f42ee817900fe0cfc1cb87af0d0216442d085332fc6168c0108197114202ec0e0804f037601240198b8701ee021c96740bb8d221c3c3828043062d01fe2ee926500fe5f8c2bc85910b42168cb0a8021032d013e041883d0bba044400980a502f241849be804f2a2602ec932848a809f013c0ea40bba6fa05e400980a50506505c0f6951303e6181437f872304ca1344048c1bb0026029409d809101ee2a2c041804922ce41dc14c92cb03be04045538987095213748c040b38f8a4592054c1ef01960614a0292cb0202536a041c839000102061ab91448067020c09f813c803f5c2c0f24013800217d4009401b95165f7c19685dd0012006a00ac05701ea369c00f83af0e8e08c2009d00502f200542bc803303a21c743d786950c72004a03cc835000100ce0008195010205e400a899b00f240140dd97e30d02070406481c3006607dc037809304360e0c41a83571b4e015c4a3831906b208ba019c38b00660e0c024c8351aa603d41ab8da700ae251c1ac88c91d963adc0708e6280674784176803f008e03749be815f012650e452c97a100660124043c0d5153101261f082ad0c3900ce30b82ad01660a6418c813d1aa603d43a28d80802b05e400a8195134900560008179244e005419f8363006603bc0c8836700f240140dd85dd038215dc76d937d244e0cfc1a28829106a0124301866b087e10e4b78804d23de296401787170daa083c72d81e506022adc56e8e0b15a1012676d937d244e0cfc1a283092466003c08d843f2872296430297a100920ab4017820f06022b9c1fc8b531192232c8d991bb06c24a2468b80871a21012639182e10dfd00ce80293190169005691387af0ada159c1849233017a005200dc843087a006c2a14015804a03bc00a87ad0012401402481c1006613246ee4033a00a1eb400a8049038203bc0548e5b00660d8c54c937d161d00ce7d88033198902a60128009200a1eb400a80490be616ac0e181c100321ebc3bd88350e161c5c05480ef002a01e44cf900502f20aec9a083e1054e24d447088e30672) (q (ReplayFast.packedGroup 6 0xe0c5822b031e05fc00988a107220c2c0318103032a03642ab857902264ccc3bd96150ce20cd419887a70a3a16842d180af0016000c8ac908500ce195c060c13501774be41bb40af848624fc151825d018e034c16f810880170a3c852400384860254001805f00ce41ac147913680070c2c04490890cae0ddc47288e911b2220c43781650016000c09b80af20fa18cc9d0837b094a16d405d90930a7e4d24485863d0e5607c484740bba0fa1cec16d830503c6092c06382091fe502be4c280ae811300f409a816510da21bc91f884111d2051c2ff81c706ee43746c1918c80c7062c0ca818f0aae454c8559087026a0304044822b0026018c8b880bb00ce45ec0b2865710de23a41bb40bb811243a405d40638112018c10891328113062c0ca91530182063c84390ab026a027c06c8557221e01940b28871111e08e422c90ab00ca155c2bc811322e2198c2d085310cbe534c1028217226609f486d82bb0e0e18ec04440c1a1560c2c187822b221d018e7a6818f210e062c855819522a63d2c06c85570182032424080132e4e018c90690db2646443c10b865d22fd030605d818b215641a402f819522a6063c06c802f22e6030405e9022818345ec8bc80711e9a421c8558f4b0aae010405a9223012645dc311864d018245fc2b38cc101ce1e5488740e7a4ca483419a833102fe09743f340c18f86039c74640bb831642ac834805f1e9a063c843819522a63d2c06c855701820104061802f22f202d405d80712446024c8bb8623019603548bf87c31d1a193c073c87112820dfa06ac18b008201c40c7856719820364049866b01c64c8ca548813013a49cc37f861f02e61c2c1c9829c817700bc020818b01b2038c2bc81130cd216442d0875f1bba5aa404980bb0915030606c9023017a030c8b940bf843e534a05ec4ed020200bc2688756816b0304063809d021102be061848a806715e433180e30fae00ca042c0110032024a031c5a101a901768a9836b22c100a601486650d2a01740ca818f2cb1017631c80b48053038c014805d00c6180cb2c818d0065018e053805d0052006c03180850cc61a52042c07900ba006c07185790ae606340c585310e3a1dbc18293af0339018e03c9387005e038c3458817025e06340c58177091a018c2b993310b4a14c40ba8705032637c4354406381c615ac3e98305277203f4924405d8052038c0c385790cc600ce05388168053006c1b180258e3a00ca00dc079014e006c012802901ce017407581150cc605e43a4405d81c6199423d80130e920b72014c01b00f20094382871d014e037c07180d9031e061c0a99301022a19bc23d8013061202fc4bd8a97153e00a402e854d015e2d3a02ec52b01c623248d9951100b90096071810301d2061c0a98a852601006e00d8103031e03ba00dc01b0a5602b4053807900c600940c5808480c7038c0c693010cde1d241b192d6804b006c32185490a5602b407080e3032e05dc0b68571004a0014924805300c6068408785ab089a12840c9875b03e5009629580ad003615240cb857102ee190c070802f01c602f40e6875b00c60094217844d1eaa064c0d094a900850096070810f004a004420040bd8a56006c2a4819701c605e40568eb31f4605dc03c860f017a10bc91940bd8a92065c0bc80e301b2038406f80791532190c3b8835b02ee3d54969877716f248d404e811d01fd006e29580ad01c6036401780e901ce03d40838191031e061c980866f0036045c0098009004a489c18484c9017a021e7d18a99021a03fa00dc0e7031e14ac05680870692113c012801a810f039c0c3852b015a038c980866f0296063c0c8810701ea03a403c80e101b200640d09233085a04bc0439323094202740c98111023202f40f58a3a823314ac07f80bd03d6046208ec1fd0e7904667d1810d96ea07f45bc407f95622a8c559807f155503f606281a123c90396071818b08b215d206ac0e327ca3d1a056c11303160742040c0ad157900be38b802e80ff0f2c00b402f8e1e039403f818f0102040c03c802f01be027c04180fd0916029c06a863d0c820c1408680230ef600548a2410dac2206cc30b810b81e22e1a06ac703014e032c0478f25031e040c097810b0ee6505c06a81930d424c8c01180f12c22185c5c340d5831e040c3b9808b01be027c06c80e30a6204447a385ab2c221dec91a8617002a0a8454c80d520ed042e053808f031e040c071810d0a623d1c3d3810a821b040c0c0876f0245042e46a87b3060a1cd49e096fc820714ac08640fd81ca01fc0c580e30026029c9ad881681cb020403f818b00f200bc06c80e329160394980857901061c3c08d86732e4e2c3c5c340e58102522c33786630231020603f818b031e01e401780e3008e18fc07280830e1e1c5c7928085099611042bd86d5097615e450b825911aa19c418286170101021608a820101f901fe01780e300fe042c38781d1004a040c070852b0012131c04292a682075cbca1c821b0012040a085c70f00fe18fc01780df01b2038c0e89661089e04bc06587171e4a079c04284410a5616ac91a86a1097e396c0c9810b032e15dc0a987a702d6013c51d410b8a56037c06c80e3030e05e422e810b1d6618bc9cc8a3a810b038c008821b0ad20b5a03fc70f01dd00be3878195031a049c08e80e301de074431f844f025e) (ReplayFast.packedGroup 6 0x12c1aa836d22e100161f0897f11c2055a001c193083e025a000c0d9031e062c0018015022a15e408980010b4616942988005001600340198487114200bc01a90dd2222317c844822b2c2a0cd401d830b2666090c1af96c3231900d69a093b9016e01ea019c00d000a000c0c580d9002a004c1159110801b002c00280030316036400a811505da011c0ca818f01be003483f803328ea4ebc8e383052142445c82890bf026a071c01d82d9116a08944438ad301a2310a019c557031e062c00180d9002a045417680050016003483f8487005e446485091170c46019c328803306ee23ac4a0837f06a20df2006c00b031603640018015022614c42d285a30af204541768001008e06540c78557152601bc1159615066a024c015830b2666090c04a96c3060a00d4858908d21ca019c09a800c806b00d483e9093044a0b6c26040358ca200cc84d90b700760d7a019c0670181002e00280030316036400a811505da06540c785570016441484290a722b24584115813500ce194418580ba801b4cac0e3803b0019002e002818b032a004c1159104800b03640018015031606540c780050016456200ac04700e211f4049400b808e038c2ab800b012601b403882ed238e42b4844918704d24632005c47d18be42b42239088800b000c0c581950aae110c034865f022a0bb400290a72162087c005848706ee00bc47590b31282188c1be400ba1620d2c06190ae800b000c0c58443022a0bb432f806903ee011c0c780df01b2155c002830f00160ddc225801328ea4ebc00a94d3017e085c872401595fe40cc56a80d71889002e18781f711d223b4437889102ca080c09a8afe800b000c0c58443022a000432f8069039206540c78557210a04d40028377114223b404a8849006a00ec80d90d12fd64492002c2ed22c20d2c061915c8007030c0018063031606540c780df01b2155c01780050082002c8c89113211642bc42d80150c5a019475f83750085002e020808f000a00bc00180630316063c06f809f01b2155c01980370016424485a91a100ca18b425380428017036404f80df031e062c0318003005e0014020808f006600dc0ca8659001641e485390b300be00f431684a709b213741bc90ad2076235c22c80f701f242c413e821f03fd002e06c809f01be063c0318003005e0014020808f006600dc00580650cb207242528375094e0264b54908f20e6025401e81350502210444582048017155c06c809f01be063c0318003005e0014020808f006600dc0328659011606540248039018a1d7c02a80e50015012632c828109ba081448381988073019401c8099206641cc3168042807300e431086330c5a189c83990e7233203dca89888d279900e603280431fe640cc01c80f706f209f48f34043807a04d44b28378806f41fc88c911b007a18b4253837911b62524482932d0552092c05a84d10156402a019c041011e0014017800300c6062c0ca818f013e0364019907f2142441488c911b007a04d431684a706f2236c46e894910d24cb40a3824b016a1344805822d028900ce002818b032a00cc8b2830f216900ce0ca818b0006012418580410722022c002802f00c6063c08180df01b2017426e8061246a03cc021803708b200ca01bc283005e038c0658037062d018611d84590015017602f830f210a01748b1405fa0f242cc02ec03d0c5a129c058837880935d4c187831121710106002802f0006018c0c7818b032a037c06c85570026478400a836b064e017c035808500820174019804880bb11649f2972700ba466449e8060810b445c22c911080d7466c22c918a80bf41c422c906a808313745ed4015a226464c84590af10b641b40328659026a0a04b708164800b020c002802f0006018c0c7819501be036438291b900161c2c017818b01b2038c066801500825aa405a80c502121d7c53f85a9290e03542ba401589a20dd4553913902024042002c70b0009002e8289063206641b48399071007a129c329821f166100160c580d9010a0a0c0d0801100f200bc0018063031e040c0ca80df01961c1424580050c2e002c084805f00d602d404d8a7f01aa1dcc085400b813a017a002c1a100f2040c002809d001500160029323214a449489f926d21f6189c082400b8032004491a94870d4a028c40986ff053a033c1c9812b2dfa07b2001c18f0206062c0ca80df013e0364037822b002605fc1c888a1000643a4933866d212a030c017800b090601e437980a70046020c3bd87a7032600dc2d3809d093e0dd4553913900be360c0448015277e07940559010811340bc05e907680bf09d400f400b80261c142454003831e062c115817f0026228404a83910616018c0ca8557000642448b290b5007a04d400584810af2462c33880670111002e2ab802f2326468431684a706f2235c435816500be019c83a918b0906002a001c083031608ac00980030906063c08181950046063c0c5822b02fe004c4508003090200bc02186730906040c0ca87a7032602bc3f78005039a1dcc32440af831608ac3d383310006159c0098481005e063c0bf88a124ca090c1f0867309060e44031819501be027c06c80e301fa002c15180af013a0dd455382ad03ca032405590271fda3fcc81484dd007a193484e8b30815702ac0c28f3d0665032680d915d017a418a005c2110e45))) (q (ReplayFast.packedGroup 5 0x2fb406b8bf517f2501442c834110ee0d8c8dd94451781005e052807901be000c04f818d0322004400280a7002e0d141c34017868a2d945b68b6f079a5c3c5b54005814e027c0528003031a0644008834501be036403c800506d22ad455183cd002e2bec5b2401787b2005a008c0fb0035001604180d900f2027c06f8aab00fe0072001c0df01b2029403c809f00061a4c345801b014e009438e8011000900765668abf01022b2a002c00d000a2a8c275801795620cbc555401181b2037c00d800d0002004400e80e301b603b479c8073089e205a008cb5d17ea2fe45f680d706825012006ca99001a33c46798c4719d6592466b400d89d62e1c5c48017170100160028359069a2c5a002cb2306a22c2a001c001014a01e407181d101de000c0cb81790ad215c40028021001a10bc0298eb31f46020c029801102161dcc979876f05fe18541c784a301961cba010c0a503a215c42b480ef00f2038c3218647085a020c078830500ae3acc1078b86801b029404f84410106006a002c0a5000207442b4966101de038ca5384291eaa04bc07e4003814a00040e8844f2cc203bc06f80d900f200bc071809f030e0144041801b000a16842d185a50a6614c42b380a7004600ac0ba80f1004210a452c80b700063ce4909803105320494006402181e2029407793b900b6001e7d18b86800b000405280ef00a2061c0e8844f2cc2037c06c802f01c6027c00280c5085204bc07e802b01e63ab40cf84c9059a013c02d8086800b061c071857700020294077809f0036009c3bd805103a2113cb3080d9005e4ee4220860529a200b4053800500421bfc14b8291134600cc5c38007018e5ac48d68156800f000405280ef277203640178275025a001a019c0a5005e032c00080ef013e006c9dc802703a2036403c8d9f090a3bf4991927304ea396c55380450956001a010c0a700020294077809f00364ee40e8844f2cc2037c06c8079005e1c8c93182ad051e031c0108d9f208600cc0038075015243d405990f08067011460e80d716d5008606c80a5018e027c00d80df025a001c6958c4f1a2a342c2798ae0800b0014010402d814e06ca013c64300f2483a003d02f014a4b440ca80ef0f7a40a43df90311f2e01e405380070c8e06cc8008363044e02e2003c0a5032a23fc07781d10f7a409c7cb80a7000e129406294a720221c5c38584d326ae40b40c68191093a3fdc0c980590a6a00ac227807700fa1ed47f6900b06160122003c1951f2e4ee42209001005a01441138ff30c62221c42b800700b206347fb40159d2a3de40138f4a801b357469c8de51dae37b2005c04b00163f5c1938fda8017) (q (ReplayFast.packedGroup 4 0x27c06c81dc8007036404f8aa3014e2ad40018a9901060ebc4988ab0800701e4559400181c6000c0098083000a002c06280dd014e037c04f80010012006c9d78011000e013425e80b72eb6407c048802b00fa01e4b8e80d90019001e00880050006002c06e8083013e006c9d7800100f200bc05380c500264d5c52c8275002a1c740078091241a005c919818d000d0046002800300160374041809f00364ebc00080c500f200bc053801126ae296400a800f002e063400c92372466489c003c11b000d0066001800b01ba00bc04180050002027c00d801114b24ebc056871d003d005e0718138802b004c071843f1eaa06cc2bb401181b20134bd0975b087e4e3c048400b800a000c0058083013e030c00d400b8872180c21d800f2466000c0029269007e0242002c0c3000a020c00180130022000400592372746027c014876106e2065a008c00101dd0016081815301c214ac2a580830006004c071800505ba2a143968663103e1eca002c0e10a56152c08180830006004c0718011000a00043f7881f002a16ac0c38af3290d0046081811503120282002c10302a6020c070852b0a96183c001801301c64d6c919801501de00640bb87df01ba0c8c96c8ec72645000e04f80a5000606340c8801101be001403c8083014e005c5ae8bef17ee) (ReplayFast.packedGroup 2 0x83014e001c00280df013e2d7404f8bf9013e000400187832c8e2fb2003c005013e2fd2002c0790002001c002944b0f062644a3c88530efd001600283af1875001600280010006091cafc4007987a0014000800317160d647658c20800b000406f8d5716de02345b540018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38182 : (runProg 6 (evenMask 217) (s38182,get4 s38182 0) p38182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h64 h76 h78 h80 h84 h103 h108 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s38182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3197 128),(R (R Z6952 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z959,(R (R Z4178 u14 14) u78 78),Z959,Z959⟩,⟨(R u128 Z1650 128),(R (R Z5152 u14 14) u78 78),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2505 49),Z5724,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z141,Z3488,(R Z7227 u24 24),Z141⟩,⟨Z1167,Z4593,Z1167,Z1167⟩,⟨Z1851,Z5263,Z1851,Z1851⟩,⟨(R Z2650 u56 56),Z5976,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z357,Z3689,Z7579,Z357⟩,⟨Z1355,Z4829,Z1355,Z1355⟩,⟨Z2048,(R Z5381 u84 84),Z2048,Z2048⟩,⟨(R u120 Z2867 120),Z6406,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z556,Z3878,Z7763,Z556⟩,⟨(R u29 Z1475 29),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2298 45),(R Z5559 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3004,(R (R Z6644 u44 44) u108 108),Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3293 128),Z6988,(R u65 Z28 65)⟩,⟨Z999,Z4250,Z999,Z999⟩,⟨Z1735,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1735,Z1735⟩,⟨Z2522,Z5756,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3538,(R (R Z7325 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1197,(R (R Z4756 u14 14) u78 78),Z1197,Z1197⟩,⟨(R u109 Z1917 109),Z5297,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2713 113),Z6016,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3756,(R Z7633 u24 24),(R u80 Z390 80)⟩,⟨Z1384,(R Z4851 u103 103),Z1384,Z1384⟩,⟨(R u45 Z2089 45),(R Z5403 u84 84),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u128 (R u120 Z2886 120) 128),(R Z6460 u24 24),(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4016,(R (R Z7823 u44 44) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5099 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z5598,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3035,Z6742,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,(R Z7083 u24 24),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R Z4312 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1763,(R Z5194 u84 84),Z1763,Z1763⟩,⟨(R u113 Z2555 113),(R Z5794 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3593,Z7495,(R Z294 u78 78)⟩,⟨(R u29 Z1260 29),Z4774,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1962,(R Z5333 u84 84),Z1962,Z1962⟩,⟨(R Z2760 u56 56),(R Z6124 u24 24),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z455,Z3799,(R (R (R Z7668 u24 24) u44 44) u108 108),Z455⟩,⟨Z1411,(R Z4882 u103 103),Z1411,Z1411⟩,⟨Z2170,Z5471,Z2170,Z2170⟩,⟨Z2952,Z6528,Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4137 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5116 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),(R Z5631 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3056,(R (R (R Z6822 u24 24) u44 44) u108 108),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,Z7120,(R u1 Z100 1)⟩,⟨Z1128,Z4430,Z1128,Z1128⟩,⟨Z1819,Z5226,Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R Z5835 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z318,Z3641,Z7536,Z318⟩,⟨Z1328,(R Z4796 u84 84),Z1328,Z1328⟩,⟨Z1993,(R Z5360 u84 84),Z1993,Z1993⟩,⟨Z2787,Z6288,Z2787,Z2787⟩⟩,⟨⟨(R Z534 u12 12),Z3852,(R (R Z7712 u44 44) u108 108),(R Z534 u12 12)⟩,⟨Z1440,(R (R Z5064 u14 14) u78 78),Z1440,Z1440⟩,⟨(R Z2211 u44 44),Z5532,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2986,Z6578,Z2986,Z2986⟩⟩,⟨⟨Z907,(R (R Z4156 u14 14) u78 78),Z907,Z907⟩,⟨(R u93 Z1590 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),Z5679,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3093,(R (R Z6863 u44 44) u108 108),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3232 u64 64),Z6963,(R u1 Z11 1)⟩,⟨Z980,(R (R Z4183 u14 14) u78 78),Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R Z5730 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3498,(R (R Z7258 u44 44) u108 108),(R u76 Z172 76)⟩,⟨(R Z1172 u24 24),(R Z4648 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1860,Z5278,Z1860,Z1860⟩,⟨(R u120 Z2659 120),(R Z5984 u24 24),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z375 u16 16),Z3699,Z7583,(R Z375 u16 16)⟩,⟨Z1359,Z4836,Z1359,Z1359⟩,⟨(R Z2055 u56 56),(R Z5385 u84 84),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6420,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R u76 Z593 76),Z3882,(R (R Z7777 u44 44) u108 108),(R u76 Z593 76)⟩,⟨(R u93 Z1484 93),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2305 45),(R Z5564 u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3011,Z6664,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u120 Z3298 120) 128),(R (R Z7016 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1009,(R Z4262 u84 84),Z1009,Z1009⟩,⟨Z1750,(R (R Z5176 u14 14) u78 78),Z1750,Z1750⟩,⟨(R u49 Z2526 49),(R Z5765 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z257,Z3563,Z7351,Z257⟩,⟨Z1229,(R (R (R Z4760 u14 14) u78 78) u103 103),Z1229,Z1229⟩,⟨Z1937,Z5306,Z1937,Z1937⟩,⟨Z2731,Z6060,Z2731,Z2731⟩⟩,⟨⟨(R u80 Z396 80),Z3761,(R Z7638 u24 24),(R u80 Z396 80)⟩,⟨Z1391,(R Z4860 u103 103),Z1391,Z1391⟩,⟨Z2107,(R Z5415 u84 84),Z2107,Z2107⟩,⟨(R u49 Z2908 49),(R Z6470 u24 24),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z747 u16 16),Z4042,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,(R (R Z5103 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z5603,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3042,(R (R Z6799 u44 44) u108 108),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,Z7089,(R u65 Z66 65)⟩,⟨Z1091,Z4374,Z1091,Z1091⟩,⟨Z1789,(R Z5198 u84 84),Z1789,Z1789⟩,⟨Z2574,Z5802,Z2574,Z2574⟩⟩,⟨⟨(R Z298 u78 78),Z3614,(R (R (R Z7505 u24 24) u44 44) u108 108),(R Z298 u78 78)⟩,⟨(R u93 Z1287 93),Z4779,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,(R Z5340 u84 84),Z1968,Z1968⟩,⟨Z2769,Z6148,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z488 76),Z3813,(R Z7675 u24 24),(R u76 Z488 76)⟩,⟨Z1415,Z4895,Z1415,Z1415⟩,⟨Z2182,Z5501,Z2182,Z2182⟩,⟨Z2961,Z6540,Z2961,Z2961⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4142 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5120 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z5646,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3074 u64 64),Z6829,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3417,(R (R Z7130 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z1135,Z4476,Z1135,Z1135⟩,⟨Z1825,Z5233,Z1825,Z1825⟩,⟨(R u113 Z2612 113),Z5846,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z332,Z3647,(R (R Z7548 u44 44) u108 108),Z332⟩,⟨Z1337,Z4810,Z1337,Z1337⟩,⟨Z2001,(R Z5364 u84 84),Z2001,Z2001⟩,⟨Z2805,Z6360,Z2805,Z2805⟩⟩,⟨⟨(R u76 Z539 76),Z3858,(R (R Z7716 u44 44) u108 108),(R u76 Z539 76)⟩,⟨(R u76 Z1449 76),(R (R Z5068 u14 14) u78 78),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2230,Z5536,Z2230,Z2230⟩,⟨Z2990,Z6592,Z2990,Z2990⟩⟩,⟨⟨Z928,(R (R (R Z4160 u14 14) u78 78) u103 103),Z928,Z928⟩,⟨(R u93 Z1594 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5699,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6889 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3237,(R (R (R Z6975 u24 24) u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R Z985 u84 84),(R (R Z4188 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5162 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z5737,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3506,(R (R Z7274 u44 44) u108 108),(R u76 Z185 76)⟩,⟨Z1181,Z4700,Z1181,Z1181⟩,⟨(R Z1868 u108 108),(R Z5285 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2666 120),Z6000,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z380,Z3718,(R (R Z7598 u44 44) u108 108),Z380⟩,⟨Z1369,(R Z4841 u103 103),Z1369,Z1369⟩,⟨Z2069,(R (R Z5390 u84 84) u103 103),Z2069,Z2069⟩,⟨(R u120 Z2878 120),Z6432,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z3886,(R (R Z7798 u44 44) u108 108),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1488 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z5578,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,(R Z6719 u24 24),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3302 128),(R (R Z7020 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R Z1015 u24 24),(R Z4276 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1754,(R (R Z5181 u14 14) u78 78),Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z5774,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3574,(R (R Z7377 u44 44) u108 108),(R Z269 u14 14)⟩,⟨(R u120 Z1237 120),(R (R Z4765 u14 14) u78 78),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1946,(R Z5317 u84 84),Z1946,Z1946⟩,⟨Z2744,(R (R Z6076 u44 44) u108 108),Z2744,Z2744⟩⟩,⟨⟨Z402,Z3765,(R Z7644 u24 24),Z402⟩,⟨Z1401,Z4867,Z1401,Z1401⟩,⟨(R u109 Z2121 109),Z5432,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R Z6484 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4124 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1505 29),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z5610,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3046,(R Z6806 u24 24),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3337,(R (R Z7100 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R Z1116 u24 24),(R Z4392 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1801,(R Z5207 u84 84),Z1801,Z1801⟩,⟨(R u49 Z2578 49),Z5815,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z305,Z3618,(R (R Z7515 u44 44) u108 108),Z305⟩,⟨Z1304,(R Z4785 u84 84),Z1304,Z1304⟩,⟨Z1973,(R Z5347 u84 84),Z1973,Z1973⟩,⟨(R u120 Z2774 120),Z6192,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u76 Z500 76),Z3820,Z7689,(R u76 Z500 76)⟩,⟨Z1422,Z4903,Z1422,Z1422⟩,⟨(R Z2186 u108 108),Z5516,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2970,Z6548,Z2970,Z2970⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4146 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5125 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),(R Z5655 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3079 128),Z6833,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3428,(R (R Z7152 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1142,(R Z4522 u103 103),Z1142,Z1142⟩,⟨Z1834,Z5244,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z5867,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z347,Z3663,Z7553,Z347⟩,⟨Z1344,Z4814,Z1344,Z1344⟩,⟨Z2032,(R Z5370 u84 84),Z2032,Z2032⟩,⟨(R u120 Z2815 120),Z6378,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u76 Z544 76),Z3864,(R (R Z7734 u44 44) u108 108),(R u76 Z544 76)⟩,⟨(R Z1461 u84 84),(R (R (R Z5073 u14 14) u78 78) u84 84),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨Z2235,Z5541,Z2235,Z2235⟩,⟨Z2994,Z6608,Z2994,Z2994⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4165 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5142 u14 14) u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u80 Z2476 80),(R Z5709 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6909,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3246 128),Z6984,(R u65 Z24 65)⟩,⟨Z992,Z4220,Z992,Z992⟩,⟨Z1723,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z5746,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3530,Z7310,(R u65 Z221 65)⟩,⟨Z1190,(R (R (R Z4752 u14 14) u78 78) u84 84),Z1190,Z1190⟩,⟨(R u45 Z1873 45),(R Z5290 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2682 49),(R (R Z6004 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z385,Z3733,(R (R Z7613 u44 44) u108 108),Z385⟩,⟨Z1380,Z4847,Z1380,Z1380⟩,⟨(R u120 Z2075 120),(R (R Z5396 u84 84) u103 103),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2882 120),(R Z6449 u24 24),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3982,(R (R Z7818 u44 44) u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z5588,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3031,Z6734,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 (R u120 Z3307 120) 128),Z7057,(R u1 Z42 1)⟩,⟨(R u29 Z1051 29),(R (R Z4284 u84 84) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1759,(R (R Z5186 u14 14) u78 78),Z1759,Z1759⟩,⟨(R u113 Z2551 113),Z5787,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z285,Z3585,(R (R Z7381 u44 44) u108 108),Z285⟩,⟨(R u120 Z1247 120),Z4769,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1954,(R Z5327 u84 84),Z1954,Z1954⟩,⟨Z2754,Z6092,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z421 1),Z3774,(R (R (R Z7660 u24 24) u44 44) u108 108),(R u1 Z421 1)⟩,⟨Z1407,Z4875,Z1407,Z1407⟩,⟨Z2136,Z5451,Z2136,Z2136⟩,⟨Z2942,Z6510,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4131 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5112 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),Z5620,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3050,Z6813,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3359,(R Z7110 u24 24),(R u1 Z90 1)⟩,⟨(R Z1121 u24 24),Z4410,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1814 u103 103),Z5220,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),(R Z5827 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z310,Z3633,Z7519,Z310⟩,⟨Z1321,(R Z4789 u84 84),Z1321,Z1321⟩,⟨Z1983,(R Z5353 u84 84),Z1983,Z1983⟩,⟨Z2778,Z6244,Z2778,Z2778⟩⟩,⟨⟨Z512,Z3825,(R (R Z7698 u44 44) u108 108),Z512⟩,⟨Z1431,(R (R Z5060 u14 14) u78 78),Z1431,Z1431⟩,⟨Z2204,(R Z5524 u103 103),Z2204,Z2204⟩,⟨Z2979,Z6564,Z2979,Z2979⟩⟩,⟨⟨Z894,(R (R Z4152 u14 14) u78 78),Z894,Z894⟩,⟨(R u29 Z1569 29),(R (R Z5129 u14 14) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2397 45),Z5667,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 Z3085 128),Z6848,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R (R Z7181 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1146,(R Z4557 u103 103),Z1146,Z1146⟩,⟨Z1845,Z5257,Z1845,Z1845⟩,⟨Z2642,Z5956,Z2642,Z2642⟩⟩,⟨⟨(R Z351 u103 103),Z3677,(R Z7570 u24 24),(R Z351 u103 103)⟩,⟨Z1351,Z4825,Z1351,Z1351⟩,⟨Z2039,(R Z5375 u84 84),Z2039,Z2039⟩,⟨(R u120 Z2822 120),Z6392,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u76 Z548 76),Z3874,(R (R Z7749 u44 44) u108 108),(R u76 Z548 76)⟩,⟨(R u29 Z1471 29),(R (R (R Z5077 u14 14) u78 78) u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2239 u108 108),Z5549,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2998,(R (R Z6630 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z941,(R (R Z4169 u14 14) u78 78),Z941,Z941⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5147 u14 14) u78 78),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2491 49),(R Z5717 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3180 u64 64),Z6946,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3209,Z6953,(R u1 Z5 1)⟩,⟨Z960,(R (R Z4179 u14 14) u78 78),Z960,Z960⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5154 u14 14) u78 78),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2506 113),(R Z5725 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z160,Z3489,(R (R (R Z7231 u24 24) u44 44) u108 108),Z160⟩,⟨(R Z1169 u24 24),(R Z4630 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1854,Z5265,Z1854,Z1854⟩,⟨(R Z2651 u56 56),Z5978,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z360,Z3690,Z7580,Z360⟩,⟨Z1356,(R Z4830 u103 103),Z1356,Z1356⟩,⟨(R Z2051 u56 56),(R (R Z5382 u84 84) u103 103),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6408,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z557,Z3879,(R (R Z7769 u44 44) u108 108),Z557⟩,⟨(R u29 Z1476 29),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2299 45),(R Z5560 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3005,(R (R Z6648 u44 44) u108 108),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z3294 128),(R (R Z6994 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1003,Z4252,Z1003,Z1003⟩,⟨Z1736,(R (R Z5172 u14 14) u78 78),Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z5759,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3540,(R Z7332 u24 24),(R u65 Z239 65)⟩,⟨Z1198,(R (R Z4757 u14 14) u78 78),Z1198,Z1198⟩,⟨(R Z1920 u103 103),Z5301,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2714 113),Z6024,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z391,Z3758,(R Z7635 u24 24),Z391⟩,⟨Z1385,Z4856,Z1385,Z1385⟩,⟨(R u45 Z2090 45),(R Z5409 u84 84),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2889 120),(R Z6464 u24 24),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z724,(R Z4020 u103 103),(R (R Z7830 u44 44) u108 108),Z724⟩,⟨(R u93 Z1497 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z5599,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3037,Z6793,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,Z7084,(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z4318,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,(R Z5195 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R Z5795 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3595,Z7496,(R Z295 u78 78)⟩,⟨(R u29 Z1261 29),Z4775,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1963,(R Z5335 u84 84),Z1963,Z1963⟩,⟨(R u120 Z2763 120),Z6132,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z459,Z3800,(R (R (R Z7669 u24 24) u44 44) u108 108),Z459⟩,⟨Z1412,Z4886,Z1412,Z1412⟩,⟨Z2171,Z5476,Z2171,Z2171⟩,⟨Z2953,Z6534,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4138 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1552 u78 78),(R (R Z5117 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2363 109),Z5633,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3061,(R Z6823 u24 24),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3397,(R (R Z7121 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1132,Z4450,Z1132,Z1132⟩,⟨Z1821,(R Z5227 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R Z5837 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z320,Z3642,(R (R Z7539 u44 44) u108 108),Z320⟩,⟨Z1329,(R Z4798 u84 84),Z1329,Z1329⟩,⟨Z1996,(R Z5361 u84 84),Z1996,Z1996⟩,⟨Z2801,Z6350,Z2801,Z2801⟩⟩,⟨⟨(R Z535 u12 12),Z3854,(R (R Z7713 u44 44) u108 108),(R Z535 u12 12)⟩,⟨(R u76 Z1442 76),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2212 u44 44),Z5533,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2987,Z6580,Z2987,Z2987⟩⟩,⟨⟨Z908,(R (R (R Z4157 u14 14) u78 78) u103 103),Z908,Z908⟩,⟨(R u93 Z1591 93),(R (R Z5135 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2424 109),(R Z5682 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3096 128),(R (R Z6864 u44 44) u108 108),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3233 u64 64),(R (R Z6964 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z981,(R (R Z4184 u14 14) u78 78),Z981,Z981⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5158 u14 14) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R Z5731 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3500,(R (R Z7265 u44 44) u108 108),(R u76 Z176 76)⟩,⟨(R Z1173 u24 24),Z4674,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1865 u108 108),Z5280,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2660 120),Z5986,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3707,Z7584,(R (R Z377 u16 16) u24 24)⟩,⟨Z1360,Z4838,Z1360,Z1360⟩,⟨(R Z2056 u56 56),(R Z5387 u84 84),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u128 (R u120 Z2875 120) 128),(R (R Z6424 u44 44) u108 108),(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z3883,(R (R Z7778 u44 44) u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1485 93),(R (R (R Z5087 u14 14) u78 78) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z5567,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3012,Z6668,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u120 Z3299 120) 128),(R (R Z7017 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R Z1010 u24 24),(R Z4264 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1751,(R (R Z5177 u14 14) u78 78),Z1751,Z1751⟩,⟨(R u49 Z2527 49),(R Z5766 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z260,Z3564,(R (R Z7355 u44 44) u108 108),Z260⟩,⟨Z1230,(R (R Z4761 u14 14) u78 78),Z1230,Z1230⟩,⟨Z1940,Z5310,Z1940,Z1940⟩,⟨Z2734,Z6064,Z2734,Z2734⟩⟩,⟨⟨(R u80 Z397 80),Z3762,(R Z7639 u24 24),(R u80 Z397 80)⟩,⟨Z1393,Z4861,Z1393,Z1393⟩,⟨(R u109 Z2110 109),(R Z5416 u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2916,(R Z6472 u24 24),Z2916,Z2916⟩⟩,⟨⟨(R Z748 u16 16),Z4046,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5104 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z5605,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3043,Z6800,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3331,Z7091,(R u65 Z67 65)⟩,⟨Z1095,Z4378,Z1095,Z1095⟩,⟨Z1791,(R (R Z5200 u84 84) u103 103),Z1791,Z1791⟩,⟨Z2575,Z5808,Z2575,Z2575⟩⟩,⟨⟨(R Z299 u78 78),Z3615,(R Z7506 u24 24),(R Z299 u78 78)⟩,⟨(R u93 Z1292 93),Z4781,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,(R Z5341 u84 84),Z1969,Z1969⟩,⟨Z2770,Z6156,Z2770,Z2770⟩⟩,⟨⟨(R u76 Z489 76),Z3814,(R Z7679 u24 24),(R u76 Z489 76)⟩,⟨Z1417,Z4897,Z1417,Z1417⟩,⟨(R Z2183 u108 108),Z5502,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2962,(R (R Z6542 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4143 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5121 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),Z5650,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6830,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3422,(R (R Z7138 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1138,(R Z4482 u103 103),Z1138,Z1138⟩,⟨Z1828,Z5234,Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z5854,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z334,Z3649,(R (R Z7549 u44 44) u108 108),Z334⟩,⟨Z1341,Z4811,Z1341,Z1341⟩,⟨Z2002,(R (R Z5365 u84 84) u103 103),Z2002,Z2002⟩,⟨Z2807,Z6366,Z2807,Z2807⟩⟩,⟨⟨(R u76 Z541 76),Z3860,Z7718,(R u76 Z541 76)⟩,⟨(R u76 Z1451 76),(R (R Z5070 u14 14) u78 78),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2231,Z5537,Z2231,Z2231⟩,⟨Z2991,(R (R Z6602 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨Z929,(R (R Z4162 u14 14) u78 78),Z929,Z929⟩,⟨(R u93 Z1595 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5701,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6890,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3242 128),(R Z6979 u24 24),(R u65 Z21 65)⟩,⟨(R Z986 u84 84),(R Z4190 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5163 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z5738,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3512,(R (R Z7275 u44 44) u108 108),(R Z190 u84 84)⟩,⟨Z1184,Z4706,Z1184,Z1184⟩,⟨(R Z1869 u108 108),(R Z5286 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2671 120),(R (R Z6001 u44 44) u108 108),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u80 Z381 80),Z3719,(R (R Z7605 u44 44) u108 108),(R u80 Z381 80)⟩,⟨Z1370,Z4842,Z1370,Z1370⟩,⟨(R u120 Z2070 120),(R (R Z5392 u84 84) u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2879 120),Z6436,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z3978 u14 14) u78 78),(R (R Z7799 u44 44) u108 108),(R u76 Z605 76)⟩,⟨(R u93 Z1489 93),(R (R Z5091 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z5579,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3023,Z6720,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3303 128),(R (R Z7046 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1042,(R Z4278 u84 84),Z1042,Z1042⟩,⟨Z1755,(R (R Z5182 u14 14) u78 78),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z5780,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z276,Z3575,(R (R Z7378 u44 44) u108 108),Z276⟩,⟨Z1241,(R (R Z4766 u14 14) u78 78),Z1241,Z1241⟩,⟨Z1947,(R (R Z5319 u84 84) u103 103),Z1947,Z1947⟩,⟨Z2751,Z6080,Z2751,Z2751⟩⟩,⟨⟨Z406,Z3767,(R (R (R Z7645 u24 24) u44 44) u108 108),Z406⟩,⟨Z1402,(R Z4868 u103 103),Z1402,Z1402⟩,⟨(R u109 Z2122 109),Z5438,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),(R Z6488 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1507 29),(R (R Z5108 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z5612,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3047,Z6807,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,Z7101,(R u65 Z71 65)⟩,⟨(R Z1117 u24 24),Z4401,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1811,Z5213,Z1811,Z1811⟩,⟨(R u49 Z2579 49),Z5816,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z307,Z3619,Z7516,Z307⟩,⟨Z1307,(R Z4786 u84 84),Z1307,Z1307⟩,⟨Z1974,(R Z5349 u84 84),Z1974,Z1974⟩,⟨(R u120 Z2775 120),Z6196,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u76 Z501 76),Z3821,(R (R Z7690 u44 44) u108 108),(R u76 Z501 76)⟩,⟨Z1424,(R (R (R Z5057 u14 14) u78 78) u84 84),Z1424,Z1424⟩,⟨Z2187,Z5518,Z2187,Z2187⟩,⟨Z2975,Z6552,Z2975,Z2975⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4147 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),(R (R Z5126 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),Z5656,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3080,Z6834,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3430,(R (R Z7153 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1143,Z4534,Z1143,Z1143⟩,⟨Z1837,Z5245,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z5868,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3665,Z7554,(R Z348 u103 103)⟩,⟨Z1347,Z4815,Z1347,Z1347⟩,⟨Z2034,(R Z5372 u84 84),Z2034,Z2034⟩,⟨(R u120 Z2817 120),Z6380,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u76 Z545 76),Z3866,(R (R Z7741 u44 44) u108 108),(R u76 Z545 76)⟩,⟨(R u29 Z1468 29),(R (R (R Z5074 u14 14) u78 78) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2236 u108 108),Z5542,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2995,Z6612,Z2995,Z2995⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4166 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5143 u14 14) u78 78),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5712,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6910 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3263,(R (R Z6985 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z993,Z4232,Z993,Z993⟩,⟨Z1729,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1729,Z1729⟩,⟨(R u113 Z2519 113),Z5750,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3531,(R (R Z7313 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1193,(R (R Z4753 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1894,(R Z5291 u103 103),Z1894,Z1894⟩,⟨(R u49 Z2693 49),Z6006,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z386,Z3735,(R (R Z7614 u44 44) u108 108),Z386⟩,⟨Z1381,Z4848,Z1381,Z1381⟩,⟨(R Z2078 u103 103),(R Z5398 u84 84),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u128 (R u120 Z2883 120) 128),(R Z6450 u24 24),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3984,(R (R Z7819 u44 44) u108 108),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z5095 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R Z5590 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3032,Z6735,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R u120 Z3308 120) 128),(R (R Z7061 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u29 Z1057 29),(R Z4288 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1760,(R (R Z5190 u14 14) u78 78),Z1760,Z1760⟩,⟨(R u113 Z2552 113),(R Z5790 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z286,Z3586,(R Z7489 u24 24),Z286⟩,⟨(R Z1248 u84 84),Z4771,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1956,(R Z5329 u84 84),Z1956,Z1956⟩,⟨(R Z2755 u56 56),Z6096,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3793,(R Z7661 u24 24),(R u65 Z441 65)⟩,⟨Z1408,(R Z4876 u103 103),Z1408,Z1408⟩,⟨Z2156,Z5459,Z2156,Z2156⟩,⟨Z2946,Z6512,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4132 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1530 93),(R (R Z5113 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2356 109),Z5623,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3051,Z6815,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3380,(R (R (R Z7111 u24 24) u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1122,Z4418,Z1122,Z1122⟩,⟨Z1815,Z5221,Z1815,Z1815⟩,⟨(R u49 Z2589 49),(R Z5829 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z314,Z3635,(R (R Z7524 u44 44) u108 108),Z314⟩,⟨Z1322,(R Z4790 u84 84),Z1322,Z1322⟩,⟨Z1984,(R Z5354 u84 84),Z1984,Z1984⟩,⟨Z2779,(R Z6248 u24 24),Z2779,Z2779⟩⟩,⟨⟨Z525,Z3830,Z7699,Z525⟩,⟨(R Z1434 u12 12),(R (R Z5061 u14 14) u78 78),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2205,Z5527,Z2205,Z2205⟩,⟨Z2982,Z6570,Z2982,Z2982⟩⟩,⟨⟨Z900,(R (R Z4153 u14 14) u78 78),Z900,Z900⟩,⟨(R u93 Z1580 93),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),Z5669,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3087,(R (R Z6849 u44 44) u108 108),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3464,Z7206,(R u65 Z129 65)⟩,⟨Z1147,(R Z4560 u103 103),Z1147,Z1147⟩,⟨Z1847,(R Z5260 u103 103),Z1847,Z1847⟩,⟨Z2644,Z5960,Z2644,Z2644⟩⟩,⟨⟨(R Z352 u103 103),Z3680,(R (R (R Z7571 u24 24) u44 44) u108 108),(R Z352 u103 103)⟩,⟨Z1352,Z4826,Z1352,Z1352⟩,⟨Z2041,(R Z5376 u84 84),Z2041,Z2041⟩,⟨Z2828,Z6396,Z2828,Z2828⟩⟩,⟨⟨Z550,Z3875,(R (R Z7750 u44 44) u108 108),Z550⟩,⟨(R u29 Z1472 29),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2240 u108 108),(R Z5551 u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2999,(R (R Z6632 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z943,(R (R Z4170 u14 14) u78 78),Z943,Z943⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5148 u14 14) u78 78),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2492 49),Z5718,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3181 u64 64),(R Z6947 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3211,(R Z6959 u24 24),(R u1 Z6 1)⟩,⟨Z962,(R (R Z4180 u14 14) u78 78),Z962,Z962⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5155 u14 14) u78 78),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2507 113),(R Z5727 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z164,Z3491,(R (R Z7241 u44 44) u108 108),Z164⟩,⟨(R Z1170 u24 24),(R Z4638 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1856,Z5267,Z1856,Z1856⟩,⟨Z2652,Z5980,Z2652,Z2652⟩⟩,⟨⟨Z366,Z3691,(R (R Z7581 u44 44) u108 108),Z366⟩,⟨Z1357,Z4831,Z1357,Z1357⟩,⟨(R Z2053 u56 56),(R Z5383 u84 84),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6412,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z564,Z3880,Z7770,Z564⟩,⟨(R u29 Z1477 29),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2300 45),(R Z5561 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3006,Z6656,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 (R u120 Z3295 120) 128),(R (R Z7002 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1004,(R Z4254 u84 84),Z1004,Z1004⟩,⟨Z1737,(R (R Z5173 u14 14) u78 78),Z1737,Z1737⟩,⟨(R u49 Z2524 49),(R Z5761 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z244,Z3542,(R (R (R Z7336 u24 24) u44 44) u108 108),Z244⟩,⟨Z1199,(R (R Z4758 u14 14) u78 78),Z1199,Z1199⟩,⟨Z1924,Z5302,Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6052,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,Z3759,(R (R (R Z7636 u24 24) u44 44) u108 108),Z392⟩,⟨Z1388,Z4858,Z1388,Z1388⟩,⟨(R u45 Z2095 45),(R Z5410 u84 84),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u49 Z2895 49),(R (R (R Z6466 u24 24) u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z745 u16 16),Z4022,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5101 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),(R Z5600 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3038,(R Z6794 u24 24),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3323,Z7086,(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z4336,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1770,(R Z5196 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2557 113),Z5797,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z296,Z3596,Z7498,Z296⟩,⟨(R u93 Z1281 93),(R Z4776 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1965,(R Z5338 u84 84),Z1965,Z1965⟩,⟨(R u120 Z2764 120),Z6136,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3810,(R (R (R Z7670 u24 24) u44 44) u108 108),(R (R Z480 u12 12) u14 14)⟩,⟨Z1413,Z4887,Z1413,Z1413⟩,⟨Z2179,(R Z5483 u103 103),Z2179,Z2179⟩,⟨Z2958,Z6536,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z4139 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1553,(R (R Z5118 u14 14) u78 78),Z1553,Z1553⟩,⟨(R Z2381 u78 78),Z5644,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3067,(R Z6825 u24 24),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3399,Z7122,(R u1 Z102 1)⟩,⟨Z1133,Z4458,Z1133,Z1133⟩,⟨Z1822,Z5230,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z5844,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z323,Z3644,(R (R Z7546 u44 44) u108 108),Z323⟩,⟨Z1330,Z4800,Z1330,Z1330⟩,⟨Z1998,(R Z5362 u84 84),Z1998,Z1998⟩,⟨Z2802,Z6352,Z2802,Z2802⟩⟩,⟨⟨(R Z536 u12 12),Z3856,(R (R Z7714 u44 44) u108 108),(R Z536 u12 12)⟩,⟨Z1443,(R (R Z5066 u14 14) u78 78),Z1443,Z1443⟩,⟨(R Z2214 u44 44),(R Z5534 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2988,Z6584,Z2988,Z2988⟩⟩,⟨⟨Z926,(R (R (R Z4158 u14 14) u78 78) u103 103),Z926,Z926⟩,⟨(R u93 Z1592 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,(R Z5684 u103 103),Z2435,Z2435⟩,⟨(R Z3102 u108 108),Z6869,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3234 u64 64),(R Z6971 u24 24),(R u1 Z18 1)⟩,⟨(R Z983 u84 84),(R (R Z4186 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5159 u14 14) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z5735,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3503,(R (R Z7272 u44 44) u108 108),(R u76 Z178 76)⟩,⟨Z1177,Z4692,Z1177,Z1177⟩,⟨(R Z1866 u108 108),Z5282,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2662,Z5992,Z2662,Z2662⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3708,Z7585,(R (R Z378 u16 16) u24 24)⟩,⟨Z1362,Z4839,Z1362,Z1362⟩,⟨Z2067,(R Z5388 u84 84),Z2067,Z2067⟩,⟨(R u120 Z2876 120),Z6426,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z3884,(R (R Z7779 u44 44) u108 108),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1486 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),Z5569,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3015,Z6680,Z3015,Z3015⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3300 128),(R (R Z7018 u44 44) u108 108),Z35⟩,⟨(R Z1011 u24 24),(R Z4270 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1752,(R (R Z5178 u14 14) u78 78),Z1752,Z1752⟩,⟨(R u49 Z2528 49),(R Z5767 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z263,Z3566,(R (R Z7363 u44 44) u108 108),Z263⟩,⟨(R u120 Z1231 120),(R (R Z4762 u14 14) u78 78),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1943,Z5311,Z1943,Z1943⟩,⟨Z2742,Z6068,Z2742,Z2742⟩⟩,⟨⟨Z398,Z3763,(R Z7640 u24 24),Z398⟩,⟨Z1395,Z4865,Z1395,Z1395⟩,⟨(R u109 Z2115 109),(R Z5417 u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R Z6476 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z750,(R (R Z4122 u14 14) u78 78),Z750,Z750⟩,⟨(R u29 Z1502 29),(R (R Z5105 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z5606,Z2329,Z2329⟩,⟨Z3044,Z6801,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3333,(R Z7095 u24 24),(R u65 Z68 65)⟩,⟨Z1102,Z4381,Z1102,Z1102⟩,⟨Z1799,(R Z5203 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z5809,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3616,(R Z7509 u24 24),Z300⟩,⟨(R u93 Z1293 93),Z4782,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,(R Z5342 u84 84),Z1971,Z1971⟩,⟨(R u120 Z2772 120),Z6180,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z495,Z3816,(R Z7682 u24 24),Z495⟩,⟨Z1418,Z4901,Z1418,Z1418⟩,⟨(R Z2184 u108 108),Z5508,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2964,(R (R Z6544 u44 44) u108 108),Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4144 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),(R (R Z5122 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z5653,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6831,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3424,(R (R Z7145 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1139,Z4494,Z1139,Z1139⟩,⟨Z1830,Z5240,Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z5856,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z340,Z3651,(R (R Z7550 u44 44) u108 108),Z340⟩,⟨Z1342,Z4812,Z1342,Z1342⟩,⟨Z2030,(R Z5366 u84 84),Z2030,Z2030⟩,⟨(R Z2809 u56 56),Z6368,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u76 Z542 76),Z3861,Z7720,(R u76 Z542 76)⟩,⟨Z1452,(R (R Z5071 u14 14) u78 78),Z1452,Z1452⟩,⟨Z2232,Z5539,Z2232,Z2232⟩,⟨Z2992,(R (R Z6604 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4163 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1604,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1604,Z1604⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5706,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6894 u44 44) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3243 128),Z6982,(R u65 Z22 65)⟩,⟨Z988,Z4210,Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5164 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z5744,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3527,Z7307,Z194⟩,⟨Z1186,Z4708,Z1186,Z1186⟩,⟨(R Z1870 u108 108),(R Z5287 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2678 u84 84),(R (R Z6002 u44 44) u108 108),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z382,Z3722,Z7606,Z382⟩,⟨Z1376,Z4844,Z1376,Z1376⟩,⟨(R u120 Z2072 120),(R (R Z5394 u84 84) u103 103),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u128 (R u120 Z2880 120) 128),Z6440,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z3979 u14 14) u78 78),(R (R Z7800 u44 44) u108 108),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1490 93),(R (R Z5092 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z5580,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3028,Z6723,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R u120 Z3304 120) 128),Z7055,(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),(R Z4280 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,(R (R Z5184 u14 14) u78 78),Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z5781,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z277,Z3581,(R (R Z7379 u44 44) u108 108),Z277⟩,⟨(R u120 Z1242 120),(R (R Z4767 u14 14) u78 78),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1948,(R Z5322 u84 84),Z1948,Z1948⟩,⟨Z2752,Z6084,Z2752,Z2752⟩⟩,⟨⟨(R u1 Z408 1),Z3769,(R Z7652 u24 24),(R u1 Z408 1)⟩,⟨Z1404,Z4873,Z1404,Z1404⟩,⟨(R u109 Z2128 109),Z5441,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z6496,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z776,(R (R (R Z4128 u14 14) u78 78) u84 84),Z776,Z776⟩,⟨(R u29 Z1509 29),(R (R Z5109 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),Z5614,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3048,(R (R Z6811 u44 44) u108 108),Z3048,Z3048⟩⟩⟩,⟨⟨⟨Z87,Z3341,Z7105,Z87⟩,⟨(R Z1118 u24 24),Z4402,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1812 u103 103),(R Z5214 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2586 49),(R Z5820 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z308,Z3620,Z7517,Z308⟩,⟨Z1309,(R Z4787 u84 84),Z1309,Z1309⟩,⟨Z1975,(R Z5350 u84 84),Z1975,Z1975⟩,⟨(R u120 Z2776 120),(R (R Z6208 u44 44) u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z505,Z3823,Z7691,Z505⟩,⟨Z1426,(R (R Z5058 u14 14) u78 78),Z1426,Z1426⟩,⟨(R Z2188 u108 108),Z5521,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2976,Z6556,Z2976,Z2976⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4148 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5127 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z5658,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3082,Z6840,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R (R Z7154 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1144,Z4550,Z1144,Z1144⟩,⟨(R Z1843 u44 44),Z5253,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2626,Z5874,Z2626,Z2626⟩⟩,⟨⟨(R Z349 u103 103),Z3668,Z7561,(R Z349 u103 103)⟩,⟨Z1348,Z4823,Z1348,Z1348⟩,⟨Z2035,(R Z5373 u84 84),Z2035,Z2035⟩,⟨(R u120 Z2818 120),Z6384,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u76 Z546 76),Z3868,Z7742,(R u76 Z546 76)⟩,⟨(R u29 Z1469 29),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2237 u108 108),(R Z5543 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2996,Z6616,Z2996,Z2996⟩⟩,⟨⟨Z934,(R (R Z4167 u14 14) u78 78),Z934,Z934⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5145 u14 14) u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5714,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6924,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3291 128),Z6986,(R u65 Z26 65)⟩,⟨Z997,Z4234,Z997,Z997⟩,⟨Z1730,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1730,Z1730⟩,⟨(R u113 Z2520 113),Z5751,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3533,Z7314,(R u65 Z227 65)⟩,⟨Z1195,(R (R Z4754 u14 14) u78 78),Z1195,Z1195⟩,⟨(R u109 Z1905 109),Z5295,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2694 49),Z6008,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u80 Z387 80),Z3739,Z7618,(R u80 Z387 80)⟩,⟨Z1382,Z4849,Z1382,Z1382⟩,⟨Z2083,(R Z5400 u84 84),Z2083,Z2083⟩,⟨(R u128 (R u120 Z2884 120) 128),(R Z6452 u24 24),(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3990,(R (R Z7820 u44 44) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z5591,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3033,(R Z6736 u24 24),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3313 128),Z7066,(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),(R Z4294 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1761,(R (R Z5191 u14 14) u78 78),Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R Z5791 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z289,Z3589,Z7490,Z289⟩,⟨Z1254,Z4772,Z1254,Z1254⟩,⟨Z1957,(R Z5330 u84 84),Z1957,Z1957⟩,⟨(R Z2757 u56 56),Z6116,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3794,(R Z7662 u24 24),(R u65 Z446 65)⟩,⟨Z1409,(R Z4880 u103 103),Z1409,Z1409⟩,⟨(R Z2157 u44 44),(R Z5465 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2947,Z6516,Z2947,Z2947⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4134 u14 14) u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1531 93),(R (R Z5114 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),(R Z5627 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3052,(R Z6818 u24 24),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3390,(R Z7112 u24 24),(R u1 Z92 1)⟩,⟨Z1124,Z4422,Z1124,Z1124⟩,⟨(R Z1817 u103 103),Z5223,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),(R Z5830 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z315,Z3637,(R (R Z7532 u44 44) u108 108),Z315⟩,⟨Z1323,(R (R Z4791 u84 84) u103 103),Z1323,Z1323⟩,⟨Z1987,(R (R Z5355 u84 84) u103 103),Z1987,Z1987⟩,⟨Z2780,Z6260,Z2780,Z2780⟩⟩,⟨⟨Z531,Z3833,(R (R Z7705 u44 44) u108 108),Z531⟩,⟨(R Z1436 u12 12),(R (R Z5062 u14 14) u78 78),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2209,Z5529,Z2209,Z2209⟩,⟨Z2984,Z6572,Z2984,Z2984⟩⟩,⟨⟨Z901,(R (R Z4154 u14 14) u78 78),Z901,Z901⟩,⟨(R u93 Z1581 93),(R (R Z5131 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z5671,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 Z3089 128),(R (R Z6856 u44 44) u108 108),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,(R (R Z7208 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1148,Z4580,Z1148,Z1148⟩,⟨Z1848,Z5261,Z1848,Z1848⟩,⟨Z2648,Z5968,Z2648,Z2648⟩⟩,⟨⟨Z353,Z3684,(R Z7572 u24 24),Z353⟩,⟨Z1353,Z4827,Z1353,Z1353⟩,⟨Z2043,(R Z5379 u84 84),Z2043,Z2043⟩,⟨Z2831,(R Z6402 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z551,Z3876,(R (R Z7751 u44 44) u108 108),Z551⟩,⟨(R u29 Z1473 29),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,Z5554,Z2241,Z2241⟩,⟨Z3000,(R (R Z6636 u44 44) u108 108),Z3000,Z3000⟩⟩,⟨⟨Z953,(R (R Z4171 u14 14) u78 78),Z953,Z953⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2493 49),Z5720,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3182 u64 64),Z6948,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3229,Z6960,(R u1 Z9 1)⟩,⟨Z979,(R (R Z4182 u14 14) u78 78),Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5156 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),(R Z5729 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3495,(R (R Z7250 u44 44) u108 108),(R Z165 u12 12)⟩,⟨(R Z1171 u24 24),(R Z4646 u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1857,Z5272,Z1857,Z1857⟩,⟨(R Z2653 u56 56),(R Z5982 u24 24),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3696,Z7582,(R (R Z374 u16 16) u24 24)⟩,⟨Z1358,Z4835,Z1358,Z1358⟩,⟨(R Z2054 u56 56),(R Z5384 u84 84),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 Z2873 120),Z6416,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z3881,(R (R Z7776 u44 44) u108 108),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1483 29),(R (R (R Z5085 u14 14) u78 78) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2301 45),(R Z5563 u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3009,Z6660,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3297 128),(R (R Z7009 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z1005,(R Z4258 u84 84),Z1005,Z1005⟩,⟨Z1749,(R (R Z5175 u14 14) u78 78),Z1749,Z1749⟩,⟨(R u49 Z2525 49),(R Z5762 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,Z3543,(R (R Z7346 u44 44) u108 108),Z247⟩,⟨Z1200,(R (R Z4759 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1936,Z5304,Z1936,Z1936⟩,⟨(R u113 Z2720 113),(R Z6056 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z393 80),Z3760,(R Z7637 u24 24),(R u80 Z393 80)⟩,⟨Z1390,Z4859,Z1390,Z1390⟩,⟨(R u45 Z2096 45),(R Z5411 u84 84),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u49 Z2907 49),(R (R (R Z6468 u24 24) u44 44) u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z746 u16 16),Z4038,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z5601,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3041,Z6795,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,(R (R Z7088 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u93 Z1088 93),Z4350,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1788,(R Z5197 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2558 113),Z5800,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3613,(R Z7501 u24 24),(R Z297 u78 78)⟩,⟨(R u93 Z1286 93),Z4777,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,(R Z5339 u84 84),Z1967,Z1967⟩,⟨Z2768,Z6140,Z2768,Z2768⟩⟩,⟨⟨(R Z483 u12 12),Z3811,(R (R (R Z7671 u24 24) u44 44) u108 108),(R Z483 u12 12)⟩,⟨Z1414,Z4888,Z1414,Z1414⟩,⟨Z2180,Z5500,Z2180,Z2180⟩,⟨Z2959,Z6538,Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4140 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z5645,Z2382,Z2382⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6826 u24 24),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3413,Z7126,(R u1 Z103 1)⟩,⟨Z1134,Z4470,Z1134,Z1134⟩,⟨Z1824,Z5232,Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z5845,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z329,Z3645,(R (R Z7547 u44 44) u108 108),Z329⟩,⟨Z1335,(R Z4805 u103 103),Z1335,Z1335⟩,⟨Z1999,(R Z5363 u84 84),Z1999,Z1999⟩,⟨Z2804,(R Z6356 u24 24),Z2804,Z2804⟩⟩,⟨⟨(R Z537 u12 12),Z3857,(R (R Z7715 u44 44) u108 108),(R Z537 u12 12)⟩,⟨(R u76 Z1445 76),(R (R Z5067 u14 14) u78 78),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2229,Z5535,Z2229,Z2229⟩,⟨Z2989,Z6588,Z2989,Z2989⟩⟩,⟨⟨Z927,(R (R (R Z4159 u14 14) u78 78) u103 103),Z927,Z927⟩,⟨(R u93 Z1593 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5688,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3105,Z6871,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3235 u64 64),(R Z6974 u24 24),(R u65 Z19 65)⟩,⟨(R Z984 u84 84),(R (R Z4187 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5160 u14 14) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z5736,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3505,(R (R Z7273 u44 44) u108 108),(R u76 Z182 76)⟩,⟨Z1180,Z4698,Z1180,Z1180⟩,⟨Z1867,Z5283,Z1867,Z1867⟩,⟨(R u120 Z2665 120),Z5996,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3716,(R (R Z7590 u44 44) u108 108),(R (R Z379 u16 16) u24 24)⟩,⟨Z1368,Z4840,Z1368,Z1368⟩,⟨(R u120 Z2068 120),(R Z5389 u84 84),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6428,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z3885,(R (R Z7797 u44 44) u108 108),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1487 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z5574,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3016,Z6717,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R u120 Z3301 120) 128),(R (R Z7019 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R Z1014 u24 24),(R Z4275 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1753,(R (R Z5180 u14 14) u78 78),Z1753,Z1753⟩,⟨(R u49 Z2529 49),Z5771,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z266,Z3572,(R (R Z7370 u44 44) u108 108),Z266⟩,⟨(R u120 Z1236 120),(R (R Z4763 u14 14) u78 78),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1945,(R Z5314 u84 84),Z1945,Z1945⟩,⟨Z2743,(R (R Z6074 u44 44) u108 108),Z2743,Z2743⟩⟩,⟨⟨(R u80 Z399 80),Z3764,(R Z7641 u24 24),(R u80 Z399 80)⟩,⟨Z1396,Z4866,Z1396,Z1396⟩,⟨(R u109 Z2116 109),Z5426,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R Z6480 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4123 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1504 29),(R (R Z5106 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),(R Z5609 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3045,Z6803,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3335,Z7096,(R u65 Z69 65)⟩,⟨Z1114,(R Z4390 u103 103),Z1114,Z1114⟩,⟨Z1800,(R Z5205 u84 84),Z1800,Z1800⟩,⟨(R u49 Z2577 49),Z5810,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z302,Z3617,Z7513,Z302⟩,⟨(R u93 Z1299 93),Z4783,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1972,(R Z5345 u84 84),Z1972,Z1972⟩,⟨(R u120 Z2773 120),(R Z6188 u24 24),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z499 76),Z3818,Z7688,(R u76 Z499 76)⟩,⟨Z1420,Z4902,Z1420,Z1420⟩,⟨(R Z2185 u108 108),Z5510,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2965,Z6546,Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4145 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z5124 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z5654,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z6832 u44 44) u108 108),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3427,Z7149,(R u65 Z117 65)⟩,⟨Z1140,Z4512,Z1140,Z1140⟩,⟨Z1831,Z5242,Z1831,Z1831⟩,⟨(R u113 Z2615 113),Z5866,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z343,Z3656,Z7552,Z343⟩,⟨Z1343,Z4813,Z1343,Z1343⟩,⟨Z2031,(R Z5368 u84 84),Z2031,Z2031⟩,⟨(R Z2810 u56 56),(R (R Z6376 u44 44) u108 108),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u76 Z543 76),Z3863,Z7733,(R u76 Z543 76)⟩,⟨(R u76 Z1455 76),(R (R Z5072 u14 14) u78 78),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2233,Z5540,Z2233,Z2233⟩,⟨Z2993,Z6606,Z2993,Z2993⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4164 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1606,(R (R Z5141 u14 14) u78 78),Z1606,Z1606⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5708,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6905 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3245 128),Z6983,(R u65 Z23 65)⟩,⟨Z991,Z4216,Z991,Z991⟩,⟨Z1712,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z5745,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3528,Z7309,(R u1 Z207 1)⟩,⟨Z1187,(R (R Z4751 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1871,(R Z5289 u103 103),Z1871,Z1871⟩,⟨Z2681,(R (R Z6003 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u80 Z384 80),Z3724,(R (R Z7612 u44 44) u108 108),(R u80 Z384 80)⟩,⟨Z1378,Z4846,Z1378,Z1378⟩,⟨(R u120 Z2073 120),(R (R Z5395 u84 84) u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u128 (R u120 Z2881 120) 128),Z6444,(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z3980 u14 14) u78 78),(R (R Z7801 u44 44) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1491 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z5585,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3029,(R (R Z6724 u44 44) u108 108),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R u120 Z3305 120) 128),(R Z7056 u24 24),(R u1 Z41 1)⟩,⟨(R u29 Z1050 29),(R (R Z4282 u84 84) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1758,(R (R Z5185 u14 14) u78 78),Z1758,Z1758⟩,⟨(R u113 Z2550 113),Z5782,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z283,Z3582,(R (R Z7380 u44 44) u108 108),Z283⟩,⟨(R u120 Z1243 120),(R Z4768 u84 84),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1950,(R Z5324 u84 84),Z1950,Z1950⟩,⟨Z2753,Z6088,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z420 1),Z3773,(R (R (R Z7653 u24 24) u44 44) u108 108),(R u1 Z420 1)⟩,⟨Z1406,Z4874,Z1406,Z1406⟩,⟨Z2133,Z5449,Z2133,Z2133⟩,⟨(R u113 Z2939 113),(R (R Z6508 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4130 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5110 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),(R Z5617 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3049,Z6812,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3357,(R Z7107 u24 24),(R u1 Z89 1)⟩,⟨(R Z1119 u24 24),Z4409,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1813 u103 103),Z5217,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),(R Z5822 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z309,Z3632,Z7518,Z309⟩,⟨Z1316,(R Z4788 u84 84),Z1316,Z1316⟩,⟨Z1976,(R Z5352 u84 84),Z1976,Z1976⟩,⟨Z2777,Z6224,Z2777,Z2777⟩⟩,⟨⟨(R Z510 u78 78),Z3824,Z7697,(R Z510 u78 78)⟩,⟨Z1428,(R (R Z5059 u14 14) u78 78),Z1428,Z1428⟩,⟨Z2189,Z5522,Z2189,Z2189⟩,⟨Z2978,Z6560,Z2978,Z2978⟩⟩,⟨⟨Z883,(R (R Z4151 u14 14) u78 78),Z883,Z883⟩,⟨(R u29 Z1568 29),(R (R Z5128 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2396 45),Z5662,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3083 128),(R (R Z6841 u44 44) u108 108),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R (R Z7155 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1145,Z4556,Z1145,Z1145⟩,⟨(R Z1844 u44 44),Z5255,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2628,Z5938,Z2628,Z2628⟩⟩,⟨⟨(R Z350 u103 103),Z3672,(R Z7567 u24 24),(R Z350 u103 103)⟩,⟨Z1350,Z4824,Z1350,Z1350⟩,⟨Z2037,(R (R Z5374 u84 84) u103 103),Z2037,Z2037⟩,⟨(R u120 Z2820 120),Z6388,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u76 Z547 76),Z3873,(R (R Z7748 u44 44) u108 108),(R u76 Z547 76)⟩,⟨(R u29 Z1470 29),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2238 u108 108),Z5546,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2997,Z6620,Z2997,Z2997⟩⟩,⟨⟨Z936,(R (R Z4168 u14 14) u78 78),Z936,Z936⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5146 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),Z5716,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3158,(R (R Z6925 u44 44) u108 108),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u120 Z3292 120) 128),Z6987,(R u65 Z27 65)⟩,⟨Z998,Z4236,Z998,Z998⟩,⟨Z1733,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2521 113),(R Z5753 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3536,Z7318,(R u65 Z232 65)⟩,⟨Z1196,(R (R Z4755 u14 14) u78 78),Z1196,Z1196⟩,⟨(R u109 Z1906 109),Z5296,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),Z6012,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3741,Z7620,(R u80 Z388 80)⟩,⟨Z1383,Z4850,Z1383,Z1383⟩,⟨(R u45 Z2084 45),(R Z5401 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2885 120),(R Z6456 u24 24),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3998,(R (R Z7821 u44 44) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),Z5593,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3034,Z6737,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3318,Z7082,(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R Z4310 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,(R (R Z5192 u14 14) u78 78),Z1762,Z1762⟩,⟨(R u113 Z2554 113),(R Z5793 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z292,Z3591,(R (R Z7494 u44 44) u108 108),Z292⟩,⟨(R u29 Z1255 29),Z4773,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1960,(R (R Z5332 u84 84) u103 103),Z1960,Z1960⟩,⟨(R Z2758 u56 56),(R Z6122 u24 24),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3795,(R (R (R Z7667 u24 24) u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1410,(R Z4881 u103 103),Z1410,Z1410⟩,⟨(R Z2159 u44 44),Z5468,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2950,Z6524,Z2950,Z2950⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4136 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),(R Z5629 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3054,(R Z6821 u24 24),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3392,(R Z7116 u24 24),(R u1 Z99 1)⟩,⟨Z1127,Z4426,Z1127,Z1127⟩,⟨Z1818,Z5224,Z1818,Z1818⟩,⟨(R u49 Z2591 49),(R Z5831 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z317,Z3639,Z7535,Z317⟩,⟨Z1327,(R Z4794 u84 84),Z1327,Z1327⟩,⟨Z1989,(R Z5358 u84 84),Z1989,Z1989⟩,⟨Z2785,(R (R Z6268 u44 44) u108 108),Z2785,Z2785⟩⟩,⟨⟨(R Z533 u12 12),Z3847,Z7706,(R Z533 u12 12)⟩,⟨(R Z1437 u12 12),(R (R Z5063 u14 14) u78 78),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2210 u44 44),Z5531,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2985,(R (R Z6576 u44 44) u108 108),Z2985,Z2985⟩⟩,⟨⟨Z906,(R (R Z4155 u14 14) u78 78),Z906,Z906⟩,⟨(R u93 Z1583 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),Z5675,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3091 128),Z6857,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨Z139,Z3467,(R (R Z7220 u44 44) u108 108),Z139⟩,⟨Z1161,(R Z4592 u103 103),Z1161,Z1161⟩,⟨Z1850,Z5262,Z1850,Z1850⟩,⟨(R Z2649 u56 56),Z5974,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z354,Z3688,(R Z7575 u24 24),Z354⟩,⟨Z1354,Z4828,Z1354,Z1354⟩,⟨Z2045,(R Z5380 u84 84),Z2045,Z2045⟩,⟨(R Z2839 u103 103),(R Z6404 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z554,Z3877,(R (R Z7752 u44 44) u108 108),Z554⟩,⟨(R u29 Z1474 29),(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z5556,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3003,(R (R Z6640 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨Z958,(R (R Z4172 u14 14) u78 78),Z958,Z958⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5151 u14 14) u78 78),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2498 49),Z5723,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u128 Z3195 128),Z6950,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38182 ok38182)
