import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s25087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960827043856) (lf 57349) (lf 57349)) (node (lf 1044936279962468488) (lf 90169080578056) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 112713566560397) (lf 16309182643)) (node (node (lf 1138699) (lf 95668786282536) (lf 1138699) (lf 1138699)) (node (lf 103916265447589) (lf 6125057700878335901710) (lf 103916265447589) (lf 103916265447589)) (lf 12618104422856248672278) (lf 1121531563521933496)) (node (node (lf 12013723795) (lf 7379517380278345973806) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184553) (lf 8707745998485074772004) (lf 136902151184553) (lf 136902151184553)) (lf 133056612319460) (lf 3162407)) (node (node (lf 1843359) (lf 116561118134336) (lf 1843359) (lf 1843359)) (node (lf 125908377215173) (lf 130854232637496) (lf 125908377215173) (lf 125908377215173)) (lf 9150666052579047833768) (lf 3342711))) (node (node (node (lf 4630618117) (lf 8855401004873196158992) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 114358336749576) (lf 103915460010125) (lf 103915460010125)) (lf 1712209) (lf 2023543)) (node (node (lf 81000834017446539126980612) (lf 109962437656616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424767508503) (lf 114358739402766) (lf 65424767508503) (lf 65424767508503)) (lf 1558297154291384394) (lf 16712081633)) (node (node (lf 1237015) (lf 7379517383576880857140) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 8560118003799113007142) (lf 1548349) (lf 1548349)) (lf 16443547845) (lf 3309881)) (node (node (lf 125906229502117) (lf 139651399532616) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520135) (lf 114362497499206) (lf 127007083520135) (lf 127007083520135)) (lf 132507057823949) (lf 7526983229984559317008))) (node (node (node (lf 2617319431) (lf 94568603549726) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971407) (lf 8707800026287440527368) (lf 131403384971407) (lf 131403384971407)) (lf 132506252353737) (lf 136905775440055)) (node (node (lf 25840603766799) (lf 136350717116456) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010591510958326464662) (lf 129752305074196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832804045) (lf 3482023)) (node (node (lf 14429642887) (lf 1474612) (lf 14429642887) (lf 14429642887)) (node (lf 4228309023) (lf 134153572876356) (lf 4228309023) (lf 4228309023)) (lf 16040911047) (lf 3260743)) (node (node (lf 127005875314855) (lf 139652204838996) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 135255500439656) (lf 57729259970569) (lf 57729259970569)) (lf 140203907735727) (lf 6641602564839673528336))) (node (node (node (lf 7305658333200028598407) (lf 131951999451166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 1146892) (lf 16308936883) (lf 16308936883)) (lf 64327135043605) (lf 66528440393785)) (node (node (lf 44531361898509) (lf 112161729380396) (lf 44531361898509) (lf 44531361898509)) (node (lf 11511308765289750364200) (lf 129752439291926) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 193520556818524) (lf 3277079)) (node (node (lf 156134677839884) (lf 1490998) (lf 156134677839884) (lf 156134677839884)) (node (lf 1441187619047702584) (lf 134155988795496) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 136904835915977) (lf 3440993)) (node (node (lf 31338833158153) (lf 139652204838996) (lf 31338833158153) (lf 31338833158153)) (lf 1044949476249747592) (lf 1657386792527921232) (lf 9150395787665754980368)))) (node (node (node (node (lf 1106053) (lf 112159850332176) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 8707601867903835865096) (lf 11745468587) (lf 11745468587)) (lf 130306960662733) (lf 136905641320661)) (node (node (lf 13624254603) (lf 98967321215016) (lf 13624254603) (lf 13624254603)) (node (lf 134702859460773) (lf 6789149494732342476814) (lf 134702859460773) (lf 134702859460773)) (lf 135804653068487) (lf 1720444884026638398)) (node (node (lf 1220629) (lf 9371765740242601426990) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 134151425392676) (lf 516157) (lf 516157)) (lf 7047258149) (lf 3309863)) (node (node (lf 123158188507280) (lf 1572928) (lf 123158188507280) (lf 123158188507280)) (node (lf 117111747289221) (lf 8781695115361749106744) (lf 117111747289221) (lf 117111747289221)) (lf 15906726091) (lf 3539321))) (node (node (node (lf 9463472261) (lf 9372062961325334003728) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674276) (lf 134149546344456) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 62128917192781) (lf 69826975260759)) (node (node (lf 95117487743109) (lf 112161460944936) (lf 95117487743109) (lf 95117487743109)) (node (lf 93696104730989123407855638) (lf 130851414065166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827027) (lf 139654621692096)) (node (node (lf 47832447049751) (lf 7379562419573154644020) (lf 47832447049751) (lf 47832447049751)) (node (lf 499765) (lf 8560226090190170095654) (lf 499765) (lf 499765)) (lf 7449944167) (lf 3375425)) (node (node (lf 1026915284316102788) (lf 136353133035596) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 126457260597382) (lf 129755660517446) (lf 126457260597382) (lf 126457260597382)) (lf 1080994218402152652) (lf 86871082516496))) (node (node (node (lf 4764917767) (lf 98966650126366) (lf 4764917767) (lf 4764917767)) (node (lf 131404458745999) (lf 135249057988616) (lf 131404458745999) (lf 131404458745999)) (lf 1080987069898621072) (lf 135805995245751)) (node (node (lf 96216999387275) (lf 7527082324569524437036) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653869361651826838) (lf 9076536757075279380502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8523620447) (lf 3178761)) (node (node (lf 118208171532423) (lf 9372062981116543303732) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341855) (lf 127557308317776) (lf 8523341855) (lf 8523341855)) (lf 15503777959) (lf 3244363)) (node (node (lf 819750800968704134) (lf 131956428636256) (lf 819750800968704134) (lf 819750800968704134)) (lf 128106595147973) (lf 9372026984762366017710) (lf 7822194185559232315408))) (node (node (node (lf 79791760605864921497911300) (lf 116558836432926) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1089971177462849682) (lf 7674674273965792755724) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 117112149942421) (lf 1693419988264583224)) (node (node (lf 1225023080250851340) (lf 116559775957036) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 136901614297269) (lf 6789149506826970382372) (lf 136901614297269) (lf 136901614297269)) (lf 1843423) (lf 3440925)) (node (node (lf 1302559) (lf 9150593966940080570422) (lf 1302559) (lf 1302559)) (node (lf 175926223011896) (lf 134156391448686) (lf 175926223011896) (lf 175926223011896)) (lf 132506789388457) (lf 3539297)) (node (node (lf 10920940896786378440712) (lf 76974940848136) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 13758980235) (lf 16175194321) (lf 7822239221555506102288)))) (node (node (node (node (lf 1204359) (lf 123154966773776) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 7674593206973476683784) (lf 15772016811) (lf 15772016811)) (lf 121509793800333) (lf 136905641205941)) (node (node (lf 909820592747806859) (lf 9150404808059149271080) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9002857885867424759972) (lf 101164599672846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 999917328870719638) (lf 17114718399)) (node (node (lf 12147925139) (lf 116559910174766) (lf 12147925139) (lf 12147925139)) (node (lf 1414164371881738282) (lf 101166210285606) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 6778560549) (lf 3359023)) (node (node (lf 10773348927599102173188) (lf 131954281152576) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1026932878649892996) (lf 114362363281476) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15772246187) (lf 3359103))) (node (node (node (lf 11074117765) (lf 7379454321087469649950) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763625100) (lf 8707691939896383438856) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 53331750363153) (lf 113039213253971785714155574)) (node (node (lf 774698310208405636) (lf 9371864816135868874792) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101717107859607) (lf 90169885884436) (lf 101717107859607) (lf 101717107859607)) (lf 6510321749) (lf 3162371)) (node (node (lf 10256777044239291965446) (lf 9150485879449511854132) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685058221) (lf 134151559610406) (lf 12685058221) (lf 12685058221)) (lf 7449927719) (lf 3506497)) (node (node (lf 30239724216359) (lf 116561923440716) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 127557308317776) (lf 44535120453701) (lf 44535120453701)) (lf 1080994217999302828) (lf 7084306408210998558736))) (node (node (node (lf 11208302727) (lf 9371765731446508404766) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260750) (lf 78074720927756) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 14430150867) (lf 135805189939383)) (node (node (lf 6420178585566483398790) (lf 100067101294636) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 66524279136309) (lf 114359276273686) (lf 66524279136309) (lf 66524279136309)) (lf 8523603999) (lf 3178765)) (node (node (lf 1237141) (lf 105565330604086) (lf 1237141) (lf 1237141)) (node (lf 12819292335) (lf 135253889826896) (lf 12819292335) (lf 12819292335)) (lf 66527500509225) (lf 3391829)) (node (node (lf 1035927981531652230) (lf 1966192) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 128106595147913) (lf 1144045712696983726) (lf 95667175669776))) (node (node (node (lf 11342520455) (lf 131951999451166) (lf 11342520455) (lf 11342520455)) (node (lf 64325255864341) (lf 8707800028486463782924) (lf 64325255864341) (lf 64325255864341)) (lf 1098999269653364932) (lf 136905775554793)) (node (node (lf 9731956877) (lf 139649520484396) (lf 9731956877) (lf 9731956877)) (node (lf 136901614297257) (lf 101166076067876) (lf 136901614297257) (lf 136901614297257)) (lf 942183) (lf 3359007)) (node (node (lf 10551960982613777367054) (lf 9372062982216054931510) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 7674737348549831868472) (lf 1613893) (lf 1613893)) (lf 136905372803273) (lf 3342697)) (node (node (lf 128105521160359) (lf 6051171642093026263048) (lf 128105521160359) (lf 128105521160359)) (lf 59928820162629) (lf 1085498367919587536) (lf 9371765723749927010320)))) (node (node (node (node (lf 872488965) (lf 139647641436176) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 9002758780282980319240) (lf 59926403915789) (lf 59926403915789)) (lf 8707800064226900869260) (lf 1117027414004498612)) (node (node (lf 3020038157) (lf 7822284270745919422504) (lf 3020038157) (lf 3020038157)) (node (lf 9002857885867424645268) (lf 7674674275065304383502) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9076798001593970114710) (lf 17114800321)) (node (node (lf 14295408773) (lf 139649654702126) (lf 14295408773) (lf 14295408773)) (node (lf 1564851) (lf 134151559610406) (lf 1564851) (lf 1564851)) (lf 15638241445) (lf 3359031)) (node (node (lf 125905692598437) (lf 112163608428616) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504451858438) (lf 129755526299716) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 110016382146554406048989228) (lf 3539327))) (node (node (node (lf 13221798021) (lf 9150341752166807830558) (lf 13221798021) (lf 13221798021)) (node (lf 11142328842320922066958) (lf 7674737322161552801800) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 101553901350691461164236816) (lf 140204444672231)) (node (node (lf 918828891648401540) (lf 1376296) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135801968418967) (lf 101165002326036) (lf 135801968418967) (lf 135801968418967)) (lf 761941) (lf 3260675)) (node (node (lf 10671546503) (lf 112162266251316) (lf 10671546503) (lf 10671546503)) (node (lf 4362592303) (lf 127555697705016) (lf 4362592303) (lf 4362592303)) (lf 16577798375) (lf 3195205)) (node (node (lf 100617059377319) (lf 139651667968076) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 135253889826896) (lf 44535120453641) (lf 44535120453641)) (lf 13503521126143666995246) (lf 8855193839290336739344))) (node (node (node (lf 13355835527) (lf 9150503881753393463326) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 91268860657676) (lf 3691421747) (lf 3691421747)) (lf 14430134419) (lf 9372063017957162926262)) (node (node (lf 783713206245908614) (lf 7527136367765052981292) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737953542185) (lf 8707745990788493377558) (lf 35737953542185) (lf 35737953542185)) (lf 14967038111) (lf 3522833)) (node (node (lf 1220745) (lf 112162400469046) (lf 1220745) (lf 1220745)) (node (lf 17114325167) (lf 1998964) (lf 17114325167) (lf 17114325167)) (lf 108807751456828358694338600) (lf 3359067)) (node (node (lf 57727112241189) (lf 2080894) (lf 57727112241189) (lf 57727112241189)) (lf 1044949476249747652) (lf 62129856913489) (lf 7379508356586416799760))) (node (node (node (lf 11342585993) (lf 7527046293573482151976) (lf 11342585993) (lf 11342585993)) (node (lf 101716973740197) (lf 81373390077966) (lf 101716973740197) (lf 101716973740197)) (lf 1098999269653250196) (lf 136905775456441)) (node (node (lf 1543675923) (lf 139649520484396) (lf 1543675923) (lf 1543675923)) (node (lf 12416622761) (lf 134151425392676) (lf 12416622761) (lf 12416622761)) (lf 1990885) (lf 3178789)) (node (node (lf 14966579343) (lf 109964048269376) (lf 14966579343) (lf 14966579343)) (node (lf 11953940565911115702276) (lf 8707800052675719594040) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 9150666052579048063176) (lf 3457393)) (node (node (lf 828755251310133384) (lf 8559928836122088685576) (lf 828755251310133384) (lf 828755251310133384)) (lf 114912724082885) (lf 16443662547) (lf 9150449830861283524624))))) (node (node (node (node (node (lf 155653) (lf 109960827043856) (lf 155653) (lf 155653)) (node (lf 1044936279962452104) (lf 6789140484234552836104) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 130305886871693) (lf 1108019665060905138)) (node (node (lf 1006739467) (lf 6715425583125804515368) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 90169483231246) (lf 101716973625493) (lf 101716973625493)) (lf 135804116164807) (lf 2089087)) (node (node (lf 14161207443) (lf 100067235512366) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 108862657576996) (lf 16711688377) (lf 16711688377)) (lf 1876069) (lf 3211559)) (node (node (lf 1581201) (lf 123158187999296) (lf 1581201) (lf 1581201)) (node (lf 117111478853765) (lf 134152767569976) (lf 117111478853765) (lf 117111478853765)) (lf 9150666052578913616040) (lf 3424633))) (node (node (node (lf 2483200005) (lf 9150666003643397701648) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884133) (lf 1114120) (lf 130304812884133) (lf 130304812884133)) (lf 53331750395977) (lf 69827109511255)) (node (node (lf 95117487743115) (lf 9150485872852442087464) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633159703) (lf 9002947934765865107470) (lf 65424633159703) (lf 65424633159703)) (lf 1827037) (lf 16712081601)) (node (node (lf 30238650327059) (lf 7527091336166825705524) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575925) (lf 8707745999584586399782) (lf 4362575925) (lf 4362575925)) (lf 16443547813) (lf 3359035)) (node (node (lf 125905692565637) (lf 116561655005256) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044231) (lf 8560226107782356140102) (lf 127008023044231) (lf 127008023044231)) (lf 132507057823917) (lf 86871082516496))) (node (node (node (lf 1543626759) (lf 94568603549726) (lf 1543626759) (lf 1543626759)) (node (lf 105015105872015) (lf 127552476479496) (lf 105015105872015) (lf 105015105872015)) (lf 1008921229187940496) (lf 136905775308983)) (node (node (lf 25840603750411) (lf 9372062974519473537064) (lf 25840603750411) (lf 25840603750411)) (node (lf 9076653869361651925158) (lf 130851816718356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123160135106764) (lf 3514795)) (node (node (lf 14429905047) (lf 139650057355316) (lf 14429905047) (lf 14429905047)) (node (lf 8523341879) (lf 114362497499206) (lf 8523341879) (lf 8523341879)) (lf 16040911015) (lf 3293511)) (node (node (lf 100617059360903) (lf 131955757547606) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 130857722298476) (lf 57729796874249) (lf 57729796874249)) (lf 140203773485231) (lf 7084324422609508073488))) (node (node (node (lf 1122313) (lf 136350046027806) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 127552744914956) (lf 12282388627) (lf 12282388627)) (lf 12544308438262509879364) (lf 66528440295481)) (node (node (lf 44531361898505) (lf 9150503889449974857772) (lf 44531361898505) (lf 44531361898505)) (node (lf 106115288719541) (lf 130851950936086) (lf 106115288719541) (lf 106115288719541)) (lf 1585320401457348688) (lf 3293463)) (node (node (lf 156136825323532) (lf 139650191573046) (lf 156136825323532) (lf 156136825323532)) (node (lf 1441187619047702584) (lf 130857722298476) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 136904835915945) (lf 3473761)) (node (node (lf 57728185999397) (lf 9372063005305799114848) (lf 57728185999397) (lf 57728185999397)) (lf 1044949476249731208) (lf 132507192107241) (lf 98965710602256)))) (node (node (node (node (lf 1138821) (lf 9371864802941729341456) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 9002749773083725561864) (lf 11611234443) (lf 11611234443)) (lf 121510062301325) (lf 136905641320629)) (node (node (lf 11476787339) (lf 7379517376979811090472) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460757) (lf 91268994875406) (lf 134702859460757) (lf 134702859460757)) (lf 122609976533143) (lf 17114783983)) (node (node (lf 5704425491) (lf 7822284274044454305838) (lf 5704425491) (lf 5704425491)) (node (lf 516147) (lf 135250937036836) (lf 516147) (lf 516147)) (lf 7315693637) (lf 3326247)) (node (node (lf 1351717) (lf 139650862661696) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 8781713129760258621496) (lf 125908377182341) (lf 125908377182341)) (lf 15906726059) (lf 3187075))) (node (node (node (lf 11074084997) (lf 139647641436176) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 7674674271766769500168) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53331750395921) (lf 69826975031351)) (node (node (lf 112709673787525) (lf 8855355982071061905448) (lf 112709673787525) (lf 112709673787525)) (node (lf 101717107957927) (lf 134149948997646) (lf 101717107957927) (lf 101717107957927)) (lf 1827019) (lf 139654621561024)) (node (node (lf 10256632915856606773254) (lf 7527136372163099492404) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499757) (lf 127554489745446) (lf 499757) (lf 499757)) (lf 7047274567) (lf 3408193)) (node (node (lf 1026919682362613892) (lf 1671244) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1035945575462789254) (lf 130855172161606) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1080994218402152620) (lf 6346436645261274316816))) (node (node (node (lf 4765048839) (lf 98966650126366) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 8707908112678497615880) (lf 855780147877691534) (lf 855780147877691534)) (lf 8855446076609772716176) (lf 140204310323415)) (node (node (lf 96216999387271) (lf 98967589650476) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076653868811560468630) (lf 91269531746326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510338079) (lf 3211529)) (node (node (lf 118209782210711) (lf 7379562420672666271798) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575607) (lf 129756331606096) (lf 12953575607) (lf 12953575607)) (lf 1908841) (lf 3244369)) (node (node (lf 1035927981531660455) (lf 136354475212896) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 110514274869385) (lf 1080995317913796782) (lf 9150359758868735950864))) (node (node (node (lf 9740205152082650513412) (lf 117658348077086) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1482805) (lf 107761535320076) (lf 1482805) (lf 1482805)) (lf 134705007206597) (lf 1693419988264484920)) (node (node (lf 1225023080250851336) (lf 131952938975276) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12953526455) (lf 91270471270436) (lf 12953526455) (lf 12953526455)) (lf 15101305041) (lf 3473693)) (node (node (lf 1288081172555022350) (lf 9150666024534118629430) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1581247) (lf 135255903092846) (lf 1581247) (lf 1581247)) (lf 136904835899593) (lf 3195235)) (node (node (lf 101716168335525) (lf 6789032397843495747592) (lf 101716168335525) (lf 101716168335525)) (lf 15772246155) (lf 16175177961) (lf 8855256889685120040976)))) (node (node (node (node (lf 1204363) (lf 131951059927056) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 91268592222216) (lf 15771984011) (lf 15771984011)) (lf 130305886822541) (lf 136905641074869)) (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 114358739402766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1108007568553951382) (lf 1148553160883421374)) (node (node (lf 14295408787) (lf 131953073193006) (lf 14295408787) (lf 14295408787)) (node (lf 1564861) (lf 114360350015526) (lf 1564861) (lf 1564861)) (lf 15906709733) (lf 3277107)) (node (node (lf 10773348927599370608644) (lf 136352327729216) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1026937276696404100) (lf 8560226106682844512324) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1071986469458493610) (lf 3383707))) (node (node (node (lf 13221601413) (lf 7527028273677414498334) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 7674728314962298044424) (lf 1433647) (lf 1433647)) (lf 62127843385361) (lf 140204444672243)) (node (node (lf 918813498284261508) (lf 116559507521576) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802102669479) (lf 91269397528596) (lf 135802102669479) (lf 135802102669479)) (lf 6510321741) (lf 3195139)) (node (node (lf 10671546515) (lf 109963242962996) (lf 10671546515) (lf 10671546515)) (node (lf 105565801316524) (lf 9003056034351061729318) (lf 105565801316524) (lf 105565801316524)) (lf 7986798631) (lf 3522881)) (node (node (lf 10847144907794660253702) (lf 9150593979034708475980) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 57729259987013) (lf 129756331606096) (lf 57729259987013) (lf 57729259987013)) (lf 1957999) (lf 7379454313390888255504))) (node (node (node (lf 13355786375) (lf 105563719991326) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664227982) (lf 6789041407241773760524) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16309199059) (lf 9372063017957968363702)) (node (node (lf 711647915559436422) (lf 7822239236948668891180) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737953558569) (lf 1228822) (lf 35737953558569) (lf 35737953558569)) (lf 15101321431) (lf 3244303)) (node (node (lf 10134659209) (lf 9150485880549023481910) (lf 10134659209) (lf 10134659209)) (node (lf 12819292319) (lf 1900648) (lf 12819292319) (lf 12819292319)) (lf 108807751488355205487820872) (lf 3539285)) (node (node (lf 1384489) (lf 139654083887216) (lf 1384489) (lf 1384489)) (lf 114912455598217) (lf 1974385) (lf 95667175669776))) (node (node (node (lf 13490004103) (lf 136350046027806) (lf 13490004103) (lf 13490004103)) (node (lf 64324987297813) (lf 127552744914956) (lf 64324987297813) (lf 64324987297813)) (lf 990909030104334484) (lf 136905775554745)) (node (node (lf 14026940553) (lf 8855392013067104190508) (lf 14026940553) (lf 14026940553)) (node (lf 16711622839) (lf 114360215797796) (lf 16711622839) (lf 16711622839)) (lf 1594336947366314084) (lf 3408159)) (node (node (lf 10671546511) (lf 139650191573046) (lf 10671546511) (lf 10671546511)) (node (lf 46734412161093) (lf 108863999754296) (lf 46734412161093) (lf 46734412161093)) (lf 136905372803241) (lf 3244397)) (node (node (lf 128104447402121) (lf 6124958618387998687240) (lf 128104447402121) (lf 128104447402121)) (lf 44535388872717) (lf 7986913395) (lf 7379562399781945344016)))) (node (node (node (node (lf 2483101701) (lf 8855391997673941401616) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856059404) (lf 101164197019656) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 8707854109071898132620) (lf 1117027414004367540)) (node (node (lf 5167521805) (lf 9150449844055423057960) (lf 5167521805) (lf 5167521805)) (node (lf 1499191) (lf 101164599672846) (lf 1499191) (lf 1499191)) (lf 778333) (lf 17114734817)) (node (node (lf 14295670933) (lf 116559910174766) (lf 14295670933) (lf 14295670933)) (node (lf 1564843) (lf 135251071254566) (lf 1564843) (lf 1564843)) (lf 16443613413) (lf 3424567)) (node (node (lf 99517145063557) (lf 116561655005256) (lf 99517145063557) (lf 99517145063557)) (node (lf 1468229559387742214) (lf 134153572876356) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 132507057873101) (lf 6198817656675055681552))) (node (node (node (lf 7231862348606289805445) (lf 9371702681051725103134) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11142328850567594819598) (lf 108860778528776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 123709085556937) (lf 140204444672215)) (node (node (lf 1171471) (lf 139649252048936) (lf 1171471) (lf 1171471)) (node (lf 105015642742935) (lf 108861583835156) (lf 105015642742935) (lf 105015642742935)) (lf 761933) (lf 3293443)) (node (node (lf 12282224791) (lf 116560312827956) (lf 12282224791) (lf 12282224791)) (node (lf 4362592287) (lf 130854232637496) (lf 4362592287) (lf 4362592287)) (lf 15638257863) (lf 3227973)) (node (node (lf 96218610196615) (lf 131955623329876) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 129757942218856) (lf 57729259986953) (lf 57729259986953)) (lf 140203907735787) (lf 9150341744470226436112))) (node (node (node (lf 11208417415) (lf 112160789856286) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158069854226) (lf 91268860657676) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 16309182611) (lf 9372058511608756486326)) (node (node (lf 783713206178758790) (lf 105564659515436) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 66524816023605) (lf 108861718052886) (lf 66524816023605) (lf 66524816023605)) (lf 17114587295) (lf 3178773)) (node (node (lf 1515669) (lf 116560447045686) (lf 1515669) (lf 1515669)) (node (lf 17114325151) (lf 2015350) (lf 17114325151) (lf 17114325151)) (lf 136905372803303) (lf 3318163)) (node (node (lf 31338833174537) (lf 131955623329876) (lf 31338833174537) (lf 31338833174537)) (lf 936859236700815496) (lf 62129722695761) (lf 7527082309176361648144))) (node (node (node (lf 13490069641) (lf 94569274638376) (lf 13490069641) (lf 13490069641)) (node (lf 99517816152213) (lf 6124994650483552600078) (lf 99517816152213) (lf 99517816152213)) (lf 1761367) (lf 16712114409)) (node (node (lf 3422740499) (lf 9150395804158429397038) (lf 3422740499) (lf 3422740499)) (node (lf 136901614280873) (lf 101166076067876) (lf 136901614280873) (lf 136901614280873)) (lf 1925351) (lf 3195173)) (node (node (lf 999903581552427150) (lf 112163071557696) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 117111747322053) (lf 8781587028970692018232) (lf 117111747322053) (lf 117111747322053)) (lf 9150666052579048063144) (lf 3482023)) (node (node (lf 1044936279962468516) (lf 8707502788712033533960) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 130306155323595) (lf 16443662515) (lf 105562780467216))))) (node (node (node (node (node (lf 155655) (lf 112159850332176) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 90169080578056) (lf 1400875) (lf 1400875)) (lf 130306155323589) (lf 2007157)) (node (node (lf 9597722763) (lf 7084360464600666636328) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 8560027918612425900046) (lf 134702591025317) (lf 134702591025317)) (lf 118211661586583) (lf 1720444884563640414)) (node (node (lf 14161436819) (lf 9150404811357684154414) (lf 14161436819) (lf 14161436819)) (node (lf 16711622825) (lf 127554355527716) (lf 16711622825) (lf 16711622825)) (lf 7315726437) (lf 3227943)) (node (node (lf 1843345) (lf 131954281152576) (lf 1843345) (lf 1843345)) (node (lf 125907571875973) (lf 135252279214136) (lf 125907571875973) (lf 125907571875973)) (lf 7449976939) (lf 3449251))) (node (node (node (lf 4630683653) (lf 131951059927056) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 127552476479496) (lf 130303739076749) (lf 130303739076749)) (lf 62127843418185) (lf 69827109511223)) (node (node (lf 112709673787531) (lf 109962437656616) (lf 112709673787531) (lf 112709673787531)) (node (lf 93694038668630720082395158) (lf 127552879132686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1810643) (lf 16175079617)) (node (node (lf 47830836371475) (lf 100067638165556) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575917) (lf 108862791794726) (lf 4362575917) (lf 4362575917)) (lf 15369543845) (lf 3522875)) (node (node (lf 125906229436549) (lf 139651399532616) (lf 125906229436549) (lf 125906229436549)) (node (lf 126458200129735) (lf 8707800060372300988486) (lf 126458200129735) (lf 126458200129735)) (lf 132507057627309) (lf 8855148803294062952464))) (node (node (node (lf 2617368583) (lf 95668115193886) (lf 2617368583) (lf 2617368583)) (node (lf 131404458746023) (lf 129751499767816) (lf 131404458746023) (lf 131404458746023)) (lf 1080978823225868432) (lf 140204310421719)) (node (node (lf 25840603750407) (lf 7084360466799689891884) (lf 25840603750407) (lf 25840603750407)) (node (lf 9076653869361651925142) (lf 134150351650836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1826911) (lf 3547567)) (node (node (lf 118208171532435) (lf 131953475846196) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243487) (lf 1622086) (lf 4228243487) (lf 4228243487)) (lf 16577781959) (lf 3342663)) (node (node (lf 127005875364007) (lf 1753174) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532530700077023240) (lf 134156257230956) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 140203773452463) (lf 7379472327789397770256))) (node (node (node (lf 40134926016521) (lf 1294366) (lf 40134926016521) (lf 40134926016521)) (node (lf 16308953267) (lf 130851279847436) (lf 16308953267) (lf 16308953267)) (lf 12544308438262509879316) (lf 66528306077753)) (node (node (lf 44531361882121) (lf 112161729380396) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107974313) (lf 134150485868566) (lf 101717107974313) (lf 101717107974313)) (lf 193520556818512) (lf 3375389)) (node (node (lf 156136825651220) (lf 8855392018564662329398) (lf 156136825651220) (lf 156136825651220)) (node (lf 175926223028284) (lf 134156257230956) (lf 175926223028284) (lf 175926223028284)) (lf 128108608430249) (lf 3490145)) (node (node (lf 57727112224777) (lf 136355548954736) (lf 57727112224777) (lf 57727112224777)) (lf 1486246156249423882) (lf 16175194349) (lf 9371756716550672252944)))) (node (node (node (node (lf 1204357) (lf 116557896908816) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 91268592222216) (lf 15772000427) (lf 15772000427)) (lf 130306155323533) (lf 134706483601589)) (node (node (lf 13624270987) (lf 7527091329569755938856) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 8560036925811680657422) (lf 134702322458773) (lf 134702322458773)) (lf 135804116066455) (lf 17114783967)) (node (node (lf 5704687637) (lf 9150503890549486485550) (lf 5704687637) (lf 5704687637)) (node (lf 516139) (lf 8707908128071660404772) (lf 516139) (lf 516139)) (lf 7852564549) (lf 3457321)) (node (node (lf 29140078370853) (lf 116561118134336) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276964864197) (lf 7674737355146901635140) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16040943819) (lf 3219847))) (node (node (node (lf 13221568645) (lf 6420223629252828135454) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674252) (lf 101164197019656) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 62127843418129) (lf 113039213253971786519461942)) (node (node (lf 112711552868493) (lf 9150503887250951602216) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669491) (lf 135249460641806) (lf 135802102669491) (lf 135802102669491)) (lf 1728715) (lf 139654084690112)) (node (node (lf 10256777044239291965458) (lf 105565196386356) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12953559221) (lf 129753513033766) (lf 12953559221) (lf 12953559221)) (lf 7047274535) (lf 3440961)) (node (node (lf 1026919682631049348) (lf 139651667968076) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126458200121478) (lf 134153707094086) (lf 126458200121478) (lf 126458200121478)) (lf 1080994218401956012) (lf 6641584550441164013584))) (node (node (node (lf 9597689991) (lf 100066161770526) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260774) (lf 9003056017858387312648) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1728595) (lf 140204310323383)) (node (node (lf 96217938911371) (lf 98967589650476) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515577) (lf 91269531746326) (lf 1515577) (lf 1515577)) (lf 8523604055) (lf 3293449)) (node (node (lf 118209782145159) (lf 105565330604086) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575599) (lf 130855843250256) (lf 12953575599) (lf 12953575599)) (lf 66528037642313) (lf 3342673)) (node (node (lf 1035923583082487942) (lf 1835104) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 128107132035271) (lf 1144046262788374702) (lf 94567664025616))) (node (node (node (lf 9740205152083120300038) (lf 9371909846634584522782) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 31339638464533) (lf 108861046964236) (lf 31339638464533) (lf 31339638464533)) (lf 121510330671253) (lf 1693419988130267192)) (node (node (lf 1225023080250834952) (lf 136350985551916) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 136902151184567) (lf 8560036937906308562980) (lf 136902151184567) (lf 136902151184567)) (lf 1843421) (lf 3490077)) (node (node (lf 1288081174635470870) (lf 131953610063926) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1581245) (lf 7674728341350577111096) (lf 1581245) (lf 1581245)) (lf 136904835899561) (lf 3211625)) (node (node (lf 92919941079177) (lf 76974940848136) (lf 92919941079177) (lf 92919941079177)) (lf 128656552321162) (lf 16175177937) (lf 9150404794865009737744)))) (node (node (node (node (lf 80273610948740) (lf 136349106503696) (lf 80273610948740) (lf 80273610948740)) (node (lf 1053937981860438154) (lf 8560036922513145774088) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 8707854109071898132676) (lf 134705544077493)) (node (node (lf 3020005387) (lf 7379562412976084877352) (lf 3020005387) (lf 3020005387)) (node (lf 9002839869819446395028) (lf 1163278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1108003719927611542) (lf 17114800369)) (node (node (lf 117110136283283) (lf 136351119769646) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548467) (lf 1359910) (lf 1548467) (lf 1548467)) (lf 16443580645) (lf 3391797)) (node (node (lf 99517413531813) (lf 139650862661696) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276964839556) (lf 8707800059272789360708) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1941613) (lf 3441023))) (node (node (node (lf 11074183301) (lf 92369580261406) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 107761266884616) (lf 61026049777679) (lf 61026049777679)) (lf 62128917192721) (lf 136905775538391)) (node (node (lf 918828891648401546) (lf 131952670539816) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 100617327796375) (lf 1212436) (lf 100617327796375) (lf 100617327796375)) (lf 794717) (lf 3219847)) (node (node (lf 12282159251) (lf 112162266251316) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 114361557975096) (lf 1564735) (lf 1564735)) (lf 6912794663) (lf 3547567)) (node (node (lf 10847144912192706764806) (lf 131955086458956) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 40136939708425) (lf 130855843250256) (lf 40136939708425) (lf 40136939708425)) (lf 69826572574827) (lf 7527028265980833103888))) (node (node (node (lf 10134610055) (lf 105563719991326) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 9002650696090946486284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14295916691) (lf 9372063017957968232630)) (node (node (lf 783705509597364358) (lf 100067101294636) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 66524816023607) (lf 135249997512726) (lf 66524816023607) (lf 66524816023607)) (lf 17114603743) (lf 3408145)) (node (node (lf 1237129) (lf 112162400469046) (lf 1237129) (lf 1237129)) (node (lf 17114325175) (lf 1933420) (lf 17114325175) (lf 17114325175)) (lf 108807751488355205487820840) (lf 3359063)) (node (node (lf 31338833174565) (lf 2031736) (lf 31338833174565) (lf 31338833174565)) (lf 128106595131529) (lf 62129856946281) (lf 6715425569931664982032))) (node (node (node (lf 11342520453) (lf 139648580960286) (lf 11342520453) (lf 11342520453)) (node (lf 93091568025198314593337380) (lf 129751768203276) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1098999269653364884) (lf 16712130793)) (node (node (lf 936828446616682632) (lf 116559775957036) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526453) (lf 1343524) (lf 12953526453) (lf 12953526453)) (lf 1892581) (lf 3440927)) (node (node (lf 14966579351) (lf 7527172407557188288576) (lf 14966579351) (lf 14966579351)) (node (lf 11953940561512800755716) (lf 114361557975096) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 132506789159081) (lf 3285391)) (node (node (lf 128105521160357) (lf 78074452492296) (lf 128105521160357) (lf 128105521160357)) (lf 59928820162573) (lf 13651122103080490516530) (lf 7527136352371890192400)))) (node (node (node (node (lf 4630585349) (lf 9150539902853831098384) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 107761266884616) (lf 95119232770189) (lf 95119232770189)) (lf 8707854107422429315212) (lf 1103514964915290292)) (node (node (lf 3020005381) (lf 105564391079976) (lf 3020005381) (lf 3020005381)) (node (lf 31339772698647) (lf 9076626824669780443150) (lf 31339772698647) (lf 31339772698647)) (lf 761939) (lf 17114734785)) (node (node (lf 117110136283269) (lf 9372062977818008420398) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466539) (lf 7674674288259443916838) (lf 1466539) (lf 1466539)) (lf 15906676933) (lf 3178809)) (node (node (lf 125906229469349) (lf 131954818023496) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 8707908145663846449220) (lf 127008023060679) (lf 127008023060679)) (lf 132507057873069) (lf 6346391609265000529936))) (node (node (node (lf 1006706695) (lf 7084324430306089467934) (lf 1006706695) (lf 1006706695)) (node (lf 96218744414351) (lf 114358336749576) (lf 96218744414351) (lf 96218744414351)) (lf 132505178579145) (lf 140204444672183)) (node (node (lf 17043571204107) (lf 116559507521576) (lf 17043571204107) (lf 17043571204107)) (node (lf 135802505322663) (lf 114359142055956) (lf 135802505322663) (lf 135802505322663)) (lf 15101305045) (lf 3416479)) (node (node (lf 14429708439) (lf 131953475846196) (lf 14429708439) (lf 14429708439)) (node (lf 8523358271) (lf 135252279214136) (lf 8523358271) (lf 8523358271)) (lf 15638257831) (lf 3260741)) (node (node (lf 127005338443943) (lf 136353669906516) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874309) (lf 130857453863016) (lf 57729796874309) (lf 57729796874309)) (lf 132507192090799) (lf 92368640737296))) (node (node (node (lf 13355901063) (lf 9371864810638310735902) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 101164465455116) (lf 12282405043) (lf 12282405043)) (lf 1089988771796639890) (lf 2039929)) (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (node (lf 66524816023593) (lf 114359276273686) (lf 66524816023593) (lf 66524816023593)) (lf 1843297) (lf 3277077)) (node (node (lf 1515657) (lf 131953610063926) (lf 1515657) (lf 1515657)) (node (lf 9371810785588483047582) (lf 129757942218856) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 132506789404873) (lf 3375457)) (node (node (lf 57728185999399) (lf 136353669906516) (lf 57728185999399) (lf 57728185999399)) (lf 8560226109437932765320) (lf 13577312605488510992464) (lf 98965710602256))) (node (node (node (lf 13490266249) (lf 94569274638376) (lf 13490266249) (lf 13490266249)) (node (lf 134702322573477) (lf 6789077437138304417806) (lf 134702322573477) (lf 134702322573477)) (lf 65426780905495) (lf 16712114361)) (node (node (lf 12013707411) (lf 98967723868206) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 8560118002699601379364) (lf 16711622837) (lf 16711622837)) (lf 1990887) (lf 3260709)) (node (node (lf 1302673) (lf 7822338327135587500096) (lf 1302673) (lf 1302673)) (node (lf 125907840344261) (lf 127555697705016) (lf 125907840344261) (lf 125907840344261)) (lf 8855486620552901755048) (lf 3359091)) (node (node (lf 1044928033423917192) (lf 9002650693891923230728) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 114912724082829) (lf 16577880275) (lf 9371810759746200797200))))) (node (node (node (node (node (lf 1161938600137375748) (lf 9150503874056812068880) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3154485291) (lf 8560027915313891016712) (lf 3154485291) (lf 3154485291)) (lf 114912724033677) (lf 66528305913909)) (node (node (lf 11476770955) (lf 9150395800859894513704) (lf 11476770955) (lf 11476770955)) (node (lf 103915996881045) (lf 91268994875406) (lf 103915996881045) (lf 103915996881045)) (lf 135804116164759) (lf 1720444884563509310)) (node (node (lf 945853788350218387) (lf 100067235512366) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9150449853405433594024) (lf 129753378816036) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 7047258181) (lf 3260711)) (node (node (lf 1843393) (lf 136352327729216) (lf 1843393) (lf 1843393)) (node (lf 125908377247941) (lf 8707908139066776682552) (lf 125908377247941) (lf 125908377247941)) (lf 16040960235) (lf 3506553))) (node (node (node (lf 4630814725) (lf 136349106503696) (lf 4630814725) (lf 4630814725)) (node (lf 846771849111306380) (lf 130851011411976) (lf 846771849111306380) (lf 846771849111306380)) (lf 44535388905489) (lf 66528440148023)) (node (node (lf 112711552835723) (lf 9371846801737359360040) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855654) (lf 129751902421006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1810635) (lf 139654621692128)) (node (node (lf 30238650327047) (lf 100067638165556) (lf 30238650327047) (lf 30238650327047)) (node (lf 532541) (lf 114360350015526) (lf 532541) (lf 532541)) (lf 9003074085041038983332) (lf 3350935)) (node (node (lf 810742502202318980) (lf 131955086458956) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117661167575174) (lf 127556637229126) (lf 117661167575174) (lf 117661167575174)) (lf 130307497500845) (lf 9150296708473952649232))) (node (node (node (lf 2617434119) (lf 95668115193886) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 134149546344456) (lf 131403384938639) (lf 131403384938639)) (lf 1080987069898653840) (lf 140204310421687)) (node (node (lf 9961448974183116652550) (lf 7379508371979579588652) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076626847213796245654) (lf 90170020102166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510338135) (lf 3383707)) (node (node (lf 118209782145171) (lf 136351522422836) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 1704016) (lf 8523341871) (lf 8523341871)) (lf 16577781927) (lf 3457353)) (node (node (lf 127005338427527) (lf 139652339056726) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912455614661) (lf 135256305746036) (lf 114912455614661) (lf 114912455614661)) (lf 1144046262788374758) (lf 94567664025616))) (node (node (node (lf 9740061023700435124228) (lf 139648580960286) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16308920467) (lf 134149814779916) (lf 16308920467) (lf 16308920467)) (lf 134704470319301) (lf 1693419988264583272)) (node (node (lf 10035389073414974177288) (lf 9371864818334892130348) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12416639157) (lf 91270471270436) (lf 12416639157) (lf 12416639157)) (lf 193520556802128) (lf 3391773)) (node (node (lf 156136825651212) (lf 116560447045686) (lf 156136825651212) (lf 156136825651212)) (node (lf 175926223028280) (lf 135255768875116) (lf 175926223028280) (lf 175926223028280)) (lf 132506789388489) (lf 3514795)) (node (node (lf 57728185999369) (lf 139654083887216) (lf 57728185999369) (lf 57728185999369)) (lf 15772262603) (lf 16175194345) (lf 100065222246416)))) (node (node (node (node (lf 1138823) (lf 117657408552976) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 6789149491433807593480) (lf 11745452171) (lf 11745452171)) (lf 130306960629957) (lf 136905641205973)) (node (node (lf 13624500363) (lf 100066832859176) (lf 13624500363) (lf 13624500363)) (node (lf 6936804533563976614036) (lf 9076545759876487626766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1108007568553951430) (lf 17114783935)) (node (node (lf 10182981059645083369476) (lf 112161863598126) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 417835) (lf 9003056033251550101540) (lf 417835) (lf 417835)) (lf 7852564517) (lf 3457325)) (node (node (lf 10773348923201055662084) (lf 123158187999296) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 954875284611965060) (lf 108864805060676) (lf 954875284611965060) (lf 954875284611965060)) (lf 16040943787) (lf 3416479))) (node (node (node (lf 10000375941) (lf 6641584558137745408030) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 8560117987306438590472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 62128917192777) (lf 113038991888536552793096246)) (node (node (lf 112711552835717) (lf 112161460944936) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091751) (lf 82473304375316) (lf 105015777091751) (lf 105015777091751)) (lf 122060556353738) (lf 136355549806784)) (node (node (lf 10256777044238822162438) (lf 105565196386356) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 130853024677926) (lf 12953559213) (lf 12953559213)) (lf 7449927751) (lf 3473729)) (node (node (lf 1368103) (lf 9150539935839179931724) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 135253218738246) (lf 1646665) (lf 1646665)) (lf 1067481769849749676) (lf 6715371526736136437776))) (node (node (node (lf 10134560903) (lf 100066161770526) (lf 10134560903) (lf 10134560903)) (node (lf 1071952929991475342) (lf 8781713103371979554824) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 5839167571) (lf 140204310192311)) (node (node (lf 96217938911367) (lf 9371756731943835041836) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737953558581) (lf 101165136543766) (lf 35737953558581) (lf 35737953558581)) (lf 6376054815) (lf 3326217)) (node (node (lf 7896026205551422750854) (lf 7822284278442500816950) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114341567) (lf 134154378182736) (lf 17114341567) (lf 17114341567)) (lf 66528037642281) (lf 3375445)) (node (node (lf 1035927981128999046) (lf 136355548954736) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 114912455614601) (lf 1144046262788341934) (lf 9371720687753653223440))) (node (node (node (lf 9740205152083120300036) (lf 9150593953745941037086) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64325255864357) (lf 114358605185036) (lf 64325255864357) (lf 64325255864357)) (lf 134704470204565) (lf 16712130805)) (node (node (lf 79724190736521) (lf 1409068) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 9002758795676143108132) (lf 12416639145) (lf 12416639145)) (lf 1843409) (lf 3522845)) (node (node (lf 1288081174635470862) (lf 136351656640566) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1581241) (lf 107764488110136) (lf 1581241) (lf 1581241)) (lf 128108474212521) (lf 3309929)) (node (node (lf 128104447402149) (lf 8707493781512778776584) (lf 128104447402149) (lf 128104447402149)) (lf 1679437) (lf 16175145169) (lf 100065222246416)))) (node (node (node (node (lf 1089541) (lf 1179664) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 8707610875103090622472) (lf 1417261) (lf 1417261)) (lf 8117504253868195217548) (lf 1117027414004498644)) (node (node (lf 1140957189) (lf 105564391079976) (lf 1140957189) (lf 1140957189)) (node (lf 9002857884217955877012) (lf 127552879132686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1108007568553853078) (lf 17114800353)) (node (node (lf 12147925125) (lf 1425454) (lf 12147925125) (lf 12147925125)) (node (lf 1548459) (lf 127554489745446) (lf 1548459) (lf 1548459)) (lf 15638241477) (lf 3424565)) (node (node (lf 95119098552453) (lf 112163608428616) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 127556503011396) (lf 1630279) (lf 1630279)) (lf 62129722466349) (lf 3506559))) (node (node (node (lf 13221666949) (lf 8855193846986918133790) (lf 13221666949) (lf 13221666949)) (node (lf 11142112669538808283150) (lf 8707745983091911983112) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 12396716473473078755400) (lf 136905775538359)) (node (node (lf 918828891447050372) (lf 136350717116456) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418983) (lf 134150351650836) (lf 135801968418983) (lf 135801968418983)) (lf 6241820749) (lf 3227907)) (node (node (lf 14429642899) (lf 9150503893848021368884) (lf 14429642899) (lf 14429642899)) (node (lf 4362592311) (lf 1507384) (lf 4362592311) (lf 4362592311)) (lf 16040927463) (lf 3178821)) (node (node (lf 10847144912193109417990) (lf 136353133035596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874311) (lf 134154378182736) (lf 57729796874311) (lf 57729796874311)) (lf 69826572574767) (lf 92368640737296))) (node (node (node (lf 11208351879) (lf 109961766567966) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 81373255860236) (lf 1466419) (lf 1466419)) (lf 16309215443) (lf 9150697582724241866934)) (node (node (lf 783713206245908618) (lf 7379562415175108132908) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 66524279136297) (lf 101165136543766) (lf 66524279136297) (lf 66524279136297)) (lf 17114587351) (lf 3457297)) (node (node (lf 1515671) (lf 9150503894947532996662) (lf 1515671) (lf 1515671)) (node (lf 12819226783) (lf 1949806) (lf 12819226783) (lf 12819226783)) (lf 108807456308923179341512744) (lf 3424599)) (node (node (lf 22542605918217) (lf 139654620758136) (lf 22542605918217) (lf 22542605918217)) (lf 128107132035209) (lf 62129856946257) (lf 7084360451406527102992))) (node (node (node (lf 13490004101) (lf 7379472340983537303592) (lf 13490004101) (lf 13490004101)) (node (lf 93091568025198314593337364) (lf 134149814779916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1098995421161226388) (lf 16712130745)) (node (node (lf 1204243) (lf 136350985551916) (lf 1204243) (lf 1204243)) (node (lf 136902151184565) (lf 127554355527716) (lf 136902151184565) (lf 136902151184565)) (lf 1925349) (lf 3490079)) (node (node (lf 12819095695) (lf 9150485886046581620800) (lf 12819095695) (lf 12819095695)) (node (lf 11953940565910847266820) (lf 8560226100085774745656) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 136904835670185) (lf 3342703)) (node (node (lf 128104447385737) (lf 6789041405042750504968) (lf 128104447385737) (lf 128104447385737)) (lf 59928551661581) (lf 16577896691) (lf 105562780467216)))) (node (node (node (node (lf 1409392645) (lf 116557896908816) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 108860778528776) (lf 130303739125925) (lf 130303739125925)) (lf 8707854109071898083468) (lf 1117027413064843444)) (node (node (lf 5167751181) (lf 7527172394363048755240) (lf 5167751181) (lf 5167751181)) (node (lf 65424767508519) (lf 108861181181966) (lf 65424767508519) (lf 65424767508519)) (lf 778323) (lf 17114603713)) (node (node (lf 954862087049461892) (lf 139649654702126) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 104466222563498) (lf 101166210285606) (lf 104466222563498) (lf 104466222563498)) (lf 15906676901) (lf 3211577)) (node (node (lf 99517413499013) (lf 1638472) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 9003074065242245660740) (lf 118210990497927) (lf 118210990497927)) (lf 130307900154029) (lf 6715326490739862650896))) (node (node (node (lf 1543577607) (lf 7527046288075924013086) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971431) (lf 8560226073697495678984) (lf 131403384971431) (lf 131403384971431)) (lf 132506252353741) (lf 136905775440087)) (node (node (lf 17043571204103) (lf 131952670539816) (lf 17043571204103) (lf 17043571204103)) (node (lf 135801968320663) (lf 127553281785876) (lf 135801968320663) (lf 135801968320663)) (lf 15101305037) (lf 3449251)) (node (node (lf 12282159239) (lf 136351522422836) (lf 12282159239) (lf 12282159239)) (node (lf 4228309039) (lf 1605700) (lf 4228309039) (lf 4228309039)) (lf 16577847527) (lf 3211591)) (node (node (lf 100616656707719) (lf 1736788) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 134155988795496) (lf 44535120437257) (lf 44535120437257)) (lf 132507192058031) (lf 9371702673355143708688))) (node (node (node (lf 13356032135) (lf 116558836432926) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 114358605185036) (lf 12148170899) (lf 12148170899)) (lf 1744981) (lf 66528440393833)) (node (node (lf 9346855575561) (lf 109962706092076) (lf 9346855575561) (lf 9346855575561)) (node (lf 11511308769138242404404) (lf 127553416003606) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 1585320401457348688) (lf 3162391)) (node (node (lf 101165137297544) (lf 136351656640566) (lf 101165137297544) (lf 101165137297544)) (node (lf 1581121) (lf 130857453863016) (lf 1581121) (lf 1581121)) (lf 132506789404841) (lf 3408225)) (node (node (lf 57727112241161) (lf 9372062998708729348180) (lf 57727112241161) (lf 57727112241161)) (lf 1044945627757707400) (lf 1657386792662138960) (lf 7822230214356251344912))) (node (node (node (lf 7379454313395251101828) (lf 95668786282536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 134702322573461) (lf 9076473702282449567758) (lf 134702322573461) (lf 134702322573461)) (lf 12618104422856248672326) (lf 16712016057)) (node (node (lf 14161191059) (lf 7084369475098456277038) (lf 14161191059) (lf 14161191059)) (node (lf 12953526441) (lf 8707691955289546227748) (lf 12953526441) (lf 12953526441)) (lf 1990891) (lf 3309861)) (node (node (lf 1581215) (lf 112163071557696) (lf 1581215) (lf 1581215)) (node (lf 112713432342661) (lf 129754720993336) (lf 112713432342661) (lf 112713432342661)) (lf 9150634525732254580904) (lf 3252619)) (node (node (lf 8560118005452542083208) (lf 6125057697579801018376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 130305886871749) (lf 16577880243) (lf 7527172381168909221904))))))
set_option maxRecDepth 524288 in
private def p25087 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34865f483609a3f151c1598cc89a3b31fc2578d1b8206117268cc013023d345e07f84ae997311b465c4d15846a06ca67cc52d19f1344e02d82bf1945344628d8c129a1f01641d64ce78a8e339a686c5870d16171a677c589095d306602f8c189957161c2d446cf99561b3a663c48919dd31c602c8c948eef011c6634723898211d2380c4c918e101b60ed829f0e0201b22dcc5b90e161c9c3bb43118f261c8c1884ce98a7633a2685c27108c2043a684c4ff0b951dae29d83d1075118be317876b0e1511e632182c688ef11dc25284789a0f190c24a4d0589ee172a681c5390af5340625684ab091d33fe18e824a99fb0c5c1254cfb825e1cdc36fc78b0dbd33e614e81b499e700cc67945998b0a166267bc0f9025d33d60b98c9499e7104c1c84cf1882210042574ce98a2e33a2677c483095d33b601780b28c6718cc2804ceb856e0af418f478d879215f23b5c7270f0113ce3c6876b09e52f1e29d83c90a2e15fa037c04100db14cc5e3400180da00040374ce9879215e2673c2b3039d33962c385ca99c7178c29b85ca9917178c616473997ce1bca318c211063d18b6645873889e318c4278862c99c314cc15181b499bf035466ec17d01b5336e01b815e8aab15543854ccb853a1994138870119953366255841499af14fc3458c9d0b9313fc2e44cd58b5613fc30b44978796321224ac4950952125a614c05f1851334e228849299a317dc2908500999f333c0974771805e32622aac7270ee21552667c6e10e811b363ad86cc8593151402983aa858f0b1c18c82c8999b185c13085b08e0b1c14369c77f0da5332e2968047036933262fb86730cad331e07c829d036a04bc662c7070dc31dd4370429980b20ea214ac299062a0a52661cbd102d9303602f8c0c94cb04f426c849294c724bc19183251199187e19d84cb18f5186e5318a5f0bb229922d8c61f09f2186a2d6c5b109ee16b2660c43b097e107a387c77b0e1d32fe303898c997b14ac2ac4cbb8a4a06b265cc469095d32de04280b0996b17dc30c4cb38bee148430c4cb18ba217c2657c351058132b66538bb096f713d427b85c896f3147420985b08bab2ddc5bd85d516f132ae3938770995329dc3328a72994f2edc3328b748cb317fc13446558caa13f432c4ca596962d342ea8b489947151c0e84ca1869a307a64fc0d5041602141174799897a12fc1ca47258f320c4439a87248e371e1438d4c9d8a7e1a2c3294c9b845208c410580b2993302140594c9788a6180a64ac08501a5321e6438b4898d331a45a94c93841600525e3c29f03692e165e386651709324612e831e991f19845be46c98a8614022e6c5cd0d9132363f18607103d322e3c686ca98b3004462c4c898412092a643cb4f0cbe2d42642c02d0725320e28085fd095d1e0e29b857a8d7f1afc3c14c818b96082418f4c7f8bf212ba38ec26d0a12008c0c8470185c21c043c5871c817304f426c817a816b02d400580b898f731ec2704c7d89c631ee1b28c798eca1d9c398475789021d5c37a4c77806e0e3a63ac4590022124c248854507511ad6009801109b2034a359c0070d6a1aca639c58d07d931ae02e8c6a98e3138c637c68918db1e443ae4c6b891a306a634cb370cc62d6a633c3590d25319628b838c98c714640f7857c831f14240c74c61858a124c12e8451023d119e233846b095d317e26e818898bb14f40e74c5b8a2a15ea62cc01301a5315e132831e98ab184c3404c538d8e05aa628c25d0585313e5ba8bb10cc62ee238fc6fb0e3d31360a183ac98970d7c0c44c4980720052623c451095d311628e840f0719310e3b6855898830cb40c4476d8df61db261fc52500720e4261ec54107591bee3c686fa987714ec1d44c3981fa0c7a61bc5fb04d130d604680d2986709f429185fb0c3930c60cb8014984b004c0a746f1984a1bc2617c5b304a11b1e36386f0985b161c2e34c2b83a2150c2a38692985315241d44c278a8e073a612c7930eb9308e08981190029308627f8618983f08241284c1d898211ca60dc54507590416300810504d130662a483ac982f15240e84c15897e10ec20b473d8e7a1b763ba86dc8ee71dfc3b94c138bee185a608c4bf082d303e3c68738981b15240e747558f261d52605cbe70ebd1b1e363875d09c51d5e35f875698130cbc5f94c078aee0f8a602c7170f0a1ba2373c75f0d7b1af4373816498071ce43c6876c9803161c2d54bff841209325fec5390af12fee10485a7033208a22c1c4f50ca516062c084f50b052fe627e84ff0b8d2fde27a84f70b8d1de629f86528d831b043bc4bf585960c7412a4bf3841208b25f8c7010f161cda5f7c3e9095d177e2a785de97db013403f800b01a52fae02a80d297d31cac5f3c78f0dcd2f960ca8331044d1c56395878f0e292f8e12e890184120cc418f473386720cdc48045cf8a420e4a2e6c78b0e0103662e684fb0b9d035e06b800f01b11b16362873297c30d641a686a88e231e4c3884bdf88a211d25eec04d01a52f6e19d836517b305bc5ebc72917ab1e4c3784bd382de2f463cb86f78ece1bda3c8c7930f212f3e1988228979b0d945e5c7910f261ca2376c4cb10c51b5619c86c3864e0d9404c873102ce1b0c37643698132059c07486e70f1e1b521b3c36906120d9a5e4c4b5064e0592273c4cb067605b2272c3e70829126e273849b09c9) (q (ReplayFast.packedGroup 6 0x2a1a541ca83150e075c4fa4e4f8a82171a726c0090751392e1bd83e29c9305542494e4781e23252722c5a9015e16aa6bbc5111aed390e01880148fb700c43ed4d038286124a3edc51f044a06a233cc0730029143e33c8d028323143c13981908f831f0404f87da9c8300a403f4e3f879234420d9c2350a6206ca71ec4d102dd036e02b80da8da3017c36847598eb2043a71dc5130af9338e17981430c860b123ffc58719c51f163ff809f0f8938e63da809f0f5538de17c81f89c6b07bc2bd4e338286057a610cc210b55094e01a82529c6313fc2d74d0d8bca14fc6864e2f8b0e1b22716c4fb0b5d18b61d7800080d30dd431680689bfb132c6fe403f807e33da715c53d039938a619d83629c4f06fc1004e258a92017c6cc4e23837606f41d64e21813e059a70fc1b91c3b0bbc1004e1b82360be40af4e198b3616842804e178a3a146c23842a5866e0a941b1872d8e361cb270ac58d095d384e21e837f07c505260a2814900293846228847284a70a341294e0f841e0942706c3e307b614ec1d64e0b896a2e8a6dac3431b69382625a8ba318161382703c4b51746381660584e28db31b643b44e038aba38061ce83d89bff12b425584929bfb05bc6fdc6f109c12e8e195809902cd2e4e5c98a3f076a2e8a6fac58907d9094e29181ac849f094c18d824e92a706e416349318c9e37d2490c95312620b54490495385b60b3c4a94df9837234b41264df788b2041a6fac143058937ce1a484d10d1137c628f81a88b9313f42e447258c4a096439286869bdf17f422e4ded8bfe3682617c0bb185d36d62648db49bd713543494de9838632ba6f1c5a30b3a14026e7c4cd1b9d1e1e19e868689bf137c3a38786815302a46f14de78eb60b1a6f2c195051d378e05180149bc309741494ddf8956106a6eec51d0725376e3108121058d3766256841a9baf046c23a4dd5835e0a9a0b8c341099e04a4313817105521bd638d86f49ba714841c84dd188aa041a3a9c1d7162d1bbe37787528f131b143c44dcf8c461a1a6e6c2271b97147c0d54dc98a9e17826e3c451092137160d882a69b87015c00a4dc186922f4c3434dbf8a8a0e926dec31d045136ee22884709b730d341284db78c561a1a6dac6250d0d072e29e81ca9b6715146924db1806e1c126d7c51b0c3236b627f85a89b57048431082c49b5306e41254da780ba0e9a6d2c5191b0300ac0d4474b87a21d2a3c6c5170f191c7e6c0826f0e3d368e28a8517173d368607e82689ab7015c6ad4d9f810a03c406a4d9d80b233ca3adc0570eb5342627e8d089b371ca41b24d898a4a36226ccc525007235926cbc1cd0e4e073a6cac05b0562073a6c9c0350a460a340d54d9180660e3a6c7c48b075936362928039072931ce0448c729b171cac1b142158b1e08526c4c0390725107e00583ec8323107c0c84cf581e233d23c5c0370f15359e0f78d669af3145c6bc4d8781e232da141c283035536061378d809b0b017461d4d838a220dd26c0c50f032135fe1f385929afb0974162471f8e3e0b8220fc41f021d35ee02d8d669af30f241c846d18a920732050c6d10141300e1ba8c030aad35de012826d032132f629181aa8edb009c1d981910eda32f26bac25d06a20b126b9c4a3092535c627a83a89adf0cc45f94d6d826e041a6b5c1f7005601446b34d698a3206a2688c5371a21359e29e85191acb073c0e681ab0e4e06a26b1c5250355358618d822c9abf14940d4476b80a61daa37ec02b034d1b760298c3a883f1b7437e44198832129c20f4d5d8b4a17c26adc2470a8607423adc2470eb52c2e5858ac69ab30d4c1624d578cb6355622d85ff020d354e3ae84e09aa309741474d4f8a8e07326a6c265192d352e10885009a9319bc2f285269a8f184c30883949a8b11bc1ca4d4389f616a26a0cbf70f05178e29b85130bc615ea69fc5130af534f628a85390ce215ea69dc355063d34e628e839499f3011c67c4d37897a11ca69ac4bf08291b4e08a8106818f1b4c0634d33805a145c1c84d318a7219e42bf4b0b88fa2c2a697c089016534462f38578991f1f7440a82db0fed2fd62a181cf002a2b2613181068da71b4c35b47938d721cea3b2c76515f51e2e23785ce8f0b014c1d3474b80a61d2a3bfc4db02f51df61f480908ef70d445fa4775853a0a7c564476781121004639474d8e161d32382c51d072106ce063870503651d9657b81dd15cd1d6e2a181cc8eb31b7400345b98b0a16e21d5c54907551d2e29d83aa86d30cac1b4406d808201b23a4c65f191d1cd63378d108ddf1cd437746d98e6a1b623a3c7670ec91aee3ad86ba8e871d6c3a146e38eb61b8a38cc77b0e8d1c363bd870c8daf1dec36b47178f0a1c5a2fac7930be912863c984a08e271e4c38c425b8eea096a1f2c77f07c91ae63bf874a8d631e2c35845f58efa17d2250c75909410f963a483e484b71c4c12d40078d72001a35bc6b7000d1ac635880068d771aec0034cd58a36335238ec1e30e39318e29e8c62857f016c15f4c1780be305a696c31d06360b0a695c7af0f7e18943dd4d2988a2123a118c133002908ae11583170461349e1e583a89a4b014c1d44cf38a820ea25f1c51d19e51c9e1a88be28e171c9c3854cf983ba33e2691c3e908350aae155831e9997135c6334c2783ba332a15fc2bf184d0ace159878f8a8e072a3a8c78f0ea1) (ReplayFast.packedGroup 6 0x16aa7d5c1a505293e663458f989f53083c0694fa789ae1a4a5e9cdf3069213445e94fa584a2093402b8c949f47079450d4fa1851e3e2c0d44f9f809a32527cec51f0b553e6e0de824e9f3308fc1614f9788a213041bd84709f2b13ec2d54f939ee2016c1254f2b84ba3caa7b8c2510496150c0e74c478982311a10ac08b042927d67b889f501be038c52f4f918bee160c30b4f8f88b212ba7c6c32506c93d361a98f4c9b5713441a48bd50f2236aa7c5c28f0a460a4a74fc25d1d3d3e26148851f1dc13e1e03180ea861f1e446db421b861e086a797c1171e5d3e1603e857504013e0631e82c49e9709747a54a1589b2052c0bd46db8a8e194a087c6db021d283e0f18b168ef31de424a49ff941e27fc0f18a149e8716ec7a14f6b894611ca4fbc0e513ed3c8e29b8f6a8eaf133c3ab4ae7864e3c8a3a9cae715ee1d4c5124ae79f02077c0f28ae69f070134028824a9bd304fc6f44a51866209e45284f81940207645064f7f872a363401982269efb0cc40cf8f5e9e3314f42bd4a898c42048478c4a7b95120a8453d4f7b88ae18d43058ee49ef3055424a4f779d5e19dc3574cc3869213446618df294730ecc51c4f7584ba0b0275bc04f1d6d3dce0d88a0c94a3087c18f49f593ea29440728a929ee327d44f480e114413dbe2af85009edb1e0c2bd8f6b8a721a4a7b0c1211ec13da63128dc09ecf05fc06b4f6588ba12ba7b1c4cf0692360c0948cc297a30d145e8427b84f60c7a7b0c10902bd3d7e01482269ebb3b5c7adc53d04993d660288d4e9eaf01440e74f5594c2288c06f8a949ea72f9c0b14559875e1562760c05119452f462db8ec117a237ca79cc3591e713d461ab89009d07168c7414f4f86ae17047788ed69e9b190c7a5c14b05891e3e3c78c170392016c24a4eef89b60d6c7774f498c9e1a4a7a3c6211b6d3d160f6815e8d7b1af43954ea1864e3a82744ce8902bd3d0e2cd8d7e9e83184c08d82949d170cc4745828e9e7f06541154f3d8ae20f8279dc5c518cd3ce62e285c31db93cde308819d05293cd61a8813b1cba0c7c11e877e9e673bfc72b4f31899e2f6a797c19b05293bc61ac85c5049a151c7574eef9de23bbc7574f2d863608ba795c1b91cb939ee1938e7a9e5301f42214f27822e0a3a792c3271cad3c8e25c81669e4316cc3108eae9e3f053c0af4f1d981a125278dc141073e125278cccc31b6d36ae6db8dab02d93c5e6c48f15894a12b420e4f138236097c7854f1182aa1dfc0c44c2f9be630bc71e4ddf8946377a760c4d11d8108c609c82309e1f013403f4f0d8a960802785c1331ba12f5e09484cf06c21c4e5eb816c846f1c4c38881b105a608da784c34502dd3bae12f89009d4b033c7754dc5833e045c14a470f81820d1475246eb80ae0352187c70f0dd508de6e2830f046d3c1e21e8d5c9e0b067c64c41cd80b60732781c61705253c0618e824c9dff2fa41b24ea98aea3aa26cdcbd51b353bf61bd84189df70a5477ccd5f08ed3bde090815e9deb161c1144ef386620c7413d82269de3344c61580570efd341627a8d049ddf356c615805b02f53bb618e831705213bae06680149dd3044400a4ee7880a0f7a772c2610c053b8e1308ee185220a4c01a81a8999718ec6654edf84be005276ec90104c2140276dc4c106f63a4c2384ed9811a021420b4eab8c9a3aaa76bc24d1d92094276acc67095e15142fe84830cad3b4e01983e29da3352c18f4ecf806232da766cd5f07bd3b2e02c83de99cf015c6734ec980ae073a763cbe906cd3b160ab877e9d87098418f4ec1818205ba75fc4f909ea195a75ec31f1d7708342804eb980660e52206c40d088d3ade026877e9d6b0f8c1ec805307593ace02881c89d630dec20a4eaf89b60d6c3494ead8b8a1402755c6470a013aa60dc807d04013a9e1068d7e9d4b133c0b74ea3867605ba750c3630e562f9c72b4e9f86a60c7a74ec1951cb60a3a74dc20d0b253a1e2ba8e869d330b341b34e9782523a56267816c9d2712b420a4e91823611da747c209179d3a361bd84769d170c741174e8980c603b26acc25d1ab13a1e03e8e85832a080a741c33103423a0610482289cf316f42df85009a9319d46a44d9983da36620d9c04503651db6288876c9af707bc6bd4e3f8a2e38fa498c355126137062688dc09c430cac7104db789a239e26c1c3431b6d009e0138d829b47144c6d1478d8a761e3273fc5411b1d2e165c2865f0cc62e0a72ac51f1ca935162908d449abf00e46af4da583ee3692699c3d51a650eae02f83aa997700e465d4e7d86922f543c884d11cf205b431081210925388625d8e209cf712ec1b18be91c4139e61a486869cef06e46574db7899a36da73ac4b9174539ce2688bd50f2205b415086869caf12ec72b4e7189921382737c61308e939b60de85bf17fd39ae2638e69896a13823abc75702d9399e18982289bcf136c1ad869305e604ec6f3877e9ccb007c3ac4e6389c231b663686869b530d446d44e61894612a46ebc6131bad397e63c84e29cbb04ec1a982c09cb70c7418a81950451370e1268251010a370a6dec3311b7a0a4272cc31b062616941164e578136059a319c6390c651dfe1ad877e9cab00c411281ac8ee30ffc20784ae81e303c43b84e5382ee0d6406b4e518a3e088c0d44d45806e351236ec3d50db9366602885471b312a5e4fa8a9703be))) (q (q (ReplayFast.packedGroup 6 0x2092861c1d5142143065798a3d03c22dd2253c4ad094e11c285fc4a308e142f62698dc69c83424c7204c6d899231b285dc4c108e142e67a9875ea16f12f45ef4cef9c2e33bc2d450b58a760e92859d07f0935373e1a48dce9bab0c8c6ea50b1898e1382857c32902c942b61a38e629d530bbc754509d864e42727ecc2ef1fb13cbe17c8f2e9e17044c7854ff384ce3fca73fc05d1cfd42ae1c186d3002923fe1a188fea1330c9c84c4c6f899231bc2704909867a0ce419b8908a15341c475c90a7946a0ef452150a585221e2c1475047a08e2c52851c32b02cd42860a18d069df3046c3098ef91e81427e18982c4a13b0cac46e4f4185fa3d0284dc00f001202da84ccd2102cd35b60888d6ca12f28840eb8b12a0eb145c83a486d8992132c263886ca12b14841ca503b818240ea784c0c11e11424e007800901611bc637884e295fb104c57e5091857e123a847c1e503ae2ca2846c2130b25422e5a98a2303ce2cda50fc32718f928765128a1d0766287a844c4ad094e11d2843c32b02c9412e825879698db31b4271508589921e1a841c31906260a42840c4c9067a31f283fcc7906cd3c1619882291e0a08b283ec31d04ba3b5a83dcc1704010456006825f022a3e82369c4550da541e622a814e992f098464b507787822e421b4c4b506d141d60198392a0e70c9c0b35071a0e22e5c1da8ba6a0e30eec1e08b8e9adb11646b6505182863dd244fd051113e1eca837cc3f071a31dc2908294a0db28840ed8b128abf157c0e8506b8a2a146414850698a2e0e4a833c34b069a305a731c4c91cc5419657a8b1503ae288a831c25f20c538c627c8e30a0c709847b25061864e38a2629c4cb18a502ae05580148da7097c369505f8a3e36026b6c25f1ad938b627a8e2c9bf7132c6fd816aa0bb00b41c8505b8c2a0a4264bc60d192d0346005800901a1416614a8293066206a275ec3311d79415e22b8645092541565f381669dd300bc7744eb997422ec41dd8a3c9a770d543494b218a3a0e3257ec51d1d712bb618c8313052d2ba61aa86471fed28be029802b00fd1bc6378816c940f132c6fd816c9407097469d49ff940e28bc50181d903ca27fa517ca0703ce07744ff4a039406077c5744a07940e28bc0ea81e113fd28be59081d7145d281e57e8aed03b6281a829c17302bd414621884230f692c5e18e8317052d28368288b11162e079c5065051a0a228940ee8a1aa0a3077c0ed8b38a09f097c0888106a09b3b7c18f504b8e8e138a824c2d716f9411e11a8b56a08b13f427a8616a0870154026815e9c6f065471b504196aa40fe530821915e940f627186f102dd40ee1a28dfc9ee72c5414e8ad2913f10ac44f406580ca3dca81cc2930bee3c0e7c58f0288ff131c23f50378022002408f4fcb8c123f2a79bcf3702f540d602d8490980b181c6025033827e070c16350318a461862817c51f035940b602d81d09e6f040418f42b985f63cda080c2b902013f6e0058fdaa05705743a950298a3e06ac813c00b0012034a812c5210c39408e134831ea0430f7c2244ff183f63fc40fc4ab784de09b455b410182021962154c34105513f6609a8fd8a03f33140db4a3f83b228fa11dc351047540760e282c684ef0c8c13b501b88ae12ba80cc63508ae123a80bc6350c7e378a80ac54519052a261a881b90692134473b8a8905851cb663f861c854f096419b8fb90e5a0a9a809c1971ff539760dc82ef1cb9400e260841d2006106a808c19903f53dbe2b48f6ea01f0c142b98200980b0ca4602500d8a42185a602cc051ac519a63138668a01702341f650098026004406a50078c76334a802c63d0d25400e1bd8448a00332cc23a4fff8bf618627fec64f19a53fee05782269ff3180422c82689fef09941614ff583720d445ff4ff388b6180a152c25905493fc603e8578854b0b3c1524fef84d217fc3404fed8bf61a027f5c267063d3f7e009800d016530be5ea8791185d04c61918fde825b0c9c1b24005826200140964f33864e3cca13ac259059e09d27f4cbe71ac53f9e0cb8075040530160868c049fcb065c057822a9fc700a40594fe184c60b127efc33d1bab0b6c1b142058c4a08123cac4d919a51c9603e815e8e3704ec3bf420586860b4412c84d11b6e370439287950176081438d8dd504953f762fb86529e930d547a44fdb8012035250ac35314293e660dc8da9049e0c747cc4f0182d604844a98e770d163c027ecc2631ced085612082149843146c6104de78c7a379a7ebc20917e608a47eac0311fa714640d54fd183ca2ce211dcbd50f2236ac18e8c2e847308ec18682389f9f190c0a184790da2125277ec43d1df9183e30786091d593a5e015815e9ac70ca425c810d02c930be1a48c2e8e2b0d0474b46f589ea18621b0c0391ac50aa609484cf05521bd40b6427586c21c5413a4fcd8a2a1862602cc0504ed3f2e3078500953308b4114803119790c3e187872894d329a451580df15313ab62e18eac9e570be479543dd992a016402683dc9f932a8453780df14793f1e149803505213c9e0cd8f269ce70d0c73986e49f8b13441a4816c9f8705647df4e3d869238f27e0c389023a30727dfcfa100560a3a013c3af004d3ef627e857a9f770e741f04fb9866e0d827dbc5190a2a0a527dac5b30176093a7d9c4ff09f6195a7d8c4511f5f0dec60e4fad8a36) (ReplayFast.packedGroup 6 0x1e7e21a88168553060c104872702e20d3448080f11cb62f3c01882a881e30d3419680f102e2089414a82091d86146c346879f15ee05fc723479f810a089414a851b0412161c2f28e4520864132346c2511c5e092a154cc99229a3dc212bc187139905c6393834d04120cb47618d6f17ca089c28f8ef304ae05c40cf851f069a359c88385870a6e3b7212bc067181a441a0b8c34d12020cb4104822704fa35bc5f282570d0220c40aa849502e1095e1a68d0d220e151c83e417191460d341968209044e2f940cf89011de63b7c3938f710192061c7758ea50176095c154868d02e2273425a879e82e31fac3dc882310420b5c0b8479f901e20544538dfb02521eba346c79b0f4e1e943cf854f20910aa61a6832d0412089c5f2819f12023bcc3938f711062061c0318eeb1d4a02ec12b89cd05521a344e1c43510c11a361a6832d0e4e08245f28ef31ee2089c0cf80bb1062018c0c389cd1dd63a9434686ed138503ae07586d909c51a361a6832d0e4e24046b7820917ca3bcc7b88227033e3b7c41880c9030e01fc046827d01e232b41e9844708ee102483186a70d1a31a2154c2a90996270e07586d70ec6440a453c54f16a50aa621a89cf116a270c4ae82d70551228e1a6832d0412089c5f2819f12023bcc76f87271ee20324418818702aa01fc7758ea5017609f46b7851f1d861a8c34e8e791e0e17b46f191070a8e125445189cd096a229c4b8c42b1355229e3f387a3068237f2451ccad139a12d443684e30eba218c5ea914302de222e1a0897090630d341968209044e067c7758be50e4e3bcc7b88ea512023b7c064827d1ade147c76180f11f4638bc7648c0d0a8e228c44583e1211620c2451d11b1e3d20c6418888b8bda3b9a418c0bb0d0220c48928391215120c6453888b10623da445151258d0216948924fa3869a0cb41048227120209f46b7851f220e179479c8d0d22a53bce1968209069a3b0c0788af72086445a773c4ef088e3b9c2244af79942015c88340f184120cb41a680f11de60c7a078c34d04120cb4078827b179d03c6393834d0412455427a85a701e2092c57b81cf0306453257bd1550a2605647424a0195ee28040f18fa2940328040f38af0a2ab0d34480827f041200bc7758dc30bca161c76e8f390a7e14dc8a9c6812249454628080670a6e0f628a7cea504a14536007800901653d067488c3f1e81452e0f68f56a293046c85b514784ba0b9c1494d9b8676366c784514586760c9c5e6514386320c7461751418862126a89fc515182544f636c80ea828b11640a28492a277192c3228500a273132c784421b8132086c70551178412092c5f99117044d1af619386bd20e11bbe25c810d0ddd44de10f8223063d2c6e29c85ff0a012b2e150829d163519e656a829f159501a603b8678803b00741df804100d144d66af905f08313b1e7638ba29ccf08247338bfea26701641d340678b0e1504280403d98fe119c30e4019807a0064033513189621382694c4d31a5144be2fb866f0cad44b633f85ef0b0144ae2c4808907d913ee1d484fb07d9349e0298d2698871424621871ca1d300ac8744d87805e361a6a7c02d071d07266a782c503911dde2968776a25319bc2d88cb308e5449e49c88cd0b2e2512892c1870d4d3f3633d8fcca247144c2f585aaa243091c2e848859106221416a8886a23f0cec19384b51dff3bfc0b3511d886a31f2618c22d04520214618511b869e3e9a88cc31d062e0a3a055c6750b01029605280aaa22f147c7174ae995d23ab21fbd11707ee29bc1f88a6a87ef0fd41fb8b90a22f2ecc53a83f31731444e25a9112a22b04245e45113864e31ea6bac2e71ae9444616e8366a21f0d4c09d82e71af931e625a8e7118f241c2886c64312a541c61939070a2030d2c880510b85c63142884c435219b0d1c8665107869a2ffa882c4c921d944061718d7c95ef0dbc57b8a2503c22ce2507c36f04051d963b2910103aa283a881c4b509c52d2e10c8b4aa12f425c57951019622076459c4b7196ee2db41d98b70a1ff137422150cb86763e3282ad0550ebd04b619d812c92a70bc44a94a33896a0c9c86543bb877628ca7c0c2f31f011e261ac8788a1fb31e41b150fb85aa0d9a379c6f317ce382a377cd630dde11923c4c5c104a119b63c4866ca1f306a414a50f7865a43da7c0c25d06aa3e02154c627055143de12e82e305250bee17d90f5832a0a52879cc0b093543c619e8e62a1df0b641b350ed8856138a748c6131d2143ae397870d03d143a60fb81aaa1cf0c9c5ed50e589a6123a157c2af1689438e269849081e703cc2244c89869a32227ccc3551f31438626b84ae8de3132c1a086f094730f0451c4de584ba0cc46f2505185ce4142838c33d06c50de623083789da700a476942af96b611f456942ab855e0aaa06fc5870b160942033c0df00cd3dae2288f6b1b8d28768388a1ca1bf19bc28d8cb49ba711cc6e98474a1bb199444350db8cca1c7a4bbcb4903c62cd24a5c54519a124a626e86a68b33175c2cc4283806a0a0a161c53d058501be0ed806e924324844a5892905a225da86cc53b0401435e028802b03da01fa86ac521216d434e41285971011434629b854303f9433e3388cb4a19b16dc38050cb8676132c63e4fb985aa3ee2864c3e708352fc65f881b6a18f3bfc5e4504b8992412c3c350c5830a)) (q (ReplayFast.packedGroup 6 0x13e427b8269190140f6265903ca417482c24a520d841a08b2905ceaf1b3a1dfa904c2671bed481e652916f1525402e2c6900aa40b05340a38014a40706545e74cbf932632fc497459d8b3a168c89d85e51d5d16ee2dd85928fa3204c2db87d0a2fb4284614847885d30ba48be4d73894a35ca900c5930a0147fe12e82caa3fb169c2cf8500a3d347a400a51b19b9646c28fdc6490a0144f66ff8592972744f424d4b8d886a10ac4d34a3980b2125247fc5ed04590eee5c98a3907762e321a3c34711fd47e66498090a3ef15842b58500935b10ac4d6516786ae459a8fac457092547ce1b08cbd08e147c624d86d98db203b28f7c4fb095d0fee1fd89f4a3db385475351eb88a23f2c8ce8387217547a6649877c932f10c42158996a3cf30a46ce8bfea3cb115c30151e393aa36d66da8960a3c3050c6ba51d78282475a8efc209044d4776215897aa3b710ac4d451d988a213046eb51d7826e00528eac0590029474e73c81c5049d3fde0dc82ef1fed2f7e16d8bdf1ce9474621d837b07b5473e0e28ed09dfb3bf457b9157212645d277fc3271dfd47367538500a39703e409791c98dc2001a8e3c33d096a1b0a8e2c35105d209741628ceb195d470e2fe8d1a84ef18140848276861f0c3c87d51c18a8e196a8dfcbf904d146f60dd8071201d46ee22185f0a1db0ca40b344b3a2722f543ae84cb096643b28dcd14d192946de6d78a98a36b0e2423b4e1f9da632620bdc56902f6387a4a9c13b1bce18f44a951b38862381a8d8c36108391b1e26586c722711be621d8eda8d631ac437c51af866208b217bc2f7072546b61c184768cd71534335455b8ab63b5a8d5c3570b4a0cc41048e831ade3b0c0578e791dd6453a88fc3d90a8a3ad27ccc20906ae136c34a87eb0b823bc418f8bff0bfe33ac32b4bd997b2447a780c1b91f3202ec7804f478f223d1a721cde31c850bde006845c81e30bdc07851a985fa1a027f4cfe90ebd469e73c8250951309741728a88a34b1a8c0c44f0785ea03c2739c4bb06923c1c7399072a3470dfc70651a18a8a0eb4635919f80b21dfa8cec63f0c6a14025ebc32717ad466e1aa86470d25426619d90989dcb115c772425984b20b446024fd98c9e1faa418c13d106105ee03a8fd900e200520a4c4d9029205ea8b1c37b22c546663bf917300b2023475280d49e970d6c3278f4aa32f1fac357519586b602e28c9c3d5174d46462ca80931811463e7918578a31b134c669518b984600541c48472a3130e941d384f500120e428c3c3911b7546162a28298a3070e3c1c680091ae1460627b83eca2ff052c32787948ddf181c377517d84ba3d328bdc25d05ce24c28bcc64f092945de03d815ea2eb0fa461147578c4e0d040948756a2e713646e35171865a32428b7c913018221828b6c5451a4d45ae0cc8569040545a63068500a2cf3a940bd4e4384120c5413182291c862fca882d10522cb302c6fd51638ae210f41f15083a1063dd2375c247010a1baa8b0c5a5181131f619c8c7ca20b12cc8824afb864a4202516c3610c2636223bac1d50ee928165028a2d03ae2bea502c1d503b628128afc0351fa5457621a8e06a2b714e433a8578a2b3146c2c4850099c3011c670515795ee12b47d75155864642028a9c4d30759450e31d8eae94070cc45014ddb97aa1e447e28ddb1b6d44ae6af803508ed395e72b8e0b11c9449672b89b8a1233034848510b833e3b7a15dc0510056148c6b242b585760ad418f50fd81f2010c35840c78086020c06350e98a86091c67250d384c637da867c05f1acd0a0e29282829887078c621507d8c6e099416250638442087467550558bd21ab2824c22b06c210624bbc97715e51af608686bc9ffb0c9c25a861e9697135c7fe4a5f86a20c74132868c867f2d2c52f42a786460a9a13ac32304e908de19f823695ef130457b4379804a0de251cc3bd14713ff60a18ffc828b13640a247eb86b21faa815c34b221536ee25e8dbaa00f14548674403880644aa7e7c51921d13a9e2cf8ea6854f0b3c1534275866e09d27dac31920f90a9619182a49e4f0be47934fa384ca180a7b4c43511693ce687e84e09e3f098c09a8cae9c530d6418f4b0b961638a200ec51100393c1e25d909897b30c9c19d84cb14660d940708bd89de712d4773c32721013b76193810d218d3b2619390c69d6311dc22e4e5b82b611ca722c4b9021a0b6c35e4dfb8652395a6c5d02b0ec9300e19d8f3297cb0bcc7e7447985e611e25efcc0517ce0c2c6c54b6589721b0a59ec33b1623133c389812c85530b941544b0b8e522f543c88ad4959f0c9c5674ad59c7a3ed46f94acf899612d41b190990e521cc40498bd50e8e05bc27180bb084203d20b0c09902c1299e5338b6495970c3c838467995aa2b2c33c8ace95970a8c5658b1095ab2cf45658ad495ef10f47584a6794ce086457c4af1877a300a480caf11436075c588467389a612f42288bdf0ce6124a453c2cf06cd0bc617885770d01228e5858b0288f3050c23c483189ae401a411c6750af5208618982c0900301d40cb81f88fd7170434947b98a76343a3d2c8010e0310c42178812855306e46284257886a23aa0b8d0d30f9903c61a68eeb04120cb476181710126095c0788bcf034200c46e185b31e7239e415480ad0f4a12d44ec84c90e02138c18490548f4f132c43347a593a2) (ReplayFast.packedGroup 6 0x62400281b105d2114419884d90342082474183571d8639e4128824d1e0a378c2a38549091d06860d882e90472001426e86ab08a2299409e91730a8a35b419891950b3a19147ed8059193e324c8cc81a10b7614021b8c4d923da114408d813d14ca3074391894b22e50c2e70d807d1b650ba626e86af047313740c481b1000a114408d8e9105fa04f4532917322da057a0d8c4dd0362062211bc33d066e21420f4c49f226106c6002830b03620d5c10483311d863a0c73c824d235609447828de30a92151c81241b1836208dc1938365096a07a211bc33d067224620f4c7310e8e39c44ec41b185d20c2c1938005232a45ec05d87950c7e0d942ce84b50e521cac397873117ce1d44386874720e6024c79f82390936138421080e5093e10641b884630dd2245c4b088b905aa06c411b865f03d11ba6777891512be22dc0d88b1484731c44488895b116606c411b8f21047118fe3ca863e85d30c2c193800505d21a5448483650d2a0ba4484863f0b4a1ba43958be7096a41cc04987290f220ba4484863f084227648428621027a37fc6b9841a8dd30c9c25a908113b118fe19383650e562f9c79289aa86170c9c25a830b13a2276421a908086170c2c3748327000a18fc8bd8b8d09361d7c3b48be70d8a3c944d48fb912a90c2e374800511320ba419384b50616274421a836521020cdc4b1430b8e5e1b5c185890b886a274244cc00505d20cc41ab82091d8613748ca8ccb1c523bac06780cd1d5a356c8858ea5179e089c7be85a70a2610345c681fd212e22e23cac3370672240a374c4dd0d5e1ba426e86ac8e2f14ec24a46e9800a46547ed90090c763abc09e9217092a3c6c2a080d51926339404291ae8c7f0d5c1048331232a38a477580cf019a3a948858ffa86170d5c6b682fd027a02e475280bb022e3e1c0af42779d4e44ea002c81713121e54002863f1132250448589d505b624843748be70e2e1cac45381311baa0c2c4a48f9704ee3ec24a4c42b12aa45fc4d6492188562f240848fb11355242e4ea82db12162f9c3958dd5061630144df490b9ac626fa44cc4dd031218fc4a08899096a27544ec84c91cbe04c244cc4dd128218fc002889922fe275416d8961066e43ec750872b13562f9c88a8fb0913313642d889d51132193c7a486af0bce17a46434899937e09644b047338c9e0b1a31fc0050c7e1ccc3cacbd910c91cce4a0842b086a10843ca89ab0e6627423cac9bf1ac626ac4e886e517ce15c434a85a50f221cac4ec9085114e41c43108961059a052c6ff88988e67169426c84511db60dec26091ed1c063f2a31fc4dd0312250425a91550c7e20c44ec463f93b20c8c4df810d218e0cdc19c896112a6245a002c005102d149e264881887fb135c7ec400589ba00140c443c5992a0d4e05791e8828b05143ca4005800a114426e8353230a46543554353800a114426c813d230a29948b9863f1b660ea4007800906a6137422180b313e90d4e26091ed028b18fc8f5400580ca0012037c9491ac6277a002c0050b62367426e8145197e01bc5db4145800a16c46ce84dd06a601be355844307fa04f48ca920b028a46148048fdb023e16942f785e900de3a9c053840722760054293904303320c1a1a9c005027a367426e83c506ae02e48c291e7095a12541a986aa878b001409e8d9d068e16748ca920b028a46147ed84a5095a1ccc20a83930a2e1a2c6ae4353841216740a285c11e9e164c646913a868f137435541458c9e482a002c00500cb10c44cf4005896a367434a800509ba110c0a289950992138c3ae879112f20ff42d2835308b201bc05380af080e005408f83c5099204f41a386870c421254614805302be403c33e80650e332d64205cab508c22cfa032c06512150ff609e85a509b20d5c05c918518ea01bc0579166828b04f42d284d906a6051403743c588f206fc5f24353827a136453284910c7e19dc6d983a9034740dc0af414581260ff4057840b1f1e047c24d87630ed21b5c3628e991d1101be78b822a800b26240028353142a338c0a290a0800b367409e84d9000a461422b845900de0d5c8b391e7204a405c33a85f1209239e40d189211a9101be8c28459017604f47ed811f09361da43628e9902be018c5c940058d2a267409e816901720d5c00284950cee19bc33a8add17623ae45ba8bb702b23b0490c8abc800b30a41cb847b09362b7459387630ed21c643628e9916ea485400286e30e1233e45d883c50cea01ba6cecd9d1dcd461609e84d914ca4614248521f8a3215e2773c4dd0d5d267625a8ee7134905166148479053213f431f814504d11c0638084351339367626e86ad0c7646547578d9d204b05cc24a4c8d8ad217c24eec0311931253e6b1881c9267323441349219b2208aa399c7330862126c3af876917ce1b144908d63128e43ec493492193ba43ec4b3473392420c9c39983630e562f9c4cc8dfb1265226609e8a651ae61a0422b90250829019644c8065129d41260578fe5209148761c183dea43700b43824d6186263582662c45723f9102620484ae854333b40af406f95ba11ec24a8bb9182e0a845938005198a01ba90ccc27164d485e31d920aa3d347a405380148853204c21488049d0f0be47435215964e0a745ba4e29841238a2909cadd092a2ee41518c29164d484630e8680a41f17bc5064c8189ea)))) (q (q (ReplayFast.packedGroup 6 0x15a418f8ccd132e126c3b186d701ce241424a90f50cb12416490807d1b6633cc61d8c4f208e484c4824309929203f440083090aea41ec509494993ea01f4184c997168d03f6002836b1002037c19784dd12920c2451580af014e01f48eb8b2901fa0e7c0df806081fb2ca403e80a7015e475c0af91e901fa24c43534b2980fa029c05791d702be2c741cf8f1b206e0f6c1b88cd7032a2bf47538cd11b792c7605791e9124207e4549c21d187128ae4a4807d13e90c264a4807d171a2524400800513ea024c509817f096a126c3ae875f17aa2f9c0b3816306120ca4084815f0242050c60b8e371092132c0b64a1387b60f84019856f0729051e0a390d293bf135c35349dda2361a9a4bcc9f5012602bc05384b523ae126c0af875f02123d4a440c1d1110125263808b4692334364440490182b2434c8f448a58c923e8a440c201243e07e2428c32f0286057c0178ced1936004c0ca811e908b08040fc85191a211d1e6498c308dd744a423a46d989ae30ac60b90348c0730244ee82288bc3030448b41db94462cdc0ed8b148b6f41b459a4523966e2d4c0ee8b1487772bcc1dd8a2b03ae2c721ddc1e121850c0e480891903c2076c5754301805a42520eacaf30602078c0ea8b2886032ddc0ec8b1c85db3a9c7e541999b0a123a078c3bb1149037e00286a30d320cbc06f8199041203c41a6830305da148c18090270ada3e9464a8bf700b201540d584951a1a08a22b6c209065e3734604430185da0d34104832f060215dc5fd807d0402091c0de8ea70a0246747f6831e8a470bb40788209065e148c8dc8c092052089a291c56d05db0d3407882090d461a641978ca11912150c176852317f22fdc3469117045202bc05381ab23ae06ec03e815f187247a2291cc891942150c176834d01e208243518699065e26748a68bf917ee1a3411480311ace35946d489de85db0c0417641998332102606b830382fe00120ccc19901be0014351869901b210242918ea702fe0c0c5f2807300ee1e3c8f484591ada04dc2db867b0cea3fcc8fb45b79102018c3b28dcb197a1a0431084b50bc216dc1e78491094612ac26291b109c6024c36c45e1886a270c4e9916f1b8116de06c92068a4710240cc80df000a1a8c34c84dd096a2e340bf86eb0e8e138c3b186d70a4619d41e88f788a471a8c2238be50f1e01dc181817f00c61a6406c832f0eca0dac0ac81550b6e148c049822501ce32948b745b787b20d846c68e611b8d148e1ce83cb0bc212243408cbd0a463dec2db45e18bc219bc2418477098612bc301820d0b1208b2301c3ed233a082c48845e18d0235cc6ff8cbd0a4631fc2dbc27d1d79102600286a30d3203640cc80df065e16dc753817f06062f94440878f141a152c33d867523ee3c6c22b86031fe612d418e91e9015e27d41168421079a165480c8495098a048427187630d8217848b78c5310c10fee11583fb081116de00286a30d32036426e84b5088e2e344fa836f012605fc3a385b7129221140848ef710a11e9e7bd91f68e8f13243d346eb8e8e1baa440cf690dd5066606f800509ba05fc06b8577060201f4101819904023a147f386a30d320cbc06c8881073e305c83386430286338c178907d02be098c30e846f23d2111c603488187be0f8422384071d4e10148ce822d092a3c6c09b8c92905b13d46a140dfa2fa001435180df12f20cbc1a6882d060605fc078820918b20c7c32c8c3704d21a0427c84fd0af920ee1048f8300fe00ac7af482da2fa03c434c883a85db0bb433b8d951e3920061b780048dd712d441686c71101037e00286a3060225e41a680df02fe15b440080af014e31648eb82091b8600548f386eb00e2125433a820090030cbc5fd817f069a08241808c0923be167c18f919d18b203c434c917d04d230dc5fc868118c6441a2b6c34d01e2082418086a3065e284c8a68c99001a3f9c4008c310ada06e42d484ff04d218c2509c34d04120cbc60491df122216a418f84ff0b0e3fd488382691b4207b409b815e81bf0d341048301065e328464485430376037c50280af014e47a48eb8c391fd6057c8fe90d71d01281610491df222e1df40cb8feb0029037e1048da919120d3407883010d460cbc4ce89df0ada318c06f8e8093bf3f9c059831f002630dc7f7499d869a08241978c091222037e06f85a892f300140bf86a30e02255625a89170d8e21924a4d0b909c51c7e5ba871f176d248660b8ca3092924665028a1290770d341978ca1191220ec5fc8bf70c621b2241dc34d04123dc46508011237d20b641d882d219a20da488c22d0a3e089a484cc5723f922de7f591fc915708240698c950016089c1168dcb0a3e16a42c38df891333fe418f48518996138c3ae8bd51f8a24622dbcb8d10a221845a685b710cd21460608a928fa31b4429e81cd1a0d1e560a38c9305691d4660b86750a7a40b424a4747886a10ac45545698ad24042398c0c110c51c461cf83e08e1b17b47018de28dd3136409e9166800b00144c4465f87b200b41f0463f894a3a4a0a6c14d028e47a22ddc11b1f6116761f083df0bda363411580331935127e50687b688c70cc474e43718a8a14e41f0423999e630ec2f841b187ee2012002c005102d06863e88818800b001426e81b10472068213bc68b04ed0ba6228848f00ba334a11cc4c108a20dc40c441a189ba) (q (ReplayFast.packedGroup 6 0x58e81c910080cb10240324149873a14e424a40b389463362032c0650166037c002832f06de052434e821f168e25c42d2816302aa01dc039815923d211646b684c5045206ac7e784f509ee17446ae416393ea024c05380af23ae057c08485690bce159c2ae8ea70a02160c24a8649096a27640b186e50f22478a2c1c6d1073e3ba47ea83028ad3283436883e0898b0c740838c92843f02cc45c4149800a05fc0a4843522de2a520a4c56902aa0564032807300ee00140bf80df09ba05248f484591bee099c35384d70922124c1ce83d10d1647f490341498ad2001426e80df01660194262814900c6024c8f8414982aa01cc03b817f043e1a9c1b5836f065e135c0a48490843f01cc03b84ad08b2160a0a4c39d07a225dc0a492071b9644dc10f851f221616a41f58090829333940a44583a3f201a22b4c00506de019405980df13ea024c2628569015e029c0bf91d702be04242c184351386244c89c84b50e72058a2c1cb350b6e065c3688b4907b6145c78c456993ea2e3459a85b7032e2d248a68e2a8abf135c7a444c581663da45a344a787c20f6c28b87828897115c3b8440d89f2160a032c06507f70014210817f12a907060e08b34845b10c445041c18b6e065c5a4853d0afe146457981e11441065e0f38a20816700147b380b2829b194416340e788ae194a059c14d0166039c22880df00ea01c40aa815923d230743918d6d1bee0e1c7ff414d8166039c400814d00fa0554228807502b2065c2518dd2832f21446e3414d8166039c002880101be053434e845100fa01d4038815502b224842b4839108e611dc7b58d730a8a3f720a6c0b301ce037c26e86a709ae01f40aa8cd31b66371a0a4d20d0b95013e02780531b8d02ce073800506d6200406f832f09ba02cc0a489490b4a45ac7f2814d126a19243288a130a0208b475380a70bce057c7138c228293039c05984c108a2200400280df09ba065c8b5840d07f617bc1008e85182e052420380a723ae11c465a8494829302cc26e800501be2004073819707f617bc742820108421694206916b06d60cbc116820b0292305c22880df0abe371c24a84c5196a1c8c08484b509c607043af8be7215e23f21fdc0051002137406f80e70166065c20689f5014e475c0af8c2300ca15d4388406580ca2d1a0e0c4e30d8e1d7c5f38880832f11441b5819713ea11247cb89f50d4e135c36c83fb040206541e69007091d065e05780a723ae057c6118197073e24620cbc9df1b8d02ce073800506d6200406f832f09ba02cc225869d22d6129c2ba8a0f04023a140cb81c1037e1e5442285ed0bd2284c62b8ceb227a1402422ca1501be27d483184b511fe313c42288fb121a441448e48ff98d2476a422cc4f0d8e218a253c4a7088627d2253c14322d6129c0e08c29092a192475d8cea894f45ac7ba82c7040207e442282c1196a17ac61f821d1636129c2c9444b96961a9a059c0e708a2001440080df09ba02cc225869d22d615d41008e85182e0f84210855f1b8e12548b984a3098a188465a8475021212d4271875d0ebe1e445f388810d8e247a440d0af1091157e60b84511a26016c24781d1094613f40a8861908e9112e1b5832f088e27d422886a709ae1b6410081f90ade065410e831f1ffe0c246e38cd319d237b423b430988a20544080847719d2123a059c4dd08862004184916b000a10341c880e708a20dac19789f5120a453405985eb0026082c901831f0cb230ec61b90bf091d10360048197141e157c0fc4309800a200406f84dd089622044fa40e786121034073814300ea2402073c40d0612039c002836b1002037c26e88ff087a252635384d71e92193c4a4814d126925260cb8fe521a2339247fc40d0612039c002836b100213740a184490b4a17bc2f4916b1fca08047538935038247ea206c40d00fa103418480e70842001419784dd00ea01c40aa815923d235b46fb831d089223fc25a809309361d7c5f390ed1281103618480e7000a0dac40089dd087a001406f832f09ba3d54206894893bb0c24073800506d6200406f832f13ba17bc74282010b4a3f944a488ff0416475c0d1892093bb039c26e84488b3b43b4425430981ce001440084dd13ba3ca40a1836b065e110c22385ef22d6167418488ff073a284e18e820d23f60b12452c4571149277607384dd1e5200140738801065e13744ee84470bde41ec2ce49dda1fe039a48fcdb7123d25e66898490926b0b1c1628263037e47a248ccc17123124168a682010ef213f40e84881a29a220427e87790a7214dc4ee477986d60cbc7f38a0f1d0a02cc10e8013204503f6215893481cf00141b5880101be0cbc07e869d01ce16947f28905014e475c3bc8979120301c44804979800a16947f28905014e475c1b5832f02be25e47438575023e2a4c507497980ca25e23bcc5a51fca029c8eb894900fa01c40ac91e908c637dc18e826704523f3c2f88cf30ef125267f280a723ae057c58e9037032a3a1471b8dbd182e44fc24a490593ea08ac20c807d1b11039e00280fd0d3a0dac400832f1292039c0a1830900fa3f8c105808918ae265c24d89d90eba13243c88851092a18843288ceb0d0a378c2b485b3240121466148db3058d0c2642885eb044a283a073c949000a453404980fd06d6200406f832f0612018c03e815502b23f8c49080130416) (ReplayFast.packedGroup 6 0x382c47748f79c1623da54ac4c71c0d2a4e19b8a81896a0c9c88e4a6391f2382c41546d5922e1b5433884c7149b0ce488946d58daa205a51ec4c718f51b5625a86d511dd28c66a5824c945713048c54a198676247a509c1df1501283e1aa863d05e6282e09a8fe093bf277c5058b0f03be2bba504c00d0012053a500c333063d277e4ef81d903ca28624efcb3303ae29320f3c1e713be07840f18a4a93bf28c40f28b8683cf2bfc58681e7141127768538a3c938f00dc1c849af948a2eec0ef8b2c935b3424682861c8583056c8008e5a8393072416040a1a1fa0282336d11105ba19b24cec3e50d6d1b262c686c8819303247074821862a2082131c2630226374235ec4b90d790b8e171825d20d615ec78c8539205525e6706805d07b52556320901c859733fc165468d86320c74130868c897712ec77f48a19e8e228206fc0df0b01247e193891e92930d54802479586aa31446be87950d2524d60888117002924c689d8ee48eef0b543bb425b833e0052003c25b000d1ce639c8f0891fb134447e8e7c924312f423a491f9ac60b64690491d99423e94813856c8c4b3aac349430f8c4a0c3a48cc3910016002427d466d8a9e19b248ac3e30a760f6a471c09b1ce5201e40389af1cea238a472c8e517462022489c20f0029235e71088d6921b0d3c780488b841e222a482c31d062e0a4a3e1ce210f85240626389c690bb0cf419d885c91ff43ec46848fd889a128247dc14b221922ae2df8f9a83ff06e40ff48a18f222f547e28ad502423c72445c35119211e7604f879c81970324065801491030e0423b48639f1e0052422cc0b2205108e211842b1005200621588168fa3108c4cf47a58992219a2c8c59107d91e562a181cc823b185408e8faa8b2f165c421478f92f2123a2c8c591063d1de68ee87f68ea31f443a8477786822f5a00ec1d700391c060128d0a8b930dbc50045838b92160a158c2b10f1d10a638087a4850f2e34214427b850e09ea398c3511fed1c8e08c91b48e230f2c8c946f1869645c215dc1ed057508de19d82368ce300144e2450d8ce244fa154c3510551015602a8cf486f314341bc403d8a4200f2376c50715e11b662c391508d770d5c8a741918046064210dc32b043519660f190da8c3f0c9c30f4603935a20622dbc3391f19168e1c1803a8b3b0fac846458396f6019a2b4c32914c5126684e8166881319dc24a43dd89ae3d24327856886a7226487043098a76123a159cb85177d0016002881684b3205440687e704b21f72158c6d105660ac424a4269805a0e5211dcabf03ba2aca106ca9501c6288a0e1c1dd0eed06ee0aa81591bee47a20a6ccb31c21039e073849481e31cc448a40df829215ea037c20d1de901961a58c56806302fc05e86ba800b00140328209069a05fc018814d22c23e94018800500ca05348b080af065e08242d2822909ba037c0378f0702fe0d3412385e90bce316464a8f8300b206ec0d5836109f20f740e182eb141a08b407841c38412408a0ddc2ff0401053626e800501be0194018806f02fe0824197814d220e015c64a8c091222128c13b911a829b137406f86a700ca137400280df006201bc1238f0702fe0d34104832f09ae1a2c813814d0ada029c8eb849311320bac163414d89ba001406f8065006201bc0bf8c590d16135c12385b3017608241978bfb05fe3ab422b8493028230c42ca890b0242055478684b50936314c3b186c10bba21c2037cf07069a08241978ca1191205348b085a5015e029c114806f035613e40dd81c308120c7a0ddcf710022408a037c20917f606ec0378e78829b053435341c1a3ae057a0a6cc8919420d34197814d05d6070c498826504c60d4c88b414d865e0d346508c89029a150c10481c123fa115c7b88c0d02820c220a6c209202605320e0cca119123c1c1a68209065e302411480af029a3dc40d58011190105361048bfb03763ab4037cfeb23d100c600280651e0e05fc1a6820901be0cbc26e826905d6050c62b814d006216dc6f186a70c9e40cc455403180ca09a400282eb02860534104832f069a315c783817f01be32846448da9222e070c04980310d3a17a42f385e50b0612d41148a99056e0d840e088ff195a35cc1f186ed02b2138c708875d0ebe2f9c037823b0b3907064cb883b07520704078403181be13743538b8d09ba111c032800519420cbc104834d04d2315c88b8da905d63c1c06f91b7006208942f18977195a2302018cb8d04d22d2c0028065065e38a41318f07041232841a68c57222e024c1758143045200c408f815f00c647c2184c4d70d161262134c005065e01947838209069a05fc06f836f04d2180c05d85b70612168c2f585ed096a46e462c8227226e3ffc32c88ff195a1bb4271875d10ca30bc445903c8c0700141b78065069a082406f832f194232242a183090bd2179c2f28583181208a48a6914b1ee21de42ff88ff168d0c2613480df125109a600280651e0e05fc104832f0d3a38a418485b7237231644888dad04d10c2600284b500ca0cbc714869d09ae0dbc7838209069a22640bf80df09ba32844ce8447171a1a2c63990e10986334c0908137186e0c2465688630de2257a0a6c1c5029916de104832f0c05160e1a68209065e0c7a2b4c247058d128e2d286a6881309940e28e4287f7181c434406587f6019210fc14322f1))) (q (q (ReplayFast.packedGroup 6 0xb7485941798f5625d4404412b89b6465a07bc25d1e690186030825d04d60b9c09d8caf038a443c3108e5d053605fc1ab816909ba05e403181591f860c5c1a3865d1e9a271448084b5038e0a546af802b1b4a360486b8eb50a060ebc21090550d5a138c35d82510ba61d7407b810701761e443aa844d08fe1204024812b0dc61dbc39081ed172620aa0f6c685210a14bc16f855316f9071e030817f068e19bc887417980c20974173813b1bd236a47a689c502be042449a820f238a0c8473584b50dcd018603082f90bda05fc1ab84dd038e01f40ac834704aa3d0415c8295120a130c6d281ed0d02092c12686ad02f216fc80585bd190509560bf85ed038e0554030807d00ea1ba41a38071074e271426e844306ae184430982690f6a184c30586110cba074c26e826b0d5a19bc33d8e790be238b466c88a317622e443b68ba0838f01842f681c71b523cbc374890105f212d40bf835709ba1ab480791bd0ae6388c10187f302fe02d41ab9053120a057c12882310bd202441f089f5211241bc50e87c50e01071e03082f91b52184c30883570cf6158c66c820282eb04f460286e880c336a417e85ed0e7a018461980610bda36a439e8ef905fa02d40bf835709ba1ab40e38111022e05447529167180e12ac7768091126a05d42f3855a82eb301c26e86ad120227141ab86810cb60e5412a844302ea28742fe84b509c6430443e425587c60f7c2f483a11dad071e17e835720a6057c4828f9282eb0d5c1d38c0d074a1504067825480c336a417e806102b218446c091191df217b4180815502fe1cf44e2860b0cba12d41ab84dd0d5a19bc33d8e7902ea0ebc03b80731ee203348268321038e14a43018779067a28f20e3c3cf055d05d648089c509ba110c3c288a30f6a12d4271852910fa2dc40f18bb080c336a430586110bda1cf448089c505fa12d41ab867b02ea044408b8151051609fc1468ea50c62140418f820f126a01840e383a113fe21f444f84e282eb36a430884dd0bda3be439e84c305fa0d5c829815f02ea34746e08357051209f40d48631083d1cf617e80b506ae04f405c87f50dd202ec08b90531b3a00b401580630cde19ec24a8d25181a38b439e87b5932e205a39ec4dd088607545c983f70f6917f621189988bdb36a417e817f06ae13742f687f515323cbc2fe815502b20a546d281ed0d021ab4482824d049616fc6ab8ea48bfb3cbc3fa82fd06ae1374356900f237a15cc7118681040647042fe873d0fe709ec10789348e7b1374356890106ae057c82981750462383c25a8c630bd2024c6788f3d21521c0610684e118161fca1bcc3790e7a1c02619c159052a00ac603c1a91ad2196c34045ed82fe36a454c86130c16184417e84dd180e0554038807d02b201d42e785ed22321ab433d81fb1cf2310a2f6c61306ae0a24619831f0c62083c0588015020e12942568f15082e17b47ce4c0782fe36a454c861305fa36f4603867b0405301e1ab828918660a346034dbd8c16184417e835709ba045c0cd911920a6469c3564c8d92ce360c4f049c19382471c4744a999b5213746de89c5120212d4270875f17ce1d743c88a991056360c3f7487d8ebe2f9c3ae8791191a382c43e4dc1a2323e4a6dec2fd06ae04f405c86e9022e36740af91851c8200b425284ad1e2a105c2f680f28dd335b43744dad9e2608c400a80711c3536a60bf83469b433c4c62986e89b3b01dc0af47f585fa136409e8d6d22ce045c74b82948f871f0c3fa4197832e2d226b3cb191452077c5b047f3a0e61fca603c31f041e08c40af406182b2018449a48d58fde301c70388d4855318f41544d659abe2c5a030c1c700c134866a48d07192e34826aecc0d1eae356e2a384949a0f0d6434586451a0d35262e2864b2235350e27285c69a433ab488d4d138d163ed4643490189922402369c6d31d49158e0de8563040134361dc8ba699b3182c1448cd8841b08345a34d0b894a3762683cd4b1dad33d6127824b0a6e352a679c31d062e33b68358ee098f71844305866f18f5338e7b88913063a3f1a66ccc331da1244e4898f70988706f470c8c42833b0c740ce8d4a99af0cb42f38db9049e0c74108853d20d61402651c32b096a0592650c5650ade140264fcfc7023a45a264dcbe7096a3202648c31d04c23ab41264c8d8f5e360c3df4c87a0d63db2116c22d0f6d320685187cc98f73ab475740e781ce124263ac05d16ed318e107877c98a711447e04c2b93a610d440c465b89f213d432d4c0792da10d43f747398e7227124bace211856207a39cc9750306245c60380050996205c39c8a9898a30d145eb8dfc988735fc2804c37896a4422586c8710f522c344214c2b981644c25ebc0c1102d23fe47f88ec838301ec0e046c7886a1b1a4bac917180e26241a28bd691af235c4ba4c078daa21924e1c9c30f45301608b815e97af132c88946f589fa1bd25d1c17f1259232604d809911912e3670488cc96f710d449e452995e62ed45ba8bb1157a14a46214b77a34230f47574b4d8ebe39aa599c17f131106760ce905a9653189c3f846d582fe1b5258ec3710cb51b5636a89889637485456e46d382e61b4a587c6230c561fb2586c43521e6382a36ac17d0da90b5616a892282970d6c50a855f1e96193c0a591ff05ca1d6a105c20b0ef92bfe3118e6295e31cac577cbe71533) (ReplayFast.packedGroup 6 0x1c432583a8833b0674306890484fb213c43a8d8310d507b6192911d103d065e1a88196818f23bc0638106834b0cf48894007899613843ae8a071bfa0c440218006818f12d426584e10ed21b143af8be70eba2f540d282332146421c04e827d103e042c86587fb05ea031c415869900b624340f6427d899613843b486c5219609e60c1898884d336ac47c41a5834a041a12ac4cb1216381a0f7c23706c9071e32191e0832f06e482840c79f8a031c71e4123809a391a087c4cb1c0e10c4703899f085616ec4d5410780c2219202dc197020e016c030826b096a071c22f811b0f52132c270875f17ce1fec19682f51f7e09743e687ef1902328c1a08095013a281c6fe812321fa043a0e3c197096a041c02d82330ff60cb417a81c7099613843af8be719021f3440f8ca3013a042c0848fbf04ba07b63f78341140e031c6fe41c780c21ea40cbc197034b132c25a84e115de1d7a0cbc10700c22c3442188551c121a743d2410786be041a0a5c09318c5047604d8099107d016e02d82f5020d04561a081290eae127450340e9981a073c29e83e080b7137407486a7020e0d3408a84dd00c2310407488b900b6046c08b815102960694506920f0bce065c1278f91147204720a5c0e90caa27140e38c0d055d04761a68935041e09ec2e485e71eb9016e620834d02be016c0a08d6d023a3bec30a860d1cf2052c7c98913049e335c1088c53181a487412a414b869a409c0698fa10352083c7da8f5b0b9104760a58a0d0bce04747d4824e834b303424a8f910db613e47714197849a0c746798f890be105d66068d5b039d016e5048fa10632097c02d414b8296073c18e85bf0239045608a84dd01d21a9a08ac4dd00c2310407b825d1bd20d440748061228e35440af8f8b1f42357c0a190270c6221b408a860d23a6327a08ad045075a05d4845811482eb17bc1ed857e822b28741ef81a481ef09746f4888b126903a603080f7020e045445c8151022e044407484dd18820d640cb84d71a9205d46068a0d0b0235a46438f6d079a1e341cf8fb51dbe144c1dd89130d1602341438d871ae610720bac10700c203a407b8115022e05441ac84dd1882065c6a484d7117205d46898494832f22e44e28197038f28346b49064832f30340ba8f191d7e0aba0bac1971d9a172208ac15f020e03a426e806118820d6445c8175022a016c6a481411a42073c7db8a0c80b728240a78fa12086016c67f417581d203dc08388b909ba0184620835902ea28342e48197181a3b32074c4dd00c209746f48c41111624d40748f8b228e317c0e3860d01a63ab41ac91cf049d071e171917b138a131c12e8de9111624d46a88d5f228e41141d683df143a06940cbc4dd089210a40cb8b3482eb3edc2bd8f1909fa3244781414b9f420a4c8228009039d047676b825109ea411481390f8820f1374030818881ef018426e80e98d3a0622030c17d06ae018407482fd12a631ec07b80cd019e24d414a8905020e369434086390d16452c126410781d20bf403081ed01ef31ec4a982fd06ae1dfc09c8151052a24147b882b904a2092c2e181ef0c661a02074c06102ea05fc26e8f1109ba05fc03081751d6e0574066893501d2052c3748075005644647a786ae81d301840ba8eb7019a24d426e817f025605740748f2b00ea3afc1188ea51b5a35546098657120a3bc2074c17f00c205d475b80cd126a1374095815d01d23afc6c08295223217dc075cef10cad03a60bf806102ea3adc066893509ba04ac0ae825d027632bc07b86470c9a08f412383210d5e03a478986d300d200ac08e8eab0afe3d0c22188b90f6a25da074c9c5098e188425a80e921ae0a5430284e10ebe1d845f386bf117203ac083817991ee209a083c5510ccd03ae25a84e10ebe2f9c4d188031cea237a074c4b504ba131c05d807700d232dc08380eb052a185c286851b0a423c542f8842109c61d7c3b18be70dae03a472b87bc81d712d426380631b4a417c6af8f150be21084271875f0ec62f9c36b80e901d605e20d2c7b31c1221da0bac06102ea3b140ba82f909ba05fc030812b038e0d5c06680cf19ce24d40d28f131d4a09e41348da108a202d42d1918484d30b3426d8ebf234208b47918d31199246b2116c753243a137425a822d04d2287475c8389088509e6142912a834b13740bf86af019e033449a817505f213740bf80610256071c13e86e90c8a192c0d282790a1a09fa13cc06102ea09f437484dd02fe04ac322864b034a12d406780cd126a0be467382cd038e09e41d4875304d228743258f4f1a0e148458b427989ba04ac3258e13016a00ec1c28d06834b0d5c1408279034a3b4213ec061019e033449a817505f213740bf812b038e3afc609827d1a6217bc7068d651e9d09f626e817f00c204ac0e38ebf182605d406780cd126a0be413e827f962e3d3a13ec4dd02fe018409581c71d7e304c0ba91a1096a033c066893505f2339c1668d5f143a0f7c1348d670816266a134c7b3112a3b1c43b42558b5e46ea0bac4dd02fe018409581c702ea07b43bf815104aa1abc4558789225e241212ac06103da1dfc0a8817f02ea137409581c71d7e0d5c15f8f93120a17dc756824e83db0334067893520a5071e12e813b05ce37a43bf9053019a24d2074c4c7038e201c07489750f9503a604d80e8838f071c72b87c2838f)) (q (ReplayFast.packedGroup 6 0x28aa0a2c17f020e065c4e284d9027a334c0a289d902f2052c21591dd238e23820a5c4b50c4213248258e0711b905160bf8107032e05141a340b98172114426c813d0922461402c80d502963e5c1f480851842400a0a5c0b908a2136409e84910982461402c80d506f610f476c40b988a2136409e849106ae02e48c28059019a052a0a2c9c50982136409e84510922334c0a283e7198d065e0cb81bd040e07b421588e0840f06f40cb8207042a10ac8e3817f12f508560de817d032e20040be8804840f06f40be81970c0506f60bf8207032e131c0be8215096a05f400388cd06521f3484081bc842b12d400387cf11ce233c8b284e2840f05fc2638e07096a065c0be84e30ebe2f9c3e18e2115f6202a0cbc8ef02fe05e40cb91c71311065e0cb8179040e10c44ca84b502fa041c361830d0436165477e89a4840f2a540bc41ed82fa1f1a062c7fb018a1fba0dec00711b244144624197898e05fc0bc8197037a261425a91c7067a095c50f41bda2ba23740cec4351de5065e0be8c2b1c0e23c20bcc17d102d03ce260800b001204641c48a2b02be12b4014807701e6105a0b3c2d10c4e19aa0a5cc231f5d041e36a814b032e052c083817d000e059c8ca81bd101a23a425a8ec712760b6c4de4167829605f44e284c702ce05e447a84c71c1105e600387df103a067473541678296041c0be89530d2a059c0bc88d3152623ca0bcc4b50d86457419b896482cf1a5425a87c90fd2206c19b81ec8297041c003816702fe46540bc814b03d208541038986842b05fc8ca8007037a261a0bcc1790da907a66b18be70ebe07a20bcc167027a05f40839195000e06f40bc82151ac62f9c3af826911da07a60f486ee84d3358c5f3872b114e0c9c2588ec717be0b341ee895e842b12c4003821507fa232c36183371249085605d800716f60da400388ca82f304f40bc8d6317ce1cac4538367059a0b6c1ee87ec837b05fc19981bc840f04f40bf835b0c761a548a192170666299410a89ad11320bc46f341bd86b6254c665863b042a2264532419d85b641fa061c6070185059e0b38007138a131c735875f17ce358c5c6416782fa203c735875f17ce001c6b187e2820f059c083819782fe26020b3c1071382041c0be880c820f041c599414b800e2e8a083c6d502fa059c0cb8327000e041c0a58be70e561d7c73589c5033a23c48778bdf117623ec4eb419d8a4e44c20b3c167032f0cf476e833d0962001c0bc86c3119505e600387dc82cf001c0838be70e56052c0b1c8a712c5052e0038942820f358c3f28e75119d03166c18bcb114d030e1688668813b360414a40959412426c61280b680b7352c2c94007896a025402d8917013a001c39c84c70daa13843b486c50b6e215204ac18300b61ce4263809d000e1b5404a409d820e001e25a8179000e052c02d8917068a031439c84c7140e138409081290ed23e040b34007829609ac02d89170e72058c0cb829b098e13843b486c50b6e1d7c5f38207213a126404e8995068a281c0928dfd0186001c856419780b61ce448b814b02c60d142638a0709c204a43b481678d8a16dc4a84163818a016c0b1834b04ba245c17e8739098e40ec270875d1b56060c415416380b6245c1a287392076281c09481830fdd052e02d8917068a03140a581631f02048450341638296058c30f88dc82c7031417e805b0e7239ac1a5825d04d21d720a5c05b122e1ce41a28162818b052c02d86d5018a12d439c891721621da436285b710a6060c02d86d5018a1ce40a584c70129052e08380c5896a016c39c84c709c21d7c5f38917068a281c0928dfd018a030c0cb814b08be09ac84e81651cca059a0cbc4b502f3060c02d8c51122d052e02d87390daa05e473587690d8a052c48b819d0b6e065c429419d80b61ce426386d5122e060c526883c82f305e402d891702961ce473587690d8a16dc13c41978306052a003c629000d05e60a5805b0e72245c1a28183098e444c46d4163940e04a4468414b80b61ce426386d502960254083414b896a016c39c8917068a052c12e82e702f2065c7358a070ebe1da40908be70d8a421c2db81090ff60cb40b141978de61c3a0bcc4b520761f320a5c345096a043c50381290fdd043e25a903a820f016c36a8840818f41fc85840959c121ea202dc10700b609ac063845f11de12d419d84cb1f1a1ca43958bd517ce139c0b78bc920e6010c07c809d012a1d62030c0791c35016e13c805b00c213748d280c700b6132c087811b0c26440c1438e8d0851043e03084dd1896031c02d8ef90c26046c08782a9151243dc4ca410f89ba0184063805b1df2043c4e2875d17aa1c5426588d4821f0bf408d91d91e8215dc03e818918aa057c351848d088e0f8202dc4b500b627140de90b080b7018426e8189096a06f447784cb09c609fc34e805b032e35b406382f90236043c3728a6302961bdc3cb8db502f1052e7e28e3d024202ec0af807500fa01c421180152146052c472410f84fe1a7402d82f9018e046c0ce810f105506f603084dd0312031c3af8be70eba016c13f82f902361a74531819d869a0cb43c88bd5185e2b540de819c84ff09fc2658e6884ff1d745ea805b05f2132c03084dd04fe24a4486818884ff1d745ea805b05f2132c063811b125223541a0871502da2714090845109ae057c249849100fa) (ReplayFast.packedGroup 6 0x283c163904301e60b1487483150e8d041e0bd84350fa6041c40f417b864631f4143891a826705ec0f68723027204cc75291e885171ea4145884684f3178413c4207929e2f9c5a64167814204ae0618c5e818f04044ea81150186007c25a8005018e271208ac9890187028408082a91e0e25040bf80c3096a1a7408086710d3242c43ae875f0ec62f54360812b02ce10d45f384c70552040425a90ed1bf6024c4db885b181204542ca89591b920bac10382ac82cf0b8c3d4412b896a19c4858875f104a2f9c6fd89b4818709ac34e81010ce2131c34c82ff096a270c43884e30ebe1d845f386bf05be213c43980c302ce21a4095885685bf0bfc25a81010ce2131c154869d1386138c3b186c1065e21c43d4829b05d60b7c5fd8ff503722ba217fc69d055204044e88671098e0b8c21a849b0eba1d8c5ea86c10e2a0b7c17f8207020219c424d875d17aa1c544b042df8552040434c826b069e0b7c2d985c50d160c044b784350bbe224a180c2eb2066282c1e282f584120cbc4848c0885c7040415486990ce2131c135834f096a13843ae875f0ec62f545f386c10e2a1fbc175820705be16cc41384b50f3e1ef42a790ed2322177216fc20912390aa60bf82a8857337ec4ac42ad9bf622ba154c91701420aa440b84b50d8e2192154c69d13a10a3648b828b81822192143c8451ac50a167c981a28503458c57b915700e645d213fcb29105109e65eb87d284ab104c3be422d900226aa0b7c315213d02e626d89490d5d02860c1801f9312095419d8327099612d405c80dd01420fbc76483650e521cac5ea8be709ce05bc00f90728143028403d833b064e09fc11640a184f228ca00fc083003e028213fc33b059a057456742798fa226aa134c3270ed21b14453836305b2224a116c4b5045a3d8450342678d16124a12ac17d10c9086e26484b5043503de17380f6848313e449840b9842e02e2105c0a70415081e1ac8f0083d331ac185412b86f642bc8768109012609e4746851b040d040647780b981720404265825504cd02e6080832b096a001c05c81e9025609a41208efd0b4209e4084822c84f33a347d784530c3109a64e881e901720dec1208101096a04ac265800722ba1e7c271875f17ce326c65180930212081c6108e8c84ab25c470341e9933e040426591b304cd059e21784c709be059a05cc8ef137e04ac13380b903d2275205cc0b9000e212c2658b8c825704ac080825504cf090440b412b8d4604aa131cfe91cd5095e5b78b8308c22ae2120c183025508c602b80e8845b132c37384e0843730bc6a942158a3618620dec4c90379075601286b11aed06f619e8f38832f358c4c64145826a098a09ec2db1285031e16d80c6825726247fe8100821b0cf4433410786723b72080c0b910c903f64be810d125503ae68b811e819f0bcc81983511416005205cc17f0daa02e40a2817d000e12d40808695019e1de440b91db085603f416d8ec711c1033e0a284db0256033c083800701d604f45a58451092246140cb815d00fa1dac1e781750dfa075445c41978256041c06780cd184605f482982cd102e2624578836681d70514080812b020e0334003819701d601dc03e806904623c2c131831d1e9d03ae0678b770d2a0334611905301d638341f083830aea08c400a8263060d03ae34a84db0fd617bc90e8231002a3c2c1318267063a03aa0cbc14502021a542e084db0fd604ac0678107019a308c05c800706660d6c0cb815d037a3afc79a831d056e09320deccb520ba11da0cbc4dd02fa02e42218145138a040434a84db0fd604ac0678107019a308c0038333016a0d6c8298173032e098c3268647055a3a94768838b08ee40c401d4197898e12d427187690d8a001c05a8fb31d7e16bc65a847719762bcc19f88ff11b90406083814509ba040441886ae820302e40be828709ba111c09580cf020e03346118007066605141ad89c516ee04040cb807700fa01a41188f0b04c6099c18e86af1de23b5c0bd88811d59065e06780cd18460d6c8298e0d1eee0e0c1c08241002a3fac7564101817216b40678107019a308c003814509ba04040ae86af02f62dd455e8bb3176e09c4893417b8cde183c7574101898e033c08380cd184602e425a814502fa137482984e30ebe1da4357867f0d8a254c75c8100825702e40038333028a0d6c26d817d020e13748ca8f110efe271409d815102561fac34a8f371d7e32d4107847704620e0c3da84dd0886131c25a80b5000e138c3b486c51f92065a095c17d028a137478880b9016a111c143812a82032f9c003810111ae229c46a412b8b5a3f240b88bb282031f6470588c6817305fc083817d028a001c26e8101106202e48ca41018daa001c199814506b6136c0be810709ba04ac8d081bd0d2a04043bf80cd019e308c0f690070bee32cc65a903121be3afc0bd8efd040e390465b9053059a347c11641bd82564684199835b09b606f43bf80cd019e308c0f6866f0d5d04ae26084db1d5e04ac3078723042a11dc23a838708a63ab210ac11302a2459a103cf15183907b6260847508ee11541c49166820304ec09c81011d7e0c7c65a820f184646d411841bd898204e40998101029618c418f84ad041e308c118838908ee401c7d69003082a00a481041978fee1f7445387e682f32d0c5a8847d15a1052e26084af07d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3844f542ed87c20bb44cf43bb943a267a1b9c373133d0db604691d486d70dac1b6831e874b13441a48bd50f223f143438dcf024218848c689c4871723243e0411d823a1e743d04385820a28021b4cd89214907b61ca8c9703d90d8e1c890d5071d0d3e1c0834e86bf0d646f5435b8b9e1484668846707ce0e421abccf903ba15520f6c8ab03d90bfe1978fd70bc6144c17f434f8d16325c756434180b230f2132c93d0682279210dc1430c920994669821a869b0a8c53e434b862609421a3c08f063d0d161ac8ead14610d0e1078e0f0122092c5fb8bf90d910bfe78c910685db3ae417682ff1475040608088c08683181c4ed433f96c217645b4433996ba175c5af42cb86a20b2a19bc329230d0cb62988d14865336ec01b90b6864b24dc167895685433f8c1504323805a336a188cc77071e00b40af42e585ca3792186c57b122a1602185c5d506162e2c2ed8b888617175418585d9170d0c2e2eb85d485f7169c17d41d983b227e454681d71509076618589f303b227c2185c1e514250c062c6841a85ff0edc52142fb86fa330217acaf3211e28fc50842ed87863432171c3550c490ab61898f2c852f363414b851d05590b7e0b389ff11350b661738e32858b13d47ca416b82d621ca15ccc2d1a850ace2cb885a855b00dc1ca42a9905a38ea143c2fd028611e40e38f4517c90a061ea8c84800b00144d9427f800a10e213ec00512d109a6002886e84cf001421b4263800a278a0b0c32b02c101360268eca84b713bc1f1422d8d021aa210dc5b123c903be04280ef1fc503ce32780f2840f192c79d41ed9cf2352c12841c5800a06144c741bd8132026c43c41a58a3238d20cec005030a27320cbc005139105fe00289ca82f71a2c2ce913a82d70fec42541678566058e3028749170a2f0209dc4071b2104e64ee813917620efc5cb4139878641da098ca1b166a039452e412b81c62a42087c4d704cd040645e860711110316002881081872d4c3328b36817300144c140a1800a2732035c3af00d5015e587827e803f133c6cd400793a6206421989a0800b02e4002800706620824050812b098e04041ab8ec3003e3a0c8d58e7917fe094402b80cd096a030c062809320e608b470240c584120cc47a8910b044d030e0878005020202e4003801f2356082405084b5026204ac2638f070ef2138c3ae87911b06254200fc01f01860cf409583270272007c06180c5033a001400380b904120404098896c818b030c193801f067a04ac0628139979a360a062c005000e02e410480a1020204c43f340c3803e001400380b904120404098812b1e0e12d40618991018a2542061c005000e02e40508f070ff5007e09584c70142007c25a80c3064e04ec19b81388277001400380b904120404098801f12e504e6415911d13cd030e002800701723c1c061413186623a7a080c0050142001c05c8f0718bd00160028940818b0d0c315843518d90016050816702d602e400f8101025600141048e6b0eba1e4409c80c5069a04ea062c12b1cd61d743c881391b0612d43af8be721da024c3b486c5098e040405c80c50572254419e8c7921e204c40ce82690d120b34310896f12da15cc72c85b30d0239b41764139825639ac3ae879117aa0404002801f02c625cc38a813882c704ac73587690d8a007c0b1899482d705ec05c8351003e1374080812b05d6082419784c702fe12d41948e6b0eba1d7c5ea8be721da024c6048227122244dc52f816b04361ea4882885b05ea128c32081c5058e055481385630ad905ae05c8c09065e08244888351044e44dc52f80bb003e137443a882b224a05ac17a84a3024225520bdc10f099206944c44167803e12d40bd8167099213843ae875f0f222f9c0958d63191905ee25a8167099213843af8be71ac60ca405c8101032e05ec19e81bd18de0b642d98ff51179065e05c810104120d4410d817f10d105ee25a8167099213843af8be7032d059e00f812b04c6278209dcc2f027305fc13e413387461252095c101014219c2063c70b0369030e00f898a81731b540508865122e02e40808671018e030c89c84b317aa1bdc3ae87972282043c6e78101025616944ea8281133d04ae4db86a317b225fa087c01f13b102e648b80c3017212d40808671068a2bfc26e91a5104d031e48b810f122e02e40618101069212d42658671018e1a8c88987fa818f0d1457f8f6309961fb41038a071cc61f8409086212202444c3fc40c381862184099812b018d04ce00f80c310e904ae61b8916818f1ea4061c917096a314205cc819003f031c06180b9000e0cc400f800502ce3e6436a40b981722502079d2050925031e06184dd018e0d6407980071dd60cc407b816709b61abc17e8c7b1b8a3a948b3813902a20bec67140f786620b9c44580f704ba35446f4825a81e702e44a280a101e6040208ac665127d03ce09580b90ce2131c06380f3018613743f18a81066e249c4a986ae820f1f8c792893881e702e4061892c818f028436a812a8173031c34a8167022a274405c80c712a612d4061801f020219c426384db0f3e138c3af876917ce1b146b190af114e04243f7896702660ae205cc9d1096a031c08080c3003e0c8c33884c706b613743cf810718fa138c3e9875f0ed22a045f386c5066e42bc7928367120e042448782cd1bce18f405c813b0e36) (q (ReplayFast.packedGroup 6 0x1403280b9044a02d205cc0cd0a4a00e461483c70002001403283951c4a06e40f585491a4e017c0d780cb041e02442c483ad0a0202e40f48c968173083c6dc80390a4a03141ca80b902a2463431087e30fde0a9c3fd40b98172057a065c0cd018a10a429280390f3230a41e38001000a01941ca805f002a1154051cdf5095d01962a48d2700be104c1ff840f01ea318c06280650029001606a85d30a4a00e48678c291c4a07ac06680010196091411f85491a4e017c00281ad01461e64214810502be05cc6c6811f01d603fc1f38c3d021e171a0b9c5491a4e057c122805f184611a40b98c3d021e0d0a082c5250072433c6148e25019a06e4065823f048a00140d680a3030e06140d780b982421f743fb82a50fdd028e00080cd007230a41e38e2503d61524693805f018a03d405180a9075a088461c81c0800b149401c85491a4e38940f58c29019a03542e990cf000206e40658245047e0f1c02f8e8504f6057c082817d01ea060c0c28c3d012639fc242848d0ece33c42578395017211ac64b8c5502ce3ab413e800504c639cc1344105848a08fc02f80c5020a30f48eb83430efa0d3c1ca41058302017c0588173002612140a740d581aa149401c90cf185238940f580cd0002032c122823f0a92349c02f810504f6057c0bb8173090a0eb20bbc0c5032e060c8d385c10d563dec1d64105848a08fc71281b90002033401c805f0a4a06b4110831f020a05cc062819701523fac8d341738f3210a40c28cf11a5e12ba06ac5250072433c6148e2503d6033400081b90196091411f85b3078e1524693805f035e062c07a80c510261e642148181030e1a6c8d386a1075a115c25781730242054406a8c6b072a07b484487a90c0a330c3f187fd04ea1fc20b9c45702be124c13d86210bfe0c7c19087a902e61f943ea87e1061e1f5a0b9c1730ff20a9c3f641738fde0a9c10287fc81ab00e4614837b0a4a433c06680010196091411f83c70a92349c02f80f50efa03144098015234e1a846358feb1fe60a242d840cb878e17c406d90c5032d022e06d840108490006066803918520f1c8678001048e022c2f880db032e204c065805f019a061406a40db994a10ac19c40d5802603140c080d28117152468780d51b1a103c7128001047a090c066803903d614942a48d2701ba022c254817301b606b411188b681b7097c13d8df68117103c1ff84af08ae47f465d827b02bd01961d684291f1d000606a8d8d019a38940f580390a92149460b817702fe0cbc1ff836b198e000426c8d59095e33140d6400186d603546c6832f07fe1494066817702fe305c2a480d701b6022c000822323fa169462b806508ae0d5425784290d5900067128039185236341ff8cc7182e03341e383af03d6074c2a48d27219e32ec13586f11afa0d5400085491c320fec7bd84290d5500062a48ce5000206140cb4001982e0a6c354840b0cba0b8439086cd000210c21b5c5491a1d0cbe2928c29019a03546c6817702fe0f1c2a48d0f182e152402f8d9f056f342c6ef841b09260f9c8fd417f982e152402f84bf081e03146878d730c9e192415b86430a0205fc2c7836b0d5505fe2ce8cdc82ef305c2a4805f18990376242848b0ee1035606a8469065e00e406680dd022605ce02f8015019602340628429095d037602f8039065e0354234846f1c4a07ac8678cdf0a92017c1d6808d095e331c214868102ce05fa06ace2503d61524693815f0a920cbc02f817301ba05dc06a40dd9c4a07ac01c8c290a92017c06e8c17019604dc1d6432f807230a40668e2503d6152402f84bd08da031419780cb075a04dc8bb432f9c4a07ac2a48c2908da033425e80c5182e03768bb81431a1d033601c8c29078e38940f585250a92349c06e842f13ea03341978394856b088c15a432f8a92017c0bb832f02be308c0468cb9086b10a4050432f82a205cc06a8189897a028206ac4751b1e03520bbc4511a1d035661a8466819b149401c85491a4e30a41e3842f13ea037402f8189197602843cc8429019a12bc1d683e707d230d4280801501aa05dc0b99209047a09ea066c03918520f1c29285491a4e10bc0508799085227d425680cd1f1e343a066c189197600e42a48d2718520f1c21789f51c4a07ac02f8015065e05dc0b980cd075a305c2418d7c865f00e42a48d2718520f1c21789f500be00540458189197638940f580dd065e09ec12180d68863288451285d9144d0cbe4fa815f090a343a0c4c03918520dec29285491a4e0f1c71281eb085e27d48678195086a004c045808d023e062425284a91a1616942cf91fd044640542fc84570c020c7c1a090670486305c8cd822c83130f1c4fa80dd0a92017c21881890916057a0c4c771095e30c425f832f20a6062221ac5491a4e0f1c4fa80dd00be0f340694431878e343c4fa442f81ba00e42a4805f0a4a10bc042801508623b3c21a8cf10d6a0eb221ac45908b60d048e6443181ba3262217cc29078e1524693820c885732942ec85db16c510a62a4805f22a510962f88197075a134c7c7442389a60282095cb350256286a1e2ca69078a27dc52940f181e2205220fc1491c010c36186813982720f8c4cf4417884a267a205cb39166a176459d43fd987e36241fc8c46838f071c5f2405780ae203a1fdd01b1c310f762258e18879b060405043c581c6) (ReplayFast.packedGroup 6 0x277c17a8933044209920ecd18d06c230a434d82cb09ea15041c9902700661dec0ec89df13ea1eda165d18d18520a641d480090726377427b85f10596174215ec143185203fc16382ef22fa2f1c1d740ff98521944244848305320ea407f82bc862331dc1c883b519710af609c80a1030a0af4678914c857b193c1d880a1030e061409c862113ea387415e82cd05ce09e41b08d8a857b387424f427984f21e6a0ecc93302020a340ec40ff890619441d4848922fa0a1c07f80a0850f16042138bfc81ff13b410985eb01fe002483483ae81ff050c23a8dbb01fe145c67882b68427050c05084d309de0a1c8c682131b8e19243288db3075200247e6828986b604e2143c0a109de061c0ce84d3030245f40a185b1208a0974173917b0d520af40ac8d25050e438c24a8331051212b422b8c130e6a143419784f7087218fc05a831117da0cb40d883f7064203842178af286430c8453943119cee32c215ed17d0b620b9c05084ef0286057c3c58139057a30a428682c6857b143424a429185ce06140ac9147052a0c4c86b9050850f0b9c12e821302860b646a88185050e435c81c82c68427134c17381430236371c42882d8837f190c173825d028606fc1098291023603d2148d03906d2056427783ae84270b9c7c241bf8c92190c173825d028606fc19c87250aea01f408d825b05da00048068290837f35b412e8f27037e005415e864909a6190c173831119d60d1c109845109063dbc81c836902b20eea0fdcff1084e07ea225d18f084e160204dc09b01322382224c69b0141111e0c380a0888717c44d3433d899a0cf45e6878687330e642138d1088831b443c74065868e019221ec4bf1a4510e65d98b9903722ea221bc2210446269a219caad0cc22aaa217c21911c1109e213842b89de028220ecc95186a107214fc533053d07160e28b90884f109c5a3436d86da2d12214ccc71b7d071651081c51685109e2138517167d109e2b781b90a2e13d45a284211a4a0eba212c207148910464e38cb9081f13d4205c3b5001e0ea21e3c139083230442c49122818f13c429980c70f010f0e2778138878329140f68ba8877f173400c43bd973208945dd43b98e2607ba1a3c347095d0ede1038b98876b13dc1c383ec8767190c0a18d728763461450a43998bce1602188c0a1097a050c27584bf05ce0c441cc83af967e2d1c1038a22873302840a1827c86ef31d48cf8b7686eb13bc176436d9446071459f436b96a62cfc0e08b4486af0c4c67e434f8a3a16a21a6c15d027106360c68af486871614279406b8d9e01aa19cc44101410cbe233900c829b12f40a690b6837701dc03981ba857f0afc0ba432d95422a7c0f58aa4864329ac0e08a6c863f42dc83c892085c3083c10480b084f709ec08f42b5897a11446e3836d095d01162988045046a16e2159c68b1c9d0a9e2698c46854b1e4c11e429f99c20a8c31741f9985207e201dc03b00290a4e6af8d350fb63042145c00d00261164079428183322ec213fc5171a2109f62528d731b66438a13cc7b115961efa13acbad176e06e45cd4269897a374a133d04f15920c1a07ac4d301ea371a131c3af0aa5097e1d7855684ab0ebc13f4253875e0dda121c3af06e909061d78398847b0ebc13342258782267a111c427133d0886219899e840f0efc4cf4205877a267a0f6c3b9133d07ae1db899e838b0ed44cf41c18766267a0dcc3b1133d06b61e1899e834b15444cf41998a9a267a052c0a5174d065e296835681e7135c0794045808a0cb20c5c53d0349060e27f824082ff07143fd417d890e470a0bbc517050105ce26b8206828b281460f410f8012468a082c785216a04e207fc517138d03d625e84d3231a114485b854508e60ea4004835a81ab09e414540cd8d2e0282065ccd308a20662062c0c5019629fc14e8a9c81970a7c1a640c594f62a3a060c45105d2334c09b814a816f0bcc18281ce815318d48fa40a595be11f45e0408b8a72208a032c591095d018641a80c110fd00161598870800300e4292805f0a9230a469383c70002001460b806501ea022c1ca8061028a02a2030c005182e32ec292803901160e542a480651c4a017c6268060811700e461483c700021524693806501ea017c86780ad014a104c2088cbb011602dc22c83ac816f33c473f904e80cb15242928039219e30a41e380cd00ca032402f8001018a1e642148005182e02e41ca80b70b1214041d683ed114a1924047860d1bfe0ad40d640b7816e12ba064c5f101b6204a05cc799075a025428083e71f1e005410982550b390256452864918fe37fc1f4920480cb00142a480950b96152404a80cd018a00140324095812a033406284290a4a00e43cc8005182e000471281eb0a92349c02f90cf07ce38541d68459198e12148f48cbb1afa0d540af80d904a61a840b38826812b033406284290a4a00e43cc80050a92017c1ca80951c2a02de22883ac812b172c032c69b0ba1001600080cd007230a41e385250a92349c0028065072a02542c3806708a602dc06287990852179467740b78a4a03d411285ae812b149401c8c29078e0334000800500ca0e5471281eb0a92349c05c80f51caa089434680b7078e152469380f502fa0e540dc80951c3502de1e380f5080602dc0648313019632e423382928197122c70d40b9807230a41e380cd0002))) (q (q (ReplayFast.packedGroup 6 0x2d1a017c15702b60b341e68447033a00bc066846b05e60bf418284a3131208dc1b3872b17ce3a844dc81070d7a26c2251c7fb0f7a207c3d48a190fc512760a48fba86970a2c1438716805f055c0ae849d02720bb428e85a90b1200bc1a58189198e11b21a5c5ad066214742d4858b1efd00be0ae849d027214742d4858b195616b40ad83cd033a36bc22d8395204e00bc1a58f7e867f0cfc5a7402f82ba127409c815b1b5e116c6c682ed088e00bc60b81fd060d127e52a8aa301ca27f224ec82d02b605741e68447033a144c69f85a905de0be40f884ff1b5e1aa41a2849c84b327d412c449d88b6035c106825884f334ac13c449b95da3e9a24cc0b5010e2f3a245c545208a059a244cb45168e06e459f41c181422e445c781eb172d02860508ba103822ec2050c1b9040a2e9a046c08d014107260e480a0830f061c0504185830a028203dc07b014100d601a80a0837f06fc05044818df2028221ec43d01410f1e1e380a085270a4c050447fa1c60282134c269014111f669b80a0854f0a9c050431f863e02820a6c14d014103d607a80a0874b0e9405044779822028223acd3501410ca619480a086c70d8c0504337866e028217dc2fb014111ce34f80a088db4634050446b8ce60282234d1490141118669480a088bf36ec050445ba16e028222cc7990141110666080a0887f3054050443b89aa028221cc6a5014110be21f80a0882f10ec05043df89da02821e1c4e901410eee25f80a0844b2cfc1128a2286bf0d7c05043018142150c25f8e2f060214021dac1d3045d0ec65a9843106eb06b45a343698c460cf2196cd0f1832093a190c0a109a619d4065431d814212fc29b87ff09ca172a18bc0a1097a47ca188d0e501410bd627a8392809b013464a42f1906610b441b4271886e09c440242eb87be0eea165c24d0682092a15ec3c301410ad61048dcd17e50ac61ba80a08543474405042918142134c15a428b8b02109c2bc427d8cfe0c0a12dd13b018108be09c8d5f0ea508461b0915f0271072e0e58c171d660bb202cc0591869023604680851829072622c90e2830f0ce41ec848309da134c2574185830e1a6c0e486a10309072607f8ea9045d06160a182c7092a1b448f085b10303059c4ea407b89a603fc0a185670aea05242f585e700f612546ff82c709261b4422b8d4b240101ee2f385eb01fe050c0a485750ace0604324850d0a02167403d90e3095a11642c98e9b00d20c7418d83170422057c6769037039101ee2f585e70b3a0ce42ba81850d420e7c1e4876b01a6057c276893509ca457c150822b13ea1f1c4998a66806b050c07f8339006a1ccc0c3822f0be206140a180ff04b60b1c32886491c32378c05a807a84b701dc19183c280f7050c16387350c9219446f18e190d36061c6f890831a7201ea01ac143058e19443248821005e1a6c07f80b90672096c01a825d1e0617442c684ed02b2331c176425b89a6114425e8e150ba100d60178143058e02e42d8825b005e1a6c07f81870672197c01a425b8ca21a6c26984830ba213b470a4035828603fc01780b90d5608bc12d82c70ca200d426990bd21c61294256845901d6057c034827502031d9408042758ace17ac2f3859d1905096e26986d1088242f424a84a5095a3d64075815e806b00bc11780ff0286096c01a8d9c84b70d840a180ff0672107c6e58fd3035613dc658407b830203fc19c825b00f6035c6dd80b9057a2e0c55580f1195a32a40708c8e845f00bc07f857500fa080407f802f01721aac19c857500fa0f0c176816f8002080a05cc6a1014100be07f814301420604269802f02de061c35490a10c862f941ce839f01b20bc4392857700fa0f0c0c283231a8a148406b80b882df0bac17986a8805f028434b917b1696157c01782ef02ba0ac468287830b6213bc18683611b1604060808b58805f157c07f821f073a172c2c78ce50c9e02841aa828b09a6050c399816f0da21c942778c61064600bc01a8cc1045e0762138c417086e204a109c9f50191076682083f711c103fe05084ef01fd06fe6dd90b70652134c188411593aa250430389be81ff04540a180ff034b42f40504115a2fa050c07f8495022a0bb414385eb0732087c10988a5034a056c0ec8f6f088e1aac26990e309da12b42c98317037e03ac19183ae83b345f40a180ff092a0454176865102d615fa0d2c14301fe125408a82ed02be0bbc698816b8a2e0eba08ac14301fe1254310821f042622948be815d034a01e403a80710142060413e90bd21c60a440ac8187095a116400a8115050e05ac138822103b21e8c3fb8acb103109c649e89d3130a26ec72289ce83b30884647419196fa07ac5b9416b995a2edc5ba8abd04e224fa08ac1d303b2045465689d4822b04540dc81eb172e2efc5be8adf157e353c6c48ddd126605ac65f80f904e2106c0538b050676232c5b28190822b2dcc55d8bad174e09c408a41d9873217ac2ce8f6e834b02840ae8063028603fc10f821322fa060485e90e3030a0a440c381d9035e014403f832304ea040465f89d52222069416e90ea83b320840ec8275057b05ac0808cbf13aa44443948ddb13b107665f681771a9e00b4196807f1bba342c84980d506a220ea07fc14301fe057442840ff8142050c61480ff058e0b9c17782bd02720d84109917d030206148c681d91172) (ReplayFast.packedGroup 6 0x1aa41f38f8f0abe162c19982c5029600740758293205e22641ac868f013a475c00a849502be3c6c692409d95ea0b1400781d103f634fc6348b370eca2adc4434091888e108c15f810b01461aa40a58165003a0f340ce8d6d03060a3c1498161001e05cc1628c0105de024406b8c67090e04240ac807d0139024605185ab0b163004162800f095a111c08586a922f6052c00e819d01222de418481d1063e120c2428fa70cf20c641898ee100fa08343f3431f87b60f6403e8d3e8613042c0518be104a10bbe08580a305160ea46ee81c082e7003c8fe817323d1058600e80a3057e052c147844702161aa40c18d6d23ae00540b091fd04ee04ca0b0c01d01460afc0a5828f1ada475c2238293095a05940ce80b108ee3774034810982be042440b8989025a1cac5f3816111dd0a4e15f842304cb067c132428f822e3cbc6e282950b560f9c14942658216028c21191d7002a12441cf827903ea377409c419f87762fba0a5c423057e0eec08580a3003a111c0ce851b0d52052c66a85b1199a185c6b6833108ae09940a88141051e067c8f480151ca60d1a0a5c44708460afc08580a30d52146c22880c10c9632d46b685bb18a6052c0fa804f05110afe22382bf13110b464bd87f7085a2612100c3610002080215fc1650557040460189aa852f108c0aa876b092109e62118db31c91096623f815505d907d6211828b050e0c220b9c17301ad07a611b8b6482cb0f34432410b879a219406689d90692040421180a3088e26241938f33025a1ca43958bd50f2239f45f38e3d1be611444e889bf017e02f42da84b920e623f40b2809707ca042c35b4101833a205a051c5eb0145037606e896f05b6254206ec2d1059e264a051c1010146056406e81f1003a02e40f483d903ea146c28f8295022a2d6210ac167118107d62f283df00fa01dc0ac81f103ea16c46e582150a021624663818502ce3d5c117c765118108560ac81f10b6201cc03e83cd033a108c22b821b095e3d5c61a8765022a093c3de8061155507d6224807d00ee05640f88423042a115c724864903e908560f8870d0c2e02720fac7350ca60a542ff8e51207107c6228847c83d304040518155084603fc2248d2501cd04060518155003a108c0808cd3092a02e42f5848b13a905be5db8bbf040a2e6a080c0dd1c06151429c81c081bb028c0aa8159003a108c016851d08b202e42f580b715fa0e546ee84970b4a0ffc03e8495226a0fec39a8547052a040205bc1a522da11b2051c01d084602dc0b785eb05da03740c484510ee2028c38240dd9642377406e832282df17ac05b851d003a0f340ce842305da3eec1cf83df07ba028c1ca8451095e30d42c4840313ea14040a6816f02be124c08d8649057e084406f416f88a20f340ce842302a2050c635831f2122325c65e80de829b05bc10040df93fe1ef2051c42300160c8c24280a281a327fc45c40b78bd604e200ec01d0bd605740ab80b7093a0074211813907ba05740ab80b7093a04e428e82ed01a200740ad82cd079a111c0ce842301be0be41738c0d029a02d471885af0b120cbc22d8395204e0ed44fa844904f105362118de30662115c132826109263f7422d829681bf057409c851d016e03440ab849d003a056c16683cd088e067421180df05de07a46f184570926053457e8395204e09620f4c1390a3a38c42d782150b16116c1ca902708920ccc71880b50846194c2498899066a27d440287c71cf61fea06fc15d02ae02dc24e81390a3a034400e815b079a111c0ce8423060e086c6f18501042a02d4199858b08b60aac1ca902713ea0ed43db40d18172007205bc01d02ae056c0ae82cd079a111c0ce80ff016e02e41768139084603440c4846d08a2116c37585450c1a456423340d182722f8c17684231bba36245908c450b4a11241ff83fb0a9207f481389f5045e09e205bc5eb003900be5db8a47040e2e6a00ec157003a00bc33f834a805f00740ae8139033a0344017851d05da108c3b8845700ce0ec4409401d833a0344211802f0776055c0ae82cd079a111c24e801d02720bb41ff851d08260dfc1cf8f8f002a1dc466384570a02019c8fe858b0122035c63386a905fa02dc3fd8569007720ac58587a8803b05740ab849d01a2108c017815b088e067433f851301be07c40fa82ef05f2007423f849501ce1a3c13b913b0b160e1200ecfb107de33a41cf803b1f9a24cc5a78b4114522c6400e8af880770eec2118457241212bc1f48403007503460688423005e0eec0ab815b02ba06942368451183a116c70b8fb10dd607a42a2850f07120a22068c157088e0d9c01783bb0d5209940ad815d079a067406882f905ce102409c82ed08620ffc28e80671b12331c30b849a8813144c06f40d182ae111c1b3802f07761aa4132815d079a067420482ef01a2144c24f868f04ee44ec19983e70b160d4a24fc6a904ca125429d8ce923fa0a2c1e3839f1c8e0832132c42320ad034609c84130a3a0ffc17685b108460eec35480670862377476a80d1051a127c13282211f9110c617681390a3a019c1dd842307fe3e3c209849d073e0dfc28080150b16024476a80d6881305742238423060e03fc10f821b0abe178c033837d02710d9e211802f02ae057417982fd060a02a433f84090272303428e836100ce1d4c09c8413020f22d4218861b01ca)) (q (ReplayFast.packedGroup 6 0x1d41b180ff00e2074c0aa815d079a111c0ce807901ba030c07580fd1ada019400a808117222dd455e8add038203e4084885912ae2c6c09390d703aa2bca084cbb1195a313c0cc85451fba11244d340fd83e22dd455e80fd02120c92075c07d01ba10dc0ac807506c607c40618079001a03fc038815502ba111c075806504720702089cb6f040a2df2075c5b101d6275465f810904ae26c2084c2db05a903ae0b78b83158a2b940fb81f316122cc4136829d1245037603c800d02b201f403a836303e205740ce880501ba0fdc05a84630b6224cc5cd83f1178903760ac81f101ba2e4203cc19d00f203ac05c881281d701e406180b9134d01e60ac807d00ea0d8c0f8815d033a174c13889ab01ba01e45b640df88460624228844702b2392400e8e6f0dd501e622380c300fa0fbc6a780ff00f201c403a800d02fe1fbc16787e31ada02e41388813172a05fc16787e307de174c0b881950662324c11440dd818601f41b98079103d030e03e8223168d02de33c888e80cb00f429d801d00ca39348344065816e00f429d80650afe03fc00680c3240638dc1048c168187067405b803d0a7601942bf800d0846030c0cd80dd016a02c431f819e81bb003401e853b016e067420c829913ea06c2061c2f903f102de3b5803c80cb05ac0ae81591f6d00f6211803d00ca02dc27a85171f6e05740ab83db01ce112414540c190a6217c0f48840816f024406086a8812303041e6819d00ca35b400e800d084602dc24a848f02ae05540a084570c2e0a54061818b0846123c22b861707b636346248d0b1c8e029c6af8565068a083441380d5012102de6b68539050e15ec17c872500fa050405b83da81831124032803d1ada007421180c101ba14e4073815702aa050405b836c81bb019400e8423092a123c0ab815508ae185c14a80c39b120db2060cd6d001a108c2ae80e702ae05540a083db016e123c6808457065e179c28089050b2502de21184870a1a0a546c6819f1891019601e801d022e0034211819d02b2054423f8495094a12b422b8539193a039c224834b07b6145c0bd8c83072a24d474d90931a1500f600e82e7043e01ec354401d8056112401e8065003a116c05b8461034a14e40a18fdc816f108c29d83c901fe3f74065401d807a00ac0328449079a108c0ce815b02b2054408d8cd3034a15141e480ff0532205c095801d01ba212c4978927061e251a032c42303e2117c0a8811b200e334a01ec03d03e2056409c403d80ca114412c802b0892030401e8155016d0306211815719a615147ee82e7196500f6032852108de114412c81890846057c0a08137091a00f46248039018209a4257839d07d61404306814d035500f6228825900ca11bc0af848d028214840c4800d084600f430680c100ce0e0c1ce91d70a02028e70a859c80cf0624134800b23dd00f6228806508de057c211814304b2080c84889ff02821bd401e8383075100f6237815f0286108c0ce8189079a1ef40a091d7007a30d4044806680cb114412c8423033a003422f845b08d20ca40ad815902a2334c2a28065090203fc6148299029a33c418b809d93fe1ef4033c3c501ba2212032c45b08a209640328c23073e06fa032c45b02a2114412c842319a61514089815902b60ca4234845f0312067400783a907020a4466383eb0112140410d89f5029a0c5c0ba80de805711440c48423005601940ac81510232334c0d2854500ce07d41448cc70272102c19b406780ca05440d2842319a6046408d8159005600341cf8c2300ce04e41c0817b0d51019e6bc900708bd01960158451001a116c23e852100ce0e0c0328d7908c2069429c814323ae05ec7ee406588a211f4033845b0312108c12c83cb073e01944a5848d02be119c1f590ab0581019622d845108fa14840338259073a0e7c1e58383005606241e68423033a0034236815723ae119c1f58c350112140430685fb13ea204c0328d09191e0c2a032c42317c2019419982010455019e228847d08b600ac21181f504d20964005800909f6119a015c451084600ac7d8845b08fa07d41c480c104b2151469282888057108c0ac81510236334c0158f9706f6401c09c402b82a206942118cd30a8a0564228819d001a07d414c8139054e0e1c67883e70a02096c5fc8212801b108c15f814b001a11443b890ba803b275c09e898a801b111c006814b0a3e0074289851d0272056414a810b01461aa457a8b37156e24f44ea816701861a2c19f400d857e111c08580a30d5200ac13b809d0d2203ac057800d1a02125423b815506fe09fc176400d879a067481382bf015e0024006800b0b3e052c08580a30a82019c1d485cb23ca01a41bf8315028a0c32075c2bf084609dc0a580eb00ce115c7f9826481d70afc21183bb04ee0f340ce8d01091e12547c7845702e6475a04ec2bf088e108c1dd810b01461aa4015827702960f340ce835f1f4e035c18c820b23ca47f40758f8f013a47a48eb813281d70afc21184ad07fe3404724853b0271027601582bf015e111c08580a30d5209dc7d3831b062611dc01c8226812310cc54d402b81220afc05185ab18020f9c2c5809d057e0eec0158009088e042c05186a90abe0ccc00e80eb0d1e0d4a075c2c506be0744075402b8056395465d83c681d70b140fd8d3f18d208ba04ec44708460afc1dd810b0146) (ReplayFast.packedGroup 6 0x108c23d802500fe013c02981770b9e2b6c55d8ba7184e2eb2012c3cb0e222b6c0e18aba8043000c0aa815d08f60e5c0258535034a05dc0108ad715be077401283d30482003456e874315c21dbc28285db04bd009656f81eb08562b72010c00302aa0e5c0d281770a6a012c0ac847b00420e6c14e81af0e821d14370870b025e06d407c823a8043057459b40038856000c59f815502ba05641e6819d08f60034021804500422ecc5938abd15ba2c6c026850b008e3e7c1fb80868043011403b8043001a000c59f815502b2067423d8071010a00845618ae31786011c28583f1010d00860ac8155167e0034022807908f606740ac8155167e000c0068043008a01dc0388085000e011c01280210ba603ac2eb876b15821254043850301150096023853107de0fdc1f880ef1fc62b045538081004a03e411a86b30e0606da010c47b033a0f340ac8b3f00060034021804500ee01c404280470a6201cc003815d011200841dd863f083a0a5c03140898a6208d40db874d04790086023802101de29e4553850b010d008601085030a22142c2838aa7160e2eec06b8fd31ade3602010c047010e295c53c802101ae090c1198bf0810f009407c8cfb048502165598b2d165e009428585d707e2090c39d87730d72166412a821700ea106404d8a5a80e30114021800d00062cfc0ac808515662cb40388b2e810b010c0aa815d010a2e0414e8ae2810b05740aa8045001a2cfc0ac8079053a2ae40388b7e80f32abc5708071804a142c2eb83f1054a090a022c043001a000c59f8159000e05540ae83cd033a11ec07f8bed009a08140dc8085010e022403c8045092a028403880aa808b1dac6d98a2f01d6044c5dd877500890226595876b1649021e5de876b17550216552876b153d01e611a824f120501365938bb5157a2b7458d8aa1008e14c407c8235203e04ba021c00702aa108c026876b0a6e1254021868b0cea039a026c3df00f205540268087001a000c59f800702ba0f34223819d08f60224163808d0d06021405d83f1011d02ee5968b7f17762b845b3804703ba0a7433180c6811b0b1c05d82d1011a269c4d488a902c619b2046c3f3011902ee163808f989e2c6c4af408d85a208dc25d408981121a2c5fc8c9d198e010a044c423095a37fc2c682b30921021e0068155079a06741dd8475083237fc014812300ea030404340798006001c0aa815d00f102162918b371ee6223203cc4790a462cdc7b9888e809b02e402685d3001a000c59f815902ba0f340ce85e717ba018c0068155033a108c05d807900523f8c03a83bb08ea18fc6ff80c1092101e620c83f7100a2d1c0708a6080c72a2c54d8a7915422a9c552802507e214b40ee86ec809b05540ce800700c6107c005800d00062cfc0ac81f102ba0f341ef85e707b201e43b2808508ea02340268075093203042d88214810b02241f4808c80f307c4042808900f102162e98cc715a62cdc5a98c69162a141c0cb4079801e002c61a8dff0b1a023c34585d104960d5c18c8d612072069a001c15903e2001c0aa815d088e06740288d5d01fe051c03480030eb6150c215800d00860f4404281850172061c04483e907ee20145a3808d057601e408a8d970136298203cca7700f22aaa046c22b03b102160f88423010a03340548643038e1a045fb861c810b07c4354917b0d1616c40b387191379010e07f821f21420f642f38d40800705640aa80071aba051c07f806901020a6c59f847b00062b0c571802501f2010c1e78bab0092030a021c47b001a2ed45e1850b07e2090c39b86df025e010c0248aa9175602341e88084800705540038d5d01fe2cfc0ae815900060f442a483cf001a03ac06f8643038e0ecc05c86811bfe105449e89a7057603b41f88ac116fe09b458340df82aa001c6ae80ff00060f442af815903e2057422380df030a1aa2076caf3157a09b45ba40eb994a17642eb8bba81bf05540038d5d0006120c07f83cf001a05640a380690da2083c1a883d10846067c1288085810a0fdc06d8442800705540038d5d02b2051c07f806905362cfc0f8815d033a11ec24a847f21421884324844d15a6000c5b98ab9009214bc06ec0f9004f333c12040038102000c0248b4480070a6c0618abb0a5e090439f8741181e1bec370812f000603ec06e8ab10a22009c12983ef096e037c56284650c2e1d3c28d85f506862b0206fcab10c0a09bc14a8193042e02d41c58a5681bb35ac21583d8818700948e540c182aa00a40298159090613140ce800700fe15042118cc71c2a1a2c0448c730ba22fd40dd83190495021e0068029000e05540ce8423092a11fc29f84a5095a18fc345914d1fc601fc1ec82750cea350203cc42101c2003420c81b080eb02c405a808908e901c624a8539084619d422480e680c7002c007807e800f001c21580c2800f10ac03880dd00f201f407f807502aa05740ac83cd088e0674031800d01be069424a847f039205dc1c98d890b9e18846858015052a024c04380a701d62fdc2b4800703de26443fb82211949001e07f83cd088e067440b872f0dae1ca43c880ed000e36dc06040eb8d1e0e1206fc07d00e201d40aa8159075203d417a40dd80f201f407f807100ea055421180b9089210bc06f80c3072613d41d480e68187003403c807d02aa108c31f8279092101e6215815900fa)))) (q (q (ReplayFast.packedGroup 6 0x2e421c842b003901561c684f5071e00241d48007005e31946a782b0805f10ac02a80b9000e067403d8003004614ec14c844700ca16c4017820d126501ee001813880c3111c00e405583e2046c0c4845108e2001c2118055200e032a02ac05503e206940a982ea80ab07c408d80b90312114423886f5000e108c69283a90272003c174842f196a46046634037903e1ef448f87e2804b038407189ec800f111c4c4800702ae111c19c815b006e26fc19c83cd000e00942248865059a0cec006842313b212e483090991d421ca404989ab1a1639f2012c449088e0ce4003815702b600dc0ce802505e60b9c41587fb104e207c72287e2806f11ac00e40258172067422383cd006d001e1e6819d0672111c00385710aba15d400e844900f6009401bc7a90fee205440c830f0fcd00960ce83cd0042000c4c48025084604ac0988e4700aa0e7c07340218042225c01ac865025a1ca445d8bd509a222840308ea280431eec3cd87af0f620c3c3df400780060ce421182ed0272001c0af8143090a12340108037006a0e0c01c8203212227fc05c800b042a185c27f83ed07be31fa01bc33905da123409c85210172060201ac339088e0e5405c801c80430ce400182ed090a108c709819f23ad001e19c800305da0e7c7dd8139079a06740068423088e054405c801d004212b422b8483089206141978167006a0df468580071c8e305c07880c512bd00d60b383390272363410180e913fe0b7c45688c31072224447187ba8043000c19c813902a20bb41cf8fbb079a06740068423088e00841dd837d033e034c49a8cf1056e053410880e9013900860a884230926000c19c8139088e007401b8fbb033a00346c6839509ee021c22480210112174411f912103fe023401a80b51fbe2f3c08f403580060ce409c8d8d033a0034115803514c1023619c800d07be000c09c8447003a3634176819d03ce25dc6638c7313ea20141fa8a6081130ce400685f0806b06f471c4021804200d2043c449081902164d58447010a0f34430881318060b42042c42d102d020e05c8b4713a20206110810080e714dc645407187ce0fa428083a3002900fe1dd85410571006600c842b007e07b45d94019803210ac1e08ba4807f006421583c11481006600c842b084a2eca00cc01916ba01c401f90b5187636140049069054e0fe403c8ce908720072038c019173a14ec6c28ad9216a11ec0388c29164600fc1dd8073085e0a2c32e8079198e2d9c040857d03a60a7c2f9867b173d020628c8da3160217cc0eb829e80f319d46ff407380f201c201fc01900e200fc5ce807300f30edc5ca4073833a17bc222403fa312108c01f8363001600241d484fb09ea0e34233833680e3006451b8a4b0a2e14ec0388e4d072101c629d8517216a30ec61482990012285c4fd8393054e0fe42008a41064227bc0708e3f178e020c52781d30365006600c8a4480d30eec1fc842880330064034403f882231da00cc1ad0a962ecc00c83ab135e0eac5968da71b7e46248998ae116ce101c5538ce1077e29d200cc1ad1766108c1fe8b0703ca00640c48451095e0fe420789188033460c6148b2d027629d4211847b07760fe42578cc7090a2d9c57082a319c21c1c38486e10d9a00fc00c8ac1154e00dc17a829880d3152c1de406795ba07ac56f404f809e29ba031c19116e9014620d83e70b8d01365378a6b037229b2025cc291a4a07f2024c22516a5005e215800d0092014402680490856012c0118705002e36c461f80510bd6197433f867b0552074c0ce827115e6057c1e68a0905361c7a025c04900a2144c02585eb07860f7c2158d3300c619ec2d484ff0b1212bc0ce8271138a05e40a981031d61018e024804d00a1016e535820514e50126215805b0092000c3c24049809204e202dc42b001a42d2028c42b0382486c158404f94da07ac539404d8bd620b4145404b8bd6456a024c049231211442118189095e103c1c889c70012019a024cc65071a353c1c784f51c9a0bb2023c2af138900c6018858102aa19d41574031884e456c013c155055d008e0e28023146a06e451d402585ba0b4c4af4023838a07b41038b8e80430d4478f9051023d001e2808e7900b5000e0ce815902aa001c0018043034a11fc0e4845700420094013803107a601a4006804516062c943888abb1aba008c14d90a10cb240345d640459abe3634053843c8063009c010800302aa0674003804301fe35745924027804a00840018155033a001c02181a502ee00b40ae8159079a011455980271e1e36242e78295159a2cac5458aeb01f2008c136871d03c61bfc3d68031105d009e23d815902aa000c0ce8007008606940bb8021004a011455983d3001a2cb45668b2b164e1414024852b0bb6009c12087430ede098c16b825e808b00940aa819d000e000c021847f08ae12540d28177039200b40ae815908f636640288d5d00fe005414d90a10102403414a804715be2afc582804901f20112023c04715622b140f1826f21b9011e2958027158e2b940118658804f012406e40258042000c0aa819d000e010c0d2817702ba056423d8025163e2ae456b8b7316fa357407c80490a560a6c013404599ee008c8e4402580420554003815d01fe357458f4021833a001c001804302aa05740ac8021004a2dca021c02d00a60f2c03f4025805a) (q (ReplayFast.packedGroup 6 0x60e980531abe01a42098035009200dc1b0837f06fa0dec013800100da01041d68d0f00221174038800705fa1aa421d8cf080e310e4644847301b101b605684170a820e8406483cd192a093c1468a9680d3074c0298d5f006a0df420b806b073a0e84034406b877614048fe90c880d3074c0298d5f006a012401b828306c20dfc0138001082e30f40038447033a0bf41e6815700d22944035820b1ca61aa2035c19d01a6093c06a8a9680d3111c1dd8d0b1a46099c00a405383a600d420b8049069a00da024c417077614ec1e485190a020f9c27287db08ed00de01a841700920f2c01b4049806a105c09c8001141901062808ea7035100d60ce81d3008228bc01a40418082014c0018035806a0104024405398521e143a940419852074c3b5853b00a61464020912d0605014e2bf80b90af9010601a80408087001c05540418ed60eba01ac1d3008210ac0e98027006901065e380b90f1900d60298b52804f0674021402380462bd40f081e31449008e57a8fd11435006e1ed8022803319742a5819d0012009c00c803500d210ac09c806b00ee2bd43a98509003601c4020806c80e3201431686cb0d9a1bec3b7807080ef0d8401c8d5f0a4a363417e8d470662116408d84691bae11546f080cb02bd01c6284801b0ab2063c2968217013e02d452c406b80d600242a5842b027206740348019004e001c00083cd019a2bd40f28b470bb21ef4071842d05e22f4c458406b8012152c2158139033a01a401a8019004e001c409806b00da000457a81e5117d01ae003806b00d101b658980e301ca2a1c70f8a5880d7077c45a40698012288a01ac01900120674003844500a50066004803500ee014c2028019004e30a4203854b00d627a4034806d06c228b48d4406d80122bd41158753043221ea035c009006a01dc02984050032009c6148407162a01a40ef8b5b00d60d84115903f10f501ae32e826b05fa01b459b405386ea288a01ac00900ee0eec013854b06fe0df401a82fd00a6108c0e38f7b1ada30340388a0d198e12bc24280b680a7152c004802700ee0df401a8417079a067472580cd000e01ac2a28c1b002237bc1e183bb00a612bc5fc805880d70bf420b80091c961a0430583c3082e0f341be819d00a60e842a08059077602ec68e815e80b30ffc20080590425014e1dd83ad0a0200441f38f64806b002403b837d06fe152c20b8e4b004e014c01a8c0d00be152421a83ad077602543219210806b283420b84471c96227401a847900d61a04163861d00ba13f41d6406b98d6068c60d40418a5a0104035855880ef152c112806f882e04e2029c67d0cee009c1798c0d05fa00242a5815b02ae0af41b08af50ea62c545ad8b59156a2b4c1518273110500c600482b0804f00242a582b080130674013815d00621084029807d001200dc0218155000627141578b53166e148c0f18d9915e9014e0188421004e020c003819d000605745a981eb168a0b241d5815518d219e406180c6801300c4210802700de014c004807700f60e9c1b5406f800e22d40ce804307be009c018815500062714157800716a6176c2ec83c316aa2d5c28e85870a7e320c1ff834e80a700c4210802700a600dc0374053804e067403f805306d501be013803108420f64001815502ba447c60c80c3016d00ee0968be915cd00c62158b46804f01bc013847b0e96001c018402787ae2d1c013803a80a306740038084803b108422380070039009e2108447000e014400ec3d502ee145c36e8083003a2ff4013405180a201be00189c480a30674003808500a20f4403e8b3f02ba2cdc00383ef02aa2b4c15780f91a7a0de45ac405188421dac244403b82b22ad201bc13907b2000c0ae8c190a4500d609c836105da30340038037001a036c01b800d07be0f3406682ed033a001c2a080dd006a31c40284035819a00dc06e82ed079a0f7c1e1813906c23034223800700de100406f83930e5a0e7c6638f8f01b21a048f482cd0ad200ec6c5803481bf03340038bf68077067401d40dd8272001c5fb839480df0bb409c8361181a06744fa87530f7900de1ef83cd019a04e41768007006e2fdc0038c0d068203742a08361072a01441a08541033a001c61e80d90b8e424c1ab806e81bb147457e858318020d5c15a4037846e04e41b082ed181a037406f819d006d037e09c8afd06c20bb460680071b16041a06ec00701b7036c6c588be819701741e6814e818f1fb4110896a818b1b4460680cf1aea3462061c15d058d030633a828681771874088893508ba067a055c53b051500162d6811d000a29c2050c4f91f79027606a8a82811f0cec086408d8ee20e52003c0b90892001c044c4471311021e48f885e800f001c4ec89d5064e0da2003c0071389009e01389c480cb29bc53681ed13d9016e082848880ab016c537404b8776106a017c3c318fd00861e18cf0800f108c00380ff017200bc02a83bb085e11241e68439000600746c48065010e00cc20080a720d20e4c7c782b109ea005402f804b0ea60674010408780ca00bc0038055085e02e421c801d1b1200341154065800e067402a83bb085e0f3400680b9005e000c21c801d00ca11246918d0b0112409c6c489f5010d022607f84230726475c206849280cb0674019909320d20e4c6b882b080ab00bc003806500a9021e82087c680cb) (ReplayFast.packedGroup 6 0x3a2c193800500ee13444ec40418146475a01ac37f016a475a00cc42b011200f401a800907c60f8400c814d012a057c19180cd0082271405b80710152011402380c51b260342022c6210c6e08dc05c8327008902e6267832721ce0d9403b80970e5604a45f38ae712b502de6a283270d02188419e89b88153271406680710002001e45988bb106a134400340418152009c02840198856002400c803507c205341f1400780820402002c007033a001202cc19d00b102d61e1819e81470f0c0514075833a01d201fc007007d009601281008137026c08040b3800e0f0c22540a9878602a2058c007050d02be1e1835a815b001c162401f803e0402055c20d0201029e00380c081430f0c80c409f97a2040204ec3c30925026604c8100812f03840804095885a0402048c19d016902361e184ae8117001c354402b800e10ac01540859e66040203fc00709fa0334145407b8786362483a82ad0ee2101400682f680db0dec066841700f61a2c03f806d010a13d428a8eb4810b0f0c30c8ead02360b94173879480db001c27e8d090e6201b475a407f86f6105c2408d4d0b4e1b6203dc3c306aa0dec20b8ea70d26466c171864d223e47f428a848080ef05a41dc4047888e011a039c417021d00ae223802a80e3105c725406f8312396a036c00718b501ae1dd84e480cf001c475405f800e257202bc0070141014e0038580809306242384047800e08b2022c33d10cd01062278349025a3ccc19384b90e521cac5ed914517aa12845f380bf017a37cc0b68ae70b6a049404b899c807b001c4e8403585e60c140ae82ed181a0bf409c83610ea622e200cc019169100c60338ada804f000445c4023930e189c4a64021800e0a2a009c461062241d46854011887634ea000c0010026105c0088009003500460098417000200c40098417002214940e98d5f004601ac010836100720f5429c853d004e1c9c1738d2d0081009e0008007088e067400885250072074c6af801306f60084011841700d60d842b0803d006a14f429c853707aa009c67a89f50342015c5b540278002111c0098417079a0044292803903a6357c1bd802300d60d842b0803d006a009c1ae4035938a14e421d8f231ac20abc68d808c80470084009837b0022074c6af8361007214941dd8417079a111c00380010802087401a800905da008c020835d0876033404884af138a022c22e8103055d010620b800714060b9c06c804106e214f41638135027e47a2011c013082e00040e980110a4a001c01a800905da0d8401c804501b2008c020825d05ce0dc41614045887603347b64023806a074c0098417039600040088525000e0024176802302ae076a01ac01103a6357c10e852500420d840098417000e000439380351ee23e0c7c9825105da3ab401140358026105c000802700630024176402786b200440e983611abe1c9c01080390a4a004c20b800700020f540118d7b049e129c17e81da8047008c4e28b1d055d008e04584948043004c1bd801103a6357c1b080390a4a105c1e6819d0002316406b80f7041200241768231004201145f58023049201041b88149008d008e00381d3049a129c17e827b02bd0086009819d082e0f3406b801103a6357c1b08c5901ee0024118800105da001c8fe85370ac22f845ff40138856001c00081d3002603342c080308027111c00380830d5100460048001004e008c215801b0a2e001c0e9808b0022001c00d851703a63c642bd83030042004c4e2402182ae0522009c157055d004601181d3000e0004215801b0a2e022c013837f05420674066856123ee19fc01a80131a9600440398301048e0914024909318ba428401040499d1e029c067828501d100864e2842b03a6008c01391f7006a000400d851705420dfc2b080070116004c0088301048a091c6a582af1f2604d422e80208027074c3a881cd008d00460e980010036145c003808b1a9635fc00683c3011a11740098011019e317201ac27d0045009e01180010856006c28b800703a616042be853d04f9008e0008030802b001c4c2400180a600042a481d30092009c01a8015000e008c3a94053806a01241be81d3004e005400380230002105c1dd850107ce1d4c037841a8093074c01a8015000e008c00080490a921d9420b834c809300d400a81d3000e008c20b813900063ad2011c53b079210fc22083e723ee34fa00ac19d006a105c0248001002a014c09c84011da6074c01183bb0ea610d460c805f0a9230343688d951f1e459c723815b05b208343e3818d0fb901262238035079214ec00084170776074c024850109ca166c2bd806d00df003460c406d8ed609f2034c19d2125012620b856b0a26159c1e480b30c7e01243b590648093074c60c8c0d0d52193c6814037833a02c200ac001006a105c1dd81d3015e029c01b80490a7647f431f84e523ee14042b380151832017c60686d11b2e03cc17f86a8802b105c31f876b014e02bc034839f002a01b41b7830280db159c05380af03a61aa407983031ada0c1a034c567082e02b405784470d5201a4348831d05c20b2a034c7b90ed61aa41bb8e6701390126000804900a705740018c190ec9012601b806f006900de0e98027000200d41e483bb015e029c200803718321d4a000c0350776074c029837f1abe01a420080a7000200de211839f10c5))) (q (q (ReplayFast.packedGroup 4 0xe0138005088e10ac04580030062014c1cc80a7008602cc03f842706be004400d807b0056271401780230c4e0c9c00f8902806310ac01e802d800a02041404003804e0014223808b0856000c0ae81550f0a2714019836b00c600c40168129006a00e45d88ca7015e0664326805e8073020401e4035800a05e405281eb0cc62eba019c0a7055d00be5d78bb903da2922013c65d0009006609081511d2a07c44e24005879a0012003c01b187604e2002c9d5011200f421580cd000a19fc33a867b057e2d1c04085770ad600644e28027024205540a88e8d12f20dfc0478007000200bc1309058805f2c440438848804f27140408561004e0abc01f8c19058e0cb433c890312c6027c426402781020f2415740198216006403c8495079211d200ccf1b0ac2042c00185770286073c00c806b08321e9c7ea8303117100662bb83c90142009a005c179092a2712002c42b010603341ef842b011200640ab815502a20f8c1f0805d000a002c038802f011a30f402c402f820600ba005c3df02ae05540a88005019a2714090800a805f05f422e85f9008d002e0058b3d021a0212005c85d1622216a002c3e107c6033408584851f7612340238521006a001427f8609072a002c1f6802e800b148401a8051028608dc090850100820e0c01980390c3a) (ReplayFast.packedGroup 3 0x2342009c0270a2e02c4021801900260e32006c001002e10ac00689c500b6104c00d802d00ce005419580991e6229bc02787850049006e01380ad0041002e0aa801d00150066013806080030004001c2ab011100060448005004e0c9c19d8003082e04b43948bd500360dec01583a5003227143bb801f000201f409c8e0d122a386c213802308a601bc0248961122e32d48194023882e32848fe806a80030dec20b80230002223c03688ba8047009c27e80571d69006e4df8027025a1cac5f384470006105c573809305f6006c4e2800d0882012c21e8d0b06fe0f9c8eb809d2276022a00dc3270006105c7988097168d)) (q (ReplayFast.packedGroup 2 0x2e013841700560dec0398e0d078e003c01b40078002001c04c88ee800f00ec4df40058856003400080050016106403480750052001a005c0910136009c026804300a900160138169001a000401880430162004c4e2800b004e00140588399008600bc31186270022026403280691c8e02aa008c8f10022) (ReplayFast.packedGroup 0 0x3cd10ca111c00080050006002400580071311))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25087 : (runProg 6 (evenMask 217) (s25087,get4 s25087 0) p25087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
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
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h62 h64 h76 h80 h88 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have u13 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u77 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u61 := (R (R (R (R Z6467 u24 24) u44 44) u88 88) u108 108)
  have u125 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u128 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88) u108 108)
  have good : Claims4 f s25087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4860 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1040 u88 88),(R (R Z6794 u24 24) u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z1957,(R u113 Z2939 113)⟩,⟨⟨Z194,(R (R Z5338 u62 62) u126 126),Z194,Z194⟩,⟨Z1344,Z7082,Z1344,Z1344⟩,(R Z2212 u44 44),(R Z3102 u108 108)⟩,⟨⟨(R u65 Z446 65),Z5522,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1457,Z7526,Z1457,Z1457⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3498⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5725 u39 39) u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1752,(R (R Z7714 u44 44) u108 108),Z1752,Z1752⟩,Z2679,Z3857⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4890,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1138,(R (R Z6821 u24 24) u88 88),Z1138,Z1138⟩,Z2030,Z2999⟩,⟨⟨Z270,(R (R Z5374 u39 39) u103 103),Z270,Z270⟩,⟨Z1370,(R (R Z7145 u44 44) u108 108),Z1370,Z1370⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R u128 Z3307 128)⟩,⟨⟨Z512,Z5588,Z512,Z512⟩,⟨Z1500,Z7582,Z1500,Z1500⟩,(R u113 Z2556 113),Z3586⟩,⟨⟨Z927,(R (R Z5767 u39 39) u103 103),Z927,Z927⟩,⟨Z1801,(R (R Z7769 u44 44) u108 108),Z1801,Z1801⟩,Z2772,Z4775⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5214 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1190,Z6858,Z1190,Z1190⟩,Z2073,Z3034⟩,⟨⟨Z308,(R (R Z5415 u62 62) u126 126),Z308,Z308⟩,⟨Z1407,(R (R Z7273 u44 44) u108 108),Z1407,Z1407⟩,(R u109 Z2360 109),Z3335⟩,⟨⟨(R u76 Z547 76),(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1565 29),(R (R Z7649 u24 24) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2613 113),Z3647⟩,⟨⟨Z971,(R (R Z5822 u39 39) u103 103),Z971,Z971⟩,⟨Z1834,(R (R Z7821 u44 44) u108 108),Z1834,Z1834⟩,Z2822,Z4800⟩⟩,⟨⟨⟨Z139,(R (R Z5288 u39 39) u103 103),Z139,Z139⟩,⟨(R u93 Z1287 93),(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2156,Z3056⟩,⟨⟨Z357,(R (R Z5473 u39 39) u103 103),Z357,Z357⟩,⟨(R Z1437 u12 12),(R (R Z7378 u44 44) u108 108),(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3427⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7675 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2662,Z3760⟩,⟨⟨Z1003,(R (R Z5852 u62 62) u126 126),Z1003,Z1003⟩,(R Z1869 u108 108),(R (R Z2866 u24 24) u64 64),Z4835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4874 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z6801,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1964,Z2975⟩,⟨⟨(R u65 Z227 65),(R (R Z5350 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1351,Z7096,Z1351,Z1351⟩,Z2232,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z459,Z5531,Z459,Z459⟩,⟨(R u29 Z1468 29),(R (R Z7549 u44 44) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2526 49),Z3505⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1756,Z7719,Z1756,Z1756⟩,(R u113 Z2713 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4902,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),(R (R Z6826 u24 24) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2044,Z3011⟩,⟨⟨Z285,(R (R Z5382 u39 39) u103 103),Z285,Z285⟩,⟨Z1383,(R (R Z7154 u44 44) u108 108),Z1383,Z1383⟩,(R u109 Z2318 109),(R u128 (R Z3312 u126 126) 128)⟩,⟨⟨Z531,Z5598,Z531,Z531⟩,⟨(R u29 (R u14 Z1506 14) 29),Z7606,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u49 Z2576 49),Z3614⟩,⟨⟨(R Z932 u81 81),(R (R Z5793 u39 39) u103 103),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7777 u44 44) u108 108),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2781 u126 126),(R (R Z4782 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5239 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1194,(R (R Z6867 u44 44) u108 108),Z1194,Z1194⟩,(R Z2081 u103 103),Z3041⟩,⟨⟨Z329,Z5434,Z329,Z329⟩,⟨Z1411,Z7318,Z1411,Z1411⟩,(R u45 Z2385 45),Z3351⟩,⟨⟨Z556,Z5651,Z556,Z556⟩,⟨(R u29 Z1569 29),(R (R Z7661 u24 24) u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2617 113),Z3665⟩,⟨⟨(R Z983 u81 81),(R (R Z5828 u39 39) u103 103),(R Z983 u81 81),(R Z983 u81 81)⟩,Z1847,Z2835,Z4806⟩⟩,⟨⟨⟨Z164,(R (R Z5296 u62 62) u126 126),Z164,Z164⟩,⟨(R Z1304 u81 81),Z6984,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2171,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5481 u39 39) u103 103),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1443,Z7490,Z1443,Z1443⟩,(R u128 (R u80 Z2471 80) 128),Z3454⟩,⟨⟨Z724,Z5699,Z724,Z724⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7682 u24 24) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2667,Z3764⟩,⟨⟨(R Z1014 u24 24),(R (R Z6719 u24 24) u88 88),(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u109 Z1906 109),(R u128 Z2874 128),Z4842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4878 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z6810,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1968,Z2987⟩,⟨⟨(R Z244 u77 77),Z5360,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1355,(R (R Z7107 u24 24) u88 88),Z1355,Z1355⟩,(R Z2237 u108 108),(R u128 Z3246 128)⟩,⟨⟨(R u76 Z488 76),(R (R Z5559 u39 39) u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7567 u24 24) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2532 49),Z3536⟩,⟨⟨(R Z907 u17 17),(R (R Z5748 u62 62) u126 126),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R Z1761 u97 97),(R (R Z7741 u44 44) u108 108),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2726 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5198,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),Z6834,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2048,Z3024⟩,⟨⟨(R Z294 u78 78),Z5389,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1394,(R (R Z7208 u44 44) u108 108),Z1394,Z1394⟩,(R u45 Z2330 45),Z3317⟩,⟨⟨(R Z537 u12 12),Z5614,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1531 93),(R (R Z7615 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2588 49),Z3618⟩,⟨⟨Z941,(R (R Z5800 u62 62) u126 126),Z941,Z941⟩,⟨Z1819,(R (R Z7797 u44 44) u108 108),Z1819,Z1819⟩,(R Z2786 u126 126),Z4788⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5257,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1198 u88 88),(R (R Z6889 u24 24) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2110 109),Z3045⟩,⟨⟨Z347,(R (R Z5446 u39 39) u103 103),Z347,Z347⟩,⟨Z1417,(R (R Z7335 u24 24) u88 88),Z1417,Z1417⟩,(R u45 Z2398 45),Z3372⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5661 u62 62) u126 126),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z7665 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2648,Z3708⟩,⟨⟨(R Z988 u81 81),(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1854,(R Z2839 u103 103),(R (R Z4818 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5308 u62 62) u126 126),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1323,Z7011,Z1323,Z1323⟩,(R Z2183 u108 108),Z3080⟩,⟨⟨(R u80 Z381 80),(R (R Z5487 u39 39) u103 103),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1448,(R (R Z7501 u24 24) u88 88),Z1448,Z1448⟩,(R u49 Z2496 49),Z3460⟩,⟨⟨(R Z750 u13 13),Z5706,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1712,Z7697,Z1712,Z1712⟩,Z2671,Z3800⟩,⟨⟨Z1024,Z6734,Z1024,Z1024⟩,Z1936,(R Z2889 u88 88),Z4848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4882 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z6815,Z1114,Z1114⟩,Z1973,(R Z2994 u126 126)⟩,⟨⟨(R u14 Z261 14),Z5366,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1359,Z7120,Z1359,Z1359⟩,Z2241,(R u128 Z3297 128)⟩,⟨⟨(R u76 Z500 76),(R (R Z5565 u39 39) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1489 93),(R (R Z7575 u24 24) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2552 113),Z3572⟩,⟨⟨Z922,(R (R Z5759 u62 62) u126 126),Z922,Z922⟩,⟨(R Z1789 u33 33),(R (R Z7749 u44 44) u108 108),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2757,Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5205,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1171 u24 24),Z6848,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z2056,Z3030⟩,⟨⟨(R Z299 u78 78),(R (R (R (R Z5395 u39 39) u62 62) u103 103) u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1402,(R (R Z7241 u44 44) u108 108),Z1402,Z1402⟩,(R u45 (R u14 Z2336 14) 45),Z3323⟩,⟨⟨(R u76 Z543 76),(R (R Z5623 u62 62) u126 126),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1555 29),(R (R Z7637 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2603 113),Z3633⟩,⟨⟨Z967,(R (R Z5816 u62 62) u126 126),Z967,Z967⟩,⟨Z1825,(R (R Z7801 u44 44) u108 108),Z1825,Z1825⟩,(R Z2810 u39 39),Z4795⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5282,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),(R (R Z6959 u24 24) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2122 109),Z3050⟩,⟨⟨(R Z351 u103 103),Z5455,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1424,Z7357,Z1424,Z1424⟩,(R u109 Z2421 109),Z3399⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5678 u62 62) u126 126),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1594 93),(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2652,Z3733⟩,⟨⟨Z993,(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),Z993,Z993⟩,(R Z1865 u108 108),Z2846,Z4828⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5318,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1335,(R (R Z7046 u44 44) u108 108),Z1335,Z1335⟩,(R Z2188 u108 108),Z3087⟩,⟨⟨(R u1 Z408 1),(R (R Z5508 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1453 76),(R (R Z7509 u24 24) u88 88),(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R u113 Z2508 113),Z3488⟩,⟨⟨(R u80 Z759 80),(R (R Z5715 u62 62) u126 126),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1737 u33 33),Z7707,(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2675,Z3829⟩,⟨⟨(R Z1036 u88 88),Z6742,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z1951,(R u113 Z2927 113),Z4856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4866 u62 62) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1041 u88 88),Z6795,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z1960,(R Z2942 u125 125)⟩,⟨⟨(R u1 Z195 1),Z5340,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1347,(R (R Z7083 u24 24) u88 88),Z1347,Z1347⟩,Z2229,Z3211⟩,⟨⟨(R u65 Z447 65),(R (R Z5524 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1458 76),(R (R Z7532 u44 44) u108 108),(R u76 Z1458 76),(R u76 Z1458 76)⟩,Z2522,Z3500⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5727 u39 39) u103 103),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1753,(R (R Z7715 u44 44) u108 108),Z1753,Z1753⟩,Z2680,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4898,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1139,(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),Z1139,Z1139⟩,Z2041,Z3005⟩,⟨⟨Z276,Z5379,Z276,Z276⟩,⟨Z1380,Z7149,Z1380,Z1380⟩,(R u109 Z2313 109),(R u128 Z3308 128)⟩,⟨⟨Z524,Z5589,Z524,Z524⟩,⟨(R u29 Z1501 29),Z7592,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2557 113),Z3589⟩,⟨⟨Z928,(R (R Z5772 u62 62) u126 126),Z928,Z928⟩,⟨Z1811,Z7770,Z1811,Z1811⟩,Z2773,(R (R Z4776 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5220 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1191,(R (R Z6863 u44 44) u108 108),Z1191,Z1191⟩,(R Z2078 u103 103),Z3035⟩,⟨⟨Z314,Z5416,Z314,Z314⟩,⟨Z1408,(R (R Z7274 u44 44) u108 108),Z1408,Z1408⟩,(R (R Z2381 u78 78) u126 126),Z3337⟩,⟨⟨(R u76 Z548 76),(R (R Z5631 u39 39) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1566 29),(R (R Z7652 u24 24) u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2614 113),Z3649⟩,⟨⟨Z979,(R (R Z5824 u39 39) u103 103),Z979,Z979⟩,⟨Z1837,(R (R Z7823 u44 44) u108 108),Z1837,Z1837⟩,Z2828,Z4802⟩⟩,⟨⟨⟨Z141,(R (R Z5289 u39 39) u103 103),Z141,Z141⟩,⟨(R u93 Z1292 93),(R (R Z6976 u24 24) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2157 u44 44),Z3061⟩,⟨⟨Z360,Z5478,Z360,Z360⟩,⟨Z1440,(R (R Z7379 u44 44) u108 108),Z1440,Z1440⟩,(R (R Z2459 u16 16) u64 64),Z3428⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5686 u39 39) u103 103),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7678 u24 24) u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2663,Z3761⟩,⟨⟨Z1004,Z5867,Z1004,Z1004⟩,(R Z1870 u108 108),Z2867,(R (R Z4836 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z6803,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1965,Z2976⟩,⟨⟨(R u65 Z232 65),Z5353,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1352,(R (R Z7100 u44 44) u108 108),Z1352,Z1352⟩,Z2233,(R u128 Z3242 128)⟩,⟨⟨(R u14 Z466 14),Z5535,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1473 29),(R (R Z7550 u44 44) u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2528 49),Z3506⟩,⟨⟨Z883,(R (R Z5731 u39 39) u103 103),Z883,Z883⟩,⟨Z1758,Z7723,Z1758,Z1758⟩,(R u113 Z2714 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4903 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),Z6831,(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2045,Z3018⟩,⟨⟨Z286,Z5386,Z286,Z286⟩,⟨Z1388,(R (R Z7155 u44 44) u108 108),Z1388,Z1388⟩,(R u109 Z2319 109),(R u128 (R Z3313 u126 126) 128)⟩,⟨⟨(R Z533 u12 12),Z5599,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z7612 u44 44) u108 108),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u49 Z2578 49),Z3615⟩,⟨⟨(R Z933 u81 81),(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1815 u97 97),(R (R Z7778 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2782 u126 126),Z4784⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5245 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),Z6869,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2082,Z3042⟩,⟨⟨Z332,(R (R Z5435 u39 39) u103 103),Z332,Z332⟩,⟨Z1412,(R (R Z7320 u24 24) u88 88),Z1412,Z1412⟩,(R u45 Z2386 45),Z3352⟩,⟨⟨Z557,Z5653,Z557,Z557⟩,⟨(R u93 Z1580 93),(R (R Z7662 u24 24) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2628,Z3691⟩,⟨⟨(R Z984 u81 81),(R (R Z5829 u39 39) u103 103),(R Z984 u81 81),(R Z984 u81 81)⟩,Z1848,(R Z2836 u103 103),Z4810⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5301 u62 62) u126 126),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1307,(R (R Z6994 u44 44) u108 108),Z1307,Z1307⟩,Z2179,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5484 u39 39) u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u76 Z1445 76),(R (R Z7494 u44 44) u108 108),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u80 Z2476 80),Z3455⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5702,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z7683 u24 24) u88 88),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,Z2668,Z3767⟩,⟨⟨Z1017,Z6720,Z1017,Z1017⟩,(R u109 Z1917 109),(R u128 Z2877 128),Z4845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4879 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1088 93),(R (R Z6811 u44 44) u108 108),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1969,Z2988⟩,⟨⟨Z247,(R (R Z5361 u62 62) u126 126),Z247,Z247⟩,⟨Z1356,(R (R Z7110 u24 24) u88 88),Z1356,Z1356⟩,(R Z2238 u108 108),(R Z3263 u125 125)⟩,⟨⟨(R u76 Z489 76),(R (R Z5562 u39 39) u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1484 93),(R (R Z7570 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2549 113),Z3559⟩,⟨⟨(R Z908 u17 17),(R (R Z5750 u62 62) u126 126),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1762 u97 97),Z7742,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R Z2731 u125 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5199,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,Z6840,Z1148,Z1148⟩,Z2049,Z3026⟩,⟨⟨(R Z295 u78 78),(R (R Z5390 u39 39) u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1395,(R (R Z7220 u44 44) u108 108),Z1395,Z1395⟩,(R u45 Z2331 45),Z3319⟩,⟨⟨(R u76 Z539 76),(R (R Z5615 u62 62) u126 126),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R (R Z1552 u78 78) u126 126),Z7620,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,(R u49 Z2590 49),Z3619⟩,⟨⟨(R Z959 u17 17),Z5808,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1821,(R (R Z7798 u44 44) u108 108),Z1821,Z1821⟩,Z2787,Z4789⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5260 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1199 u88 88),Z6890,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2115 109),Z3047⟩,⟨⟨(R Z348 u103 103),Z5447,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1418,(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),Z1418,Z1418⟩,(R u109 Z2409 109),Z3385⟩,⟨⟨(R u76 Z593 76),Z5669,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1591 93),(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2649,Z3715⟩,⟨⟨Z989,(R (R Z5834 u39 39) u103 103),Z989,Z989⟩,Z1857,Z2840,(R (R Z4824 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5310 u62 62) u126 126),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1327,(R (R Z7016 u44 44) u108 108),Z1327,Z1327⟩,(R Z2184 u108 108),Z3082⟩,⟨⟨(R u80 Z397 80),Z5490,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u76 Z1449 76),(R (R Z7504 u24 24) u88 88),(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3462⟩,⟨⟨(R u80 Z755 80),(R (R Z5707 u62 62) u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1723,(R (R Z7698 u44 44) u108 108),Z1723,Z1723⟩,Z2672,Z3813⟩,⟨⟨Z1025,Z6735,Z1025,Z1025⟩,Z1937,(R u49 Z2895 49),Z4849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1119 u24 24),(R (R Z6818 u24 24) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1974,(R Z2995 u126 126)⟩,⟨⟨(R u14 Z262 14),Z5370,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1360,(R (R Z7121 u44 44) u108 108),Z1360,Z1360⟩,(R u45 Z2297 45),(R u128 Z3298 128)⟩,⟨⟨(R u76 Z501 76),(R (R Z5570 u62 62) u126 126),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1490 93),(R (R Z7576 u24 24) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2553 113),Z3575⟩,⟨⟨Z923,(R (R Z5761 u39 39) u103 103),Z923,Z923⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z7751 u44 44) u108 108),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2763,Z4768⟩⟩,⟨⟨⟨Z87,Z5207,Z87,Z87⟩,⟨(R Z1173 u24 24),(R (R Z6849 u44 44) u108 108),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2067,Z3031⟩,⟨⟨Z300,(R (R Z5396 u39 39) u103 103),Z300,Z300⟩,⟨Z1403,(R (R Z7258 u44 44) u108 108),Z1403,Z1403⟩,(R u45 (R u14 Z2338 14) 45),Z3325⟩,⟨⟨(R u76 Z544 76),(R (R Z5625 u39 39) u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1556 29),(R (R Z7639 u24 24) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2604 113),Z3635⟩,⟨⟨Z968,(R (R Z5819 u39 39) u103 103),Z968,Z968⟩,⟨Z1828,(R (R Z7818 u44 44) u108 108),Z1828,Z1828⟩,Z2815,Z4796⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5283 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1278 u17 17),(R (R Z6964 u44 44) u108 108),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u109 Z2128 109),Z3051⟩,⟨⟨(R Z352 u103 103),(R (R Z5456 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1426,(R (R Z7363 u44 44) u108 108),Z1426,Z1426⟩,(R u109 Z2424 109),Z3412⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5680 u39 39) u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1595 93),(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2659,Z3756⟩,⟨⟨Z997,(R (R Z5848 u62 62) u126 126),Z997,Z997⟩,(R Z1866 u108 108),Z2852,Z4829⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5319 u39 39) u103 103),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1341,Z7055,Z1341,Z1341⟩,Z2189,(R u128 Z3089 128)⟩,⟨⟨(R u1 Z420 1),Z5518,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1454,(R (R Z7515 u44 44) u108 108),Z1454,Z1454⟩,(R u113 Z2511 113),Z3489⟩,⟨⟨(R Z776 u77 77),(R (R Z5717 u39 39) u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1749,Z7708,Z1749,Z1749⟩,Z2676,Z3830⟩,⟨⟨(R Z1037 u88 88),Z6743,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z1953,(R u113 Z2928 113),(R (R Z4857 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4868 u39 39) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1042,(R (R Z6799 u44 44) u108 108),Z1042,Z1042⟩,Z1962,Z2946⟩,⟨⟨(R u65 Z221 65),Z5341,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,Z7089,Z1348,Z1348⟩,Z2230,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z5529,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1459 76),(R (R Z7546 u44 44) u108 108),(R u76 Z1459 76),(R u76 Z1459 76)⟩,(R u49 Z2523 49),Z3501⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5728 u39 39) u103 103),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1754,(R (R Z7716 u44 44) u108 108),Z1754,Z1754⟩,(R u49 Z2682 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4899 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,(R (R Z6823 u24 24) u88 88),Z1140,Z1140⟩,Z2042,Z3006⟩,⟨⟨Z277,(R (R Z5380 u62 62) u126 126),Z277,Z277⟩,⟨Z1381,(R (R Z7152 u44 44) u108 108),Z1381,Z1381⟩,(R u109 Z2314 109),(R u128 Z3310 128)⟩,⟨⟨Z525,(R (R Z5590 u39 39) u103 103),Z525,Z525⟩,⟨(R u29 Z1502 29),(R (R Z7598 u44 44) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2558 113),Z3596⟩,⟨⟨Z929,(R (R Z5788 u62 62) u126 126),Z929,Z929⟩,⟨(R (R Z1812 u97 97) u103 103),Z7771,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2776,Z4780⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5227 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1192,(R (R Z6864 u44 44) u108 108),Z1192,Z1192⟩,(R Z2079 u103 103),Z3037⟩,⟨⟨Z317,Z5432,Z317,Z317⟩,⟨Z1409,(R (R Z7275 u44 44) u108 108),Z1409,Z1409⟩,Z2382,Z3339⟩,⟨⟨Z551,(R (R Z5648 u62 62) u126 126),Z551,Z551⟩,⟨(R u29 Z1567 29),(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2615 113),Z3651⟩,⟨⟨Z980,(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),Z980,Z980⟩,⟨(R Z1843 u44 44),(R (R Z7824 u44 44) u108 108),(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z2831,Z4803⟩⟩,⟨⟨⟨Z160,(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),Z160,Z160⟩,⟨(R u93 Z1293 93),(R (R Z6978 u24 24) u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2159 u44 44),Z3067⟩,⟨⟨Z366,(R (R Z5479 u62 62) u126 126),Z366,Z366⟩,⟨Z1441,(R (R Z7380 u44 44) u108 108),Z1441,Z1441⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3451⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5689,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7679 u24 24) u88 88),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2664,Z3762⟩,⟨⟨Z1005,(R (R Z5869 u62 62) u126 126),Z1005,Z1005⟩,(R (R Z1894 u33 33) u39 39),(R u128 Z2868 128),Z4837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4876 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),(R (R Z6806 u24 24) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1966,Z2982⟩,⟨⟨(R u65 Z233 65),Z5354,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,Z7101,Z1353,Z1353⟩,Z2235,(R u128 Z3243 128)⟩,⟨⟨(R u14 Z478 14),Z5556,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1474 29),Z7552,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2530 49),Z3512⟩,⟨⟨Z894,(R (R Z5736 u62 62) u126 126),Z894,Z894⟩,⟨(R Z1759 u97 97),Z7733,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2719 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5194,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),(R (R Z6832 u44 44) u108 108),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2046,Z3022⟩,⟨⟨Z289,Z5387,Z289,Z289⟩,⟨Z1390,(R (R Z7156 u44 44) u108 108),Z1390,Z1390⟩,(R u109 Z2322 109),(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨(R Z535 u12 12),(R (R Z5600 u39 39) u103 103),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1527 93),(R (R Z7613 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2579 49),Z3616⟩,⟨⟨(R Z934 u81 81),(R (R Z5795 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7779 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2784 u126 126),Z4786⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5250 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1196 u88 88),Z6871,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2083,Z3043⟩,⟨⟨Z340,(R (R Z5441 u62 62) u126 126),Z340,Z340⟩,⟨Z1413,(R (R Z7325 u44 44) u108 108),Z1413,Z1413⟩,(R u45 Z2394 45),Z3357⟩,⟨⟨Z558,(R (R Z5655 u39 39) u103 103),Z558,Z558⟩,⟨(R u93 Z1581 93),(R (R Z7663 u24 24) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2645,Z3696⟩,⟨⟨(R Z985 u81 81),(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),(R Z985 u81 81),(R Z985 u81 81)⟩,Z1850,(R Z2837 u103 103),(R (R Z4811 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5302,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1321,(R (R Z7002 u44 44) u108 108),Z1321,Z1321⟩,Z2180,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5485 u39 39) u103 103),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1446,Z7495,Z1446,Z1446⟩,(R u128 (R u80 Z2477 80) 128),Z3456⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5703 u62 62) u126 126),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z7689,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,Z2669,Z3794⟩,⟨⟨Z1018,(R (R Z6724 u44 44) u108 108),Z1018,Z1018⟩,(R (R Z1920 u97 97) u103 103),(R u128 Z2880 128),Z4846⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4880 u39 39) u103 103),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1091 u81 81),Z6812,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1971,Z2992⟩,⟨⟨(R u14 Z255 14),Z5363,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1357,(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),Z1357,Z1357⟩,(R Z2239 u108 108),(R u128 Z3295 128)⟩,⟨⟨Z495,(R (R Z5563 u39 39) u103 103),Z495,Z495⟩,⟨(R u93 Z1485 93),(R (R (R (R Z7571 u24 24) u44 44) u88 88) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2550 113),Z3564⟩,⟨⟨Z920,(R (R Z5752 u62 62) u126 126),Z920,Z920⟩,⟨(R Z1763 u97 97),Z7743,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2734,Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5200 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,(R (R Z6841 u44 44) u108 108),Z1167,Z1167⟩,Z2050,Z3028⟩,⟨⟨(R Z297 u78 78),(R (R Z5393 u39 39) u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1400,(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),Z1400,Z1400⟩,(R u45 (R u14 Z2333 14) 45),Z3320⟩,⟨⟨(R u76 Z541 76),(R (R Z5617 u39 39) u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1553,(R (R Z7635 u24 24) u88 88),Z1553,Z1553⟩,(R u49 Z2591 49),Z3620⟩,⟨⟨(R Z960 u17 17),(R (R Z5812 u62 62) u126 126),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1822,(R (R Z7799 u44 44) u108 108),Z1822,Z1822⟩,Z2789,Z4790⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5266 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,Z6898,Z1200,Z1200⟩,(R u109 Z2116 109),Z3048⟩,⟨⟨(R Z349 u103 103),(R (R Z5452 u62 62) u126 126),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1420,(R (R Z7341 u24 24) u88 88),Z1420,Z1420⟩,(R u109 Z2411 109),Z3393⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5672 u39 39) u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1592 93),(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2650,Z3716⟩,⟨⟨Z991,(R (R (R (R Z5835 u39 39) u62 62) u103 103) u126 126),Z991,Z991⟩,Z1860,Z2841,Z4826⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5312 u62 62) u126 126),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1329,(R (R Z7017 u44 44) u108 108),Z1329,Z1329⟩,(R Z2185 u108 108),(R u128 Z3083 128)⟩,⟨⟨(R Z402 u88 88),(R (R Z5492 u62 62) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u76 Z1451 76),(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u113 Z2506 113),Z3463⟩,⟨⟨(R u80 Z757 80),Z5708,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1735 u33 33),(R (R Z7705 u44 44) u108 108),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2673,Z3823⟩,⟨⟨Z1030,(R (R Z6736 u24 24) u88 88),Z1030,Z1030⟩,Z1940,(R Z2916 u61 61),Z4850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,(R (R Z6819 u24 24) u88 88),Z1127,Z1127⟩,Z1975,(R Z2997 u126 126)⟩,⟨⟨(R u14 Z264 14),(R (R Z5371 u62 62) u126 126),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1368,Z7126,Z1368,Z1368⟩,(R u45 Z2298 45),(R u128 Z3299 128)⟩,⟨⟨Z505,Z5585,Z505,Z505⟩,⟨(R u93 Z1493 93),Z7580,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2554 113),Z3581⟩,⟨⟨Z924,(R (R Z5764 u39 39) u103 103),Z924,Z924⟩,⟨Z1799,Z7754,Z1799,Z1799⟩,Z2764,Z4769⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5211,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1186,(R (R Z6856 u44 44) u108 108),Z1186,Z1186⟩,Z2068,Z3032⟩,⟨⟨Z302,(R (R Z5401 u62 62) u126 126),Z302,Z302⟩,⟨Z1404,(R (R Z7265 u44 44) u108 108),Z1404,Z1404⟩,(R u109 Z2356 109),Z3331⟩,⟨⟨(R u76 Z545 76),(R (R Z5628 u39 39) u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1557 29),(R (R Z7641 u24 24) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2605 113),Z3637⟩,⟨⟨Z969,(R (R Z5820 u39 39) u103 103),Z969,Z969⟩,⟨Z1830,(R (R Z7819 u44 44) u108 108),Z1830,Z1830⟩,Z2817,(R (R Z4797 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5284,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),(R (R Z6971 u24 24) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2133 u97 97),Z3052⟩,⟨⟨Z353,(R (R Z5462 u62 62) u126 126),Z353,Z353⟩,⟨Z1431,(R (R Z7370 u44 44) u108 108),Z1431,Z1431⟩,Z2435,Z3417⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5683 u39 39) u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1604,(R (R Z7673 u24 24) u88 88),Z1604,Z1604⟩,Z2660,Z3758⟩,⟨⟨Z998,(R (R Z5850 u62 62) u126 126),Z998,Z998⟩,Z1867,(R Z2861 u64 64),(R (R Z4830 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R Z5325 u62 62) u126 126),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1342,Z7057,Z1342,Z1342⟩,Z2209,(R u128 Z3091 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z5519 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1455 76),Z7516,(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u113 Z2512 113),Z3493⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5718,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1750,(R (R Z7712 u44 44) u108 108),Z1750,Z1750⟩,Z2677,Z3833⟩,⟨⟨(R Z1038 u88 88),Z6745,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z1954,(R u113 Z2933 113),Z4858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4873,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u29 Z1044 29),Z6800,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1963,Z2962⟩,⟨⟨(R u65 Z226 65),Z5349,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1350,(R (R Z7095 u24 24) u88 88),Z1350,Z1350⟩,Z2231,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z455 u77 77),(R (R Z5530 u62 62) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1461,(R (R Z7547 u44 44) u108 108),Z1461,Z1461⟩,(R u49 Z2525 49),Z3503⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5729 u39 39) u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1755,Z7718,Z1755,Z1755⟩,(R u113 Z2708 113),Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4901 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),(R (R Z6825 u24 24) u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2043,Z3009⟩,⟨⟨Z283,Z5381,Z283,Z283⟩,⟨Z1382,(R (R Z7153 u44 44) u108 108),Z1382,Z1382⟩,(R u109 Z2315 109),(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨Z529,(R (R Z5596 u62 62) u126 126),Z529,Z529⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z7605 u44 44) u108 108),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,Z2574,Z3613⟩,⟨⟨(R Z930 u81 81),(R (R Z5792 u39 39) u103 103),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7776 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2779,Z4781⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5233 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,(R (R Z6866 u44 44) u108 108),Z1193,Z1193⟩,(R Z2080 u103 103),Z3038⟩,⟨⟨(R Z323 u39 39),Z5433,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1410,(R (R Z7313 u44 44) u108 108),Z1410,Z1410⟩,(R u45 Z2383 45),Z3341⟩,⟨⟨Z554,(R (R Z5650 u62 62) u126 126),Z554,Z554⟩,⟨(R u29 Z1568 29),(R (R (R (R Z7660 u24 24) u44 44) u88 88) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2616 113),Z3656⟩,⟨⟨Z981,(R (R Z5827 u39 39) u103 103),Z981,Z981⟩,⟨Z1845,(R (R Z7830 u44 44) u108 108),Z1845,Z1845⟩,(R Z2834 u103 103),(R (R Z4805 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5291 u39 39) u103 103),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1299 93),(R (R Z6979 u24 24) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2170,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R Z375 u16 16),Z5480,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u76 Z1442 76),(R (R Z7489 u24 24) u88 88),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3452⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5691 u62 62) u126 126),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7680 u24 24) u88 88),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2666,Z3763⟩,⟨⟨Z1009,(R (R Z5871 u62 62) u126 126),Z1009,Z1009⟩,(R u109 Z1905 109),(R u128 Z2871 128),(R (R Z4841 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4877 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z6807,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1967,Z2986⟩,⟨⟨(R u65 Z239 65),(R (R Z5355 u39 39) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1354,Z7105,Z1354,Z1354⟩,(R Z2236 u108 108),(R u128 Z3244 128)⟩,⟨⟨(R Z483 u12 12),(R (R Z5557 u62 62) u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1477 29),Z7554,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2531 49),Z3531⟩,⟨⟨(R Z906 u17 17),(R (R Z5745 u62 62) u126 126),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1760 u97 97),(R (R Z7734 u44 44) u108 108),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2720 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5195,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1146,Z6833,Z1146,Z1146⟩,Z2047,Z3023⟩,⟨⟨Z292,(R (R Z5388 u62 62) u126 126),Z292,Z292⟩,⟨Z1391,(R (R Z7181 u44 44) u108 108),Z1391,Z1391⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨(R Z536 u12 12),(R (R Z5606 u62 62) u126 126),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1528 93),(R (R Z7614 u44 44) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2587 49),Z3617⟩,⟨⟨Z936,Z5799,Z936,Z936⟩,⟨Z1818,(R (R Z7780 u44 44) u108 108),Z1818,Z1818⟩,(R Z2785 u126 126),Z4787⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5256 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1197 u88 88),Z6874,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2084 45),Z3044⟩,⟨⟨Z343,Z5442,Z343,Z343⟩,⟨Z1414,(R (R Z7332 u24 24) u88 88),Z1414,Z1414⟩,(R u45 Z2395 45),Z3359⟩,⟨⟨Z564,Z5656,Z564,Z564⟩,⟨(R u93 Z1583 93),(R (R Z7664 u24 24) u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2646,Z3707⟩,⟨⟨(R Z986 u81 81),(R (R Z5832 u39 39) u103 103),(R Z986 u81 81),(R Z986 u81 81)⟩,Z1851,(R Z2838 u103 103),Z4812⟩⟩,⟨⟨⟨(R Z167 u12 12),Z5304,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1322,(R (R Z7009 u44 44) u108 108),Z1322,Z1322⟩,Z2182,(R u128 Z3079 128)⟩,⟨⟨Z380,(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),Z380,Z380⟩,⟨(R u76 Z1447 76),Z7498,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u128 (R u80 Z2481 80) 128),Z3458⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5705 u62 62) u126 126),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z7690 u44 44) u108 108),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,Z2670,Z3799⟩,⟨⟨Z1019,Z6726,Z1019,Z1019⟩,Z1924,(R u128 Z2883 128),(R (R Z4847 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),Z35,Z35⟩,⟨Z1095,Z6813,Z1095,Z1095⟩,Z1972,(R Z2993 u126 126)⟩,⟨⟨(R u14 Z258 14),(R (R Z5365 u39 39) u103 103),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1358,(R (R Z7112 u24 24) u88 88),Z1358,Z1358⟩,(R Z2240 u108 108),(R u128 Z3296 128)⟩,⟨⟨(R u76 Z499 76),(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1486 93),(R (R Z7572 u24 24) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2551 113),Z3566⟩,⟨⟨Z921,(R (R Z5753 u39 39) u103 103),Z921,Z921⟩,⟨Z1765,(R (R Z7748 u44 44) u108 108),Z1765,Z1765⟩,Z2750,Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5204,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1169 u24 24),Z6843,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z2051 u39 39),Z3029⟩,⟨⟨(R Z298 u78 78),(R (R Z5394 u39 39) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1401,(R (R Z7235 u24 24) u88 88),Z1401,Z1401⟩,(R u45 Z2334 45),Z3321⟩,⟨⟨(R u76 Z542 76),Z5622,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1554 29),(R (R (R (R Z7636 u24 24) u44 44) u88 88) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2602 113),Z3632⟩,⟨⟨(R Z962 u17 17),(R (R Z5814 u62 62) u126 126),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1824,(R (R Z7800 u44 44) u108 108),Z1824,Z1824⟩,Z2796,(R (R Z4791 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5275 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,(R (R Z6910 u44 44) u108 108),Z1254,Z1254⟩,(R u109 Z2121 109),Z3049⟩,⟨⟨(R Z350 u103 103),Z5454,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1422,(R (R Z7346 u44 44) u108 108),Z1422,Z1422⟩,(R u109 Z2420 109),Z3395⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5677,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1593 93),(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2651,Z3719⟩,⟨⟨Z992,(R (R Z5836 u39 39) u103 103),Z992,Z992⟩,Z1863,Z2843,Z4827⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5317,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1330,(R (R Z7019 u44 44) u108 108),Z1330,Z1330⟩,(R Z2186 u108 108),(R u128 Z3085 128)⟩,⟨⟨Z406,(R (R Z5506 u62 62) u126 126),Z406,Z406⟩,⟨Z1452,(R (R Z7506 u24 24) u88 88),Z1452,Z1452⟩,(R u113 Z2507 113),Z3465⟩,⟨⟨(R u80 Z758 80),Z5714,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1736 u33 33),Z7706,(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2674,Z3825⟩,⟨⟨Z1031,Z6737,Z1031,Z1031⟩,Z1943,(R u113 Z2921 113),(R (R Z4851 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4887 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,(R (R Z6820 u24 24) u88 88),Z1128,Z1128⟩,Z1976,(R Z2998 u126 126)⟩,⟨⟨(R u14 Z267 14),Z5373,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1369,(R (R Z7138 u44 44) u108 108),Z1369,Z1369⟩,(R u45 Z2302 45),(R u128 Z3300 128)⟩,⟨⟨(R Z510 u78 78),(R (R Z5586 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7581 u44 44) u108 108),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2555 113),Z3582⟩,⟨⟨Z926,(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),Z926,Z926⟩,⟨Z1800,Z7760,Z1800,Z1800⟩,Z2770,Z4772⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5213,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1187,Z6857,Z1187,Z1187⟩,Z2070,Z3033⟩,⟨⟨Z305,(R (R Z5413 u62 62) u126 126),Z305,Z305⟩,⟨Z1406,(R (R Z7272 u44 44) u108 108),Z1406,Z1406⟩,(R u109 Z2357 109),Z3333⟩,⟨⟨(R u76 Z546 76),(R (R Z5629 u39 39) u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1564 29),(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2612 113),Z3644⟩,⟨⟨Z970,(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),Z970,Z970⟩,⟨Z1831,(R (R Z7820 u44 44) u108 108),Z1831,Z1831⟩,Z2820,Z4798⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5285 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R (R Z6974 u24 24) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2136,Z3054⟩,⟨⟨Z354,(R (R Z5471 u62 62) u126 126),Z354,Z354⟩,⟨(R Z1436 u12 12),(R (R Z7377 u44 44) u108 108),(R Z1436 u12 12),(R Z1436 u12 12)⟩,(R (R Z2456 u44 44) u64 64),Z3422⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5684 u39 39) u103 103),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1606,(R (R Z7674 u24 24) u88 88),Z1606,Z1606⟩,Z2661,Z3759⟩,⟨⟨Z999,Z5851,Z999,Z999⟩,(R Z1868 u108 108),(R (R Z2865 u24 24) u64 64),Z4831⟩⟩,⟨⟨⟨Z190,(R (R Z5332 u39 39) u103 103),Z190,Z190⟩,⟨Z1343,Z7066,Z1343,Z1343⟩,(R Z2210 u44 44),(R u128 Z3096 128)⟩,⟨⟨(R u65 Z441 65),Z5521,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1456 76),Z7517,(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u113 Z2515 113),Z3495⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5723 u62 62) u126 126),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1751,(R (R Z7713 u44 44) u108 108),Z1751,Z1751⟩,Z2678,Z3854⟩,⟨⟨Z1039,Z6793,Z1039,Z1039⟩,Z1956,(R u113 Z2934 113),Z4859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25087 ok25087)
