import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s38844 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 134705544077493) (lf 6494001586253917896712) (lf 57349)) (node (lf 34636696838159) (lf 774708756574732316) (lf 8560118002699601379364) (lf 34636696838159)) (node (lf 2056381) (lf 8265060165114212745244) (lf 2056381) (lf 2056381)) (node (lf 12691792317210438565960) (lf 1130511267736879112) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 9740205143286557491204) (lf 3195149) (lf 8707691942095406694412) (lf 9740205143286557491204)) (node (lf 10920724719606016802824) (lf 1008905283517022260) (lf 7305793455477668479024) (lf 10920724719606016802824)) (node (lf 1663171) (lf 8264925065921484406828) (lf 1663171) (lf 1663171)) (node (lf 1008927826794610844) (lf 1130531059751780372) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 96766553849992) (lf 3522875) (lf 108861718052886) (lf 96766553849992)) (node (lf 8781505959783715651726) (lf 116556688949315) (lf 1071975465952673872) (lf 8781505959783715651726)) (node (lf 1044953874296258756) (lf 8855401021365870575662) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906676933) (lf 891803996086911014) (lf 15906676933) (lf 15906676933))) (node (node (lf 100615985488007) (lf 3195245) (lf 127554489745446) (lf 100615985488007)) (node (lf 1499191) (lf 7822320290746845429784) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 900825487046672448) (lf 16309215443) (lf 16309215443)) (node (lf 8855504637150434525356) (lf 1130531063107223622) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1597579) (lf 16577896681) (lf 9002803816279254106120) (lf 1597579)) (node (lf 1351843) (lf 85770363232284) (lf 8560262117887677497380) (lf 1351843)) (node (lf 532541) (lf 8264916051025648255006) (lf 532541) (lf 532541)) (node (lf 14564368585) (lf 1130481581190922252) (lf 14564368585) (lf 14564368585))) (node (node (lf 1155085) (lf 3375389) (lf 6789194530728616263694) (lf 1155085)) (node (lf 59926403915789) (lf 100066497904694) (lf 8707908134668730171440) (lf 59926403915789)) (node (lf 7822338331541218279556) (lf 8265006130714777223212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510288977) (lf 11006148635) (lf 6510288977) (lf 6510288977))) (node (node (lf 46732801155093) (lf 3260743) (lf 6494001593950499291158) (lf 46732801155093)) (node (lf 16174686383) (lf 131949851967555) (lf 16174686383) (lf 16174686383)) (node (lf 59928820162635) (lf 7822320306140008218676) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040927463) (lf 828759098861748272) (lf 16040927463) (lf 16040927463))) (node (node (lf 48932092846103) (lf 3309943) (lf 127555697705016) (lf 48932092846103)) (node (lf 105015777091751) (lf 1008889887871205400) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319301) (lf 7822338331533634011208) (lf 134704470319301) (lf 134704470319301)) (node (lf 16040911023) (lf 1130533264412213352) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11074084997) (lf 2056427) (lf 7969885227341442498568) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 1080971123556745246) (lf 9002803832771928522790) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 7527091324072197799966) (lf 4362592303) (lf 4362592303)) (node (lf 1827037) (lf 1044920335097200652) (lf 1827037) (lf 1827037))) (node (node (lf 13758603405) (lf 3408169) (lf 134150351650836) (lf 13758603405)) (node (lf 130304812884133) (lf 105564056043584) (lf 1044936275599687736) (lf 130304812884133)) (node (lf 8486466154191170060422) (lf 8265105209906579554348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106994141370981130044981282) (lf 14496784472) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117108525670533) (lf 3424597) (lf 828744800177422358) (lf 117108525670533)) (node (lf 16308920467) (lf 7822194189957278826520) (lf 16308920467) (lf 16308920467)) (node (lf 130306960629901) (lf 1008905281033994292) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257865) (lf 1098975076504469552) (lf 15638257865) (lf 15638257865))) (node (node (lf 119309428007063) (lf 3473791) (lf 14496235600) (lf 119309428007063)) (node (lf 31339772813337) (lf 7822194192156302082076) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426915254295) (lf 8265105227498765598796) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722499121) (lf 666607517010395144) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 4764917767) (lf 3195139) (lf 6051207673089068548108) (lf 4764917767)) (node (lf 3825606695) (lf 1080971124496269356) (lf 1062940778772955174) (lf 3825606695)) (node (lf 1581121) (lf 900806795349000222) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 1130531059349127182) (lf 6510321749) (lf 6510321749))) (node (node (lf 11745222791) (lf 3424565) (lf 828743700665794580) (lf 11745222791)) (node (lf 61026049777679) (lf 963882483530252364) (lf 1098986069003206724) (lf 61026049777679)) (node (lf 48933166948361) (lf 7896071250339426730030) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 828752495148040219) (lf 1876069) (lf 1876069))) (node (node (lf 47830836371463) (lf 3473755) (lf 91270471270436) (lf 47830836371463)) (node (lf 101716973740197) (lf 8855247886883911794712) (lf 101716973740197) (lf 101716973740197)) (node (lf 130856783495310) (lf 8855355989767643299894) (lf 130856783495310) (lf 130856783495310)) (node (lf 7315742765) (lf 972885282054144068) (lf 7315742765) (lf 7315742765))) (node (node (lf 1269907) (lf 918823944382414872) (lf 6494001601647080685604) (lf 1269907)) (node (lf 12953526453) (lf 810733703289798684) (lf 12953526453) (lf 12953526453)) (node (lf 8191327264458147414166) (lf 698134917183275016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662547) (lf 107761266884616) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826975162455) (lf 7969741112153366380552) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 864780749122306076) (lf 9076626836764408348708) (lf 10551960982613777399822)) (node (lf 2056383) (lf 8265096193911231774748) (lf 2056383) (lf 2056383)) (node (lf 123709622509781) (lf 137997836746760) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 10268778629) (lf 3211535) (lf 8781325797102559870990) (lf 10268778629)) (node (lf 1400875) (lf 98966986276916) (lf 9002893910262034235440) (lf 1400875)) (node (lf 97926681115943860034904130) (lf 7527082324569524437036) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510338079) (lf 738675561106538518) (lf 6510338079) (lf 6510338079))) (node (node (lf 1204243) (lf 3440961) (lf 129752439291926) (lf 1204243)) (node (lf 3288719405) (lf 1080981571400237142) (lf 1071986461069115472) (lf 3288719405)) (node (lf 1044953874296258696) (lf 1080959576537169966) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15369543845) (lf 972868789379727398) (lf 15369543845) (lf 15369543845))) (node (node (lf 6715326495144419672198) (lf 3244399) (lf 101166881374256) (lf 6715326495144419672198)) (node (lf 31339772698647) (lf 900803496814116888) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 8855355995265201438784) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 118757658394704) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1089541) (lf 16577667257) (lf 828737103596027912) (lf 1089541)) (node (lf 1351717) (lf 810737553727979550) (lf 8707908128071660404772) (lf 1351717)) (node (lf 4094009373) (lf 7084333437505344225310) (lf 4094009373) (lf 4094009373)) (node (lf 15101272217) (lf 10403020812) (lf 15101272217) (lf 15101272217))) (node (node (lf 42334217805837) (lf 3490077) (lf 7969669061156398088212) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 900825483422752832) (lf 7305793459875714990136) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 7896107278036934131756) (lf 1630279) (lf 1630279)) (node (lf 123709958095064) (lf 11812429872) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 99516071190675) (lf 3293515) (lf 7969741119849947774998) (lf 99516071190675)) (node (lf 16174817457) (lf 7379400274593406222360) (lf 16174817457) (lf 16174817457)) (node (lf 59928551710733) (lf 900818889976905780) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577847527) (lf 891809493645049904) (lf 16577847527) (lf 16577847527))) (node (node (lf 48932092846089) (lf 3219847) (lf 13153992772) (lf 48932092846089)) (node (lf 100617327796375) (lf 6641539521041959993372) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 7896161336625625464904) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584211053) (lf 1130534364192292972) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 13221601413) (lf 8523800687) (lf 972852292208951304) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 810742501865848876) (lf 7969822193439333613606) (lf 88859811120685952352403462)) (node (lf 4228309023) (lf 819742002056183838) (lf 4228309023) (lf 4228309023)) (node (lf 1810587) (lf 1098963530625744908) (lf 1810587) (lf 1810587))) (node (node (lf 112711552966797) (lf 3391789) (lf 7969732111551181389844) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 954873083104755784) (lf 8707836081472738623544) (lf 8707655931444491223180)) (node (lf 57729259987013) (lf 1008900882987483180) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 15838961772) (lf 1876163) (lf 1876163))) (node (node (lf 7822122132367603810436) (lf 3359063) (lf 882787995705966614) (lf 7822122132367603810436)) (node (lf 31339638579221) (lf 774702707247513624) (lf 31339638579221) (lf 31339638579221)) (node (lf 1062970472097464460) (lf 7822284278442500816950) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175145161) (lf 1130511270958104632) (lf 16175145161) (lf 16175145161))) (node (node (lf 119309428007049) (lf 702645109250031640) (lf 16375513168) (lf 119309428007049)) (node (lf 4362543157) (lf 774704906270769180) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151126) (lf 1008918475173527628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107241) (lf 6124994647185017716744) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 107761535320076) (lf 11208302727)) (node (lf 7046897703) (lf 864786796906020910) (lf 8707908129171172032550) (lf 7046897703)) (node (lf 869299194305118384) (lf 918821193858514974) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6241820749) (lf 10403086356) (lf 6241820749) (lf 6241820749))) (node (node (lf 1433743) (lf 3359031) (lf 882786896194338836) (lf 1433743)) (node (lf 97318524510375) (lf 1080976071694614604) (lf 8707908145663846449220) (lf 97318524510375)) (node (lf 57729796874249) (lf 8265042160611307880494) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 972867689868099620) (lf 7047258149) (lf 7047258149))) (node (node (lf 87421443301523) (lf 3408225) (lf 108862657576996) (lf 87421443301523)) (node (lf 101716973625493) (lf 7822239225953552613400) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192781) (lf 954863185017077814) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315693613) (lf 1062957274601717828) (lf 7315693613) (lf 7315693613))) (node (node (lf 10478164980977407000588) (lf 954870333587488792) (lf 8560036937906308562980) (lf 10478164980977407000588)) (node (lf 499763) (lf 819740902544556060) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 698139315229851656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 127552476479496) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1335429) (lf 113039213249465437307715638) (lf 6789194527430081380360) (lf 1335429)) (node (lf 999886538786652302) (lf 954852741669879836) (lf 8707745998485074772004) (lf 999886538786652302)) (node (lf 1400987) (lf 8855401011470265925660) (lf 1400987) (lf 1400987)) (node (lf 15101272279) (lf 1130531058946473992) (lf 15101272279) (lf 15101272279))) (node (node (lf 900803497552822404) (lf 3277077) (lf 6493992582353198022670) (lf 900803497552822404)) (node (lf 15772000427) (lf 864791188510081078) (lf 972874282441506864) (lf 15772000427)) (node (lf 97926681115943859833552900) (lf 810742499382820908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321431) (lf 882790749182656534) (lf 15101321431) (lf 15101321431))) (node (node (lf 14161191059) (lf 3195205) (lf 6493992586751244533782) (lf 14161191059)) (node (lf 7583703087) (lf 1080987063388209187) (lf 7583703087) (lf 7583703087)) (node (lf 12175328511995280900106) (lf 8855256909476329340980) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7986815079) (lf 1062940778772611099) (lf 7986815079) (lf 7986815079))) (node (node (lf 7896026205551489900678) (lf 3178869) (lf 118759067680816) (lf 7896026205551489900678)) (node (lf 65424633159703) (lf 7896161310237346398232) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 8855392024062220468288) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503521126143666995246) (lf 129752774836304) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 4630585349) (lf 15638143161) (lf 9002839845076273135624) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 878307491057238046) (lf 8781713118765142343716) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 8264925058224903012382) (lf 12953559213) (lf 12953559213)) (node (lf 761939) (lf 792718755963994124) (lf 761939) (lf 761939))) (node (node (lf 11610988683) (lf 3440927) (lf 96766955749396) (lf 11610988683)) (node (lf 95119232770189) (lf 954868679756505152) (lf 8707746009480191049784) (lf 95119232770189)) (node (lf 98531217821732469624815622) (lf 7822338316140471222316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843877) (lf 13154607172) (lf 843877) (lf 843877))) (node (node (lf 117110136283283) (lf 3457357) (lf 9002758787979561713686) (lf 117110136283283)) (node (lf 7717953587) (lf 702645113209454616) (lf 7717953587) (lf 7717953587)) (node (lf 59928551661581) (lf 7896161325630509187124) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 972874286937866288) (lf 16577781927) (lf 16577781927))) (node (node (lf 84628054252196339615170568) (lf 3441021) (lf 134153572876356) (lf 84628054252196339615170568)) (node (lf 9076653869361651925158) (lf 7526983236581629083676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 8265105225299742343240) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913489) (lf 6789041405042750504968) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1006706695) (lf 1040449) (lf 8560262102494514708488) (lf 1006706695)) (node (lf 1035927981531652258) (lf 918828892922937388) (lf 9002839861568947552294) (lf 1035927981531652258)) (node (lf 8523341855) (lf 7896071241543333707806) (lf 8523341855) (lf 8523341855)) (node (lf 1826971) (lf 698140415144149006) (lf 1826971) (lf 1826971))) (node (node (lf 25840603750407) (lf 3359023) (lf 6494001592850987663380) (lf 25840603750407)) (node (lf 1433647) (lf 1008916280780783688) (lf 891820483728162884) (lf 1433647)) (node (lf 44535120453641) (lf 810743598894448686) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892547) (lf 16375832692) (lf 1892547) (lf 1892547))) (node (node (lf 7822230220957885309060) (lf 3539287) (lf 8560181045397803286550) (lf 7822230220957885309060)) (node (lf 31339638464533) (lf 8264925054926368129048) (lf 31339638464533) (lf 31339638464533)) (node (lf 13624729743) (lf 864791192469504054) (lf 13624729743) (lf 13624729743)) (node (lf 7449960523) (lf 1044936279022436408) (lf 7449960523) (lf 7449960523))) (node (node (lf 7969822186296669536392) (lf 810731500307120152) (lf 129757942218856) (lf 7969822186296669536392)) (node (lf 11511056563710617616408) (lf 7895990175650529263644) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 119311441748119) (lf 963886876946251860) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124990184) (lf 675614716265152520) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 6493992581253686394892) (lf 13355835527)) (node (lf 7046832165) (lf 95668451393582) (lf 7231952435987167510576) (lf 7046832165)) (node (lf 106115624272048) (lf 954849990877544478) (lf 106115624272048) (lf 106115624272048)) (node (lf 6241755165) (lf 792718756500865044) (lf 6241755165) (lf 6241755165))) (node (node (lf 11745222791) (lf 3506487) (lf 8560181044298291658772) (lf 11745222791)) (node (lf 131403519221903) (lf 112163273293900) (lf 1062958370958999622) (lf 131403519221903)) (node (lf 110514274869385) (lf 7896125293534955274286) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 1130533259848810532) (lf 7852564549) (lf 7852564549))) (node (node (lf 100615985504407) (lf 3195235) (lf 129753378816036) (lf 100615985504407)) (node (lf 134702859460757) (lf 819738703521300504) (lf 134702859460757) (lf 134702859460757)) (node (lf 1513271053890756684) (lf 8855446061760190873654) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507057873069) (lf 1130537660042870852) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 103914386137229) (lf 1008913529116033048) (lf 7969786163542802956324) (lf 103914386137229)) (node (lf 516139) (lf 7896071240443822080028) (lf 516139) (lf 516139)) (node (lf 48934106603545) (lf 738675560167014408) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852433461) (lf 6125057697579801018376) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1335431) (lf 16577781943) (lf 7969786148149640167432) (lf 1335431)) (node (lf 303139) (lf 1008892084880957468) (lf 7969885242734605287460) (lf 303139)) (node (lf 1548349) (lf 1080949680932519964) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 1098963530357309448) (lf 14564384921) (lf 14564384921))) (node (node (lf 11476770955) (lf 3375385) (lf 8560027918612425900046) (lf 11476770955)) (node (lf 1417261) (lf 963877534855512118) (lf 8560262124484747264048) (lf 1417261)) (node (lf 117111478853765) (lf 7379562415175108132908) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038111) (lf 1044920335768289302) (lf 14967038111) (lf 14967038111))) (node (node (lf 1220629) (lf 3342661) (lf 8560027923010472411158) (lf 1220629)) (node (lf 11879702701) (lf 123156242088032) (lf 11879702701) (lf 11879702701)) (node (lf 1925323) (lf 7896071253637961613364) (lf 1925323) (lf 1925323)) (node (lf 7449927751) (lf 1130534359494672422) (lf 7449927751) (lf 7449927751))) (node (node (lf 31337759301653) (lf 3309941) (lf 107764488110136) (lf 31337759301653)) (node (lf 93696104703966975552176150) (lf 8265105198911463276568) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974708232082422267924) (lf 963875881829974080) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194343) (lf 1130531064315183192) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 4630683653) (lf 1108019664322756792) (lf 8560172030501967134728) (lf 4630683653)) (node (lf 810742502000967812) (lf 954849988058832926) (lf 7305703377987562766374) (lf 810742502000967812)) (node (lf 12684992669) (lf 8264952079822667284510) (lf 12684992669) (lf 12684992669)) (node (lf 680011) (lf 1130512367516958732) (lf 680011) (lf 680011))) (node (node (lf 10537246853) (lf 3309861) (lf 9932767252) (lf 10537246853)) (node (lf 97318390243469) (lf 1008911880586788928) (lf 8560181064089500958776) (lf 97318390243469)) (node (lf 127008023060679) (lf 7896161321232462676012) (lf 127008023060679) (lf 127008023060679)) (node (lf 843811) (lf 16845946950) (lf 843811) (lf 843811))) (node (node (lf 99516071190661) (lf 3244369) (lf 8781442895090918227990) (lf 99516071190661)) (node (lf 12148170899) (lf 711652312464211992) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871749) (lf 8265105214304626065460) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584161865) (lf 1062946279485440048) (lf 7584161865) (lf 7584161865))) (node (node (lf 101715094462613) (lf 3359103) (lf 127556637229126) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 6641602571436743295004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834291348) (lf 1008916276150272072) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129722695761) (lf 6124985639985762959368) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1543626759) (lf 925761) (lf 9003056017858387312648) (lf 1543626759)) (node (lf 3288653861) (lf 1008900885470511148) (lf 8707745999584586399782) (lf 3288653861)) (node (lf 12819292335) (lf 7822320294045380313118) (lf 12819292335) (lf 12819292335)) (node (lf 2056395) (lf 882790748645785614) (lf 2056395) (lf 2056395))) (node (node (lf 10671480971) (lf 3506479) (lf 7969786154746709934100) (lf 10671480971)) (node (lf 26941189316623) (lf 109964250038344) (lf 9002902928456405270596) (lf 26941189316623)) (node (lf 48933703852101) (lf 8855256906177794457646) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925283) (lf 747687700647411739) (lf 1925283) (lf 1925283))) (node (node (lf 30238650343447) (lf 3342681) (lf 9076770944255903072278) (lf 30238650343447)) (node (lf 93089501971846011145191444) (lf 7084360455804573614104) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130856783528134) (lf 8855337975369133785142) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040943787) (lf 891820488761327684) (lf 16040943787) (lf 16040943787))) (node (node (lf 237595) (lf 864774695835664408) (lf 134156257230956) (lf 237595)) (node (lf 106115288719513) (lf 7379508363183486566428) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164807) (lf 8855446079352376918102) (lf 135804116164807) (lf 135804116164807)) (node (lf 132506990739632) (lf 90169080578056) (lf 132506990739632) (lf 132506990739632)))) (node (node (node (lf 7305658333200028598407) (lf 3211529) (lf 8707601870102859120652) (lf 7305658333200028598407)) (node (lf 3825606665) (lf 864790088998453300) (lf 8560118009296671146032) (lf 3825606665)) (node (lf 614467) (lf 1008893186406088734) (lf 614467) (lf 614467)) (node (lf 15101304989) (lf 85222083919892) (lf 15101304989) (lf 15101304989))) (node (node (lf 11879440521) (lf 3391803) (lf 91269531746326) (lf 11879440521)) (node (lf 131403384938639) (lf 1008922875703066708) (lf 8707908146763358076998) (lf 131403384938639)) (node (lf 128107668906181) (lf 8265096203806836424750) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 828753601303609382) (lf 16443580645) (lf 16443580645))) (node (node (lf 118209782161559) (lf 3178857) (lf 96768163708966) (lf 118209782161559)) (node (lf 9002857885867424759956) (lf 7896071238244798824472) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 7822320312737077985344) (lf 5839167571) (lf 5839167571)) (node (lf 132507057627309) (lf 138001997496390) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 990895282651873428) (lf 83571339976728) (lf 9076590807967389319204) (lf 990895282651873428)) (node (lf 1564861) (lf 7896107269240841109532) (lf 1564861) (lf 1564861)) (node (lf 53332287332425) (lf 1130500272620437512) (lf 53332287332425) (lf 53332287332425)) (node (lf 134706483601589) (lf 7969732104954111623176) (lf 134706483601589) (lf 134706483601589)))))) (node (node (node (node (node (lf 90117) (lf 1103514964915290292) (lf 6789149491433807593480) (lf 90117)) (node (lf 10551816850382935736334) (lf 810737553593761820) (lf 8707691955289546227748) (lf 10551816850382935736334)) (node (lf 1564851) (lf 8855355975473992138780) (lf 1564851) (lf 1564851)) (node (lf 12691760790363645214744) (lf 891797947497889800) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 10268778631) (lf 3244301) (lf 8707745985290935238668) (lf 10268778631)) (node (lf 10920940896786848202788) (lf 1008905279020490804) (lf 882802289357127728) (lf 10920940896786848202788)) (node (lf 1728707) (lf 8855220876281263800364) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 1098963531162615828) (lf 1826911) (lf 1826911))) (node (node (lf 11812323468) (lf 3350935) (lf 10066984982) (lf 11812323468)) (node (lf 8781505959783715618958) (lf 116561319805012) (lf 1098997064119550032) (lf 8781505959783715618958)) (node (lf 972888033719779464) (lf 963865986225324078) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906676901) (lf 1130512369261789222) (lf 15906676901) (lf 15906676901))) (node (node (lf 118208171532423) (lf 3244397) (lf 129753513033766) (lf 118208171532423)) (node (lf 31339772796967) (lf 7896107267041817853976) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 7822338327135587500096) (lf 14430134419) (lf 14430134419)) (node (lf 1080994218401956012) (lf 1130533262130511942) (lf 1080994218401956012) (lf 1080994218401956012)))) (node (node (node (lf 1335443) (lf 16577896665) (lf 9076590792574226530312) (lf 1335443)) (node (lf 1368227) (lf 107212853723164) (lf 8707836070477622345764) (lf 1368227)) (node (lf 4094074925) (lf 8855211861385427648542) (lf 4094074925) (lf 4094074925)) (node (lf 119311307448473) (lf 698139315498287116) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 24740957888523) (lf 3391773) (lf 8560117990604973473806) (lf 24740957888523)) (node (lf 90671650296583557193433100) (lf 100064014393398) (lf 8781695110963702595632) (lf 90671650296583557193433100)) (node (lf 8412634141899923931268) (lf 8855301941074556616748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 11007123492) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46732801187861) (lf 3293511) (lf 6789149499130388987926) (lf 46732801187861)) (node (lf 12953460909) (lf 131954482593904) (lf 12953460909) (lf 12953460909)) (node (lf 44535388921869) (lf 7896107282434980642868) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577798375) (lf 1130504673351368752) (lf 16577798375) (lf 16577798375))) (node (node (lf 31337759285257) (lf 3342711) (lf 129754720993336) (lf 31337759285257)) (node (lf 101717107859607) (lf 1080947481909264408) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 8265060189303468556360) (lf 117112149942421) (lf 117112149942421)) (node (lf 1080995317913796782) (lf 1130534363923857512) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 13221568645) (lf 958573) (lf 8560181037701221892104) (lf 13221568645)) (node (lf 1368103) (lf 89620801896478) (lf 9076590809066900946982) (lf 1368103)) (node (lf 4362592287) (lf 7822239229252087496734) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 1130531059214909452) (lf 1810643) (lf 1810643))) (node (node (lf 13758734477) (lf 3424553) (lf 135249863294996) (lf 13758734477)) (node (lf 130303739076749) (lf 105561572532288) (lf 1062950674377605176) (lf 130303739076749)) (node (lf 1646665) (lf 8855401020266358947884) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 16846094424) (lf 1892581) (lf 1892581))) (node (node (lf 117110136348821) (lf 3473749) (lf 8560117995003019984918) (lf 117110136348821)) (node (lf 8929043885775664726162) (lf 7895981166252251250712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062970472097464516) (lf 1080962875072053300) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175145189) (lf 1130537658700693552) (lf 16175145189) (lf 16175145189))) (node (node (lf 101715094446217) (lf 3506559) (lf 15570108496) (lf 101715094446217)) (node (lf 4362543159) (lf 7895981168451274506268) (lf 4362543159) (lf 4362543159)) (node (lf 65426780905495) (lf 8855401037858544992332) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584161873) (lf 8559955857719852957704) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 6789077436038792790028) (lf 4765048839)) (node (lf 3288653833) (lf 94568939765804) (lf 8560262118987189125158) (lf 3288653833)) (node (lf 4362543153) (lf 7896125284738862252062) (lf 4362543153) (lf 4362543153)) (node (lf 6510321741) (lf 1130533258372415502) (lf 6510321741) (lf 6510321741))) (node (node (lf 1171591) (lf 3473717) (lf 8707691946493453205524) (lf 1171591)) (node (lf 91276186993368266130636814) (lf 1008918477656555596) (lf 8560262135479863541828) (lf 91276186993368266130636814)) (node (lf 57729259970569) (lf 8265006131814288850990) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 828752501791981604) (lf 7315726437) (lf 7315726437))) (node (node (lf 47832447049751) (lf 3539291) (lf 96768029491236) (lf 47832447049751)) (node (lf 99517816152213) (lf 810731504266543128) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978770662473870) (lf 918834387998048310) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584194637) (lf 1130522266879852612) (lf 7584194637) (lf 7584194637))) (node (node (lf 1269899) (lf 918841536568459288) (lf 6789149506826970382372) (lf 1269899)) (node (lf 12416622745) (lf 7527091322972686172188) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 1130480481410842632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 108860778528776) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1106053) (lf 69826975031351) (lf 8560036922513145774088) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 864776894858919964) (lf 7305793448880598712356) (lf 86441664369572064459407374)) (node (lf 1466539) (lf 8855392004271011168284) (lf 1466539) (lf 1466539)) (node (lf 119311441764553) (lf 972862740790706184) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 13490004101) (lf 3244303) (lf 90169483231246) (lf 13490004101)) (node (lf 3154485291) (lf 98964502765620) (lf 891809488611885104) (lf 3154485291)) (node (lf 97926090784102505085681668) (lf 7822230229749414133804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523604055) (lf 747682760361295894) (lf 8523604055) (lf 8523604055))) (node (node (lf 1543675923) (lf 3473729) (lf 134150485868566) (lf 1543675923)) (node (lf 35737416622125) (lf 117658683949142) (lf 8707908156658962727000) (lf 35737416622125)) (node (lf 1044953874296242312) (lf 7084369478396991160372) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9003074085041038983332) (lf 1130522264866586662) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 107763951239216) (lf 7895918115861830975622)) (node (lf 65424767508519) (lf 8265060162915189489688) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610181) (lf 918839885556187200) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574767) (lf 138003205521488) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 872488965) (lf 16443580633) (lf 7969822176946659196936) (lf 872488965)) (node (lf 3557138469) (lf 810734798842003486) (lf 8781695104366632828964) (lf 3557138469)) (node (lf 499757) (lf 7527055295275178770462) (lf 499757) (lf 499757)) (node (lf 14564270233) (lf 738675560435449868) (lf 14564270233) (lf 14564270233))) (node (node (lf 9887797112474035109892) (lf 3522845) (lf 8559964871516177481748) (lf 9887797112474035109892)) (node (lf 90673421238057828838834188) (lf 918839888039215168) (lf 882806687403638840) (lf 90673421238057828838834188)) (node (lf 12027736550504451858498) (lf 8265042159511796252716) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15101313244) (lf 12349300792) (lf 15101313244) (lf 15101313244))) (node (node (lf 117108257235091) (lf 3375437) (lf 8560036930209727168534) (lf 117108257235091)) (node (lf 1466419) (lf 7895909108658213191704) (lf 1466419) (lf 1466419)) (node (lf 59928820162629) (lf 7822338320538517733428) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 1130512369932877872) (lf 16040911047) (lf 16040911047))) (node (node (lf 10330428896601853558792) (lf 3375485) (lf 118760409858116) (lf 10330428896601853558792)) (node (lf 105015642742935) (lf 6715326497336932417564) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 8265096218100487585864) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946257) (lf 1130537662727225452) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 11074183301) (lf 14093884494345342271550) (lf 1044909887320621064) (lf 11074183301)) (node (lf 100617059360903) (lf 819749701120606252) (lf 8560118003799113007142) (lf 100617059360903)) (node (lf 8523341879) (lf 7379562407478526738462) (lf 8523341879) (lf 8523341879)) (node (lf 1827027) (lf 1130537656284774412) (lf 1827027) (lf 1827027))) (node (node (lf 7527046286980775231620) (lf 3440941) (lf 8707601874500905631764) (lf 7527046286980775231620)) (node (lf 8707709976289488486540) (lf 954873077803057219) (lf 9002983986652628320312) (lf 8707709976289488486540)) (node (lf 40136939708425) (lf 1080958477025542188) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876131) (lf 16846258284) (lf 1876131) (lf 1876131))) (node (node (lf 7822230220957885309074) (lf 3408215) (lf 8560172038198548529174) (lf 7822230220957885309074)) (node (lf 64325255864371) (lf 7084333434206809341976) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854107422429315212) (lf 7896071254737473241142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080992019110461640) (lf 1130512370469748792) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 828746454143238280) (lf 711652308504789016) (lf 16509747280) (lf 828746454143238280)) (node (lf 35737953542169) (lf 6641611578635998052380) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215052822) (lf 1080976069211586636) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192107185) (lf 6493929528659879837704) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 9395896332) (lf 13355786375)) (node (lf 7046750217) (lf 1008901984982138926) (lf 9003056034351061729318) (lf 7046750217)) (node (lf 869299194305118384) (lf 7896161313535881281566) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 761941) (lf 738675560972320788) (lf 761941) (lf 761941))) (node (node (lf 10671480971) (lf 3408183) (lf 8560172037099036901396) (lf 10671480971)) (node (lf 105015240155303) (lf 1080976073842098252) (lf 9003083072441500418116) (lf 105015240155303)) (node (lf 57730333745161) (lf 8855337970971087274030) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852630117) (lf 1044925283906158628) (lf 7852630117) (lf 7852630117))) (node (node (lf 100615582834835) (lf 3440993) (lf 11006509092) (lf 100615582834835)) (node (lf 134702591025317) (lf 7896026202248525037592) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192777) (lf 8265105215404137693238) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315497005) (lf 1130533261996294212) (lf 7315497005) (lf 7315497005))) (node (node (lf 10478164998020038606868) (lf 963853888912908312) (lf 8707610890496253411364) (lf 10478164998020038606868)) (node (lf 499755) (lf 7379562406379015110684) (lf 499755) (lf 499755)) (node (lf 1777753) (lf 698140414741495816) (lf 1777753) (lf 1777753)) (node (lf 7852679253) (lf 129751499767816) (lf 7852679253) (lf 7852679253))))) (node (node (node (node (lf 1597573) (lf 16577880279) (lf 7231916385199915925512) (lf 1597573)) (node (lf 999903581552459926) (lf 954848888547205148) (lf 8781532974780047196196) (lf 999903581552459926)) (node (lf 2056363) (lf 963856090620674076) (lf 2056363) (lf 2056363)) (node (lf 123709622509721) (lf 1130533257969762312) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1138699) (lf 3162391) (lf 6789140487533087719438) (lf 1138699)) (node (lf 11745452171) (lf 954863187500105782) (lf 1044931877553176624) (lf 11745452171)) (node (lf 117111747322053) (lf 8264961094718503436332) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 1130511268676403222) (lf 1843423) (lf 1843423))) (node (node (lf 12013723795) (lf 3227973) (lf 7231862349700968775702) (lf 12013723795)) (node (lf 4362477613) (lf 1080987066810892384) (lf 4362477613) (lf 4362477613)) (node (lf 1679563) (lf 819754096684089396) (lf 1679563) (lf 1679563)) (node (lf 7047274567) (lf 1062940781927301158) (lf 7047274567) (lf 7047274567))) (node (node (lf 7896026205551422750854) (lf 3195253) (lf 127555160834096) (lf 7896026205551422750854)) (node (lf 93694038668630720082395158) (lf 8265096191712208519192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632900) (lf 954868682575216704) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503584176538450182190) (lf 138004682096720) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 1409392645) (lf 135256306680024) (lf 7305793433487435923464) (lf 1409392645)) (node (lf 99517413499013) (lf 900806791724818462) (lf 9003074047650059616292) (lf 99517413499013)) (node (lf 12953559197) (lf 783713205037154334) (lf 12953559197) (lf 12953559197)) (node (lf 761931) (lf 1130500272888872972) (lf 761931) (lf 761931))) (node (node (lf 13758472331) (lf 3473695) (lf 101165002326036) (lf 13758472331)) (node (lf 130303739125925) (lf 954870336271843392) (lf 9002893914660080746552) (lf 130303739125925)) (node (lf 14430052551) (lf 8265060173910305767468) (lf 14430052551) (lf 14430052551)) (node (lf 942181) (lf 16845930564) (lf 942181) (lf 942181))) (node (node (lf 86321931657349) (lf 3490125) (lf 6789194535126662774806) (lf 86321931657349)) (node (lf 7717969971) (lf 7084261376612771282968) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114947140) (lf 8265096207105371308084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 1130522265537675312) (lf 15503777959) (lf 15503777959))) (node (node (lf 10330573028832560988168) (lf 3473789) (lf 135253084520516) (lf 10330573028832560988168)) (node (lf 9076653869361651925142) (lf 7895918118056491204636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 8855401035659521736776) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913457) (lf 8559928836122088685576) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1543577607) (lf 8523751489) (lf 8707836055084459556872) (lf 1543577607)) (node (lf 1035923583015338118) (lf 918841537910636588) (lf 9076626837863919976486) (lf 1035923583015338118)) (node (lf 12953575607) (lf 8265006123018195828766) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 738675560569667598) (lf 1728715) (lf 1728715))) (node (node (lf 1215988393071165446) (lf 3408175) (lf 8560036929110215540756) (lf 1215988393071165446)) (node (lf 26941189349415) (lf 1080973874818842696) (lf 7969885260326791331908) (lf 26941189349415)) (node (lf 57730333745223) (lf 7084369475098456277038) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892515) (lf 16846323828) (lf 1892515) (lf 1892515))) (node (node (lf 1237015) (lf 3211609) (lf 1044917583902015510) (lf 1237015)) (node (lf 64325255864357) (lf 8855220865286147522584) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040845511) (lf 7822320307239519846454) (lf 16040845511) (lf 16040845511)) (node (lf 16040960235) (lf 1130531062167699512) (lf 16040960235) (lf 16040960235))) (node (node (lf 972878684850667656) (lf 819744752580083736) (lf 130857453863016) (lf 972878684850667656)) (node (lf 106115288719541) (lf 8264925057125391384604) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881991) (lf 8855446078252865290324) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587504) (lf 7969669054559328321544) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 7231862344203410636812) (lf 11208417415)) (node (lf 3825508361) (lf 819754099167117364) (lf 7305739412282139934768) (lf 3825508361)) (node (lf 106115490054320) (lf 8265105202209998159902) (lf 106115490054320) (lf 106115490054320)) (node (lf 761885) (lf 1130500273425743892) (lf 761885) (lf 761885))) (node (node (lf 11745353871) (lf 3522871) (lf 1044916484390387732) (lf 11745353871)) (node (lf 131403384971431) (lf 963886874261880867) (lf 1098987168514834502) (lf 131403384971431)) (node (lf 128107668906183) (lf 8265060175009817395246) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564517) (lf 1107975678689460260) (lf 7852564517) (lf 7852564517))) (node (node (lf 118208171548823) (lf 3228003) (lf 130852890460196) (lf 118208171548823)) (node (lf 134702322458773) (lf 7379562404179991855128) (lf 134702322458773) (lf 134702322458773)) (node (lf 1513271053890756680) (lf 1008906380545622070) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 130307900154029) (lf 1107993270875504708) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 121506572181645) (lf 1080953530968047640) (lf 8560081973902582349860) (lf 121506572181645)) (node (lf 417835) (lf 8265006121918684200988) (lf 417835) (lf 417835)) (node (lf 53332287348809) (lf 747682759421771784) (lf 53332287348809) (lf 53332287348809)) (node (lf 13724904574675183108148) (lf 6493992579054663139336) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1597575) (lf 16577650871) (lf 8560081958509419560968) (lf 1597575)) (node (lf 319523) (lf 1008913529384468508) (lf 8560181053094384680996) (lf 319523)) (node (lf 4362575925) (lf 7084324430306089467934) (lf 4362575925) (lf 4362575925)) (node (lf 123709622493385) (lf 1130537656016338952) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 13624254603) (lf 3408153) (lf 8707601871202370748430) (lf 13624254603)) (node (lf 26941055082509) (lf 1008906383028650038) (lf 8707836077074692112432) (lf 26941055082509)) (node (lf 125908377247941) (lf 7527136367765052981292) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826975) (lf 1071941933532561430) (lf 1826975) (lf 1826975))) (node (node (lf 46731190509587) (lf 3162439) (lf 8707601875600417259542) (lf 46731190509587)) (node (lf 132503030849709) (lf 123153758814275) (lf 132503030849709) (lf 132503030849709)) (node (lf 1663115) (lf 8265006135112823734324) (lf 1663115) (lf 1663115)) (node (lf 7986798663) (lf 1130537658029604902) (lf 7986798663) (lf 7986798663))) (node (node (lf 48929945346069) (lf 3211639) (lf 108863999754296) (lf 48929945346069)) (node (lf 93696104730989123407757334) (lf 8855401009271242670104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 8855446067257749012544) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192058031) (lf 1130534362850115672) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 4630814725) (lf 135255501242552) (lf 8707745983091911983112) (lf 4630814725)) (node (lf 1026919682631049378) (lf 963857187447529502) (lf 792724799251415078) (lf 1026919682631049378)) (node (lf 864795044384964764) (lf 8855247890182446678046) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 679963) (lf 85221547048972) (lf 679963) (lf 679963))) (node (node (lf 11610988677) (lf 3326245) (lf 118757188632596) (lf 11610988677)) (node (lf 130304007577765) (lf 1008911876090257472) (lf 8707755016679445807160) (lf 130304007577765)) (node (lf 118210990497927) (lf 8265096202707324796972) (lf 118210990497927) (lf 118210990497927)) (node (lf 942187) (lf 1269840) (lf 942187) (lf 942187))) (node (node (lf 117108257235077) (lf 3260753) (lf 9002803823975835500566) (lf 117108257235077)) (node (lf 16308936883) (lf 7084324427007554584600) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 8855401024664405458996) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282160193960349040712) (lf 1130533260654116912) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 119307280507029) (lf 3383707) (lf 129755660517446) (lf 119307280507029)) (node (lf 1515577) (lf 6715389547731715719196) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1080973870188331080) (lf 1761367) (lf 1761367)) (node (lf 62129722695729) (lf 6493920521460625080328) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 2617368583) (lf 794689) (lf 8781713103371979554824) (lf 2617368583)) (node (lf 3825524773) (lf 1008900880973979692) (lf 9002893904764476096550) (lf 3825524773)) (node (lf 12819292319) (lf 7896107270340352737310) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 1130511268139532302) (lf 1663131) (lf 1663131))) (node (node (lf 11745222795) (lf 3277107) (lf 9076590799171296296980) (lf 11745222795)) (node (lf 61026184060967) (lf 954875282128011340) (lf 972885277557784644) (lf 61026184060967)) (node (lf 57729796874309) (lf 819750798149206062) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 747687708499165220) (lf 1990851) (lf 1990851))) (node (node (lf 47830836387863) (lf 3359067) (lf 8707908120375079010326) (lf 47830836387863)) (node (lf 93091568025198314593337380) (lf 7379508360984463310872) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122059348295822) (lf 900819989488533558) (lf 122059348295822) (lf 122059348295822)) (node (lf 9224444023324234301610) (lf 1130512371275055172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 253979) (lf 878307490654584856) (lf 135255768875116) (lf 253979)) (node (lf 12953526455) (lf 7896017197248293535772) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068487) (lf 1008923972731666518) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913395) (lf 91268592222216) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1122313) (lf 3227913) (lf 9076536751577721241612) (lf 1122313)) (node (lf 7046897713) (lf 900818892459933748) (lf 8707691961886615994416) (lf 7046897713)) (node (lf 680003) (lf 1080950780444147742) (lf 680003) (lf 680003)) (node (lf 14832804045) (lf 972862741596012564) (lf 14832804045) (lf 14832804045))) (node (node (lf 11879424137) (lf 3440955) (lf 96767089967126) (lf 11879424137)) (node (lf 7010555477762724118670) (lf 1008922871206674499) (lf 9003074066341757288518) (lf 7010555477762724118670)) (node (lf 119310502109321) (lf 8855392014166615818286) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 1130504672680280102) (lf 15638241477) (lf 15638241477))) (node (node (lf 100615985488019) (lf 3211625) (lf 101166210285606) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 8265006119719660945432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 7896107289032050409536) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 972886381565771846) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 990895282651873420) (lf 107212585287704) (lf 7231952429390097743908) (lf 990895282651873420)) (node (lf 1548467) (lf 8265042150715703230492) (lf 1548467) (lf 1548467)) (node (lf 53332287332377) (lf 828747552714588168) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443547861) (lf 8560027915313891016712) (lf 16443547861) (lf 16443547861)))))) (node (node (node (node (node (lf 286725) (lf 2023543) (lf 7231871349203642138632) (lf 286725)) (node (lf 10551960965571011592206) (lf 819744752848519196) (lf 8781478931584518651940) (lf 10551960965571011592206)) (node (lf 1564843) (lf 918820094346887196) (lf 1564843) (lf 1564843)) (node (lf 12691792317210438467608) (lf 1130512367248523272) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 13490004103) (lf 3293453) (lf 6124994650483552600078) (lf 13490004103)) (node (lf 10920940896786848202760) (lf 1008913530995081268) (lf 7969876242132420296752) (lf 10920940896786848202760)) (node (lf 1613893) (lf 783720901618548780) (lf 1613893) (lf 1613893)) (node (lf 6510338135) (lf 1107970730417373204) (lf 6510338135) (lf 6510338135))) (node (node (lf 11812323464) (lf 3375425) (lf 118757322850326) (lf 11812323464)) (node (lf 8781505959233624260750) (lf 1008923970718318659) (lf 1062977062656868432) (lf 8781505959233624260750)) (node (lf 1044945627757707400) (lf 8855446057362144362542) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547845) (lf 91269867634726) (lf 16443547845) (lf 16443547845))) (node (node (lf 118209782210711) (lf 3309933) (lf 134151559610406) (lf 118209782210711)) (node (lf 31339772796951) (lf 8265042148516679974936) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309182611) (lf 7896125303430559924288) (lf 16309182611) (lf 16309182611)) (node (lf 1067481769849749676) (lf 1130534361642156102) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1597587) (lf 16577798361) (lf 7231952413996934955016) (lf 1597587)) (node (lf 1400995) (lf 774708756708950046) (lf 9002983975657512042532) (lf 1400995)) (node (lf 4094074909) (lf 774706005782396958) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 1130484879725854732) (lf 14564368537) (lf 14564368537))) (node (node (lf 24740957888517) (lf 3440925) (lf 972855590743834638) (lf 24740957888517)) (node (lf 90673421238059478307651620) (lf 107214598553654) (lf 9003056039848619868208) (lf 90673421238059478307651620)) (node (lf 8412670170696942895236) (lf 864785694911365164) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709958095064) (lf 11141341222) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 83418980840614172431630340) (lf 3342663) (lf 7305658333195195957270) (lf 83418980840614172431630340)) (node (lf 132504104607917) (lf 6346382606463792283672) (lf 132504104607917) (lf 132504104607917)) (node (lf 59928551710789) (lf 8265042163909842763828) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 882802294390292528) (lf 15638257863) (lf 15638257863))) (node (node (lf 48929945329673) (lf 3449251) (lf 135252279214136) (lf 48929945329673)) (node (lf 135802102669479) (lf 6346391615862070296604) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 8855355999663247949896) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 1130537662458789992) (lf 1974385) (lf 1974385)))) (node (node (node (lf 10000375941) (lf 893021) (lf 8707754990291166740488) (lf 10000375941)) (node (lf 3691372583) (lf 86869874860062) (lf 7231952430489609371686) (lf 3691372583)) (node (lf 8523358271) (lf 8264961087021922041886) (lf 8523358271) (lf 8523358271)) (node (lf 1810635) (lf 1062934733606715404) (lf 1810635) (lf 1810635))) (node (node (lf 95118293049477) (lf 3457321) (lf 6493992585651732906004) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 107215269642304) (lf 1098979471933440056) (lf 6936768500368374268044)) (node (lf 44535120453701) (lf 963864886713696300) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925349) (lf 15570526312) (lf 1925349) (lf 1925349))) (node (node (lf 117110136283269) (lf 3490133) (lf 8707691947592964833302) (lf 117110136283269)) (node (lf 1482805) (lf 8264916047727113371672) (lf 1482805) (lf 1482805)) (node (lf 990904631520952460) (lf 7379562420672666271798) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132506789388489) (lf 1107982275759226928) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 119307280490633) (lf 3539327) (lf 15838576720) (lf 119307280490633)) (node (lf 35737953558553) (lf 8264916049926136627228) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038939215151174) (lf 963882478899740748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129454063665) (lf 8707529810309797806088) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 9597689991) (lf 3227907) (lf 90169349013516) (lf 9597689991)) (node (lf 7046832167) (lf 94566456254508) (lf 8707836071577133973542) (lf 7046832167)) (node (lf 11806208975238779568176) (lf 8265060166213724373022) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 794717) (lf 1098963530759962638) (lf 794717) (lf 794717))) (node (node (lf 11745353871) (lf 3506485) (lf 9002839851673342902292) (lf 11745353871)) (node (lf 91277957943850287122169894) (lf 1008918473160097859) (lf 8707836088069808390212) (lf 91277957943850287122169894)) (node (lf 57730333810761) (lf 864786794422992942) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852597349) (lf 882795697320525860) (lf 7852597349) (lf 7852597349))) (node (node (lf 84023517546404981246148614) (lf 3318163) (lf 101166076067876) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 7084369463003828371480) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395977) (lf 7896161326730020814902) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194605) (lf 1044942876092203076) (lf 7584194605) (lf 7584194605))) (node (node (lf 1286173) (lf 954852741401444376) (lf 7231871364596804927524) (lf 1286173)) (node (lf 12953526425) (lf 7896026204447548293148) (lf 12953526425) (lf 12953526425)) (node (lf 9076770979996205891734) (lf 698136016694919176) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16309182643) (lf 9127460872) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1138821) (lf 13798732086116386390102) (lf 8707610875103090622472) (lf 1138821)) (node (lf 105014031999119) (lf 878307490923020316) (lf 7969876235535350530084) (lf 105014031999119)) (node (lf 1466523) (lf 954848891365916700) (lf 1466523) (lf 1466523)) (node (lf 14564384981) (lf 1130522262853320712) (lf 14564384981) (lf 14564384981))) (node (node (lf 110511187370117) (lf 3178773) (lf 135249460641806) (lf 110511187370117)) (node (lf 11745468587) (lf 107214464335924) (lf 7969885249331675054128) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 8264952087519248678956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376054815) (lf 792718756635082774) (lf 6376054815) (lf 6376054815))) (node (node (lf 3422724115) (lf 3547567) (lf 135249997512726) (lf 3422724115)) (node (lf 62125695688749) (lf 117656200593475) (lf 8781713156148537688168) (lf 62125695688749)) (node (lf 1663051) (lf 7379517383576880857140) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1044926383417786406) (lf 1892455) (lf 1892455))) (node (node (lf 7896026205551489900690) (lf 3482023) (lf 108863462883376) (lf 7896026205551489900690)) (node (lf 65424767508503) (lf 8855355973274968883224) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972254741) (lf 7896161332227578953792) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438324271) (lf 127553751547984) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1409359877) (lf 16443580601) (lf 8560117987306438590472) (lf 1409359877)) (node (lf 3020201989) (lf 819741998096760862) (lf 9003056033251550101540) (lf 3020201989)) (node (lf 499741) (lf 7822203200455068467230) (lf 499741) (lf 499741)) (node (lf 8265118743802991411352) (lf 747682759690207244) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 9887797121270128132100) (lf 3359007) (lf 90169885884436) (lf 9887797121270128132100)) (node (lf 90673421238059478307602444) (lf 918839882200670272) (lf 7969876246530466807864) (lf 90673421238059478307602444)) (node (lf 12027664485213765386246) (lf 8855337969871575646252) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101313240) (lf 16845832248) (lf 15101313240) (lf 15101313240))) (node (node (lf 99516339626131) (lf 3391821) (lf 8707610882799672016918) (lf 99516339626131)) (node (lf 3691421747) (lf 8264843990133075312664) (lf 3691421747) (lf 3691421747)) (node (lf 44535388872717) (lf 8855355988668131672116) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 96767425773616) (lf 16040911015) (lf 16040911015))) (node (node (lf 10330573011789929414664) (lf 3391869) (lf 127556503011396) (lf 10330573011789929414664)) (node (lf 135801968320663) (lf 7084261378811794538524) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 8855392028460266979400) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946225) (lf 6493884492663606050824) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 13221666949) (lf 1040497) (lf 1062924286098538504) (lf 13221666949)) (node (lf 127005875364007) (lf 864785697394393132) (lf 8707691956389057855526) (lf 127005875364007)) (node (lf 4228243487) (lf 7527136360068471586846) (lf 4228243487) (lf 4228243487)) (node (lf 1827019) (lf 1107970729880502284) (lf 1827019) (lf 1827019))) (node (node (lf 1171471) (lf 3457325) (lf 9002749779680795328532) (lf 1171471)) (node (lf 8707709974640019669132) (lf 963880277192015939) (lf 8707908139066776682552) (lf 8707709974640019669132)) (node (lf 48933703852103) (lf 8264952088618760306734) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925351) (lf 15973179502) (lf 1925351) (lf 1925351))) (node (node (lf 7822230218758660702340) (lf 3424599) (lf 8707745990788493377558) (lf 7822230218758660702340)) (node (lf 64324987412517) (lf 7527055291976643887128) (lf 64324987412517) (lf 64324987412517)) (node (lf 1062970472097415308) (lf 8265006136212335362102) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1925227) (lf 138001057972280) (lf 1925227) (lf 1925227))) (node (node (lf 972861642219094152) (lf 774708756306296856) (lf 127557845188696) (lf 972861642219094152)) (node (lf 3825639449) (lf 7084333436405832597532) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038389123694614) (lf 8265105231896812109908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192074417) (lf 7231799291609604079624) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 10134610055) (lf 3326211) (lf 129751768203276) (lf 10134610055)) (node (lf 3825606693) (lf 1008901980485607470) (lf 9076843010646034153510) (lf 3825606693)) (node (lf 106115624304824) (lf 8265096195010743402526) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241820701) (lf 747682760227078164) (lf 6241820701) (lf 6241820701))) (node (node (lf 11745222795) (lf 3424567) (lf 9076680871163843870740) (lf 11745222795)) (node (lf 97318524477583) (lf 112161125810252) (lf 972886377069412422) (lf 97318524477583)) (node (lf 119310502125765) (lf 900815591442022446) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693637) (lf 1062939679260966939) (lf 7315693637) (lf 7315693637))) (node (node (lf 118207768879251) (lf 3514795) (lf 118758262374436) (lf 118207768879251)) (node (lf 134702591025301) (lf 8264961083723387158552) (lf 134702591025301) (lf 134702591025301)) (node (lf 1513262256791060552) (lf 8855401025763917086774) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 110016382146554406048989228) (lf 1130534361507938372) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10478164998020038606860) (lf 1008895936929988632) (lf 9002758795676143108132) (lf 10478164998020038606860)) (node (lf 499739) (lf 7527136358968959959068) (lf 499739) (lf 499739)) (node (lf 53332287348821) (lf 10402988040) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564565) (lf 134149546344456) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 1138823) (lf 16577880247) (lf 7305703361494888349704) (lf 1138823)) (node (lf 999903581552459918) (lf 963856087935901724) (lf 9002893903664964468772) (lf 999903581552459918)) (node (lf 2056347) (lf 8855446047466539712540) (lf 2056347) (lf 2056347)) (node (lf 14564384969) (lf 1071941932593037320) (lf 14564384969) (lf 14564384969))) (node (node (lf 1006739467) (lf 3277079) (lf 7231862345302922264590) (lf 1006739467)) (node (lf 15772016811) (lf 954863182198366262) (lf 1062946276331094064) (lf 15772016811)) (node (lf 125907840344261) (lf 8855256905078282829868) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321375) (lf 891797948437413910) (lf 15101321375) (lf 15101321375))) (node (node (lf 14161207443) (lf 3260741) (lf 7305649325995941199894) (lf 14161207443)) (node (lf 7583834161) (lf 1080987063388209219) (lf 7583834161) (lf 7583834161)) (node (lf 15772262603) (lf 7379562419573154644020) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 1130533259983028262) (lf 7047274535) (lf 7047274535))) (node (node (lf 1253401) (lf 3228021) (lf 129754184122416) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 8855392002071987912728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762089264516544363790356) (lf 8265105220901695832128) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194347) (lf 138005219033168) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 2483134469) (lf 135256306679992) (lf 882780299124572168) (lf 2483134469)) (node (lf 125906229502117) (lf 900806791725080606) (lf 6789194543922755797030) (lf 125906229502117)) (node (lf 12685058221) (lf 7379508364282998194206) (lf 12685058221) (lf 12685058221)) (node (lf 761883) (lf 882790748511567884) (lf 761883) (lf 761883))) (node (node (lf 95118293049483) (lf 3490079) (lf 107762072190996) (lf 95118293049483)) (node (lf 130303739125901) (lf 963875879145463872) (lf 9076680890955053170744) (lf 130303739125901)) (node (lf 15503794375) (lf 8855355984270085161004) (lf 15503794375) (lf 15503794375)) (node (lf 827427) (lf 13288128539) (lf 827427) (lf 827427))) (node (node (lf 99516339658901) (lf 3178833) (lf 7969786155846221561878) (lf 99516339658901)) (node (lf 92487031301390908245950482) (lf 7379409281792660979736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114947084) (lf 8855392017465150701620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 1044931880975925296) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10330573028832560971784) (lf 3506557) (lf 13288210502) (lf 10330573028832560971784)) (node (lf 9076626847213796245654) (lf 8264852999531353325596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 963880279876485192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584211025) (lf 81372987424776) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 2617319431) (lf 8523620417) (lf 9002983960264349253640) (lf 2617319431)) (node (lf 1035927981061849222) (lf 954857689941966892) (lf 7969876236634862157862) (lf 1035927981061849222)) (node (lf 12953575599) (lf 8855301933377975222302) (lf 12953575599) (lf 12953575599)) (node (lf 2056403) (lf 1130494775464869902) (lf 2056403) (lf 2056403))) (node (node (lf 1215997189164187654) (lf 3440943) (lf 6789194534027151147028) (lf 1215997189164187654)) (node (lf 26941189349391) (lf 109962102554696) (lf 8560181070686570725444) (lf 26941189349391)) (node (lf 48933166964745) (lf 7896026214343152943150) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990891) (lf 16510050422) (lf 1990891) (lf 1990891))) (node (node (lf 17044108140563) (lf 3277145) (lf 8707836062781040951318) (lf 17044108140563)) (node (lf 64325255864341) (lf 783709906502271000) (lf 64325255864341) (lf 64325255864341)) (node (lf 14966907023) (lf 7896107283534492270646) (lf 14966907023) (lf 14966907023)) (node (lf 15906726091) (lf 1130533261190987832) (lf 15906726091) (lf 15906726091))) (node (node (lf 972878684850651272) (lf 819738699561877528) (lf 134155988795496) (lf 972878684850651272)) (node (lf 101717107974297) (lf 783712105525526556) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415303) (lf 1008922873220038740) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507124990128) (lf 8559964864919107715080) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 7969732107153134878732) (lf 13355901063)) (node (lf 7046897701) (lf 819754092724666420) (lf 828759093828583472) (lf 7046897701)) (node (lf 565315) (lf 963857190132301854) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 828747553519894548) (lf 15101305045) (lf 15101305045))) (node (node (lf 9597722761) (lf 3178809) (lf 8707908119275567382548) (lf 9597722761)) (node (lf 105015105872015) (lf 963886874261880899) (lf 8560262136579375169606) (lf 105015105872015)) (node (lf 119310502125705) (lf 8855355985369596788782) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 792724804284579878) (lf 6778560549) (lf 6778560549))) (node (node (lf 100615582834823) (lf 3260771) (lf 134151425392676) (lf 100615582834823)) (node (lf 6936804533563976614036) (lf 7527136356769936703512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716473473078755400) (lf 1080963974583681078) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057823949) (lf 1130538759554515012) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 846763051944411276) (lf 1080971123154092056) (lf 8707655926492527198244) (lf 846763051944411276)) (node (lf 417819) (lf 864776898818342940) (lf 417819) (lf 417819)) (node (lf 53332287348761) (lf 1130494775062216712) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443662549) (lf 6789140484234552836104) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1204363) (lf 135805995245751) (lf 8707655911099364409352) (lf 1204363)) (node (lf 352291) (lf 1080971123422527516) (lf 8707755005684329529380) (lf 352291)) (node (lf 4362575917) (lf 7822194193255813709854) (lf 4362575917) (lf 4362575917)) (node (lf 15101272277) (lf 1107970729612066824) (lf 15101272277) (lf 15101272277))) (node (node (lf 13624270987) (lf 3424537) (lf 6494001589552452780046) (lf 13624270987)) (node (lf 59926672416805) (lf 1008906378532118582) (lf 9002983982254581809200) (lf 59926672416805)) (node (lf 117111747289221) (lf 7822284272944942678060) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 1098963531296833558) (lf 1843297) (lf 1843297))) (node (node (lf 29139004497941) (lf 3211591) (lf 8781388851895389683734) (lf 29139004497941)) (node (lf 12953460911) (lf 123158389571680) (lf 12953460911) (lf 12953460911)) (node (lf 1679437) (lf 8855301945472603127860) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 1107976778201088038) (lf 7986798631) (lf 7986798631))) (node (node (lf 31337759301641) (lf 3252619) (lf 12348686392) (lf 31337759301641)) (node (lf 93696104730988573316399126) (lf 963853891597418520) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400518164) (lf 1008911878103760960) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175194287) (lf 1098997066737025112) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 9463472261) (lf 134155989614776) (lf 9002893888271801679880) (lf 9463472261)) (node (lf 1026915284114751620) (lf 963857187447791646) (lf 7969786164642314584102) (lf 1026915284114751620)) (node (lf 1564735) (lf 810734802801426462) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 972862741059141644) (lf 614427) (lf 614427))) (node (node (lf 13758472325) (lf 3227943) (lf 127553281785876) (lf 13758472325)) (node (lf 130304007577741) (lf 1008913531800387648) (lf 9002902921859335503928) (lf 130304007577741)) (node (lf 15503909063) (lf 8855392013067104190508) (lf 15503909063) (lf 15503909063)) (node (lf 876611) (lf 2056272) (lf 876611) (lf 876611))) (node (node (lf 117110136316053) (lf 3375445) (lf 9076590800270807924758) (lf 117110136316053)) (node (lf 12282388627) (lf 7379472332187444281368) (lf 12282388627) (lf 12282388627)) (node (lf 121509793800333) (lf 963869284760207412) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145191) (lf 1071953478740197424) (lf 16175145191) (lf 16175145191))) (node (node (lf 101715094462601) (lf 3408255) (lf 134153707094086) (lf 101715094462601)) (node (lf 35737953558581) (lf 7084324429206577840156) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254343) (lf 8855392030659290234956) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584194641) (lf 7231790284410349322248) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 4764852231) (lf 3162371) (lf 9003074032256896827400) (lf 4764852231)) (node (lf 2617548809) (lf 1008913530458210348) (lf 972868784883367974) (lf 2617548809)) (node (lf 12819226783) (lf 8265042151815214858270) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956932425629850) (lf 972862741193359374) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1171595) (lf 3375413) (lf 7231952420594004721684) (lf 1171595)) (node (lf 61026184060943) (lf 954875276826345539) (lf 1044942872669454404) (lf 61026184060943)) (node (lf 44535120437257) (lf 7379562416274619760686) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990819) (lf 792723704772952100) (lf 1990819) (lf 1990819))) (node (node (lf 47832447000599) (lf 3391835) (lf 8781695096670051434518) (lf 47832447000599)) (node (lf 93091568025198314593337364) (lf 7822230218754297856024) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130855441318030) (lf 7896125297933001785398) (lf 130855441318030) (lf 130855441318030)) (node (lf 1941613) (lf 107762542051396) (lf 1941613) (lf 1941613))) (node (node (lf 1286299) (lf 900809545872900120) (lf 135255903092846) (lf 1286299)) (node (lf 12416639129) (lf 8264952078723155656732) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 1080981566769725526) (lf 135804116066455) (lf 135804116066455)) (node (lf 13651122103080490516530) (lf 96766150443016) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 1677795335) (lf 3260681) (lf 6494001588452941152268) (lf 1677795335)) (node (lf 7046832137) (lf 918833290969448500) (lf 9002839867066505691184) (lf 7046832137)) (node (lf 1614019) (lf 7527055302971760164908) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 1130522263658627092) (lf 14832803997) (lf 14832803997))) (node (node (lf 96766553849992) (lf 3473723) (lf 101165136543766) (lf 96766553849992)) (node (lf 8781505959783715651750) (lf 1008922877850550356) (lf 1044953867785797712) (lf 8781505959783715651750)) (node (lf 128106595131529) (lf 954858786970566702) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 882796796832153638) (lf 15638241445) (lf 15638241445))) (node (node (lf 118208171532435) (lf 3228009) (lf 11140726822) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 8855301930079440338968) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 8265042170506912530496) (lf 16309199059) (lf 16309199059)) (node (lf 1080994218402152652) (lf 1130522267014070342) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 8117414155484147122316) (lf 734173611149213724) (lf 7305739405685070168100) (lf 8117414155484147122316)) (node (lf 1548459) (lf 8855337961075482624028) (lf 1548459) (lf 1548459)) (node (lf 48933972287513) (lf 1130504670667014152) (lf 48933972287513) (lf 48933972287513)) (node (lf 16443547829) (lf 8707601867903835865096) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 155659) (lf 69826975260759) (lf 747672310303211528) (lf 155659)) (node (lf 10551960982613777399830) (lf 819740898585133084) (lf 9002839860469435924516) (lf 10551960982613777399830)) (node (lf 1564827) (lf 7896161312436369653788) (lf 1564827) (lf 1564827)) (node (lf 12691792317210304249880) (lf 85221278613512) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 110511187370119) (lf 3162383) (lf 6493929531958414721038) (lf 110511187370119)) (node (lf 10920940896786848186376) (lf 1080962877555081268) (lf 8560172052492199690288) (lf 10920940896786848186376)) (node (lf 46734412161093) (lf 7084360466799689891884) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523620447) (lf 10403102742) (lf 8523620447) (lf 8523620447))) (node (node (lf 11812307080) (lf 3408193) (lf 127553416003606) (lf 11812307080)) (node (lf 1450033) (lf 1008923977362178134) (lf 1071984262045827152) (lf 1450033)) (node (lf 8560262138234951729288) (lf 1008901982499110958) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 137999850012710) (lf 16443547813) (lf 16443547813))) (node (node (lf 118209782145159) (lf 3342701) (lf 135251071254566) (lf 118209782145159)) (node (lf 65424767508531) (lf 8855337958876459368472) (lf 65424767508531) (lf 65424767508531)) (node (lf 8929188018558074372242) (lf 8265060184905422045248) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080994217999302828) (lf 1130538759688732742) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 7158066364012550996100) (lf 16577798329) (lf 7305739390291907379208) (lf 7158066364012550996100)) (node (lf 1466531) (lf 774706001822973982) (lf 9076770951952484466724) (lf 1466531)) (node (lf 499765) (lf 6641611579735509680158) (lf 499765) (lf 499765)) (node (lf 15101272265) (lf 698140415009931276) (lf 15101272265) (lf 15101272265))) (node (node (lf 42334217674757) (lf 3473693) (lf 6493929535256949604372) (lf 42334217674757)) (node (lf 90673421184014633310388236) (lf 900825489529700416) (lf 8781713125362212110384) (lf 90673421184014633310388236)) (node (lf 8412670172895966150788) (lf 7822320301741961707564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958095064) (lf 16845684774) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 86321931657363) (lf 3195211) (lf 747680006884605974) (lf 86321931657363)) (node (lf 16174686381) (lf 7084252369413516525592) (lf 16174686381) (lf 16174686381)) (node (lf 42336231399437) (lf 8855337974269622157364) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 1130511270421233712) (lf 15638257831) (lf 15638257831))) (node (node (lf 48932092846101) (lf 3187075) (lf 108864805060676) (lf 48932092846101)) (node (lf 135802102669463) (lf 6420178592157042720796) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 918844283602698312) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946281) (lf 1108013062084804712) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 11074117765) (lf 1711431637323710524) (lf 9002902895471056437256) (lf 11074117765)) (node (lf 6912598055) (lf 107212987940894) (lf 828753596270444582) (lf 6912598055)) (node (lf 4228309039) (lf 8855256897381701435422) (lf 4228309039) (lf 4228309039)) (node (lf 2056413) (lf 1130533258238197772) (lf 2056413) (lf 2056413))) (node (node (lf 112710479093893) (lf 3375405) (lf 6789140490831622602772) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 918844288233209928) (lf 8560262128882793775160) (lf 8707709976289488486564)) (node (lf 48933166964805) (lf 8855446056262632734764) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990885) (lf 16846225512) (lf 1990885) (lf 1990885))) (node (node (lf 6641530511650192507012) (lf 3539285) (lf 9076626829067826954262) (lf 6641530511650192507012)) (node (lf 31339638579237) (lf 8855211858086892765208) (lf 31339638579237) (lf 31339638579237)) (node (lf 1062962225558880396) (lf 7527136373262611120182) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15638241481) (lf 1130538758212337712) (lf 15638241481) (lf 15638241481))) (node (node (lf 119309428007061) (lf 734172511369134104) (lf 15972810832) (lf 119309428007061)) (node (lf 3825655833) (lf 8855211860285916020764) (lf 3825655833) (lf 3825655833)) (node (lf 103366625961301253300994070) (lf 8855446073854818779212) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7583965233) (lf 9002677715489687502856) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 10134560903) (lf 3260675) (lf 101164465455116) (lf 10134560903)) (node (lf 3825524745) (lf 107213927465004) (lf 9002983976757023670310) (lf 3825524745)) (node (lf 106115691389105) (lf 8855355976573503766558) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321693) (lf 698140415546802196) (lf 6510321693) (lf 6510321693))) (node (node (lf 1302671) (lf 3522869) (lf 7305793440084505690132) (lf 1302671)) (node (lf 91277957943850287122169870) (lf 1008918479804039244) (lf 9002983993249698086980) (lf 91277957943850287122169870)) (node (lf 48933703852041) (lf 7527172397661583638574) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258181) (lf 891802896575283236) (lf 7047258181) (lf 7047258181))) (node (node (lf 84023517546408279781031942) (lf 3375457) (lf 107763145932836) (lf 84023517546408279781031942)) (node (lf 103916265447573) (lf 7379517368183718068248) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843418185) (lf 8265096208204882935862) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722466349) (lf 1130531062973005892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10478020865789331144716) (lf 954846689523949592) (lf 7969741127546529169444) (lf 10478020865789331144716)) (node (lf 864792845495992472) (lf 8264961085922410414108) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002144061472918) (lf 1130481580922486792) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056519836713138) (lf 118756383326216) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1204357) (lf 13798700558169410289718) (lf 9002758780282980319240) (lf 1204357)) (node (lf 855771350710796430) (lf 900805692213452828) (lf 8560172045895129923620) (lf 855771350710796430)) (node (lf 2056371) (lf 8265105201110486532124) (lf 2056371) (lf 2056371)) (node (lf 119311441764505) (lf 1044920334828765192) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 13490135177) (lf 3227925) (lf 6125057700878335901710) (lf 13490135177)) (node (lf 11611234443) (lf 864791194952532022) (lf 8560181059691454447664) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 8855247897879028072492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523603999) (lf 828747553654112278) (lf 8523603999) (lf 8523603999))) (node (node (lf 10134659219) (lf 3178821) (lf 6125057705276382412822) (lf 10134659219)) (node (lf 4362477615) (lf 117660831432790) (lf 4362477615) (lf 4362477615)) (node (lf 7181279307) (lf 8264961099116549947444) (lf 7181279307) (lf 7181279307)) (node (lf 7449944167) (lf 1130531060959739942) (lf 7449944167) (lf 7449944167))) (node (node (lf 7896026202252887867526) (lf 3539315) (lf 11811815472) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 918817895323631640) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610133) (lf 8265096213702441074752) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438291503) (lf 138004279394384) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 2483101701) (lf 16443449529) (lf 8707691939896383438856) (lf 2483101701)) (node (lf 6778363941) (lf 864777994370547742) (lf 9076843009546522525732) (lf 6778363941)) (node (lf 12953559221) (lf 7895990176750040891422) (lf 12953559221) (lf 12953559221)) (node (lf 778333) (lf 1130494775330652172) (lf 778333) (lf 778333))) (node (node (lf 10537246859) (lf 3408159) (lf 91269397528596) (lf 10537246859)) (node (lf 97318390292645) (lf 954868685058244672) (lf 8560172056890246201400) (lf 97318390292645)) (node (lf 12027736542807803314182) (lf 900814491930394668) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15101296856) (lf 13153894427) (lf 15101296856) (lf 15101296856))) (node (node (lf 117108525670547) (lf 3440973) (lf 8781397859094644441110) (lf 117108525670547)) (node (lf 3557187603) (lf 8855139800492854706200) (lf 3557187603) (lf 3557187603)) (node (lf 59928820162573) (lf 918833288486420532) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 138000521101360) (lf 16577781959) (lf 16577781959))) (node (node (lf 10330573028832560988180) (lf 3416479) (lf 129755526299716) (lf 10330573028832560988180)) (node (lf 7010591510958326464662) (lf 7379409283991684235292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 954873080621727816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584211049) (lf 6051171642093026263048) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 13221798021) (lf 1040481) (lf 1098953083654373384) (lf 13221798021)) (node (lf 819750800901554310) (lf 864785690951942188) (lf 8781478932684030279718) (lf 819750800901554310)) (node (lf 8523341871) (lf 7822284265248361283614) (lf 8523341871) (lf 8523341871)) (node (lf 2056415) (lf 698139315632504846) (lf 2056415) (lf 2056415))) (node (node (lf 25840603750411) (lf 3506477) (lf 9076536755975767752724) (lf 25840603750411)) (node (lf 8707709976289488437388) (lf 1008916274136809539) (lf 9003074058645175894072) (lf 8707709976289488437388)) (node (lf 57729796874311) (lf 8855247898978539700270) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990887) (lf 16846274670) (lf 1990887) (lf 1990887))) (node (node (lf 7822230220957683957892) (lf 3490135) (lf 891795194960723990) (lf 7822230220957683957892)) (node (lf 64324987412501) (lf 7895990173451506008088) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040681671) (lf 8855301946572114755638) (lf 16040681671) (lf 16040681671)) (node (lf 7449976939) (lf 1130522266074546232) (lf 7449976939) (lf 7449976939))) (node (node (lf 972878684850667668) (lf 810737553325326360) (lf 135254426697816) (lf 972878684850667668)) (node (lf 4362543129) (lf 7527055294175667142684) (lf 4362543129) (lf 4362543129)) (node (lf 119311441748167) (lf 8855401042256591503444) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856689) (lf 7305586267904576503816) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 135249326424076) (lf 11208351879)) (node (lf 3288637449) (lf 1008913530592428078) (lf 9003074048749571244070) (lf 3288637449)) (node (lf 106115624304816) (lf 8855392005370522796062) (lf 106115624304816) (lf 106115624304816)) (node (lf 761933) (lf 1130494775867523092) (lf 761933) (lf 761933))) (node (node (lf 10671480967) (lf 3473719) (lf 891794095449096212) (lf 10671480967)) (node (lf 131403519221927) (lf 112158642372675) (lf 1044943972181082182) (lf 131403519221927)) (node (lf 128106595147973) (lf 7822338317239982850094) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 1062939682415673380) (lf 7315693605) (lf 7315693605))) (node (node (lf 87421443301511) (lf 3162467) (lf 127554355527716) (lf 87421443301511)) (node (lf 103915996881045) (lf 8855256894083166552088) (lf 103915996881045) (lf 103915996881045)) (node (lf 1513271052884082760) (lf 963870384271835190) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507057873101) (lf 1098986071620747332) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 85837127663780156267462668) (lf 1008889885857701912) (lf 6789194542823244169252) (lf 85837127663780156267462668)) (node (lf 516147) (lf 7822284264148849655836) (lf 516147) (lf 516147)) (node (lf 48934106603593) (lf 16845438984) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852564533) (lf 135249057988616) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1204359) (lf 16577781975) (lf 792708306576998408) (lf 1204359)) (node (lf 8191210140077751713934) (lf 963856087936163868) (lf 9076680879959936892964) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 1008892086894460956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 119311441666201) (lf 1130534357481406472) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 9597722763) (lf 3326231) (lf 7305649321597894688782) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 963870386754863158) (lf 1071953475720052784) (lf 8633859947400709554314)) (node (lf 125908377215173) (lf 819749698637578284) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827031) (lf 972862741730230294) (lf 1827031) (lf 1827031))) (node (node (lf 7748434236364146507923) (lf 3293509) (lf 7969732112650693017622) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 1080987068958376032) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758980235) (lf 7822284277342989189172) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 1071947981182058534) (lf 7986864231) (lf 7986864231))) (node (node (lf 13745439023113) (lf 3277173) (lf 135251742343216) (lf 13745439023113)) (node (lf 93696104730989123407855638) (lf 954846692342661144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 8855401031261475225664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090799) (lf 1044953871208480856) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 4630618117) (lf 135256306548920) (lf 7969876220142187741192) (lf 4630618117)) (node (lf 125906229436549) (lf 918821190502998046) (lf 7231916401692590342182) (lf 125906229436549)) (node (lf 12685058205) (lf 7822230222052832739358) (lf 12685058205) (lf 12685058205)) (node (lf 778323) (lf 1130511268005314572) (lf 778323) (lf 778323))) (node (node (lf 112710479093899) (lf 3522847) (lf 108861583835156) (lf 112710479093899)) (node (lf 103915728511141) (lf 1008911876090232867) (lf 891813886658396216) (lf 103915728511141)) (node (lf 13490512007) (lf 918828890439909420) (lf 13490512007) (lf 13490512007)) (node (lf 942183) (lf 13288824902) (lf 942183) (lf 942183))) (node (node (lf 117108525703317) (lf 3211601) (lf 8707655918795945803798) (lf 117108525703317)) (node (lf 12282405043) (lf 8264852997332330070040) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939107644646129676) (lf 954862085505450036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 1130531061630828592) (lf 1908841) (lf 1908841))) (node (node (lf 84122774184073) (lf 3539325) (lf 118760544075846) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 711654511487467548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 8855446071655795523656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856716849) (lf 6051198663690790535176) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 4764803079) (lf 925793) (lf 8707908112678497615880) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 963864884028997667) (lf 8560172046994641551398) (lf 8486322024707295297670)) (node (lf 12953575583) (lf 864777998329970718) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 1130500273023090702) (lf 1728667) (lf 1728667))) (node (node (lf 1215997190170861574) (lf 3457327) (lf 7231916391796985692180) (lf 1215997190170861574)) (node (lf 61026184060971) (lf 109959619084355) (lf 8707755023276515573828) (lf 61026184060971)) (node (lf 57729259986953) (lf 8264961095818015064110) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 16846340214) (lf 1925315) (lf 1925315))) (node (node (lf 47830433718291) (lf 3293529) (lf 9002983967960930648086) (lf 47830433718291)) (node (lf 64324987297813) (lf 6715425574329711493144) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040648847) (lf 8265042165009354391606) (lf 16040648847) (lf 16040648847)) (node (lf 15906726059) (lf 1107986673805738040) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269787) (lf 864780748853870616) (lf 135255500439656) (lf 1269787)) (node (lf 12416639157) (lf 7084360458003596869660) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 1080980467258097748) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507124957360) (lf 8707538817509052563464) (lf 132507124957360) (lf 132507124957360)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 8560027917512914272268) (lf 13356032135)) (node (lf 7046733833) (lf 864790095440904244) (lf 7969822198936891752496) (lf 7046733833)) (node (lf 581699) (lf 8855446048566051340318) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 882790749048438804) (lf 15101305037) (lf 15101305037))) (node (node (lf 11879440525) (lf 3359035) (lf 90170020102166) (lf 11879440525)) (node (lf 131404458746023) (lf 963886881576763476) (lf 8707836089169320017990) (lf 131404458746023)) (node (lf 128106595147913) (lf 918829989951537198) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 1130500274633703462) (lf 15906709733) (lf 15906709733))) (node (node (lf 118207768879239) (lf 3309923) (lf 135250937036836) (lf 118207768879239)) (node (lf 9002857885867424759972) (lf 7822284261949826400280) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 7527172407557188288576) (lf 1728595) (lf 1728595)) (node (lf 132507057823917) (lf 108862053679174) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 990878240020267148) (lf 89620399243288) (lf 9002803831672416895012) (lf 990878240020267148)) (node (lf 11584834534455200006170) (lf 7822320292945868685340) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 48934106505241) (lf 792718755695558664) (lf 48934106505241) (lf 48934106505241)) (node (lf 16443662517) (lf 7305649318299359805448) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1335435) (lf 1112522164304265398) (lf 8781442887394336833544) (lf 1335435)) (node (lf 417827) (lf 89620667678748) (lf 9076689887159191650340) (lf 417827)) (node (lf 4362575901) (lf 7895981169550786134046) (lf 4362575901) (lf 4362575901)) (node (lf 123709622493337) (lf 1130538755527983112) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 7453250302387237781643) (lf 3490073) (lf 6789149494732342476814) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 1008913531129298998) (lf 9076770958549554233392) (lf 59926672416781)) (node (lf 8412670172896167502018) (lf 7896071249239915102252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510338137) (lf 1107970730551590934) (lf 6510338137) (lf 6510338137))) (node (node (lf 46731190542357) (lf 3227975) (lf 9076536757075279380502) (lf 46731190542357)) (node (lf 132504104607919) (lf 131952335110256) (lf 132504104607919) (lf 132504104607919)) (node (lf 44535388921925) (lf 864790092957876276) (lf 44535388921925) (lf 44535388921925)) (node (lf 6912794663) (lf 1130538757541249062) (lf 6912794663) (lf 6912794663))) (node (node (lf 48929945346057) (lf 3277175) (lf 118759604551736) (lf 48929945346057)) (node (lf 101717107957927) (lf 8855446045267516456984) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530437) (lf 1080969472141819968) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040943791) (lf 1130537661385048152) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 10000343173) (lf 2056435) (lf 891787498379329544) (lf 10000343173)) (node (lf 1026919682161262724) (lf 1008893184392585246) (lf 8560081975002093977638) (lf 1026919682161262724)) (node (lf 4362592311) (lf 7379517371482252951582) (lf 4362592311) (lf 4362592311)) (node (lf 12765570287955020955674) (lf 1130522263121756172) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 11611119757) (lf 3326247) (lf 129752305074196) (lf 11611119757)) (node (lf 103915460010125) (lf 1080969474624847936) (lf 972878680488017976) (lf 103915460010125)) (node (lf 14430036103) (lf 954857687458938924) (lf 14430036103) (lf 14430036103)) (node (lf 942147) (lf 14496235547) (lf 942147) (lf 942147))) (node (node (lf 99516339626117) (lf 3391829) (lf 7231952421693516349462) (lf 99516339626117)) (node (lf 16308953267) (lf 7527046284777389129752) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 8855446060660679245876) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404873) (lf 1130534360165761072) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 119307280507017) (lf 3441023) (lf 135253218738246) (lf 119307280507017)) (node (lf 3825655861) (lf 7527046286976412385308) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 954875279644983372) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584194609) (lf 7305577260705321746440) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 9003083039456151584776) (lf 2617434119)) (node (lf 7046750245) (lf 1080958479508570156) (lf 1044926379995037734) (lf 7046750245)) (node (lf 864796144030826654) (lf 8855337962174994251806) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810525) (lf 1044920335231418382) (lf 1810525) (lf 1810525))) (node (node (lf 10671480967) (lf 3391797) (lf 7305739396888977145876) (lf 10671480967)) (node (lf 61026049810471) (lf 954875284275494988) (lf 1062957271447371844) (lf 61026049810471)) (node (lf 57730333745221) (lf 7527136368864564609070) (lf 57730333745221) (lf 57730333745221)) (node (lf 8929278100447367282850) (lf 1130500274499485732) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 30238650327059) (lf 3440987) (lf 9076843001849941131286) (lf 30238650327059)) (node (lf 93091568025198314593222676) (lf 8264952076524132401176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130856783528078) (lf 8265060179407863906358) (lf 130856783528078) (lf 130856783528078)) (node (lf 7315742797) (lf 138001863278660) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302683) (lf 900803493190197272) (lf 135256305746036) (lf 1302683)) (node (lf 106115288703129) (lf 8855247889082935050268) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061571270) (lf 1080987064327864416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 101164197019656) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4899151881) (lf 3326217) (lf 6789194529629104635916) (lf 4899151881)) (node (lf 7046897673) (lf 954862087988478004) (lf 9076626843361478115376) (lf 7046897673)) (node (lf 1630403) (lf 7895990184446622285868) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 1044920335634071572) (lf 14832738461) (lf 14832738461))) (node (node (lf 9530605704) (lf 3506491) (lf 107762206408726) (lf 9530605704)) (node (lf 8781442908838841073806) (lf 116559172321364) (lf 1062968266563715152) (lf 8781442908838841073806)) (node (lf 128107668906121) (lf 8265105211006091182126) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 1130511269750145062) (lf 16443613413) (lf 16443613413))) (node (node (lf 118209782145171) (lf 3309929) (lf 118758396592166) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 864774699795087384) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 8855337980866691924032) (lf 14295916691) (lf 14295916691)) (node (lf 1080994218402152620) (lf 1044943975603830854) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1302559) (lf 711654507528044572) (lf 7969822192339821985828) (lf 1302559)) (node (lf 1548443) (lf 900805695837372444) (lf 1548443) (lf 1548443)) (node (lf 53332287234073) (lf 882790748243132424) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443416757) (lf 9002749773083725561864) (lf 16443416757) (lf 16443416757)))))))
set_option maxRecDepth 524288 in
private def p38844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51f640a86dea8f721ac3f9547988620b124acc10b0b1a0594301889712062562a3bc03f012151d640d85e4894b11f42525473895e51c606a888b123d51be33e81f6a8af24444d4806328ad51b601c858d0216123c0b2890f1127269c449546b8ca6177aa30c47d00925182a34c5130abd519e3a7876ca83b1c9423f84f328395196176939aa8c71b443698026a8c314fc251545f8bb21972a2ec719095d516e02b9440a8b313bc3a549a39206268a4b8c9a912e21b02408c71b08ee50942e18923102225944d0491784460952435c86b122d4f3e9e78080a8af24749ed5443a8860202a2ac3a504a9514e23a8031091d511623e9444a8a303a4082544f914622baa26c295082d4f3e9e78910a89707c40a7544980624f0aa22c04d2889511e393939ea88b13e4252544390fe240c49293daa88311dc38d85bd096150fe177939aa87b002c00d87050b4a1292a1dc5a7029150e69af891ca867248ca19873aa86f19342a154358daa1e8aa19c96512fd4f0e23a86f10b16123a2f3c47f09e24f0a2f2c5e50c96179aa18c60f285f15ec2f1542d8fbe1c1436f542b8b1a123aa13c47500c213242e19425284e0592a14c7050b4a4f124b7c47d12dd509e1bf8920a84b1c6c2e184b0a84706fca10c06701210ede397806b09810ed61da8403076d222e4ce888aa83f1b6c367941d8bae1302a0dc00f0016062244ac00b03150dfe4c5889486f70dfc1fd837aa8331a5c25985dea82f19d434886a6a6bb01dc9ae5415826e19f42d954138d261aaa643c6c1101a25c44d4899a832310842158c86831b064400b818ca8235044a09916f04e64682a09c27704fe4592a08cfe91fbe09d47ec540f9f6a3fb41ab8fd8a81b08840238238a8170f341df83c916c95026289855aa80f043c0a354058c4e1ab2a01c6750c361a9a3c3c01d016e4ca23c1c7870d8a1e0aa00c9b3119b263446653ff8e1209022d1c5a30cb94ff63a987a2842b0ffc1fc8695042903ae0758026a7f711641d753f9821e062a9fbc6c30d8a1e8a9fac7010a7e1e1a9f9c64f0ab54fc634b865ca52f4a5494b87a725254fbe09793e684af1cc412b53ed8c8219142ac46af88fa19d433b84a68d5b1abc32086ac938b2714480c3f7121a24029f5c9bf11db269447653e988fa1c14253867d0b5a4c4a9f3c67d26254db622e936c83f707740fd53e588aa1e8a9f1c57d0fcd4f8648e89939352264a9efc225051e009a9eec45508d14f6e38f84af88ee12ba9ecc47700c612c24cbc98b132d4f5e19b8416a7ab088c39686de8ba304542e88586a7a71a4c2ad53d18e5a01a412953cf935221e29e6d3c11269246e48d89a710ed4f2e14682faa79301942ad53c7936225064d28940a78b11f427d93c3808612923f1c6df107e1f8c32e448d88ea1232255c47709554f064d3891aa77f4efc9e0918104b245ba9e0c27104ca45829dfd1632326097c8bc53bd8c92196c2a253bb80ca4ee6035855aa76f01dc2ad47e1907e1f829dac4750dce136c24653b38d261a9a3f0c7e10cb94ec60878148a647116c99153af8cf6124c2a253ad83b611240ac8206a7571d243ec421383be084a2e4c5c9275321c445853a7973e21345d0415182a236744268d9a82a321644288dde8297052c007815088e70884020870706d608fa238c47307f211c2431c04d09412186004886310c14d0e18b9342913b269444e53a58df6127a43ed38310f94e8e1118252a73f088c9cf53a184461ccc129539f874609529cec3b30bc60cdc2bd814e8b5316842d4865ca737088c3938252a7330cfc20b53978cf615229cac7ff10714e4e19b83b092ab01340a6486990d2255430153918446093a9c7c47d0442013c013538d8af619729c5c7010a76127a4ccc67b0cb921ae4358998a7131c2402784a2a70f259448b48bb8b76180a437c86f11754e16013809f83c6027a174c2eb05d2105a9c1c98b12a94e0633b93758a261512456d37511594dfe3988254a6fb088c12b4113822606229bdc10f03114de60798300a6ef10e40fc53759376259a9b9c141025e009a09dc12b0276009a9b8c28d060107e633e81f8a6df19ec2d8536d8d36077c0798214a6af07749ab536b84461ccc12b5369886611ba9b3c57b0b6d4d964898883933a220a9aac1dd26a94d8e0929361922a22464c58890930726744c148e78cee151243ac87511cd4d7e4d48910a6bb1ccc12a535b930626744894949937625224a7c8a312d123264d788c8929b25b44a7487190e225329acc94f12da23c29abc67f26ab10cc0fd535388624cfa9a8c9111352254a98ac67f26294d3e47089a511494d3648889a912f54d2e3a9877ea69323844d289b0a68f0a3417e534590e626d29a1c43108d14d061128227082d4cfe14682caa67b097c8bb533b920e228e4d788a2a673241c46fc9af11bd4cde24084830cb94cd62bc85c8a6670cdc998c28d086a105a997c1d90ce607aa996c119035d4cae21b813526254ca60fd81f7086e0532993c24522f14c9609e81d4a647077c0b8821292df1c14252485f90be25bc36048d7931a235a468c9bb11a14c860878026a63f077c10a531d8af616ca4d6c9af13594c6e4829319937622b245ac96d116926e64dd89b8a62f10bc234531583ba032421c81fa90e721cc45441f983ba04dc0fc531383ba07e2988c75b08221972987c5190ab1) (ReplayFast.packedGroup 6 0x45bc6759172aa1301ac4c65505808653f437d84a50c4a5412a83c7210ab95416a82806b297a45aa9c2c20f0422100c202864d022e4e12a82c10329fa2634a81c6fb2a0325942ae54fda2d653f403594d6a9fb45aca7e94d6a9ff145c04f54fd8086425c8b584c1076e1b0c25294fd039253baa7ec625039e16b441c54fb8d360842a74c52d09191ac6358848ca12f425ca7454cf8f921d2a84bc089299d425684b84c5212953e642e890ea9d3019ca67800f133d22f645e8248a0ef53a490d84db241541ce83b84db20e553de27284d9241d53d639584c099d71ec41708ceaa9e742642679096a9e3426426d9094a9bb47a426d91e4a79b4f342b954cfa9ba019ca679164a9df45bc272916ca9db14b49da54eb907a1f7c41d54e9899e131490754df93261fcaa6ec3bb00ce45ac0489423036e45b4a6e898d0aba52fca5e94d91316537c4b2916308e21a842318d7ca9bf42b48b683bb0df61be48b385b106f645d42c683551a4153768b794df0aba53744dd94e784f6458a1b8c3710b5d5396019858d0a5a122aa71c701094553860198860a9bf263c8b794dd84d24582a6dc10f133d536632586530ab5535e8b784cf22d152f68b684cd22d1524e0578026a91f1a5498f546d8cf210dc0fd542d8cf207da4cec99d2432133c910542ba97e11f401380b30a36128c250855b0e0a509632585b2a6534ca48f9826123d14ca6134827b23c14c462ae89bb85de26be39693a2935326a490c84c5241926a626c84cd2415269e3499408934b2244004499f8316063c22d869b263d267627284cd2435263e39984c0931b1c94260498ba7661a4ca5e4977833651b24acc19b12b1093e039824e92eb0774994497389f2524a408c061102125b6420931092cb1c84a4b49638f5a523a4b0c47d2859251623b942483d707640f5420383b6080a104c1db041108c610c823083db07640f641ef83b207ba0f3c1d903cd07a60ec81e8891311d4244448b88ea122a248c4750921082e0ed820a840f076c103420583b60812124c21b049112c623b84b0921b137ca1548f3921a23ca45bc90d116d22ae48688aa926725b44a2490392da24ca44fc96d113d21b6481886c90ff240c43f48fb92ca23ea491c965124522164b288849263263449848c5931a2312470c9a511c1230e4d288c291fb26bc47e4867935e219a496c9af125923fe4dd88fe91d326ec474433593160cd24afc98b133d24e64ce89388a2326a428848819352220242ec9a710b91f764c787dc8d8325dc360495d92ea1b024adc9730d8118fe4b1863e9253257c31f492792c218fa47fc95b0c7d23f64ae863e8a23249c28848fb925214421fbc8ff07ed23e647d83f691b723f41fb486791f20fda19ac8db06690026433800890cb2194004485d90ba0022436c86d001151be0ee946ea8bb0174a2e54178c12505aa0fc075283d0ede23f83b6a8b71354a2d53ff84424ffa9e8c22327a14f8e41f93e28ba3120c2e853db80c64f6a431c47d10c54d0e22a9342a71711f49c553a588fa4e929cfc073273d045e0f081168fcf20fc3f34297844a0a5a128c22304a107d60ee81f483ef07740fb41fd83ba07f2120c221048108fe110823e8477088411d423d844208f2250c47d0941129e23e84a68eb721043ad44c188fe13021a1c2270685161e24185868473088411c421183be084210bc1df042d083e0ef820e894711f4251449f88fa127a1d6c0730759527e397949ea88f01cca23546580de51929b5c07726d54e2623e9388a9ab102c20283b084a7009c3688252849f088c0c680e5049d534e0b48026a9a3019ca67c1bd01210b3e034822305da094a164c2c907fa0b3aa66c6450abd532e9e193510c0d53263d3873aa98f206c2f154c58f3a1f5aa15c0392855530e0748102a98313d423f85d5076d52fe32094bd8c8a156aa30c70128c14cce22c93329153010c04842f791520fdc4b688fe84ab01a411193d10e5a0bcc17b8254a97701a4a2a48bf920622faa5cc1c5007e4dfa12ac255296f0e7c20b54b58a26152244bc391112d509e02184fb2845268e0859426912f059440789a3112d4dfe0348090875b088c1d6937ea967194c2f454b184460e943988250a95f1a6ca56c5130ab152ae111825504a60e7c17447878cfe1e1aa2ac22328a952964b4893f935e24faa15c4750dce50aa99dd33b08c94fd623b94a48b570af49fa45a38b56168a247c475091d095e0398223075a095aa54c713095d4d76111935ca94f03b401354a58b7e12c29aec3a326b9528e04d865ca8ab1cc4a2a54a18ea61df2a3bc10b03360592a2fc1c328ed176e2ed945ea83b01d4a0e45558aaa1972a4fc47f00ea1774260549d8cf616caa4dc00701a9526640d89a0a92f1f343a5498193522602a4ac5130cb91586a1f855d8aba19342b0549380861bec9e286250121524637885910fe5221e4d38886931326744c4548f853e1bb42989466a91b0714a3b54458df6169ca2248f7937623dc1fb548b8216066c2c68039024952260d2858f0c05521e21a837ca90b51c4a2e5481a9020202a41c6f70ea61f243c046b18d6212baa40c87f12062494256c47709591ace23a81a70d6551fe23a86b29343088c9ae49578c32073a488c81b076916e60db80908b6b16d432185b88d67163401c860312a6255c4d489651222268424786b3101d)) (q (ReplayFast.packedGroup 6 0x16fc4ef46058d42181c302858b0b1a16f48668821219d418685694e520c930fe27e9166946719dc35248bf800e034c3e1c4f722d1034e06988bf000e45ac519916122d245bc26193db278225e483991670dce1f0c39d4a3389f645b2069c0d3211515b6a2085bd2a4d034e8b08007117e17ac280950b22de45ac00384c31466034c02185eb20c245a49ed891f124224e49c185730ada1ee428e951122e230fc30050618d4245aa069c06701f645a423b93db123a247c445805b0436419404a80d303fe062c9fc810929c242b262dc3fd03f530fe3808589094d28ce00381bd14652b36372873a946706542f584c322d645a4a8893db12424e0c4efc6a10c09259637187b90e7522fe00384f522da001c261916b117e03ec8b7906501ae14b448989390d4215b21b6c36d0b5d22fe00384f122cd22f647f88a091531154236439fa7824f6a124c6770a8500ce8569165034e45b2003c00700d200cc048803d131e544a0aac131022d035e01b94ec800f422c8b080070066425c1cf80d721ee4f6c49288bf0e3e017412494fb06fe0e040aa45618de2123a124cb830ac2058c0aac24905b2458a003c0072a1245a206bd161212e00cc1cf80072a1245a402e916b01f61c7c9ed891d123e24949af888b117e035c0aa855d29f61c844b287cd0d8a0dfc1c0824905a21e8a1bfc16718b605646aa416782ba056c61f41559706170c2df9177104a45b206bd061012a0354170911d12ca1b8437d9113006e53a2003d08b277e458484b8033073e055445480fb22d222f402c93db123e2484445837f2a1a277c06980d7000e0254122816720ea170c414907a93bf0e7c8b593db123e24e48b7815b20ca15743e1856f1b6614bc3e59170917b2e0c2e185bf2a1a45dc414916c9153425c87b4561a9f62cd20aac39f0066425c8b5806b29ea02440148043007a00fc0aa4157a3e217048fc4155a9f643dc02c856102aa316c51a815714660254832415580b245bc8b0815502b641948b3821b159a0254a7c456180b2277c8b0906522e6545c04a82e1111203521cfc03322d615841cf908f00d2263c4549094873f15841cf803322d622f4418856122d600cc45e9509212a1bec84982612a02424245ed4f3265253c22b0c033117a01a44c7907700d2024401e8561020541de45e8069131e00cc8b588a920ed485e1fc83b890cb219406a48bda42e0e7c41888bca437010c88cc6fb094522f68b29217117a458488c916b2a06548290bc8bd29ad484e32686aaa0e71c5438f921a917b00cc84b916b00d60edc4c694f509821c34a5e80590122010c01e94dd20e6025490982e1242e03541c8888b1179485e91784db242d484e91584db242552f6454950ea653010c4cec06b01210e7e8b594bd00d62634a774033873e07240e29329133a00cc84b94e722d220ac1bd90f7215a45d4a82835522c9541669185c3104a45daa73c1c901f6539aa3bc79d274550ae2199312a23f115c107439f873e4ca44ce8033212e020c07d911f0e4e4e8c8b490f722da45ac2df855d0f3a36cc3a591630f821bdc8b8511f8066425c4ce932901f60e7c88f81c322d243dc8b685bf297e54146d4882d215a163c8ba511fa2c2459488cc26122c50e7e1cf908aa193170c91349a3a22e16f488f439fa232425c4ce932900d200cc07d94e72976070c111803d032a1574a6c872d27a2245c3ce8381073e0f6487b811700b250ac8b494772192488491389a32419539e8b294e722dd549e49093830c09545622d820ea9fb0ce408b532980d6263c4c69119806603ec8b7916104ca458a887d119221e0994888499da2d654548b59329133a0714a5e499da9fa2674019803d0df6548e31284a4a9af535c8b5499da65200cc01e909722d6073c4ce86fb094a128c33d9505a9b220b42d95329806600f48b5806b131a130436184a50c4a53ba49dd3292402478c13291ee806741948b5893b00660724a8a952322ce541429681c522ce52fca6c9375105642b42db91752a4b16446d0550580660724a919504a9f353e4a76552380d626344c7950c9467034c5198864aa2b5454a90d169098a459aa8ac06b131a459c26d916e90cb222c432550fa232136c88940338066422aa7bc5b1121b194c2a24033a2d600cca84893b29ee425ca5f94d92a2a1be42d7916d22d2459c8ba950f0b1636a2019c03303862434a82403392762434019521f8b7e170490f4033a12e157401981032a3f0bbc9e8551d9272244a486c93b212e01ac4c7803303865432019d0f722da01648b790ad22ce41948b0890d021600cc23a8095043653e2a7bc9a900d62634a7b920d09b6488249dc93b2115546e45b863e927724ec37d9515aa1215744b28102a70b08443259384aa0b157404181031376543283ad0610b7e41d2a3bc5bf095a35ec6d98921062a0dfca3b90c4927724eca8a81c32a09546634a8210aa0b541484b808302061574a8c89bb22c154668b4847727b62474a8bc05b043642b483290f7021600cc04a8860aa2b24eca8680692a274c440815511a2d2543e8b685bf21ed54368b0950ba2ca09a48b74ceb8e0252d24b7c5ad12dd24ee021806b09821b0c252862522d65414035898f29ea130436186cd0086128c28984a50cf615240818043094a128c28e8589032a458467587a50ade24ec9c1916d0d42181a675c77f0632) (q (ReplayFast.packedGroup 6 0x1914041802727be571407c809eabd702ec0588026abd3037404f55e7866e0de2af2c64d0a91578e47f89410a3e164aaf0c5490a8a577e38084a4abbb4d641cb55db827a16caaecc8ed1161575e38284a2abab1cb412855d380de0c02ae4c4392b9157462bf8116ab9f097491f55cd928e21d41af55cb9156251aae4c6792af1571605f81f52b8a0b2aae3d5c30589571616281332b871c0c11f558d88620c5cac655c18af61782adfc4bd0dbd56f61228394ab7702fc0fa55b9864a56de1f28470ab6b184c9d955b3827a0de2ad8c11906f156be0378026ab5b19e4a0955ab8ef2030c16555a987c211c246dc32d048a236cad3c8d705c92716405832d1389569622983db08d9560e22e9582ab470284ad0c75d0595567e08e81eaab3b4d241ae559b8af616baaccc4692b2f1014163559582864c4aac9c9410b25564634886110d5127164e2884aab1f0c74ac6c45508dd562e33c942aab130cb447b434d869a0aaaac3c4230cd202a4ac2c12303dd560630e9580ab070394a4755818cea1aa2abfc72704a155f6abb81aaaaf70104048494d929a270aabcc0bf03f555de451889aa9c716cc2d7804d29c555d622983d3262d55ce0258238aae31bf411d556f847608e4361800b274555b633c81faaad7114c1ec846c8c0f1634303938300722454a725569836e4fe2ab3c6fd2acb010411e550989ee5422990c06d2641558e47f893d0b3545a60379168aac31a6410945618b221582a91c4f92a45432603790c8a8970114a25814f2682524aaafc8f7118e0aa2aaec02d09c25392aadc04704795566383823aa8b31beca2c55438e12550aa9cc04b2a71555e34c931ea8970114a2555558e12013ca6d540780960dbc11c8439280d0dce025870706e608faaa9c94b0b89554602484a0aa9f1c2402784a6aa9b0d0c363823eaa970a5c20b5549821e0da40a655478bae13b44c7554586d608faaa1c04f0949174e2e985cf0cb955062d38862aa7f013ca6e496f809a25baa9ec5351262249aa9dc6fb2a4115562a88554aa731bf4a9bc369047d54d637a848caa6726dc42354e98dea53a2a98c5150eb554be392874aaa5b0cdc1d9439f873e21daa95c077295554a6a9394ab0d8608fc11e8361055e0ba420b83a12721549e15b83650471548627784a2aa2f1c6402b802b2a2e12baa8ec05128ba545e48d8080857f0d9415f535183924d42a89c4ff0082508aa87c5972a1b2504494550b8e0e08faa82c33708b20ecaa81c6410bc553e60618546a9e705b408b54f1808201a4a6e54ed8dfa08f29f8c57b27e1539e33d94b48d4f192c35354e58b1a123aa70c7ff0b690afe15f8238896316fc26684b0a9bb1c9c37e94db922e4e8c11f93330479535e384823ea97b101416554bb8e1208f2a50c2b9047951f60cd8921a19e16fc434c86912414fd60208238934b00e423a810b134a522a9b2c69728d14d4627a8090a6531a6c1095311826a48be21b854d8cfe4c4a2a3c5470c8a1532915c73301d24e8a90fc7790fa545ce9ba85130c8215628b4c2f9223b1cb49be5115821e03ac9fc50c985f226ba4d1c9a30b7e4322889c45b0765433e03093f4a1171f6c9e1880f12be245215ac3d908d1000e001908a81330ad43ab80988d6300dc29686b0926b233446d46b18ade24dc49a935f27821ac2866c05d28ba0b74a385097866e0dd283dc731274541de14a86de9317192c329855e8067045c013400792f61cea001d07700ba45ac00180070066262ca5d84c322da45dc27f84fb0e3645bc8b384af0dce24749e0935f12f2035c39d90650f8a03ec8b150738ca2196c2ad5061a87251724c5c03320ee01748b58003000e01a4261916522da13fc27d916f22ce1c4c37384af04f64f048b189791376418439d46018dee52822d6c069262115b62d684a6806741dc02e916b0952000c00384c30bd641ec2428501006652eca2391772a2251043508921270618042c590728067001c0019077095245ac03485eb20f612142808727122e4e8c02e822309864594350803322ee0eb487b808f0342262a019d1650bd615b40ca81a10066536c87b498b8aba262c3cf89f10e8e51f283dd07b000e459c27e916ea0f741dc02e800709861c4c257891f127245ac00384c30ae6000c034916b0f8a41ec84ac4a90ab915ce3508572a11f1b343be507b9376458a83bd077211e45a204cc099052d41de83d907722d141ee83d9168a123487c88a507ba2d641ec3e28003000e130c27886a10ae624e44be827b22ce1b9c39d871122ca52ec8bb508f800e13d48b6507ba2c6001c83d80fb22d6001c00180691376130c8b484f122e6459c83287b101ae14b43025077a0ee001a83dd16920ef13dc8b75075a69a1cea830c7b122e51f0e22b846e8007000c845405b8ffe16ba001d16100b61f0c00384c320c213fc27e916322ce45b402e93db05b2247c44580d5000624749af93c304c24594839c82d22e94186830826522dd418602d9162987f1bb404a8037053e02b49b2848c8f87001c3e1805b277d277e1329220917f14ac9da4605aa3a15ba02dc05b2115034e30393510915016e8b080d3117e001c27f916d22d6001c10d805b09864f6c61f8605123a22049af8477011603ec8329061012a00dc29680ab10c2122c0f281090b120522302c4c309fe45b49ed89212706065430281b721ee) (ReplayFast.packedGroup 6 0x39a42c68adead5b11fc75b4f6980823da2b55c7b70add122e3e4877e82374d7c430811b09155aa637b87530f921ccc32d864928b215143be56a784465a7a915d3a124560c02b52c2c50f055a8e40d83b2ad43209c2f1569f8dee103432b87530dbe20b441387e6ad3b1f243be568fad1e3aa470782631e195a6e13c8f50ad331bdc847874a90d3163443456978ac2512473d569584de09e4771569387ae0de2b48d69109aa132c7b056919eb213847bd568f9d5209f46f6568d8daa1e12b44c65b0ca21562866c095219951ce02e9472ad0b07840ee804b02915a063a993d4a8ef097c76e54638746064c9ae85de93d317ac0f086490cae078c792836d1ce216c42c6819b13d22794013436d83c20774324865702920db40a34f1380ae01540298f291dea4d747464e7984fe09dc79095371db92bde798847f1e5211f479286510c92195c41688271e8216bc7a285df0b1616f457b4e3d83c2078ca314e3b9092369a715c7210e4a1562658c6cd0f09261e0f08407081a077c0c5819303820ec214dcea905363b22377c09501590a6e1ff841105963c4c3778f051bda0a6c0218eb10c92196c021854b007e010414f8531130e39ac73c87c1196a0964736872d28ed2cfe75b84c91d89261e0218041007e261c0ee8bbf01122cfc08e811f19121ffc658498783ba2efc1ff8649081a195c1be85b71912048c658429b8cb619246f08043008200fc2a5829b1c5609c472089871c7620ac7118e350c92195c71e85b10b1a32c24c3ce231c5638d41ff8649081a195c724837d0b6e261a79cc26f1dd53c1603d81069ddf328c4288cca9c8b1d8c6474c3f8a6230fa716c7f706f1322e4c29387091931f641687e68ddf104420386ef01d20c024c3c59106ae322a437c86f009e010c6f8486f9bfe010477246ef9c5a1bbc4378df12cfe09f49d187271dd521be3778e2d2cfe09bc13893a30e4e383a377ce290c92196c78980430a960ffc20882cb1c5a3b3414d80430f5a1bbc772853118fa32d416d8eef1db51bbe021827104b21bbc2988f6527363bf2377c2590dde00fc3d6874f005207745df876d196a261c43780891dde08c459f811d1cd938b676686490cb6078c0f0938f0a963c4c020802907fe10441658e451bc2098c71693a30e4e09f47204e458f5a0a7c72285310dda258c63e8cb5130a0b6c9c3848d1dde37cc26e8f049ddf4e8c39387d29c8b37fc1318efd27461c9c13e8f648bab17541d942538446094a14dc29b2d02391214dc29b053e3bba789c3ff08220b2c32d86491e263ce471896890a923b7415096850a5e3cb2b45c25d1bed5a261ff841105963da2b43c47f0ab53da60f081e32d0d3c4e78983ff08220b2c7b4865b0c921524b448e2d04b2099471594ed1c815a260f081e3053e5a1471d852f271e3c1412c916aad0f08f411086c9004d5a160f081e314a2294c0134e3b9c7614bc2958e349c7738ec2988f5cad073e4427e967facfe09641378df2acff3b6c1318df09f233e4413882651db53e4677582591e193c4e1ff841105963da40f081e31e2659fc01382211f2159fe1ff841105963da4789967f1f2309647774f698cb6078432481e30446009c23e86c90a965a0c7228f69047a3bba7b4c47d1ed20a6c529852d1f215a0e324865b08fa152cb4186490cb611f42a5829d14a65a1471a852b1c755a1623e85310a5e3d72b41c6c908fa5a0c14f8a530a6208f47725683847a38aab40c29d1c5559fe364823c840b056c10248698b7a21a4a20567d8e6601dcaaa567b86d608eab3cc0a903d959de3b787750dbd59d638086ff0b5d027633e809d012e197420081faace7199cacf54e1828a5382b38c17d0306009ab37c293060159b622d8699030a084ab35c6850d0e3662b34c45b02e2083ab33c69902e60842b32c69902e6084ab31c45b0302083a1f5c0c703f90ab6329864d0bc50a9e15683eb054d59163079644a9671a5ca598562acc31a1c3448c56a5bb4b7482584cb25dd597e26284dd204d597607184bf0ab9596e3c287d2acb319ac3f88847278e595e2bc85f10b2d5956afe8846ac9310741859648aca73ff4914826b23d50c0e31c851f0b290bfe181840505fd594634b816d0c32178ab27c13728dd589621b9624ac9b03a43ce83210601592e184964985160aa2b23c0a101fd591609b85b0ac8705dc0e95641818207dab1fc76b054958f63988250ac771fc41ae56398b06045ab1bc4bf281158d646888c6ac170f94b055633885e0f7c236563180de4e42186c30d05161d9c05482a8ac5f26842ae562da93e263c1d855fdabfa26c2b15c8e106b558a628d809eac4f02841515625826a07d2b11c7030479561e21495870fe222ac4db9604a86b1b3ca1a5621a7d6212ab0fc8f7118e0a92b0ec4552c370f84236561980e64e42b0bc7030475585645a88d8ac2709141715611886656929a4d34906b5583e1948470ac1b58149a281eea7cf10cc9f3560b886611b2b04c8cf10e607bab03c0c126ad24ce22a831f08dd18ee1ae88dd11ca23dc499863b0b2d58163b5866f108d580e2898542ac031e74074855eabff04642ca55fd9282165aaf4c51b2bd157ee121880507694fee12593faabf31ddc3b886deabef18a435642b588a60ad2afac6752be718749d955f1851a03a417d55ef80ca0242af6c439017e07d409381332af2)))) (q (q (ReplayFast.packedGroup 6 0x3fa435c86b2921394e72f82771ca53b3674c82771d113b160458dec9c7b0aec3bf4a99953238f2760cec104e6099c76d4ec19df209747714eb79ea209dc771486984fe21a2755ceab1e1a09747754eab84d609dc76d4e3d9ea209ac77c4cdd9be6097c6f84a9984fe099c78648b984ea09fc6f848699c1e09cc775448b82f2073a1dbc7cf0e4e5aa2118c703058608f2045c48b1172022c03381e103be1f3c4348223075a1c9ca8f96b31daa245cb548ecd1d621c5c1c084c309fe13dc1188ec11d6e062cab485bd032a51fc734408b9172122c1db808b153221a64348ea4953327a401f81e107fe07742038649081a195c11180690e4e5acc48b83b3104220941bb85af029d0ede0458407081a22e474388691d4a088c03487272d66245c1d9848b0f9e5aa441284f7039e0eda245c8691d4a01a40458ea905363da4245486981163aac130825b10d12a5e738858d1e4925660f081e3152e2a6401348b981163aac762827504f621a675189e91d51022e3288657011606540e181c9037a22e4768822328aa5acc2f18f9112b2263c66e8e871d6e3b047348eb11daa0184434495984465acc0de81c9038607840f184c3011a38f4013891708fe0e047438eb71cd201847588ec10b7e25627c8c7271e130f7448b4ed1811606f40e486510cae3c2476896a12a113c2645c90731e0303d407c829a91730194034806b11723b46b5e8f9113d23a8a45cc6510cb63b42045c65b0ca2022c45c8f0900ca01a403580671d163a341328f009e1322e404581e103be0a6c01e80911c7a3da47848e87031606241d382309e133c249cf8e891d1a09c474c4f6985863da2780ce991da35abc2b14ebb81f2156a714cdd9109a376a45cc9e9011607840ef8e8700ce062c0c483a707463a8c45c8f9093d3010477e48b98ca2195c1188b911062177a118c6510cae13dc27f85de811727a40148043008200f401f808b0daa1b143668f0105321dc47148ea31d621bd475d852d1da208c445c93872a6a035c261874b1d893b4673486490cae0d141ab8ed1100620bc2d84f0193d200f47804e6b8cb61924735408b93d200f40458f01a772196c0218649007a39ae2a2878297231f3c37b952e876f194432b81530bc219242d88eb717223b02045c9e9001600f414d80430cb61924045832306320c9c2a283b70d861df21dbc9e9007e0104021800b02a60ffc203840d27465aa43be86ff06fa0f9cb5d83b910360edc7358e6c93d3054c32d86491e0227a407c922b012203ec9dd93b928ee1514b2c877cad0705241be565983c2078cb2c54778ca2195c27e84fb2d6613c42f082231f22000a9ddc1e103c61b5c36c8026a45701ac4f480f920e53e46752825f1d8927a67c893bb1e02054c328865701220a6c07a922b1e1213dc27f85e106da39b4001825913d23cc2915c65b03c219440f1822324554eee7808f9101225acc11194769f23196c32893ba9e133e44784547789fa5a0c784cf3528ee3bd2780c65b0ca21c0c77e823d05864eec14d4ee78e963b96366877e972339a45c88eb09cd7195c32485b10ca2054c2f08e6b1dca3b9c5c88ee904be3e5a773cf7f04be3b9a772cee504be3d92735ce7f04be39aa77ec2bb2c4539b632b86490b6219440a985e11e123c0477e8e6d172316fc2c6819b172155163839544adaf20c41bc56d5899612bab69c1e103c6088c03b8026ada326ec2af56cf819a156ab66c6210a115a26176806f13765a22b65c07307464e42b63d545047e0da42d9568f8d1e0822b44c65b0ca25b2a9dcc65b0ca24ee4b4796892d8e0bb4b65d3a10ab15b1eb44968f0f9e03e4b63534d8e764d3406b56c984be45aab63cded2d8b3b141358ea4ad135a3c9dc96889e2f3cf41318f16ad130a6c0389688ad873cd426b8f28ad83138c2758f60a74301dc9d056bf920e1192b47d6b527735a3c3e487cb0536196c32893b91bda4edcb5c53b98cb619449dc56bd9d523b141328ea4ad1f1f2c3e4829b00de0194b47543b83c20774a1d56bb880e10341f3882907715ae6b5c8ef504fa3c32b5cc26304d63cd2b5bcced1b020c3c77a82451ab55ad632d86510abd5ac613c8ef8ad5f006400d87212d3d533e37b8721299d5a9e3a9872d080e103437b96a727aa20541d956a98dee1d2ab43c7b315a53376b438cdd0992137c7bd56879eb23d942698f6099bb33747bf56598d921b2c0134b3f967e3ac266ec4c71f2d0a6e14d8cdd2192040aa41d0c90cb61944b54855aa4575a1c0134cdd85361044203922b2d112b7e23f855894d30f740bc96a290ab0484b2c448b9d4609b4755429b820e3aa420883ff080e192475d8adf058a520c14d82fd2d123e44a8484f72b2211bc2458313190a2154640448b8cb619245348cdd19c65acc2b2854519bd0a6e14d96b10915520e56f8ea91f225abc7548ea505b63b32245c5571d6d0a6e754841107fe2b7c162829b0cb61944a4186cb0db2157c2458f90a907041ca4196b383c2078c23e8043004d520e754841107fe2b7c162829b0cb6194432485451f22520c2af56b189522b7c75496891f225abe14d875307fe104456f82c50dee122ab56c6d90f092b7e75d81e303c24e3c32d86490a8a08840838041004e5ab47548e2903c607841108041004e4e3c75886490cae14b42628ac71d4a09941308ec51d5613fca9c85b11d82) (q (ReplayFast.packedGroup 6 0x6c0458ded04421044203840d0cae0ecc118806f04a20c043a986df0fee1f9a118c2312d623bd2118c26304ce3c82100c15f02ca0a6c00594ed0dee08fc00d883104421bdc1ff840d0cae20ac3f383790dbe1dc4b5486210c565a120b2c0470461057e045815f02ca37dc6f8826d1bf6511c045826d1bf637ac32886490cae20c441385e31c1638742e082010f92381c3528e150d4221246ed42018116382c2e086510c920c1470341658116057c328865702ca3b74b4a94471d1220c441385e31dd23bcc2e082011dd21944324916b060b1a943e386a11bb1080677486510c921d248b586a509ce1a846d8416584e609bc790830502ca104420394b12ba651520b2c651060a3cf4a238e8d04321c9c11186f7081a195c7a28165105a1c5c4248f290bd23d043f384770b861f6c3798200860b1c9c111969f10622bda100cc87161e1d3436f41658ca220b47a294471d1a192432b847f00ee20c4b69829b1e62178c02480451e5a2a5c2e086a10d4a16bc6e6415facfe3bd4b458edc80533b240af802902ca0804751825d1d49080615d8efd074e011c3e78e6a82cb196c32896890abe1c9c4dd82ef003601ccb53825080531bdc045840d0cae00a41119689076e1c9c6f284c302ca209ca23882d1c3a37ac3f3805904020e044d0891704a2380c00d96af05a21c6c4a286df1c2a247c3a6884913121e4a100c08b02ca209c70e8029105a38643ed94471bd60edc2619689040201dcb578e031c2a212440841658052022cb4481651bd601cc100d43f2d69059601487272d12196c328816507020c120b2c0290e4e022cb448f0d0cb619440b28201060b268412882ef0ac5080604588691be2054c6fd87cf1e1a382c0f083ff03ba101c20683b3104238641bb83530402053c0268dff0b161aca100c029076e3c343e7865b0ca2192432b85af09de16aca41855882cb37ec70581a102a60ffc2038649081a195c6f481d102ca0ecc4108e190b660de42c7835516b905960a98e0b0ca2195c4d08e030bc216fc5b5402981163c3470584070c92103432b8df3040237ac0148de9033605946fd8ec1075e074412d83891dfa0e9c43785b10b1a2da20b2cdeb1bd2382c0cd8df30ca2101c2068657104e178c1dc8e1d072217040e68b6a8053022c1008deb1be63c3470587cf08221944203840d0cae21a476088270bc60ee470e871d072217046b6802912b25abc70a8d6f0f16335407883048053022c4138e1d1e1a382c014804d1bfe059443e4201811637cc100836d1d8221a60258efc86db022c7868e0b03c2077c4139539037238746f8871d10d20e044368dff06da059401d800b031616ec43ec82d21163862436c1e103ba01341eb814690d3194432b81df26f6063403a85de8403022c7868e0b0f9e0ffc324840d0cae37a410083a71d8237c4416837d1c3216cc2c783570d6734d44268d36874f013c77e4201811637a47868e0b1bfe0594100882d1d823bf400588211bf637cc0f08407081a077c1d88e1d03260e2c38e85bb0d6508060b2808b1e1a382c6f4803908ea37cc10d87cf0dee386437893c3121e24544cb8201104e387438e87db2922217c1ab874d1c7a37c2100c08b07fe1034760837903af0aecab8416581163c3470584c3098e2e44701415f9d923c3404581e103be21a40b282290e063bf415d804b2cf6002c014823b068a057cb62886f1c1e382c6f48e190dce137ca72858d122a22449c18997291652446f587db1c3a0e9c0c48193032a22ea0afcec902ca1c0c15d823b068a21a4b3d8f0d1dfa013c02585b50052002c0238229060e022c328865715325a24a2a85e3110e08040af8e5f1cba393c7328e592d82075ca2442019d323a447338e971d3e3a74373955d0b1a1f6ca3d415f80a2057c7cb8f611cf63e74b608197279e5a5a0afc15f0b823e9c7b98e850dce55740ebd3612915057e0eb81dd03be057c10e821f14ae285451d84290402587a0afc15f1d0a21f4726415f80a216d40ef888d1cfe3a0c73b8e232d821c44a24858b211611d404a891918d6057c436488d90fa39047248e352d8251243ed886a90fb067c0288095134a3d947b796c1291221f404048878ca2195c2f1802910de382c6f48de11bd6379470e847529161634085809500b217044468af310b905967628f0d10d2022c66e8a991d9a22e47cb816500ee3dfc2df84d51dd600bc0cf80532901059678688690116337454c8ecd11723bac0178f97033e014c328865728aa3e9c2f1816510ee020426184d5131e3dfa0b2c5c1033e014c9e088871126516c7bf93a113420b4417683811ca6526c0b24a9983c2194432b81df00e60eb4a3148b984ee3a8a434c08b153222e44348eb6917337ec45c8e0e9533022c77e8a99001626ec76d4f0d81160ffc2068f0d1e4a1c0c77e82bb009608ec1bc882b15325a247a84a999532383c6f982691bf53d4632d8f251dfa002c32896d09e4b3c34045865b0ca23b04b448f511bf622e47928e0e9ea3022c7868ec12d12196c3288f511e4a3ada7a8c08b1e1a3b04b44865b0ca221a4792c3b709e6156a760cec11be237cc12d8dfa9e1b022c78688311e493c3632d86491dfa0aec023804f0a8a3c32792c65b0ca23374b4496d10ca2196c9db8cdc9e1b4ee43c14edb8ca2196cb44855e9d570134a1d4cdd9d5633747074ed1808a) (ReplayFast.packedGroup 6 0x210470153838d2e24929b0c98706f54d6e3ff813d06f54c6e394881ea4571d24284521b82d203aa889c7790591428614a875aa11708a41bb5077a46a55fc93c4fa7896615727cec9b314ad3e46114837a9eff089c7444f7b849a4d1a7bbc6412bc93dce03793a29edf21446834f698c320ed49d094749ecb210414884169ebb10d411a87fd06ed080e0ed931911a2080c47b4e8d8e923a327acc16f29a539ee3b2828b054903260648e7a9eaf228c9974f518bde4cd2077c1692ba103ae07780ea9e8b4c6c1034f418c1e15eca0a40f181e2529a79ec1e106724cc279cc61703a53cd63fe883887d704fc1f54f31a14258c491a4f29848a45ea792d6491e3b23344534f17892a151a789c0a10a913c369ad876c9e0304b409f80269deb05c40794ef38926151a775d67104251e6e30a879a9dd305740d74ee780e64e8a76ec245078648d276dc8591d213b3620583fd082239e2762cb9902c62cda75bc40b07fa0dda752c129004d3a7e5b68d6b02b6311274ec66b108d3a6e19d87e690d721ac2b04e9986ee0de474bc04b04793a5652c8a5d0dbd3a465898b170dbd32ce3b28cb29d1b18ac41c4e8b8cde19cc600475b8a321d6a744c339004d3a163fe88349d0719ec249838f9c4616ba101c2e3071e080a73fc7490fa139ee33f81fc9ce30bf473883008a2b145428b82969cf34d0483b84169cef011ca764e6b888239aa738c06f122d39b63a487d69cd710fc66b4e6788fa11fc2804e6582c6080a6ffcdff06f9397e33e81fc95bf120456f4e5dad92498272cd31b08c9394e00e818e9ca301a49c84e4f8926150a726c361082d392605094b49c83050c0fe48938cfa224a70ac6211c2938f648284649c6b116c20b4e31808e528250ac4371429389e0b1868d040d388e32985429c3b04f42da4e19930e08f4020850a9c2b124c2da4e038dbe37cc12683b09bff102c1664dfb8fd625c26f9c81510321b7a6f8c903119d37ae3ca87990dbd37a619b91129bcb10dc9894de1896614026d8c6970abd1e6e25985e48f2f1e5c3cd86de8d63221caf64633898a1ac204ec1dd01390c0e31983029adb1beca914d358e6654aa675c05d29091e1e0068786911b1ffc44648898a262222434c45710d11d36342874c8ca31c3c3284563931e158a66ec0572da92156213885499ab160cb284c878af65912102c68d04092e46212959e96d70c9cad54b6989a2545a258c061096100d601a94e8866b087c19a451188f2144247dc47911f522ee21488ba96bb1a4ca344af78d2628ca359c42d0d652bce33b94b495331c94a2c45618072158254bc0672ad1295e2159604947710e4abc4a158cfa565215fc047057d269603a9546928b01844a2479188ae523a38cc7ad0e320b743a78790932f10cc0fc40f38d3603ca2b6c7050ad9263e23f96d2930f013ca5d495989fa486a492c077131d246602793fe922b115cb3248bb8ce259e245cc671267659e2449d31303f6025c9b94891828207f2446c33702865a4a445c66b023e10b40f54217902a2064b3b40f388ba03cc10b488999d61512443c0bf2c4921fe060964e90fb0614a8a45c98b92081a437c68d02b6081a436c0e701fd21a6191846e9023033410447c78d361e4e073931e8e9b17b499a471b8ffe576a377c17108b60eba35cc2fd0602025cad746b38ce607b22d1c04d0b46577a29cc67f03f50e0e1c182e2873714e429d865c87330e6c1f783988cb71c0c160823c8adb01342b646518dc65322324c06912e516aea84869709ee1bec2f3921b0cf615eca4a45638df613bca908077094a263425bc67b0a264fc2206c067021e06dc0c7436d80ea527c2eb8986860b0194780429b85363dec7bb84d91eb10a6e14d8f61099a3d7214dc4c7098a3e22118c1591d0d057e38080490a7e188425340d581ea156a03cc6f71dcd00ae373848c80533b2401480791d8a5ae406a8165053601dc03c8ec501aa059414d96b900de00aa06ac0d51e6a09dc76e40d584fa3ce2015cec50cb619442b1875300f2103432b96b90e5a057c9cf823104fa09bc7bf8e5f1d323bac23b80570e06059414d8e410036002c015809527aa08fc11e836906d60a6473f87e7032e042ca5882d101aa2224445888110c2247c43d86ef0d725b54040851d1eca130c9c4423180f2057cb618e8d1e523cd478982770e263b74257870302ca249414d8e3110fe002c01580811cf2065c738415f82be09fc13e8f2082bf5a6c79a40798116196c328815f02ca0a6c6f68079046201dc037855a80f3209c182815f02ca0a6c00586f7047e022c6f680791e8a09e41318f571e3a5abc39383d706d90c16045815f02ca37b414d807304625abc14d80750cb61944036856284030f5c1f1818c80f3022c0af81651bda0a6c03c8e8d1c4e09e41318e8f1d165abc393807700de3a6c1008e951ca23a5c26a90cc80f301e420684070e4e0ee40af86f702ca0a6c005823f011637b4393823106d654e43908f170822101c17e87250c92195c418874107c216ccaef969110925ada03cc15f02ca0a6c00594ed0dee08fc00d808b1bda08843288649081a195c10085e3060a54e4b57836b0b661f9c36f87710ee65aa4aa783d707c60db478b884900f201c4736826307223ca42e18d6e80f30a6c25b807886db1044203806f06020942182c6f702be059414d800b047e))) (q (ReplayFast.packedGroup 6 0x20dab8ac7e1100532ceb8a876319655c56b8a8cc6af330ef472c57978e061df2b9ac4252e6a5d1ab75c3f306565bac171579588625692bc9c3c1072d56262239588aee310940ec9770af23047421281d92ee20d62bc7cb91088e0cb417b563b884a0474b9f8b90a69f1094ba3934f2c755e361fd82ca8fcb1f942c18342af170cfc1d854cd8c825332bc4c5850fcd5886225962107395df6212977d173d5c063459700af0f1d743f488469c9319ec72486b29813048460457858c32206c41d578387b611aabb6c3f306565db2b9ac1232e695e0636187a2aeff0cf41d9577d823a4cbabbdc43f088a35cabbcc15b035d58aeb1588f8aeef1a346ed577591d223dc1c9828904860beabb9c7250dbd24d61fd83b286a30d441a4893505450d1e2118346aee3238447c576fad3e335c2258d06adcf5b9c45243479142229c47b88cd068d5db61d8824305c90d1e1f9834705455dae310883caed3110c23257678fd220d2bb2c2c52ec71c0cba8576184960beabafc3a905f55d76163975b808e5d6637e823eaeaf0cfcbaac7f527c55d4e69f884d1a815d46020823e9ed3206c0bc8f6892c324644b09206ae9f1d742a3509984e64262ba6c17928631a5ca18563b824658eaba5c79d0fa95d263fd883cae8f1094336812303d5389e2248e26ae8b346cba1c8511a815d06391881ea9af013ca6b573f914a23841ac573d802e051aaecc1630d1a0e5caec8206a7bb0c7c9ee573b91c222c2b9cd7391a1e0f345b65739878e0efc5af5737ae6e343c1e48d4cae6f0efc1e18d1aae6b4d3c1ae57338ff61b7aa99c673085a54cc359550b808e542ab3cd67923415cc6023804506e95cbea2788baae5b1074152572b883a0aa2b94c00b02915c9e1bc804b06ed5c963478451040d5a3e228968eae4719ec2a586530b6d5c7621b971cae4318ac285571fae0601041ba55b18ffe56c2b51c1532d455c7609a955b2c494eee9dd8d4d078e2deab8dc42f11515c661e390fcae2f1e74a3457158ed6371ab89c5f71b2951262599448ae23261c2a354498d2e512244fc8f1113e06cab87c15d02b231cab17d62f05fd4dbe305857b09264dba11bc13f046e0deab86cabd2e17214458e57099572214458c5629852658a2b7cc22504460bf2078c0f12df15c1e28c93f0ae0b57641c9570386ea5b8c11e57019016212ab7fc3370ffa1fdc701544d90825132b7ec79f0f421b7ab7dc18102f6009ab28d65100e60beab7cc2ff2cde092c01356f78cf65b0ab7ac045008e0deab28d65106014e3633d938cade73fa47ed825f1fb15bc63a493be87d719fc21b83eaaddf091486856ed8b061972b75c243075d5ba645896e7913a06baadfc55f0aba1464adf418588b60612b72cae315ce009a99bc1dd266e19fc57356d38ffe19f4b69555badc6556c1ba508b8fd2422ab71c3750e0e0de2b70c45b07615b7eb148026adbb10ac1549401a802211a71ac3371c695b6e6c396d990a23722b6acb7b10a22e82acac68d0be25652b69c1432d855b4645a83f692070ddc3818e98835722c444e81aa8c7317f424385930c7214ca31ec03f029114d6154955f119e18f44818534ad933c741544f919f220a8ab62c28b05455b0e306931c9f2304647c856c18c561d2441e53b7a76e207ab5dc851182d5ae64288c78ad6f3284b5ac85119915ac633d8542ad5f229444e81acad4f1a6ca3456a188ae4c5ab4fc447089e35cab4dcf1d05450e0e45788b310ce235c1c1569784ea48faa99c8ab2a655a56226844f18f15a4e8018ff104ea402ab48c28b05ed5a2e32a86470b615326a648fdf22f609ac8d0568983aa072c30c8192acf715e42e4c68d0b9155deabb81b4ab9f19b4b3d51f382de53ea7f9cff323e6573c80d4ff39fe609ac13b91e0ad0b260c4be567f8cda107cb3dc11f03d559e612f917aaca31e8448b82faac8b4e4491a552f886a0d84a974ff39fe6097c8005605823e595aa45c4350466522aaf6c013004a0522af2c45708d9576e39687a2aba709e413e8263249540161309004aa6b54d445855af885a4cbaad5c58110261fdc74d559fabf21d6c36f55958af21722abec6190bc955e6264903eaad30cdc1d755478c8607f2a9ac89d036544de89d8843226d54be1598416aa574084421901caa47084c036931eaa4310d409f80c503e937f6a8b8dfd04f63842a8bcdf91e4609fc79b55159e463bdc1338df8a9d312cca72c6970ab13ece20582c49f634fac9ff4faf9f5e3ec413a8fb2a9a7534c139826722c1534e7ed825b1fb15326a64826904ce3fa2a64d18104fe3f6a98dd435263552ee4219030a94f10b4abe932ea9430d8c20b46078dea181a398c61928751bbe0b887310ddd486e34d821324364c7aa4dc27522c11cc61d98731274601bc10754958c32074aa48c067031d522e01e82c4a91324fc44d548586020bec396948380d2245aa3fd5d907394476034911ca6f30c6c1469378a8f70f3c4f8537988ba4de299ac5f126690e5646888e905ca21241ca4185903606141d9547782a6084a720c67d1c815056aea9414a8c71a3c9d6545b80e652caa2cc67f29695126a6c85e0a87758f49b5939100e61792a0ad36b2c6215729c3c3371eba4ccc41f9386a7ff05744058398a7770f3c1e18b6ca7730ce40878374a76f186441e53798f3a4de20f3c0a103cd4e1e19b933308b2) (q (ReplayFast.packedGroup 6 0x95c2ef40bd817a009a0aac33902a95ab636596aca9e71c0cab253e3867253ca658c6c319611fe63fc93e2acf359e48b257ddacea1e12bedc93f0b255f6645181ecafaf024401e81029d4b011475257d5a5da4bf426b9048a8d751ac2ac57d1a39a1c4c8db57bf8e02127abd9c03f1d4a0242bcfc03f06f95a4e8c8917f04b245b2456c8ad040d39361b28e4ca3d347a4bd9979f04be09dcb4957b3a3d209fc1349692af3f3fd413591e2a3d347a4bcf825b04e65a4abcfd24b04ba40b28f4d20123d2099c7fd5221a4425e7c12f827720115e7e7fc826b23cd4886910905104ba498a6ffc435009201346ff523faf3e48d491f827f20015e7ebcf901b04d24042bcfc26b04ce49e2bc8c4c10d9e161abbac3392ee95df62ec8554aeeb04a408b576faa9e0df2bb6c06d00de55a2ba9c5010e021e12b9cc25b22c55cce98c93ac9d1310dc0ee93411d12105a29cc0c10a715bae3b596dcab7b111cade56df817e041ab54c643022d58d634285c49ca7005472956278cfa28eaafdc6430fcd57c6ba3944f1c4d50d60739666a863039cb3453978fea5cca904c51301864e5a902d205109248229d7c68f263226e4468820710960b940a995faa1cb116c3e34f57888a110c63c4e7b889a21ba3f7c3090fdd0b9eba982e7086639ec6ef879318f2563c0ed8d07089a58447ab8d071ae60cb41888cc90456108c14590e4a69723241524e7b909a0b9c21987932c0e31dcac781db08a23414b088d71065a39ec7abc0bf064607d49b48405058a3c76165804b2b8539eebd98cc708460c241458cb32c3d0b9e17397528fdf0a2c17242e785ce1e4c3f78f1d2696305c63c8d732f3e0efc73d93af1eae56dc5d04f57865a05647ab8392a75f090c1228d0708aa57c27abc11d084a3d5c4754e7bab6e33241158d73065a0efc3c98c792f3e305c21297bd1cf62e8422a80e9023a05641ac977511b94d2e4268f1d8fde0b9c3c98ddf182a31dc6b883bf035656dc5cf47ef85ce1e4cbde830706460c74bb787ef1e3a305c6648d071ae61094115828b065a43963b2961e9e3b1e4c1738323063a21343f74e7baede5ce44268c1719922e846838d7304560a2c19697908fdf5dbcbde8ddf182a31dc6638d051ae21094347828b077e0cb40d5979d11ee2e7c45788eb1142389c10395bd2e8e37640a988052862374a173d75308a61e4cbde87ef07763c74ab58471083210c4183831d05ce39ec60b8bb5178a2f4c228868f21c939ee4268cc91a0e08ac14586730eca5a5473d977d119a0d2c4d99780a1cb1e2c1dd822b21ca32cc87187bd22d5439614582a52c3e2324bb650e3930e585c3a8d40d0a8d0b9e18383bb2f7a377c60a8c772f66331c68284510d1e0a2c33983471ed2028405480a31b8e0b9c4c396170a8d0b9e6ec916b0ae224dc173800301fd0b9e1458b1716260c1c06680e301ba03e48718dd30af2439428887510ec20b9c997d6350549439647e863f115e234c480820b02a65baa871c6250276075278ec7ef079a4e9a714c3cd173d1fbe3f7896187b611c23f7c4530f265ef41838323063a38a41ec956b08320ff43f789611a0e305c6649695051608ac33987651cf6587c46788cd10e626ccbc087e90fe20d3c6ea81ef0c4a0284054883d106e3724ab888190a26480c9d796a892c31e4c2298323063a38a41ec956b08320ff442687efaf7a377c60a8c7708a21a3c18387ef162e2c4c08c81231ba618940e781d502d605d407c80fb01125b7a3f7d7b30fde5564b0b957321ca210c87147ef8ce6331c682828b1bbe1fbcbe8920503de50d49a580a10152480c6e38843296a481c2a3867b2f7d1fbe663828b162a2c4458987890f1a21243c7920910321fbc9018cb3108654c41af896111c6151c46696268fdf1d743c182a52c3e1474465833122d623842b8835f126e1fbc4b84e29863a0c8c1838e291bbe341c60b8cc917421094115811d1cf63c749974e29909a0c741918793182a31dcbd98b9f1a0a331c228828b2f220cac22983db1c5106ae196811d2e765a8c12e81aaae7f048cb9f9746ae770cb4212811d28c65cec1ac56a388a20564b5157d3877611c2bbec4250ce61d9447b961f13560d4cbc047938d36115c3c956a3ae0a518a714cddf182a31dc69f8b9f08a21a3cbbe88a1263221bc10396a31c515f4622788a111465db447b57cf865a5e72be6d40d2ae607d274fcec51d3d321e33e8c86af9719f40fd57c98f5e4c12b87c84322113b16b878ec4af8f19f42d857c5818a5f0e09981f4af83216455e509984b645aa7d7cfaf04fe4262851d093214609dc7d757bf8e0a200aaecc4492bb15c06225880b2e024facade5585884a19b4ac257bd83b2076c5da57bb8dfe200abd5c67f02665eaabdcc69b28ed3bae3ff95b286a31a64775434783b20d1c1a881ee819310e406448918cfa10e40628890af6f112cb804c09823a3022bdac3bf1e515ece1158cc68357112c34781590356081abd8c81b03155ebe1159162af07114cbc15735865a5cd2bd6c41b06b95eae06381f6ab3b5674bc057a98b021972bd3c8130b02177abd2c813102e57e2bd1c67d27e10b4e1698392a3e703ac8f980268fc71cbc3f157a18242595abb6c9bd11a6212c402976caf3f11242288d72af3b0a2c21188668f8710cc3e15781884e211a9a5d34b0ea65e02bcdc81b0c1a) (ReplayFast.packedGroup 6 0x209441088270e8e1bf43a186f70df62cf4693838f1b6e5664656876b16823692905c843207a485413992b29b6f61b4acc8db70d5a32cc2fc98669b6f5664c368589286e4b3c6db8cc70bfa45140e99861293e34fc905822b30c54b3e2fc985e871f349c59e86fb0dee1d0c37e882710422094acc838f259e50dc6e9d26f1ba50e3eacc838f30e2616c6595871871e56644278ccb30d31dac6e558679b4a1dac656585f909e36ea905c4e109aa4aa4139920aa977617cc31825b2975618e4218ffeb0bf210c81e900f098e249482357cb88665f2a967ccbd0ed636f2693cb3d0df61bdc3a186fd0e8e209c41088251a4d49be4278dd6a46749bc919529b9a7e49964278d429a4f349c2385223885e60742354e29971a2d1c0548b2e9a4f0c8c96798611c52618c693926530be2e1c911921109c23ff2693cd2716c201fc94d9054b0bf49941158b46a4cb4a6c1e692c89c53618418e832301f61ab4932985f1c52619c1e68b8d168e2e1c115856522d5619e6968d2716c215942ff92fe9c5338a469f585fa592619c95852658d5a617c041907b22e261dc93292c930cf4b0c84086a10a5a371a932d26f04b60d4c93292610d4234fa967c471259e619cc31c1d3075a566eacd8ffd205e096c806559bab3609cc13391eaab37480c12e924ca59f11c41c7943730d245142a380fb25373fac0d491a2a28b2e545cf85f9170d2d0e5a18ca724f609bc9014ca784f209cc8fa4b439ffa40bc136952a967b1bec37b86fd0e8e209c410929b259e2cf48a28fd71683151c07d8470967b4b3c94d86fb0dee1d0c37e8747104e20844128b3d286e61ca1c7c67b071d2cf63b29863286e2d046558b3d0bea17ec654959b194d2d06c388b450be617e45a1959b168161e633d85aeb0e317fc2fe85f71976566c660505f90861ea48188fff20be096c177900ea59f209cc3892ceab330c8cacc58718eca1d8c2388323109a32da967c6f70e8e2094c38526fa59e096c9375877a562096c92c587580d24e8ac39d85f10ae0b9ac38c6ad10ae21346e48db90acf159c8e25145a28a4844901923310ae138401881a926054516139825d005e4ac4967924d09c2215c1d69303033e45127ebd05d20763ff481788570076096c80683ad1fae068498184c7208a532ea4c8924a607162ca65529b90422094981929ab0db61acc369224b0df210c94e586d84e64152912c843244961ae42192caa4cf210c933529b8dee1bf44138821104a488c964986504b609b482a9265253601a418e907ab0d3488c964986504da415494d986781f6151a981c8430f7a4c0ac32d22304e64b22b94c0172e5156662189598b0c7030c19182c8b0c310bcc0e846ca5cf4b9c42192e4a0ab414c4219054b0bf6074b19585b8cea616ac2ec94f0d4550de33b94370d49616e35385aeab3719ecacd54a58cc21a14b2b94a50d450d4622b8350b0b30f94b605857ab5e6156a278206b0a72e44a27886eab670cdc1ea95b2b0a308ac8b5582580de4e6a105c4510415428ec12855c9f5f3ebc851478783ba1e1a732c4491cc959ce21995e481df04ac0774e8b8cca3a2a446c437111921a62188868ac531094b3940ed81da58a2bc4c3412f1142863cf90a087ff1044014875d07fe0b2a08dc4750235236e22388da8d735be435c49c588962712ae2c4392b894456036911492ef11d44bb48b9885222e2b16c0752c59613e21b8f011efe0df2669c44b19a56136138825924bd5f6621497d9115d574ebef95d2b097039c08258498bae60a2a35c69728d5611e2228441087e336ac22c6c90dae1e12bfcc47f04465fe2c21d8012faa40dc26d9050b0830ddc4b78374b07f10a40f6583d87f20ecac1dc5651b0108ce09c823306e960e6315861909814d6e1f1935ab06f005400580caa7c704a49f15835a02e097491d5005a00a49141319024a00b09e48025833a02648dc13392708d0f1a1c344868518e960c6221886eb05f24942ae582d8c9e19642af582b8d2e1782c14c0750981609e39986deb04b36c4260559f875a177a813d0250992409a963d2af09964ae26ffd2c72532406413f9276846b1ff411a470b9bfe128211ac2350e150a4636f82912b3d608e36184c0b04310a40f5581f9b0217e46c9581d88060fe41bb581b826a0752c0cc53120d5605e0888148b02b09641379006b0070884c0158138c461422c08c62b0a11545e7f98e4d1e6e37e41358ef69bfb37f4a8b580fa71216d2c06c64f0cb21562720c4371c8105562bf8154b01708849df58099fba464c13591788ff30cec3fc4735896a1cd271ac1df1c69601eaa182b90a8d37f66fe827904fa3d4a91fcf012625402e805923eb00b107c0f65801b0024b8c26592f4b0070894163580189ae138c96957ff8e061e12bfed5430a8d5fee3ae8028a7c7160c9f157f98e6659dabfbd63120f654b2bfad389093e218c382837aa58f4b1c13c827b20a14b1e815827d258d5fce80b826724755fc637c86fd06ed5fbebf284a0afdb1bec25257ebafd62ddc2fa8d8cafd717ec2f68b789bff013c6ff57e9889a336abf3c429062622e2bf2c437027e01240fa55d3a3e248f412e9018a017574c805826504f6400a805d5d32016098481657e382925c0ab46c6c72d195f8621b8f7f06f20ddc1108f00afbf5f7c80482591ff15f7e137826323cd0ce633f854284af))))) (q (q (q (ReplayFast.packedGroup 6 0x131c7bc46bf9eb63d7c2668f628437130c20986590c8e103c32a822108fe1afc10d804100d64b2c7c989e901f603e42a4809f2712009c9678f94a7b3104c2008239047e1c0c16552cfa846523408b4f93a59e3acc26186bf04364b2c020806b01224b2423f88410cb21054200864f0c8e103c32a82210e12535c90585e727124acc3f1872b027a4f742d984731f2613949ec8f0aa7bb50a497353d984d209947978f2309ca072479946bfa59e4b2426186bf1ece4e244c88e0da59208843848e09a566265678782631e6d264632c8647074e1efc2a4485f84ce3d4a35fd2cf09d209ac7af82210e124acc78346bd8e9e1e9c3b6421ba59e4b242618e111c02535caa1821b0dca1ffc70d421ba59e3804905872b1c2e088438492b31bea130caa1858927121474a6b8345130e0a649648e1104361af435f8e0909ca1ec470685a51c361fcc4ca89830eda4f6210dc221259e380438492b31bea482c3958e170c9e11fc32388410cb210543f18e1f25923844704821b0986550c2c4920b0e1a535c1a284e51c1a169470d87db0fe6264442f874f27b3384c13283a71bf14bee6fa82651bf14bae79982651e154b9ea4681c906f14b3e96584db09c612142618409081e38247ca804100d60244a1181c90baa3d341348f06a5973b1c964c2210dfa48922eac9a10baa2492962c031117d4ace420883f08fe609a3afc75f000a25c2933c04b2a91496e3e28e08a4671b9c2719452a44b210441f847f2ee5487e1348f148a6314c42464f959f2a3d8c26d8f8a9f2b137c2728f5e9f27104c20482fd081e0ec47ca8f2f1e0e3d347c9838b0f660b6c66c921f272a090290ac8170bbd484690884cf09b63d6a908cf7909923d7a905c841107e088423e87090dbd4516375858b0a5612227b8c6e70dca3dc282fc3e127b9415621981f48003131429586ed095e00042464fd78f561d3c150876c921b19ec48685b69da35bcc13b826b22c136ee01f8ed09aff102cbaf4d4f823e5b9cae74d2788620c942374c8b8d2a115c1094b9b82b24eb41e096e89333144c4cc495386d6542a301c9210b7e1adc30187f31326254a2dcc067007e16e24b1c0c10a8d1efe15c89868e8f0ae473b45d98e3e4f621d6c531006e322c4b1438f9a9e2e6c37d86f70dfa1d1c4138821104a36ec1c7920b075a13847eb94bb30c6206c136825b2a56210c82f943b201d0eb6c36986520a90e3e6a78b9b071e1bec37b8743104220941d692e710b2213442b815115ee362c243985b1b250eb66dd8b9b071e1bec37b86fd104e2084391884d10b217643df921130ee0eb40348917229a206c6cc95090b7e4b5a3dfc8430f521efc90a928925d6096ca8f925a8bb32e6c42c884d10ae17643b1838f0e8620940a88af71b1517666a784c70dee1bf441388210bb24bec6bf92328bb3353c26384d91736216442688570dee162c978838f0df61d0c41088252a1217640a88d271b2536ee41088270dee1bec41292c91a9e489426c92c310864b126c8d16522f609747ef4d7fa93254226a7cb9b071e1d1c42c884d1b012e6e1c787430e8e35fc6dd9145104a208441387470dfa1d0c37b86fb071e364497392b31a9e0f3c9658b9b0be6499c5ca985b173d499e41288210dee1bec41387470dfa1d0c1c78d9125ce45149598dbb1a9e4b2c9334b9b9b9e4d6c5cd52cb8bde4aee4288ddc9a9f353c2f78d96a567209441088270dfa1d0c37d838f0e8e1bdc8a28dbb1b224b9c40d92b31a9e17e43568d9aa417482c9088273207536de33b95909b230e3c41287431b2236dc95d52bd9b36213c6cf52bb890e36246cf884f293d36de2c4885b10a2054457b8db6a5670f0c4288d749b23209441088270e8e1bf43a186f70df60e3c8a28dbb1a9e3644933d35b30e136464128821104e1d1c37e87430dee1bec1c791451b76353c1e792bc9a9f60746c8935b29c22df403f83c71a9e206c6cb85f720aa024403380692ad136ee8a288251042209c3a386fd0e861bdc37d838f259248949598dbb098e13849658d9126b653849338843205e267495d52cba44a121cacc8d88a5671d1c3a1838f1afd36ee41088270e861bec6dd8851259e4acc9658db6b0e321446eb52bd90a22e8a6ddc8250df64514a708821104e1bf49ad86f70e8e1d0c9649871256621446dd84c709c24af44ce9030b0e31d1c3a18851259e36ea8a2c743228a0e3cc33cd1d10a2350a8a2c7470e860e3c8a28d7f9afe21446dd5145904a20843a186fb071e4514c338d9f109e616c6cd5867904a208441386fb0792619c933586f90a2372ac33c3c9259f209441088270dee1bec9648843256213649615145a28a20943a186f70df60e3c9678d9f109e50dc6cd5599a59217e4a4fcaf71b354b3e8a292cb904a1d0c1c7885b15ee0542912d2cb256545164128821104e1d0c37b86fb071e45146c883c924ce4894965c84325614b26c3592c8a44b1d0c9125267a5964acc26c92c4a28b45142438d89244b21446db51458fe24b9c95985ef07920efc6cb881b1a9d36de6e584871bad349e33a85ae9683096c8034b3d84560f348f7438f8df61bdc3a186fd0e8e209c4108723104a2cf4693838f0b1236dc5a086ad259e48942fe9144a44b61ac912825b04da499c03493a3063a61ba967d599010611c418e80fb20f6151c65985f930d6489412d92669683) (q (ReplayFast.packedGroup 6 0x14ac23a8e110e1e1b8c3d587890eba11fc7a6821b082610242078655060e398c1d687d319ea378c71082fd008e37f4038935d28aa1ae443581171c3e386c1b4875f0fe234b2002cebd0f561e243ae8f4d043638643718005060e1f4c14f852b075a369427a8e2101ea3c1c71f87071bf6392a710c3070f12104c2048301274233d416e8e56853f0c1c3d587890826102414f80f506024e8465ac2651dfd0a7e183875d082610041658e370a5e0a7c65a40059d7a1e247a6821b1ee21b0c3838f491c4200147594e2180d6196426080f91b61001610d8ebd1e9a3dc43838f491c321c3c27a8e2104363af40028dfb26be035c786c0fb1c9537ee7869144800b3af4295870f0dc6086c7cf800509121d3e9af8e20800b11d438786e30e9e086c328897b26be37ec00288be9e931eac3c4875d0c8e195479387d31e8614ac6d284f51e923cca7b8ce1900823af43d587890eba11fc7a6821b108220fc11086df047a3c1c15c8f270fa614ac25a8da49e0f010411e82990dc63af410d8f071c6e14bc32896850d793c1e020823d05321c3c3718ebd043614ac35e89811c4325ec4b24e1980823af43d5874f0eba086c7b386ed0a56386479b8f07047a38c414c8e211c853c1e3838f069c333d9c3c48f4d0436191c32a83070fa6369427a8f991c321c1c7d28f498b5e3c7e2c58dbc9c33086c7a68da5060e1e24204822125663864787934705b633d2435c83f0e0e0dcc4354f0da6be3e3a740c7371bf9398e16882db274237d2730c5751d71396e13e8f2a90d720bc78f46b790825ffa003c6e70ac221ac9af86b7000d388678685308aeb3af472d8f4d0952086c4208659107e193c1108f750aea1bf439086df002653b46f38e210f46391e074855a9c43104c20087cd059638842958f6c9c431f3479d8f4921923c5413180f51c25379e420969c8aeb396c2ba852b0a5a379c7d081651c85379e6f38f751cb615d429692e69bcf3dd472d85750a5614b46f387a51e9a086c7b18fa11c8e38c407b87071cc63e54a294de79e9a12a432c864f1ebe3e847238e6125cd15d67ba8e5b1e9a12a410d85751ebe379c7d08e211d263cdc86487c11e1e369413085051ea611cc7834e219ebe3e84376821b1f163c3c7a480f71d02390a6f3c5751e9a12a410d8de71c42369428280f91e9138867ba85751bce3e2c7a68f5f0952196432787b91e2a09ac75d8e129bcf3d342ba8f5f1eea396c254821b1d2643247b880d7121e244c9e0893927b615bc3dc8f148aeb3dd47a685751bce05947b18e4324663dc471052e789521964327855b1ee3432472a8f711dee09f407a8df49ee309ac13280f51bf1395671982651c5d379e2ba8f750952196432787d927ba3dc49198de701ee38bc13580f91bc5379e72a8e2104d603ec6f352338952196432796ce9ee312a432c864f1c86398607b855a8aeb1e947ba8e5b0952086c32c864f0aea4f747308fa11e1e1bb4740d4570a61398672d821b1ee115d672d87a50c6600dc7ba8f4d04361c0c7b18f711e6e15d473090c91e1d15d672d8f4d0436191c32a826304c238447a984731efa4b9c7d285b71d0212342c889131b7e24e442785749ee31c4c373934c8c6701743194e579cc2395c1328e549edb1d245634f5f90825e5a72dcf4d0952210472d8f670dfa3d7c9198f6a9ebf396c7b38f5f0952210432c864f1ee21e943d587c11eda3c9c178c7210f460bc42ad4f719ee23dd6254980c9ee33d243ae8e5b1ece1bf47af8f4d1082104c41f840104421c8436f8013047a3dc471b82cb0a5e1f345754f719cb63d9c37e90c91dfe38c4793826301ea38027a4c4a91d2719649f94e5b9ebe3d3410d87131d26396ca29892312fe3d247938f6312ca3daa7b1c8410e060aec3c24f49843609ec13e87c51e9238042398f710e753a4e3898f5f0436527c793827b04fa09943e28f491c023bfc032847328aa3dc47ba873b12f24f0425589450b7616f47498f63037e093e1d1824ea93f12a407c8e0104d63bfc864980ca8a70174a5453dda192156a9ecc72130194f569ea980ca5cf1b9c3788fa4a59f100432383690386052c07d81fa8a6300dc29852338efa1f24c06400192f625e49af93c1000148462bc950d2cad399e3a48e669e3f0dacb458802924316f478f41a18342248266ec71319b93e567b8871328653e4ea2b85608ebf1b9c3ed873b12f64d7c919848f09121d7c7094f8f92f6194242fc85f1e1d3e2e42082ef2bb53df602595369e5f11cc41d4f0790863e926f7c84d17111afe3a48d8084373c1c7be94d70986550c35f821b1e5e511475c8def09aa3b0a7bec6bf04363de675c8def09963aca7a6c6590c8e15140b285429e5f1004323840f0caa1ffcb6b85b29e0f3b1c10d86bf1d72135c6f746bf8d7e0194327821b0cb2156a38dc99127111afe020821b0986024438d847d0d9208fc2618401081e1afc90892e710563e047b384c51f1d1c6e2618041012210042078f070e364f74a6b4f07898601047bc801d0122086c200840f04421afca4681c91e0e57acaad82389e0f01042618091043619642098f790d7e0724a118409013e03e406d93d92fee3c1c75984c51d713c1e7978f4d04c23c1a7bcc0410986103c32a8221004e4b3c38dc4c30082024410d86470caa1afca6b871b2a851afe35f8f791efa13147c54f7989b2) (ReplayFast.packedGroup 6 0x1226002920b1f063e041d387271e56098c78142fd896a001402b829f05fa3e0c1d38e5a85fb0bf400284890e36264427685752a9d122600294d7096a088438492b30e6e122225ac00500ae0a7c38482211c2638141d384b885fb015c002870904420bf425a8e0509734b2438344b585fa015c00284b51c1a3cac13c8f4a896b3a0417ec057053e00143848221074e3e0c7aa92c92566487c7d040578a9212a4420800508fa20fc38493d5000a482c02b82fd1bf2496c3db8e110e42385a17ec05709721f143db84b5000a0bf490544b980ae001490594d70972122479b44b98e421ed479f4057853e0014905821b09721adc02b8f3b1e6e3bdc0b287211c663cfc5b4951527b654e448f8e73127206942b78f330a3a1ae202bc005241612e435b805705fb1c8417e405780ae0a7c002920b0e1a086c1318f0f1e2a3c640b282791c5e12bc77d8b69123e54e449c8e6f2d56069428e8f0b0d7313e49c446b789524f6470844b98e6e0014a6b848925f50a7e002920b0e1219643278221053e152435b86b91c2237e438385590e5a12e2383cdf91c224acc25c46b9800a261c3ae84130802152416586b90cb2193c06a46b9800a261c27880c327111ade00286b724151526002920b0d6e00144c8954f0e36196432785490c423aec28446058e5260322a4c0051322553c38d94d70e1211f44208659082a193c32382210fc613b42ba9394896b3cfc1318f18853f0a7c03d875d000a482c25a86051c1a4f6428485488c0b0a7c00289912a9e15d438d84b524161c2411086050d6f4b249ec460580f61424959885e896b0a7c03d875d0e6e12d42a4c0050e12196432386552712550c38d85491bfa254c2d7cf7d293912d639b829f00f6001490584b50a1115d60028709009e191c32a96c685e33df42d9429f80f6001414f84f909da0bc44c896cd2a9d0bc6002920b05e21cb414f84f929ae1224002920b05e21cb414f84f91329122603d8413082a10246fe827d2a2d0bc6002829f09da603214fc75d000a261c32c86472712030c2a440059cc20bc49d080771bc6088473082f125661b8414f92c9000a3af410d84891ece3cdc018852b091a1f0430244898442398417892b30dc2268414f92c9000a01ec75e821b0f723acc962935f12f609f46fe83a51e8e1c4439d42f1853e398496480051d7a086c1788f6700621bb4295848d122624e43de856e85e30a7c002826b04fe3bec43586b8853f3984964800505e23e8414f826b1e290a7e1788e6109123ea403b89bb053d122614f82f11cc2122478a93a10f123692244c2f11cc24b247d0826b00090bc61788e6125923af47a6822102ca1c0c7b192b3091214b472a8e4289130884730870325663d347b192c909123d9a178cf4d05e23dac7b1829e85e3398496480051e9a08841788fa10e063d8c70442fd84c63c3a178c005006201ec73092c91d7a0bc428586e7276a4d7c4bd8e61000a3af47a6821b053e09fc1358f631eaa3c5441480771376476c7d487110f621cea178ce61259200147a68659053e3d8c7d0826b1e2a4e84399807713760bb4851429f853e3984964800504423cdc79d826b0e064acc77b429f9cc24b2423f80051e9a20fc110827d04c63e847878f5f0d6e1cccafc40059d7a3d342ba821b0442001437e92c91eb60a7c1788f830a566034420883f0e421b7c7b68aea85e315d49648f5b0dfa3af47a6821b108220fc11081651ebe379c71c8f850a5a3db436f87230e7e38ec7c3429f8aea0014964829f1e563af47a687a50f823d7c7c1429f800a15d49648e052ace0a647ad86fd1d7a3d3410d88410cb2193c1108f631c623e0c71c86ed0a5614c44898983053e1e943d582f11f090a7e420883f28ce3e1439087cd15d61b7a002c5751d72001417e829e897309946fa42fd85fa3b2c23f8f4d108220fc11087031ec64acc36f872b0ebd0bf67a6822105fa3dac3818f632566122665a8f2685fb086c3878ebd0f621b9c39d897b26be035c7a682211d9605943818f632566395214fc00508fe3af47a6821b1082104c41f84090c8e19541108fa11ece38440b287031ec6390c95986df1e6e14b4787872b1f460bf416d8ce709ea12e404782611f3233c45a68f530be221ac2d78cee800b001414f8ec71d6601ac0208409081e12249d089a119ea1c1c6f1c9bb1b4b0bb4c164cf580d613d4a608091284607241d94707891233d411092b30e0e3b4a67ac22109124acc38386550c8e16bc75e852b0f721d747a68cf50fa63c7c7cd4cf599ea162c7614cf5a7421e746de44899d7a14ac3dc80410eba11fc7a6821b108220fc3238655044212243af872b0dbe1c1c67a8f1b1b4a3c2c2d7858b0fb236f26d2cf1b00d6191c32a84f5291a39bc2db952499eb01ac38a826504d23d0c791874f26a23cca4bec1c901211d3e3a791448ebf3c641328f3e89133b3c75e852b0f721b8c2448ea68d73210c78d44898e2a09a4110883f108211fc39586df0e0e3af410d848920ea4ed2244c21b007200dc35c9075043612242c4875f0b163c323afcf4f259e39f235cc06b09ea523407d8e24853f001475e821b1c22385c70087b90a560a7c4b2897d127215ba14fce110e2a1c446fa8e1f00ee26eca2a8dfc800b3af410d80051c223804387829f1bf21ae46f1874f01ad1ae63c480f730590a7e75e80051c02))) (q (ReplayFast.packedGroup 6 0x35450d80c91bea0242064c1c101aa286c65a89f1023a2a143ff811908fa070406a8a1b196a16d40648afd15a211fc23e84d709c6469a57ec0d5143604640e08cb508fa16d4064847f1fc63f842648ad18c422b4206ac1c113e237ec33e8afd02422a1421b86470c824cdc33f81190dae1b24b858abd07c207d405f8cf50f0a468c0d180d51fd537ee08c942b2e19032606481c10036004c0488dfb143637d60e08cb50c4237d26fdc0c91bf6035608c81c113e22bf40908a85086e11fc2408de503ea190406a4dfb8026006c06481c1012204643108dfa896b11ac20184b4819311fc23e80c90536140c5684dfb88fa120cbe34df5838227c408c847d196a04742da87ff150903260e089f102321b24012801b002611f46fd882b106237d46fe819700fe2b44310861515fa32d40908a1b150a10dc1bd8379047a0cdc06480bf031e2b9c831913f0a5a45026fac1c113e204646fa4dfd906220ac23f847d206240942c88afd0c422b44b2f90289bf73fa40e089f108fe11f403f850515a137d6a3d83cd078e2af45428a9f1b2310bc6c84b3f8cfe5902583d02709ae138c95441c18a0e11fc30c862b0c4a2c1c5688afd038206fc59f875f1bea46d426491c29beb11f48d44b3f88fe11f441588251bf6164487f91a70b8646ca0e0c5070c4a2bf43158ad1038211fc23e8f790da21b2400d80131bfa16446fa882b29922cfca6d94109bfb11fc23e91a71fc213448d441c18382141a6fac47f08fa3fb46fa91bc838337f41a281c10d92004c23e86190c5618944178b0715a22bf46fd823f0b220d5c8b34dfd87c62a126fdc47f08fa442c8d891bd0992170c8ea882523bd37d626591b09bcf47dc8f682631ffd378e21783df2c6611c420183232e05369604781d49b230cdc1e9837899eb1dac52e4ce788ae586a569c32908dd2b1e563856915a532d657e811f13e1141e356829b0a0e2da65688b4d909e2b62591d4d31b21141e356850712412c7618b935294c3200c41e4a5394a62bac3b58a6094a71d8c3b28a5295c309c412c926295bf115caab49f5880a11a24f1c455279526a619495b6932b4664231918a93271a5435bc6790d510a6e14d86b708fe131c26c91b48d6f11fc23e829b235213348d3429b9352130c009801b0d6e02444ca89930d9208fc36883e313c61314002847f08fa0a6c95f94db04c249724f1c6c900261b44002801b08fa3d8495694db04c249524d4c47f236d264e23f847d1352264c96992f509b64bb24d4c0130d92265411e84c30da211fc23e874b064e26a4946499588fe46dc23e899309861b24368874b132a1adc26186d10036120423e89a901f21f3485149a9a522131494249958026006c35b84c301221b4423f847d13c613144d4899504b20f7448b925493c71b4400d916b04b209b492e8f09257d2656906826d2559264e4c992db09924bf24c9c4cf098a4b8a4c8d80109aa13ac27092d4931f131c269903890d7213c42d8ac48d6f1adc43549218dae1b4436486db12423a444268b1c92a71b5c36886c90db63a443b18ae69243215c4278b2290d711fc23e886b206e4104262904890d711fc23e886b09a21374969486b88fe11f496d84cb25d9141e23f847d0e9218ac047850690bf117498f47f38d262b7a3f1c6930cb91d7e23f847d0ebe469c26791ac8ebf131426d91b88d6f1adc23f847d0ebd1db627195788ebf1d5c81984cd20691d5e26c84c7207d1ade27086b68e7f087410f88668e5f10bc82f471b88fe120434d871a8e4722944a085948e37039c2ad470d885e11ba383c52f235d1aee35d8ae10bea023c4f146bb8ad22c242fa808f13e91ae680298328d6f11fc23e84e709aa4b42248c5910921035e06b84db20e90e861d094b68cab1d4c3ab83008c0b25ec4c089930eda1aec3f945bf80d2517a2dec5910ac20d549b14575a2da46441378fe68adf10cc49945498866224a298c6ed0a6112e688286a12205122624491010b8246fa244c5bf0b7a4432207c40f216a162c860440f8b1e16348d8429f84e20a7a17ec6250b690bc69c480c3130d0a7e10d827524e9086e960826d2525018e01d848e80af013c002898f2cf9001675e800529ae261c0278401081e015c031821b09f650a42d393890e360de40e4809100ca030c081421b800a482c10d872f0c09086e10d806305fa1cdc002939529ad086e0318057000a1c24323865508e60bc2031c057000a1c2423e8841107e179c9ea80050e12015c2f3980d000a553c4c8870900ae4f1417e92eb000a1c2402b93c524161ca4aa7899105fa1cdc03184b90a920dcc7be883880c7193c002870900ae179c9e2865524161ca42ef954f13220bf414f870d29ae0d144c3847d043620fc110806308e615bc6f58488897300143848057278a553c4c882fd0e6e163c79784b88adf3c8c1348ef68a9339cc1328e6e89733d0c1328f1a80c7018c7d58f430ef21222031c6e509721f14244873b0ef225e47c18f1523b64f04031944089733cac77b8f4700c61f6ca2093e10fe512263e28dcf04ca248478142fd80ae001417e84fd1d8d0bf602b92cb000a535c02795430912196432784b9027a0bf225cc401081e12d63ff837889130014aa1938900ae4b2c384804f0cb2193c32a84731efa52740e482fda792024202bc29f000a015c25a82fd09124b2470683a71f41) (q (ReplayFast.packedGroup 6 0x1fcc00386c908fe0094009848104a60a6c06a832913521f5c4158831047a488c0a3848329ca18b206ac0d50041094e3f98b6880431b5c36487850fe6032435d802104a6001c511425395d62b1a010c6bb000e1b443648021308a288c3a540218dae1b243c287810d76001c23f847d25e24c2496f93050992008454696872529008636480250036004c010831d04a608f472e47818eba001c3c087d514a51e061948a528d771b5c3648ab30f021aec70c4ab3800e1b5c36487851cfd0eb637683ac8d7711fc23e80070aba4fb435d935501ea14143a489208d77004c01080cb12421aec1948a8d09fe041a546c0070dae1b24b2d46bb88fa11fc28185012ace001c240847f0aba53a423e85030fe60324012801b0026008407480f904a65a4c54686ba92431fcc4904a3188263822511c3290fa9283626784e920651fce00387f28a0f45acc0a9834800f001c06495ad0a0d27ee22d82128a0f001c064850713b719dca09471b880211ba283ce0d0a0e1b4400d89db064a5634693845326fa27ec38d87d905864efa38dc507000e0324706871b0d5927ee7068d27064a101423884310d92004c70f49db8a0e1b5c36487851c1a001c06486ad0e360ca43ec471b8f9a20c423845078a0e1c6c5188ac513b6001c06488a126325a3c06689fa93b7283400380c90d5a56bc314861d13b6047c55949fb88fe12049e945079686001c0648e1d0d5a11f430e95ed10a22bc45118b0315b2141c4fd4b43800e2d0a719c8250fb138be8f191ef04c63fd2712d23504be49e2710c0f90005387600395f701912a962bc811f15492d0ea0280c8954b0c0c47f4007909e001a3afc24521f1001e3af8e0d15e2001c5a1856515b22a949d54cb587be583a5a1caa50fb2006c009874915b20a6c415886b2b6e27ec048807f16852a96194886a800f001c4354a479cb260c2003ce0d0f921f2c3af8af11c42288c00385650d422b6438d8e1d148d001e706875f0f96388451187c90eba2bc433187a508fe009400d847d196a02a4533843110d2291c344842d2b6e5e0c4fd8189154a4eb40ac8449115e453cc2b914922a626b408e84c9000e211a710c6d70d92004c21993690f0a101423880bf1c3f0b141f0823e996b38343e5875f00260084511906b019610c44348a470d121accadb9783114227ecb998aa48ebf1d7c70686c908fe004c23e886b01aa32d43a48e670c5614142f58621161e01ec19487d90ef208f48b5884f14462c0c216821b07760a7a65ace0d10d626a47068b4d05361d7c00d8013161e024403f8cb50f9220ac5a1d04d1086413a587c84f13f5217e072885e951b17ac733475f890211f43af83392d623834364801b002653e44278a231606216c562832927561f64adb8ad913f657b414d882b047a024408f8831168601fc4218fc68ebf1d7c06a884f14451d7e70687c90f961d7470f86a108fe11f4427885b085a2b1422b875f15b2399c30a862b0c42141458789fb160601ec42a829f151a0eec98b4e1f9c1a1f24350884f148e38743af8ad89c3b11fc23e8e670c2a18ac3108505161e27ec581807b02b6222c08f96ae9c3714b4295906c8a0f047c2834e1994a6471270bd1a930324712708c77f0a85383636886d70f4611fc24089210d26391a704c005058d3816047810495d715ac2b28aea9c0300142098401062e0b1a6fec4332b1d278e18b89e29bf7199c4a74df5b0ba5d1a65ac47f08fa32d496e84c919eb135c81a4cb588fe11f4968876d25dd0a7eae7811f2aed086e14f821a929f1a8c4a79628926b24d4bc1448388fa120c33d85b6962f1134c294b0782ba353a57ec3c704562af6196963a953f0014a6d4a858ffe189470e4a6f84560c4c8f74a5dae8e286eae5859693e317f436dc07f03690326064970c8a0f121c85a41e7960e4b1c81641c18fe2430206ac48108fa19fc06085448193070450d84330dae1b44364802500261b6c06a81e71d2a032405f9627029a07d2064c3e5019109063f8917483cf035454281c114361b5c36480250036004c0108299048208acb0396e50f0a33d48b840c981aa2a140f380c90d92009400d8013004211c418f832504a62974120822b22ca42b41e694d313e207142834953865256a20f3c1e714362c5c36b86c9004a006c009802110b22af421996070efa254cad2958f04a62a7c537824523052b9e0608e4095a3121c8d441e7962e5f040e0c1e501921b5c36886c9004a006c00986db01aa07045378ad115ce079c74883e507b6051c9d18a9f06225bba0f3cad101aa0794012801303ce0f940a341e795a2035454283db153e0cb41f28ae715a20eec0e08a6f01aa2a1421280c90da2006c00981e706b20f6c9d18a9f048a434413782711f72434c472c7490121079e56881c114de035454286c90026239443983db047e2a7c0f3844705125dc20f3cafd08622b9c06a8a85084a03240f382c495fb2b9c56881c101aa07943648013048229745378a8501921b44012801b274608ac18491e1218a09140a383d9153d2b9e19480d505cd2b4623883230dae1b2423e8a5d15a202840548ae706521dfc2a34ad1838229bc14583070ce603545428425019207bc45388cd04560a8a0e0c0d50d92004c18e958d08e2297412083e501aa2a140f280c9004a004c0a3822b215903561f0960f1241032600d80130382) (ReplayFast.packedGroup 6 0x1dac52a4a49940a19e4afb95c92be6292436c86cb0022008c36e8803029a29fc59f8a7d094e1e143b586d18da242fa502d5f70d96004401186dd028e57d44018a051e7e2b240908a11823a2842564d0c10fe23a3a53dc2230032008c113818b2dc2063a2c8c2211fc23ed4a078fed0b2229fa4eec0110046053436586dd1006277453d8ac9038304840e04a05abee2812768cabf109a2b02760ced12de6460412e916e9d5b202caec4e8f90a22bfa4c8c80b132139d6221844514852c1e2f88b0694e7214442c8b1e9407047c0908a0294531a340ad8efe93fb27f451490ef09ba439a514c4cb09a243a24fecfbf1f7a13147e041ab879a06aa4d1c9a3212248624f9c487154d0b360bc8910811727cc7a38f431e8e27cc4e782cd0046022c1128019044e3ab420b845703123a3c51449f3859a27cc5398e75141211b400c802308ae06244fe8e8f82b243f273aca73143f214450f4a7393e6047401180111e8e051c16690b2940b275c500c85113ed27ce4fb89f310a2275a4f9c9f7109a583c4f942cd877e3d1c1e389ce811707747a38f3d004600640ef8189002207740a3808b13a6281453983cd023a39d2045c1df0116273c51483c702b23a3a045c22304423b040458023002207740a38225077e3be47718e7504b208ac5008f2101f60b3279ec40703be3cf27a3c0110046089c110837706ea1ffc0a44f3d8446006401182271e793cce111822710360ec2543c765150d280652489cd023a2802795cf2b1e653d0e53b8f3f90a22a2279ec3af2f620ec279dc76513e53cde53e87f115b5090611582409e67088c1108f2fa2ca45ec12c91889e57088c110973922f126461969792931f01b403a94be8eaf2644c218757131e40ca793c69709665022791d6e72b5d3c7e542938926b53c6e19b93fa929f1a2433385ff129d3c6633588fc9e2b1a5473f4f0f81ce53ea31cc6690c7135c678595ad1ae13c366b88f0b909e35d23c8c4330cf255b43c893129e131a6c783d31f2a46224a781c22b22d9007600e80171ce11a9634985e30c861a923c8cc8b1d761e42780c4b33055217e146848106320bec99f885f05893bfe2218efbadd2081a77bc6792b21286e50d81ea9dbf18443564ed3823e286a52ec66d02462972767c15b2b293b361d18e5085830acc16084169d970e341c49242811b44f41c59120810f02340438026857b1df43bf82bd26e93b1e350916c9d87206c0bc957c9d7b1c4c37384c90e75123e01b848e9d77025c02280069d674c7c753c3f903f5380e36683d7066e1b3c3618e029d4b261ca79854680c71bd42c680628fc31d4c39586de8b531f842d488029d2b151c48c916a9d13189c3a488329d0315e434285c69cff19dc3554e7dab021874a124e7982d605d405e48ad8d1222b435142ef8e5a0bbc1d08250800f001c9904549800e15221a8c00706a139ce003923e9ce3001cbf04e6f800e613a148c0070521399e0038f7e9cc7001c7444e61800e3a9272ec0072f65396e0038f009cb3001c9cb4e57800e5bea72ac00723e5392e0038f589c8f001cbd240f1800e03c2722c0072dfd390e00396fc9c7f001cadf4deb800e37aa71dc007243503ae00380ea9c73001c73c4e37800e3b32712c007270d224e0038892842f001c10b4e1f800e5a0270ec0072bf1380e0038e028f2f001c3cb4df3800e37ca70cc0072ce104ee003813a9c23001cb3b4e0d800e4dca704c007289537e600395ea8d63001c3584dbb800e4452675c0072709329e00393de8dbf001c36f4027800e009a644c32105fd2da626793cd28a52d36021806b09e213042f38b43896e128a587c3d727252c2602594dc841b01cc10683ab26f500ce0039427008600ca581c04309412bc683d83b327212bae3d880d695b32b647228c8895b31dac3b28d2c958f00fc033810f031e505c0a64ac5af3a241a559c0690d864e8a546c0050826100416294611461196600284130cb2100432385452d49299e0028ef71dbe09746fc4a53823e07a2520c00708b20a3419b93331e7a078c1ff9731004e5db4bb04a23897a52ca50ec42d0152583249dc40b07fa0dd2497c38f0e95248604a8cea817b001c05980bc912b001c05c949290d7001c6dd8027015e051a3c0d7eb0f01217e00387032d011fce00788948f03363c6ca85f116f51b468d7859123b11b26c0486c91fd2098c8c046c984fa09947ed46bb87aa5412003c7f3000d193e4a0892e89030a3418c830081931a6442f40078192001c435429b8c8e193c35540218efa0b22003c0071241006e22984808027115c693400780420c940038e6d00420c9400d86d108625e0c35d937d0fe60324364801308e20f8411f8b4d05364efa36bc0bf05891aee01084312f06001c3688455051a39c2241c4292b9d12061e9952c88ff11fc8fa920304f23ff223fc47f205e09bc93d447f994e09b480e429b90620a6a23ec45110dd094e49d825304da09c412c924a84a7389412d969681ab1d2441d402581d20bfa010c47f08fa0094010808f0c56140a010c0210fe603244278a6680430084003847f08fa45cc06a8025004211fc003855d019a1204a7494af08fa02843f980c92c0e03d428282530e922c245208a1d040a199cbec42538fe62c3c06440d580421e9406a4025804a008406ac6d70d92120423e8e11000e11fc9f640258042)))) (q (q (ReplayFast.packedGroup 6 0x3d9e03480411c6d3d8e26191cb1ec6461c38a825f04d245dc8d289e908e6476c3a791de9ec71b9ca8f91dd0f621c3c06b8f6181f641ba7afc27522ed3d6e036807109113d6640a833f07653d5633681230b2d3d4e2be8998871f0e3cba449f1878e27c2753c211041e19047534f4d801e002c0c74945928a50e42b04f4b80824dfa390c7210dfa525a2d7c4730b5d3d260f08df907fd3cfea6b85468437086c8b5485f88b20fec19e833f1bf2217a79ec7ff2d823c7a078c45901e139161eb8e449e77221cae24a6b860e29aa329c64d0ca5393e33d8e4e9d0317b474042c1800a0b0279bc0052cf9294e3368a52943b19c450e4b09800a2c22673c42f19cd124601c84908d7b1b8c35e476d89b61db26bfc4031afd3c86002953e950f0c9c543461b8cea186a166c3dd05990076007801c9df313fca5c4ef18372499a775c4cf28a5082e347820a95d310145744ee3800a53c2768c6fd2ea128c62008a309d9700147784ea9889e4eba1a3c429068d0e0e22383828407111c101439588960e5208dc039023503c6b7c80f09c8b11647224e3f8d2e38fa4e2c68b13891c2ebdf870a9ce710dc73942919bd60a42751c2bb300d3a3e1e0973a9ceb0014a974e2587ae3892726d20b2aa938de00295289bcf2854bf74b0b800a393257fc3e31dd52bb61ee978495d3104c71b4ad5896e41cc0f181e1097e02f4013849d27792b2619f87e695431a5cb8b4a89a6b6261c5424a878186444a53dc3f90f8d29ce21895b907c23d1a36bc4390dad29c65398ed0829f0044011814e94d7088c1108e2f04b209bc80149c7938e08c2401c4432f32389a0a7c14f1005298e1de832d2f59194e329854f0bbd2966111822120e241f412d907e943f471c3dc91d2940306f40e485e293ef0f747b449e5883e19c40f54613823a3c8a230c11d079a529a21fc227044210d41ba41c193ee184423081c1087e184c7a3843513ca214453149e593ca11840e0843f0c263d1c21a89f70d22287c008801f10a228cc57680cb2d5a1dac05483cf210127963098a00887f11840e083d70776184c4fb8a1f083e19cc428885914b22a8458f87e90ffe20b421f89e5114622ac48389b708ca211c183875d0fb129661dd86910022008c4288aa1146610fca0b8aed02925f9c52c8a628c2727dc30986ac94bf0c9c0814a59844e0884a434a519e8e0044011822704421874417968294970df44178374948715e452e49f790a2290cafb83cf13ed290e521822108c207049ad83e30c52467c4288b0b15fe17bca028ad4948711840e08a1f0da6088c00c80230dba089c521881f07ae3d1c1fc8435075e062c4288a63149602a478a8aec94973d1c21a8011003e3c540659066948711840e08a25143e292c21a84610382290c42889f716161a54550815d14a2529c791807f0be22b54a018afe94a3089c1108a509487089c1108e7510a22c2c55089f714860574346985714a3046408f837d0ffe2bfa525c4610382289450f841f1496294473a885113ee298c5218313148d294650f8f152b06611c4288a632fce2bb2525c8511615289611183d714f60ed24cfc0e7133d284634493ac94070c2c23249e593ee59fc57f471ba152455c1ab91168b231c6c2c889e48e37280c5088a7e846356a4118408d8e3628940469132944b0e4476592348e3749fc765913c846309041188a63109e2962118ca25046211545258a890e3629c2525c24104621154525884f14d5292e51282410e36213c5404a25848208c42298a059542213c54d471b8446088418482450456478230dc61b276508c638d8230939b2ba452f876314a108c61118221140a379c2388231139a10bc21995b7144a20b49df4a25844608849df80190022024477c822110621d2427e8ac91e762a1c2da8a03142127361188a05044a089c20b82211d460a74754423188e2089400c8023044e3a3c1ef9575085e2734525841703be28940c482309d1f379c7718e8e9df3004401181c3028d3b8e111801100320884adb96f101213a3e52f824110ae2962574c76b0eca2ba26f3ca0508e2210c56dc223044227744168ec0959342c414e90ac93bb379c4ee924104ba408217dc0e505f529f603f8fb693bf277c8f34a559c5e2926808825d246928161108223277e1b64365801100322814524919522f23cac3bf825d07ca1d240488fdc94931b6436582230022006412c826d04de3f6c8bd918307ca23943bf4a058442088c9df86d90d96004400c916122e2458c131877f1fb21d24adb8090938f0894113843130065fec20b48038d961b7440189c693bb09bc12c900e938f27744e345918b22273a4eec22304422c8c11082231d8220c44ee91750b1e45b24eec22313ba461412e8fec93bb088c110858f1d8220c48bf825d1fcd271e1118221215e42b412e8fb48b23048c4e34241ab5a501450295f70d961b7411095f5100616444e789cd048227922c8c0230022051c36586dd1006277436580110032130c03f8091094a1642502c1c12bee088c008801904420c8c23894050d5a02444f0c8311d810706afb89e12bea275c53b86cb0022008c36e8803029a070455749e1abee1b64365801100461b741108a050cf22924afa8803029a4c4c21c8b3f0f0a29f456489e10ed627340908a5493c327840908ada959345c41ab91d894fb42fc86087f11e6e) (q (ReplayFast.packedGroup 6 0xd8c20b83ab041a394484682d128e504960168269024a4692127c02f1fde3b5476b85ab09e2015c8eb402f805a093c8eb802f22ee54e48d28ed504ce461c584806f073e0ade13c9196805f00b4026824f23ae3b5c01791bf0ac61c82017c02f005a093c8eb9445239e1354137825d04e6465c8c391a528ca511c846910d033e1bac447424f856e09ac8c3824f00ae1cdc03d802d0a1209dc2d3954f22ed0ade02b802d092a09dc8bb8f7d09f1093e76a8f3704ee45da0d4c27d1376465a02bc02d00ae4694092917704ee097c7f785bf230d04963848f7c80af00b4026827f04ea09a47f79177230e3d2c3849543027a08fa016c12523ae015c8cb81a9005a4694127827f04ea09a47f79177230e010ca148f4b0e12550c11e823f056e0c64ad98e50849f00b48d281a9024a475c27d86bc809f1c4c2d091be805b06a402b9197024a475c8618ed51dae093c8c386051fde19240169177009e1c24a938f371c6e08f48df806f00e60abc26b908d221a0bbc0cb8a988c93093c8c381a90c0a3fbc092827723ad181602184fb03924dfa127c12523ae4cf40278057232e3bf4384823d035204948eb826b1fde13ec9e29209271106a609291d71daa06a47f7824f237e18148bb8f3704d6461a302c12523ae06a4301c2771fdd168638a870f230e477403b89ba849f06a47f7812523ae093c27cc27f2349093e09291d70e26430c8e781a91fde13ac02b91971daa09dc8bb804f2a8a477c2c7947d04d644348c380731c6d06a68e781a922ee13e48df812523ae1c4c12786e900ae465c2d0892312fe1cec12f91872a3e47742d7c7b12395168609291d700ae465c2b9c0f923963bac84644f9835245dc09291d700ae465c02184f109f209d48d244f980d603e4048825f230e547c9c1892513162802127c125049e475a0d4d1cf024a475c0d4824f89ca472a0d4d1cf035246fc278824e8353015c8cb89e923b61c24718906f0352010c11f8345047a0a6409291d70dc6430c38991cb0f7213e48d2847323be163c3028acc89f31ee438986e30e7625ec4bc89812782519c77591dd211a43241349186849f015c8cb89e90e1238c4aa194e7271106a629791ca80af04948eb857322ee06a432491bf0e26093c2dd8057239e134c8e587c509f212aa02bc24f00ae42340d480650ae645dc384804f09f64f143078090849f04948eb857322ee013c0d48057211a019412784fb096309ec7c5424f8c9206a42b9917700ae423409285a12396475c3e291bf239e134c389824f221a12c427cc92312fe2b348ef847309f1093e8eb824f09f309ec8d2424f811e093c27c45a1824a06a42b991770e12013caa193890b4216bc9ca823e8b4315cc8bb95430b1219248df812523ae473c2698057211a06a40328709009e16848ef86e51072534411f8091221a0d140ca86028c9306a42b991770e1204948eb8ed51dae2d3439984f8835306a47f74573824a09c48eb4057824a475c02b82f184e245da02bc709009e0334183812523ae3b540d48fef0ae601a402b8a9f237e1cb402e91dd05e2130ca5490cd123e41bc4c481650e32476a178c2f1020515ce09291d709f309948c341a9824a09f48eb41259daa3b5c0d49197024a46fc2d58fef1f063b5c76a85ab1fde01dc7c2826f22ed0496092908d00ba06a48cb86fb2186192427c8877008612942b9918704b245dc76894cf0ffe246a2b9c959008615ca43bc1250352041227cc4a91daa130c27e84f91fde473c0168263034a461c0408877278212b42448073288e3c848d2826d22ed192609290948ae7192408180690e4e088ca41809107ba39e40e741a9824a1bec76a8ed70ae613e40d48fef0b5654020d4d0c3024a15cc8e5908d005a260c8df84d12a0e13e437d88310e9646943e681a9153354748ee49839daa1c9441891a504ce09cc8c3917700ee393248dd1db1086477a43dc267230d15ce09285731fde1ea676b8ed50b561bec27e95008ae7473c09290c3005a06943d4908d00a2472c273808110f624e444791bf15321e942b9488f80a2020443b93c127b654748c3943f23b91ea686191cf034a00b4092908d00a21ea4886807500e646fc8c384d528851ea686191cf034a00b40928153239e0e7c8bb86eb0e4309748c346eba11a014403b91bf09121354a40439f80f61d1c07f4125a1860e7c036806500e201bc8868fef237e461c0cb810b005a3dc48bb8263232e04948e78f5b09aa3e1c48d85d8824b002cbac834529da0a6477e91db09f250f4aa193890e42477c2c4851d23ba1bac3d4812528ce260c447439f9eea45dc027839f239e13e4aa185a523be3e048cb8ed51e42461c4188f8f84c246927c5c97d23493e0677e884323b50e7e76b8ed51eea45dc7c291bf1e42461c8618f811fde00b40d284d5073e3e1e02a80809f0b013c277898d2a7612dcaa14f8384c6461a7c0c5eb009e13f40488ed12a860f8c7bfc7ff106d3dd67b88f75230d3de686491dc9eeb03a4c124f699ed246927b8c259232e03e47b841a98352068c8e7944521853dc612e8fee9edb13847b4c831239d1efe41591de8d7b09fc7f74651aa3e477438791a504ea45dc4f491db0f4e194427d84f5236646fc8e5800180023af2328c27522ee27a48ed84c32a3e47747b187bf130e19448e5906f053225ec29789810d793d8e8e78f632365) (ReplayFast.packedGroup 6 0x45dc13a91a526ba443402c897680af01a4111937f004e05e419e963880a700fc2dc80270222178a01bc0fb274203b417582d113421ccc167908d124a01a4111802f23ae52e42eb90c3221a042c02c8037234a175419e802700823d7a01bc0fb20de025401691b3006e11d476a8f6722ee08644324039805e475c01691b30e2a00e48bb804104d209948d2919708e627a48ef91db00a646fc03580912396072402ac74f239d014e01691b3007245dc01791d704ca465c4f491db00a641bc298890f278215ca029c02f23ae03ec1329196807300bc12f91d6805f00b48d9802f230e01547f7805d007245dc12c919700a6430c02b808128be01ac0314081805e461c01c917704b2465c02a8fef00ba00b48d984f700c7472c8df93db123a4d7c01a8f6080af00e402b917680a700bc8c3803922ee014c12d91a480a700bc8c3803922ee017402a8fef005a46cc41891cf00c6243c9e0808109ee014a040c05d007245dc01691b31062473c2c68119005e461c12c9197105a477c2da83571a42210c1f091db1af21f3c42c8dac807302048e788310071024e83091dc807301547f78081239e544c88680932186042c01691b3007201748d281990b7a1efa049c0551fde02048e79513221a13fcab3805d005e461ca9c81c5234a0ed41c48b67079e09846a28323232d020602a8fef010246fcab3822100ba00bc8c3802d236617ac05590c32a720dcc04991df0b761794378858b0bb2019c087891d1bf24d7c06940ab815601547f78081237e01740179187005a46cc23980ac81a7123c83740ad9f26477a055d1a5034e472c0179187015609848cb40ab805a46cc2c6803900aa3fbc02e874713d2386c35080d281274694017918700aa3fbc04091bf0e3e559c768843500ba00b48d98ed706e6477c2c581a1221a103454b94d51c69020676895670dfa0884a84872509ee1d2cad5829080bb00b48d9805d239e13648e5405d898601547f7805d22ee010404091bf00d61c94c1c8090810300b48d984c5239501764188057a34a00bc12d918680ab00b48d98057234a3db4017918700ae469402a953904ba45da02ac02f230e017401691b30102476c37690c32aba015401881a5279d020602e8057234a00bc8c38055005a46cc018825d04c645dc8cb953903ae430c1b581a523be4f3c2b0405d9ed2015e017887a80a74f6c8df403b92021f72017c03b1fde472c02991a5005e0ada028c62b03a900be01790c3005a46cc01d8fef2396137402991a504e645dc02b803928ca1d1c846906f00a20254296808110f24d7c440848d01561ad408d405380763fbca23910d00a600b48d984dd00ae00bc8618039010221e49af8561033d015e01d8fef005e430c0d18197234a511c886403b805a46cc01790c300723b54771806922ee4e6c168803b20de015c8468095239614b402e91972a3e477404980ad0542476c1db84c309ee24848df40938a5a1bd44428883130a244c7eb803523b6130c1db405d860e040a02bc06901d24e6a01dc0f5211a00f40348727290600bc8e58057007646fca8484f701220f744ab403ba21a016401691b31daa3b8c8bb86f50e4e520c1c08069005e430c25484c500ba473c27f897d0076024202ec48912ed00ee76a8ee322ee00bc86191a5039e00ec3df40579daa3b8c8bb9447234a03ec092403b805a46cc2628561121e09b49e0919728ba547c8ee402f8e4e088c0168ed51dae00bc2dd803b1fde3be40349483007e54248e7939b08b2122408781b7152e0ea40138dbb263e0a4c32586410c9a105c04f81f110d60dc49d8403ba39600b48d9803109ba00ec886805300ae45dca9c8373234a477c0ce86f1010221e49af848d0a5614b48ed816520dd015e8e5827300ae469201dc727288e0174773402f805a46cc017953922ee00eca23910d01263fbc77c85bf239e130c27b91bf00c212b448e935f2786067e41691de812700bca9c91772396015e01691b309ba00eca23910d106220b48e786a123be067c981402f8e4e46940178fef041a42348e58057005a46cc26e805100624e847738093237d08360178fef234a015cc124093a21a0674a40405da34a015e76a8ed704e609e48bb9197009653b4bac82eb06c64cc2017c22300d200fc9cd82d1005e16e408784c309ee009c06d91bf0126423402e8056805f01a49cd82d10e4e520c22c8ed51dc645dc01f91a504464434a8283b3067a009c049802f098613dc8df806100ae4234a32812584da465a02bd471095900be01f822300d21c9ca41833d004e102c9cd84591daa3b8c8bb8ef9239e00b48d98ed70122036c42f802f237e5424ba68e092bd100be25484c70bca348c1158ca8805b3b54016804d005e3fbc12791bf00ae475ca2284fd239e25bc8ef8125230e1c9c77185bf00d24e8ca4191772396469404885b90d763b0c1a984cd0912348a092c05723ae00bc7f78125232e03e43d44125805a015c8eb825922ee54e47c74057805e3fbc127812500ae45dc1389197041a16b48c3420d80ae4cf2092c05722ee00bc7f7827101f2465a02bc02d00ae0dcc8ef405780ae130c12791bf0e2600bc7f784fb239e049488690cf124625fc8e58acd12ca1f148ed83a7232d0496384802f1fde015c261824f237e1c4c016804d1daa3b5c0878067036e4e3c0498125230e08f411f9407194e))) (q (ReplayFast.packedGroup 6 0x2ac111822100be43648f8923d226a097412d901924ee09ec41684c309fa13dc94e9285251a2514413929e80bf02ac85880ab044201dc88881a500be20b48fb405f8336042c41382210156088c8f0805f02ae47e438e87db112d069611080ab2222066c8f7829506f647dc1aa8f4280ef02ac03b81a5052a066c0d39132834b08841bd81a506ae3d0a14ac0ab044620841da808d13a62a3cafb824f90b62a6a0d2c0ab0446490412d927c80ef02ac111822100ee0694127882d13b9093e3f48357044e088414a824f139e216c1be8437038227b2127c3e32bee093a14ac9d707c629da0d2c19b034a3f2a03bc227044209ec27e80770fd20d5c2c785b514fe2abc1be843710b6070442c8749162501de13d84fd098602ac416874922764a2403b819b0c0d09ee008801901220956afb804e849f29dc42d8a80843302ac11190d121b60e44853420d8156089411094790461075e02788310d5906a6b2981a924d2097482b41a984ee097c80641a1829e2be20cfc0110032007c120882b106239c208dc4370a71035e20d88028157035c19480ab009d035e02c80ab81561b2c00886af282502ae008801f01ae046c1938329033e068434e94132b5a19d406581c101562abc52680810ed6420ca0289f28343046c194804e833f046c19489db009d049670d90688237046c4ed80588237035c538811b085e090402c411b8db21b4c1118221063a0c8c4e68ec90f46016414d94132682533423380f92b35016602c86d90da61b2c36e8b19109a3a42088c6d90da61b2c36e80771db62ae206bc0d7064e0c8c53840d781ae03ec11182212d5a150408886d90d960af206bc6d90d96046c07c80d70f09046e36c86cb044608843bf81118f9e3b02076c0a91e4a22ea06bc6d90d964dd4a6687cb0efd034e060867f0d36039c75940ad81825162055caab03822b8a049ce171c361c1a040ca4d141202a4555407790b6215c55f406387860f3c4e9404f809e5c2202cc85700b101867a3824080bb189c9d94059909e2c7a02bc3e1048101562bd86090bc5013e42d884f1581012e11182211c5e29ac524402f864200ba01cc57b0c1a50bca4c85e0806b261c02585b4805f1e740238697006a03a42bd860d05fe00e44d0802f2b8100e617f860d10361164a178301273e35fc1fe8411082600e2023c57b0c1a1a5c25e921480730a54baa8e391cb21d0c41c40378cea4eca01ac79d04460092017c9a12b3d00b63eb87530fb100561d583a9082d0036085805910b9000601691b3005e475c00084db2395000601b802f23ae00048ed801523ba00347f785af0069003601c9187005e475c76a8ed704fa09fc13b9197234a00348bb40358002476c01c9187006e00bc8eb802d2366011c8bb827104ea465c8d28f6309ea46fc8e580fb20de00d4319890f211a4f0417694a91d9a018488640478002476c01c918700d200dc00a91dd005e475c76a8ed713d20594381804129e6465c837823f153e196c159827b0e6646948df8e750742433472882f5211900e601791d704d6097c1328fef22ee27a48cb4015805e475c00a91970072461c135825f1fde27a48bb4039802a465c01791d71daa3b5c027800d2a3e180c8bb4015805e475c76a8ed704fa0994138827b1fde461c8bb91a50082196c12a4001805e475c01691b3002a465c13e826504e209ec3dd8fef230e45dc8d2800120de30fc1d68f792119000623991df006e00bc8eb802d23663b5476b82bf04aa47743878001237e13d402a91ca8003472c01791d70e1e00b400091b2802b00dc01691b3005e475c3738015230e09ac12f82691fde45dc8d28f6308e613d407c91df237e472c84687b90a563bac319891d20de4d7c15c940d09220da48614015805a46cc01791d70dce005401c917704ee3fbca8f80fb23ba41bc8e587a701ad005601b804f005a46cc01791d70dce3b5400a89bb23ba1c3c3d38e37008e41bc83a8530809f00bc8eb91a50ca21af200ac02f23ae00b48d98ed51dae0054005806f00d201dc8468fef237e09fc8d29527009e0ae4157906f05de024c298404faa4e08e411e83610d861b141748251052e0e8201bc0371fde013c8e5400d8e060aec77e823b001a002c1b2836129560ba4366829707424e42027c02f23ae09dc8bb826b230e09f48cb804f0f621ee48ee91db0352002c77e404f80ae46fc01791d704fa465c01c802d236600c437380d71d7a41bc4bd804f26be22fc8ed4057805e475c13f91a504fa465c01c827722ee09ac8c3802d23661b9c76a8ed700ee34d40d482bf23ba2bac837404f805e475c13b816522ed00e6017804f23ad00de01b91bf0072461c01791d7005a46cc02e917704e2015c8cb405d806e46fc01c918700d200bc8eb802d008201748cb827b096246948e7847329a216fc24485b5081e17946d4405d805e475c01691b300af547c07d80f923ba41bc84691cb0f6218ca01bc039230e01a401791d7006e465c02b8271096201048bb4057806e465c8e780570072461c49285bb270601a4111802d236600bc8eb86e71daa3b5c4d093a10702116404881792e9a1aec074910d0bc6423402c858312ee009c8618e0901d9015e01791d700820bc201bc039230e24942dd8733270601a4111802d236600bc8eb86e701f60b3c4d093a1211a0e040768037239e014c86180570082) (q (ReplayFast.packedGroup 6 0xd9c1208edf08ea11ec23c8929128216541d5815319160bd450b89ff2bee056c4e442f5848211ec23a8479125225042c987e90b2a04641b3811f024614c417a880b2bee27446c889d48a633b7cafb89ea8757090476f8531142e57dc08f89ea86cf10fc1b395f713b10d9e21f8edf156a0d9c5058241280a2aa42f783aa88e711ec23c868b11fd0d9e1208edf087e2ad4a028aa90bde11d423d847306ce252c49f84ad8cd616521b3cedf087e2ad4561868b0482501455485ef08f611dc1b385c7145e054c0ae86950a8111ce33c8241087e04640908de514f10906afa824085eb11ec23b82f484832c0421f854908e612b434a82412b02284a256c56308e61584a02847b08ee12b451a8a3913fe28542198997145656944e58a2d0bee0574225899126b2171a256d5f708a2158c23985610d2612b44f38573139112b676f940502b6081c458887106ce17ac35b84ac8ae7187435b456388e63b7c50b8af50cf257ca2b0cedf0d161a3c50b8241147911ceafb856103b23b7ca0295f515ea2b2c4f384730d16158c51c8c8b02a619cc1db45638d160e7e228839f10dd158621f8549abea2ac22a0c9fb152114c634583b689ff56bc33988bc89f707640ed8a0b0f2627fa1dbc47b08ee0eda244c489040d13e606c8057167d0156348805489ef144c9f8857b03c6078427b8177097e570227bc05f004612742d844b1893a008a256ca170bee283a244d3a90b8d11ce23985fd0bee2bd2239c9e70bde27aa21fc43f0cea11ca21fc8511602122451084ad087e1232256d40515ae17f4246d5f713f1122633c8473a76617ac4288611161a11cc522848d091111ce428847302162882239c61d10a211ca17ac2f52aa5124634788fe891f128424f800b304512363468367275260c2244c62913f111ce58085eb0c5210fc4fc4467883e0f2c99d8b90887f11d423d84138cda047c391967e881f1d743e84185866e06121dbc2f51296171a1d6c91513f10eae339847508f6047c391888a82171a5408543a98a361404284804300c10e2634681db08f611e42f88f1907110e9e23d8477101617321d0c1db08f611e431f88b7040d0e7e458887106cd0e264a5836686e3023c0e6436b811e03fa0e8c08f03a10da6ac9892886cf11ec23b815b0b8d0d9634c95c086c70f340da43618b3218c42ce435195c2277a180c2b116150bd623c847b11f90bc63a4850a85df01c44c642edb03a55a2092c22718b6027a049c09302490bae093822684db096c136923a85d31a54167c1a10425080e2108443078a080c71e42bf909a215c6dc42bd857a40ac12e91fe857b096c1338ff8856f479c1399248856710e40fd405380a60acc594812317010ace08e812117ed0abe1df83cd16cd014e5ec8b5b023e3482008c01100a50a860088f08852f00447a4429580222b52148c0111d75021e008808684f700443f042558022380a127c0111e0d0906008879080670044019423180222902113c011112902f600880bc800f0044003422580221522111c01106a108860089224843300447394217802239ba106c0110521075e0088e608383004472e41a78022396a0d2c0111cb106860088e56833f004472a419b8022392a0c9c0111c8d063e0088e44831300447214157802238fa0a7c0111bd505260088e3a81d70044075413b80223892088c011112502ae00882168117004470e408180221e5a03bc0111be5018e00896b280c3004470c405f802204ea02cc0111c21015e0088e0c809f00446fc404b80221ac201bc01119d5009e00886de80470044013401f83ea07dc1fc80198c82084a008c0ab003e56dc05582230442012c02c8011006e4efa008c0ab003e08c4218980300965e0c5028059003208341118011044a008c11086d7011629cc283814715b61fa403b874910625184bef85b50d420682025c01f00ae02ac238801e803302ac00f8471003e0f94055822304424efc00f801900ae016200cc01f015600dc118822504421b5c00c80ab0446299c4e384570046114c0c482310862600c1068011105a209c418874907c251840a385b50b22053c10c8a92806f004400c88e4803f013c0558223044200dc129801f00be09544eb8a710e92063c553804b00fe09841368ff080bf02ac111822108c63cba01bc0ab044608840eb93be803f017c01b801f0156088c1108253009e29c43a4818f009657dc0318f3307f23bdc030401f803e017e04083e300bd02060558f2a803f020400f80ab0446004400c8221006e094c031804b01221d240c9811080c7018c0ab8a8e806f007c0558223002200640118221009e064ca2f8ff3106200dc0a493b28327004401186272766186c0a4c679029102060408019004609540c5805f0156088c11083d7144a094cab488213039063e00880192bee0242040c04f003e020405582230442094c00880230d2a57dcac08149033e264a0abc3c713ad020600f804f0d2a0204085c6790d550206120836707c62944356405f8482013a00fc04f00be00640118241003e0f8c1eb8edf031d007e120805f0156088c00c8023044e0884129837506f610fc1fc8437105620841d881c1003e28cc34a86910325007e0558011003e032c0408a5880bf088411180ab00be4efa03bc0ab0446602a02fc0ab0446088402f8831105620941bd83b5011a09041278a8e80bf) (ReplayFast.packedGroup 6 0x84c04d8060813b1a642bd812f0282125404e8061004612ec1b244958d3215ec33e81dd04224c7c75980610812528a14ad7a70a0212540a74071852a213c03844b1887256ea00fc1732cca599c00f840307f2037c98996a9044d093e34c80eb042212c475941af88ea11ec330859480e30a540fc8071048206bc4268b14835f090458281af049e13d451f868f135227bc2a08a9d0a93114c1b3454183b6090423d8479275a0f044578a831e325b4c57d44f5877659ca127c24109f506be12084fb048206bc51f868f03b6093c4f789970b160f7c30c919e849f09040d78a3f0d1e076c23a847b08f2093c27a960720aa2b942b080a1017e23fc52d892b0a8113d69f3824f848206bc51f868f03b611ec23c8119049e2bec33e8143150613d447f88990a92169c51d8a5b12323c0a2a4c119036a11d48d582410c1601fc56744f5848204640d78a3f0d1e093c57d814315062e6c54e81dd09ea18341ed8f4f096d093e34781db08f611e4335950d0ae506be12086990a9204644288abb122a115c12789ef04262bec0a98573291206ba2b9c47508f612b22a4c24109f61a6423a847715be115c82a80970426088c02491ab0bae469a148c291042512c60578060852b07e4258829515dd14c619287c2852b090458d866508ea11ec23c829515861e4c52281db0d12249c4948931128214c49aa90550cfa04642ca8b008a63090458d866508ea11e405080bf0a6e1dac53244b184822c6c0fc960707db216c56143b78b0605f409694fc852b090442d8b1a83c712dc14a81e303c23ac407184b080e301c40fcc2410a6228620dcc2410a920e620a4c133029103be21c81f480e30fb403881b9132e4ddc0fc964f07f60fe405c80af01de0edc2b1c2410cca13d21dbc0a1048211d423d8479076e2b9451f8a5b03b61a343b588ff125614da1dbc0a108f611e4342859903b6216c47f892b076d0da60b58175044d03be07780eb0336083a0dcc07107da0da40dc45618482158457d866915c906e60dc865f0c5e18d4332932b0b1506e62b981270266046423a847b08f216842ca893d1286251c4a4893110ea06e405080bf0ac628dc2a08a268ac702fc05780a1048203ac0cd911f0b320edc2c88ae4837304d40938133023209042b18a3f150616342d687f1153a06e453196731575158e093813308ee3a040a985630b5b03ac75345a1848213e457d4573848215cc57d8a390b42415442d8ab08b4302e405780190b3115ce120857315ca28fc2d080b9015e164400c8aba8b43090423a847b2c4a07d454184390fe2296c2cec593278e295a2c8c24108ea11e405080b9015e02fc0cd8a5b01e61dac53685371be259222b9c5910d0a11ec23b85992c4a16744a585c702a6007c2b9459d88ea11ec49f85930fe2216c53c4599817202bc2b9819b1e1d164682a80b9015e158c00cc19b00310da603883ed06d11586330866315b90da634681db048211d423d847906d24cac09a9625110e197c05080b911fe24ac6f183b710b6296c2a08ae4876f11d423c8a4f0a822ab21b4c68d03b6162c3328561076e10cc0b1859106d2569453a4591886655ac54a458b84822bec1b48a8287db01c4120867f10fe581c060932b167e5eac09384730b1628fc1f68afb1506076c1b4458b8b1615ca239c1fb07f203ac1078eb302de11cc0cd458dacd2089406c80228b171a142b0c1db10b615822b9c85b145d052622b81488ac32ac41b48a7887db09043458b1a87332aec1c4c85116350da623a847b08f219ac3f8836880e301c412089ef109e27e2092c22508b619f4107931f02f619341138125073d089606f966280e30fb40ad807113fe0574503845b2f7101c61cc83ed0712056c0ae807110b6054c517843f152101c60a9815b08ea11dc2b18457041e084c320942b09f2089403891a70b4e46da27cc84f16010fb61cc83890ac214c427c85632ce60eec22b884f08ee11ec34285c71296237c580866510ae19f450a83b7164250ac54583ed07ea349c08c8359045629922b1c84f148915861cc854990b6213c56145418ed614da298c84f144113e634281db0cca0eda1ccc3890482286457d839916350e7e02b946e87331a2c1208399073e28fa27ac66f15c90e9e345844b101605741d383c1065a5772239c64d02490eae06f84f887331a6c12084fb049f10cc22b824e871309041c483ab0a62286451f84f504821504572866b0a9219043238399150621543b5885114b621a455d43998b12553c23a847b086e5f949f48399127a165408c837d03ea100c20580af2a46398a1ccc5bb073211ca2a4c66b048211d423d84791476296c3b58855150610dc6f281fb023202842ca864f0a6d1506120960709f7214455d44f589f616ec2c4824108ea11dc8d591a71fc213d431644fb875619ac2c485bb07321a2c23a847b08e60edc49e84fa8a63213c1d544fb832e1652276c06b3046179a246c06b29e910fe34d89fa8733090423a84771d7e3ad41cc8eae8033115c00c942a87570e24510824108f219ac58d8a450d0a215c42d8b21158610cc22b8ce71a4e2a2c53297cd045604843f88ea124210e66276862c86cf0ca49b442f5848a0e62120c2410cbe504a120d4130d5a17ac17a83ab06ce09043c98a45071212321d5cedf16190bd621f867909f60d9c76f82f50d161a3c3c98a3c85eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2a366c8010d991c262bd85df00ea50ba383d80f06f91bf6023820c8deb34dcae78b62852b364c68f974717e9027630a869709661d2414a809c83c30784b7646f1a052491c13192748ddb53642f4418587ae0612374c6e9190d1bae32195028dd3575c7a046e78ef61dcc013454bab86152a372c00529411b8e96e876d19ea4b4236fc445089e334a36ec5553055179625e88170bc91b662ff85fb1b5d1b4e2c085e28d9b126cc3c46cb8c8a027a35dc5810fcd1ad60bc86ba818b05dc35a40b5816a031211ac08b041a1d0c11a46c188b2268235ec84f18ad1ad60b680228d63213c59c46af909e1a7e42b8c7a8a0712ec2814661864a56a232dc84f10ae2e8a0a6c01700160532328c0810fa9193e98c841b079638f2326c0170981031606280228c970f5ca8245bf884a07b22b1c5bf0ac5192621c97c48c1723ec305454ba9ae152a31ac84f1b8918c627b8d948c5f37644278ddc8c4720fc9cc4019822e008a006c0190019002600c80088c3700644ad460b80321b02303c01912e1181600c895c8c07006443045e7851e06822f0c851182517664288dc48bab110c2208c2e8b7f216495d45bd90b230421d3c7d90eba02ac1d345b18b3e26620e8c43103a1024e0498e168b5f047408f8d308b5319ac3f897808b435334a0945998fee1ff40a745918892162e0ac8573823e615a2b6c4850b25011621b80448ac7365c4268d9885e3124c31082f08ac3188474145318ce62e4227fc44f2f9d13ee4278c1289f30c9438644f7909e216c6cc4491909e124225bc84f173912d64278c748923215c6ee447b865a11e6122839288ef58c49c88073223d011633c956d26260114174c45b05d2025ca4742d3915e22c443388ed05a511d612283c3061e48d2239c76b01d91006090835e875b0f8425a43a7aece211a1d0c74913190e6606a87490fb253ac3eb8729011500d611c95590069088e1fe978283a30c94bc141b9844e5f0a0d7c67b017a1274a7b41498c460742038c7450fb1006600c80710cce06e40a484f9035e215c59089a913f2088c1cc83db07c22a8c5458afd10d22992111c01900e2199c52286890446100408c811d15161ffc6c84399835e01c442b8b212c1e06e20d7c84f00e10526038884f03720064038866703b211ec23c8149127a251c47f88ab0d0a1a244458b0d075a29120a4c07110ae2c842c481b900320524545842f07c206bc111811f135227e20d7c0710d1257945224149960200640388667035e05242fc84730fd2616456b4389906a1d0c56480268543069441a87432eae009a0d7c07100325d1c09188a5128206ba120c8171026009a038c241163601c427d40b781421d74a5a4071848201c405b89ee80e3090458d80190f2628fc347845100e22c140ad8673074101c600c8673003209043c98a3f163611443478071074222840a9815917222a7454182919036006a111c01903b211ec23c84fe80e3090458d80710f2628fa05bc0b7163507e6075931e8283183c0a04149803211d423d81230b35050633d84f6813b12cc28994e48033090404e801913de2c6c120809d09f6090404e80b7ab6e21341948b14803302741208019147e02dc57d814115062c6c4288abb08f211ec120809d003228fc0ed80b715f61a3c78c88af143210dca3195a515390506335824108ea11ec09087f10b3624f458d807183b611ec23c84908033090404e8399013a090450c8019016e2bec03885eb08ea115c82a93550c82084c087814113de17c4582966d16362a744268ce70f8659cc58a8a8312aa3bc4298831f2876296c5368245045647920a0c241013a286400c814920a90066120809d016e2bec50c8071003207e455d845702822c142f8960b13dd050622b869905222b7a00cc241013a286400c8ae50cfe50ac1cc4019813a090405080b715f6050452d801903f22aea00cc241013a286405a80c500e2088c00c8b050be227ba0a0c66b048211d423c876b0a6e24c44d98a570fe22a0c6738398816f02dc04e8241143219f40fc814083e310e405f81fc828350ac55d40b78482027450c856103e2050c541813713de050409780b7147e03ac150849508b62c6c1c48b04816f090404e8a190ac2050c541813713de04bc0ee84770ada2a740ac844916361a3c1d383a1160a158c25b80b7097e3ae22b6c09d04822c6c120809d143215840f888512b4a2aea2b0c241013a286433e81f926aa2aea1c4c3a7153907e61208389013b02740fc4541a3d2402c193898687db124c17840c7855a36c205bc0b7018e008a04ec071109e0fb404e847393f217ec580409d8cca216c34f8ac3086656944fc85eb0bfe17d404e840188f611e45228aa303b6546c9d6409d95ae027458643ed909e10041f68b00880301c442785f910b610045618ad730b2215c590440180e2213c2c4885b080217ac2398665158624541f28a45039e122c3448153154611241d044738fd211cc28e866508ea11ec23c81190ada166c757893d0d3e23fa27ad3c70b3511ce1f6885b080217ac5778ac3160219fcbd593570bf250ac05b8ad7024e021c1f296430045100658685ed16010fb64cb83ec86cb2cfc060867f2f56049c2394133826a4f8cb12822702ee020c0e6401f803e599c099812701d5027634c8a150af619f40ee809d2d864c4c2d881f70ff60fe420084990b52) (ReplayFast.packedGroup 6 0x8224c2c6890652114c40d83db2f060d9c1fd83b302a6081c3a388af114622ec5ff80d58c2a03524a7c44d0d120ca44c289892b52253a165c42d30ae1acc08c80a106f25e1c1654989992e05643a386f1195d253e22686890652264420286d7129e4eb40ac88b111da262423dcbe1078211ea4c4c689275a22bc451844d02b21d1c4c4499188621134344832906ce11ac1dd894f275a056445788b10e8e228c476847b131358a443a8d2888f711ec5f0494f9a262fa443a8d5b0aca253a4c2c32908a6074440d83db2f0655d41b383fb19222f244c1c3b3023a054cc2b493588a6206c49a47478aca1d1a4c0c849000125fe2eb8910917b1a5c219860d2f964fbc11380e3117a041236bc433017e1b5c78e9054926b0f6c49a497d8c1a114c40d83db2f0620ec38483fb27360ec211ac8752b561c1438f87990469044e34b860d022525ee1e382f492f30c2499340d5903603524bbc70b029d03561ed80d48de312cc30a8749275600b4ba941138de21d0c37e95ab10261fd408986ba86bb463c16e835c92e32ce42ff8c6086bb03341ae918e92cb0eec0d9435d85b20d724adc51b2a951b6636c8b890bf22e5a496cbe91176325a495cb89090e2e5a44bcc2511762eda3d6d30125220b7485240c790b6031a3cbcca70f2d06e600781b8892f183424b479b8f821eb2372c1dd2f450dbe1b786e48ddb20fc7a94577889615da0a8c73b02a113b627884ec84ab116412a46e1836e2b1a31cc5f5294915de0ae89908a0319d473e4231886a08c2261c799102e12f4a3544ab888211142218c32818f1d3c06384ab0aca1c9a127c69901ce3c3c44b8eb302fa02e412744ab8966130c06385bb0c2a1cec3d287492456125c28089210dc21a848db97d1239a50cc2554533823a615a1d4c6970dd90a5634c84b30c2a1d242ad83a92891031e42d895510b60a544a286650e7659843a786bd018e17ac2ff85fb081e1c9c24bc57b0d2e12cc3a494192f4e140424b8241029e4c3a207c84f1b25031e22688ad0d46054c0ac896712d24c64496893f135a08240668697018e1834a17881b0713213c6a840c782a6213c39d86971aa2364c40d879b1b02121c2bb80c707121dcc3f8812106c10e2640d95ab07ae053c3a18834818f206c6d8898b1446031c2868519071214cc418840e8aef121c3f48a570c72164c652875d0aee0c9c2f1882b0fb118ee45d8ca486bb04148e3911d22f90a5642d89550e9e1994073887d052a213c6528b7f1aa20a2c223835d17ea0edc3b9849507820cb431d8d9286bb32943b5842b117602a445388cd2c950a56332873b01ce21f4193887512b61dcc4278b7f1aa236042ff892b1b260a5405f835c925715ec306892b2522429416c925c92b70c9c34c95ab12b61bf430687430de1256e07395ab12ca15747d384bd12b52596ad583270f32053c045895d8e861f624adc70504691bd65c886f48c77109c2fd81210fe218ea4aac84f19c9251e08f8d16928b213c5bf493d809e297a24ac67d0d32125405c8eb286bb109c19683c1088e1fc4090894306ba0a2414588e1194a26c421c83272b42211a1dbc699076e24f405c80af01d6018410849438fe20f0419681210c7524f634c83b7027e16b403080eb0d9504fe21b813f03e924ee3b18cca925f24bcc0e46cba63e10143658eb2925f56ac3fe8026862f4dac9be87990ab906462138190858f115418b828d08623804163954d082d24ae34b8257a6d6095cc154927808200fc49d948a8e6327dc398492390d61a5c9d094b1074617a201cc697008e00e2489c91322d5248602184a684c746448bf82631fcd00e6773803884af4dac12b491f90825c1a48dc83f011628c23c8c0c50f21244ec268912922b4eb466d4913a476097c949490fa2fe4644130919e91f7102c08b8ca686e70dcc16448e5a2fa42648ce48bf8b020e6a45ec06700d657020a0c697028120762c0881c912f12cca5f481d903a2b2244acb6f172a5cd45b0435186a247c491e825f25311bc62bd87d70de21cac90a47e1aeba0b2a378c7d9005a064c0d2883284f31bc4bf982790fc1224e93b929904d248f2132d1cd22fe09948c847dd8482069441b42bda2d60af4814825d248d0af61398b40856f1f7415e82b6911f1a7415f985e910b205c49745df8cae177a441d679110609a4a4d4883a2de096c8c04881aa9e3b0243dc85724dd21e6361908e8f671ecc94b465588aa0a342188b1d0f5219543be47b38f5a4c143d993088f5b1eb43dd930690ef209c3ec48758d2e18543a484b30fae1f64bd38799011521ae9b596312baa4e44b1e945a90cb213c6194861a9d6298242fc84f19d921764278b709007213c5aa4801909e2e223fdd5df26e91f964278d088fc3098480347dd857a40223dfc5d7297d0a460a982908f530b2c38182c48f47092c0c389108f2f008c05a809e8bbf16043f28f65004d044e3f285df0bc612fc08947918c2e3c0231bc6670bf237d214ac77317ea19cc14a8d93303e228c3f88a5d12d218dc351477fa6925e023bdc3bf269d1dce4278d1e8e9f213c6c547478bfe22b239dc85b109e215c6cf47339b262fd44458b7e8e4f213c6c047219a92351c2438d448e3f1f5c3ea873d01151c7619b881b08b20f5c35a952d06f25c9c9d847198c86388a389c14f097a52b2385c7fd0e8620f2382c49f0e0a)) (q (ReplayFast.packedGroup 6 0x1d743bb857910aa1d340a7863f1a3e201418187f71d360464aa344b99b320eb619283ac86bb213c3438663140a17d41ae831b0f3a217c4e786bd02b627cc2b286bf0fad0d76343884f140a198c1ae89cf0d7a33940ad844d162e1d1cc2b8d1f1b02047c3a4840f0ffe188425c820110790d762fa884f0d0e198c218832503a20d740c686a30aca13e45db8c4918c2057473693ab0f321ddc1068613187a0f842cc833b06f204641e38f228c270f0430944f98aca0744192815b140e22bc45888a3135a23b427c8bd517d22ffc22687491cda11ec1f08599107a20d431088051d9e303223dc44d08f513e62b283250862198c21686f509f20f842018405087a0b2a37acb910dea34a431084b893e722b46fd84491a3e04ec6a849998d4622b44cc844917d10d760e8843112ce25a498c88a3140e2edc4f984f907c2100c1ae4a07a75a5fa44374a058d0e198c6cc8c1318ea07446b7844902b21d1cc2b8db5023a047c3a48d3d1ba20f844ffc7ff2ed516be2d78bdb0242301a23cc44708f127e620e841b19210ace05f84392a420acc0fa82250c8e04b46538e3493e72edc5c88c3c8c0b3344b148bd4866b0cd430245e78bce37a20fec67d017e10e419381fc93df106c189822b2e5a0fcc1ac49ed92820c0a23cc3c708f127ae2fa9778933325a44518b91133230f24eacd751c4e31ea4bac211081a03f2448c45b263e083c320889092671e643eb40e581ca59440794891844a04940bd822712ea03f401f81f6814f029c407895f001107f644881fd025e24cc02b8ca72bd124ce071808502011e8e072841501e624cc1fe9650882b0ca44b0423190760ecc1d8873d1dcd04ee09d8415046108de42d80c713aa1d3a0bfc81b08b2077421b83d704aa0cdcad5864b0f465134013817f031e5b8c11b802306ee0a4c1b749d593aa031c4f4c84f12f9279e18e936884470c7c22a964d04461ea24efc84f171d1a7e2ee85d71065031e063936d0d3d277602381a48d3f1a7c427865b13aa276642d8b7e93af1d0c57449d5818e217c28c49d390b6273a4e8c84f10b632924e4c45927ad146619086970f3a58043eb87d50a321d0c3c247a98f3a0c84074962e8c470c8422c81dd08720a3405f933f0f52188c04580811ef51a7e34f89c88d7b216c35e49c993921cea4e7c84f17e927363ce8e6c84630f5c11849c99392031a31dc63b17e9272619080e90f3a041408189c92cba272e01e80908d3f031c22a831d26d21a7a4e4c0e91f4d26464b389692632228c9d6892c8d3f031c18e84551322213c42b869f0e1a350c60c8689023a58a44509319275a35d41ed93431996561c50e8dd70fd25e6a4e3cb91117632424ccc96712d24c6445193ad1722344a4c8c0c72b1a262618e845501d21e74b3789158206041401e80ca90bf1154401c28d2c991bc622382450fdd07fe19487c2818f07fc063884f19ed031e0ff80c70daf213c1ccc8571a11031e0ff88030cc6031c194884f07322f5421987c306ce5e0c4328405087a56a466d86d702b21bc43a38cec87330ca433183990de233b42b285ff122a1e4c43243998652198c43481d110ca336c344844902b21d1cc2b885f023a185466883e10731245634486a31bf6259c66893192aea24520ffc66503fd26160ac8d1093071a244c185691a8635d408e8b9a93071a244568dfb02b2344a4a7c14f0fa907fe42781ff129e25f642b8dca929f07fc42780c706522e3c3418cb712e230144a78c6908ae59b43868d6315fa34ba4a7c44d129d25c665b8329086656a44cc8d2e929f1a244a78d63275a056445798571146047414c842f1a5d253e229881b07b65e0caba83fb130634ba341c329086221a40e88c691ac61a249d688af11460a6460283ad86ce1014ad486d6853358a444595af1a5e36fc08c83ac83ff213c06381ff05321e4c34f4299818e07fc32d884f05321e0c341830710ae332c145876b08561b6460c84332b4a35d40ac8245221258648c146d9917602a4b64468390ae332c3b5830923290d36215876b117602a445088a72a6623dc466834c8533113432d832308625e0c34481db10ae35d49d688af116a228cad4832308625e0c6ba8d43084e0cb45c883f718320a2436b41ff818e07fc14c87930d610a660ff80c70652213c14c86f12b520ca436c89bb129e111c4c2966d18c225c461e8bb70aca561c6fd8c710d0625f24a7c3290db226ec145894f130a26244c849bb88661f0c61e8999af9a264e18497ae93231e4c5db49898856076445d88a111ee0cb43c98c3c930b1e4c624494f86521b64215876b08a659b440d83db2f060d9c4b88c3d07f62edc44b83b303b202a408e88a102a654cc47b834b1e451b663c98c2485330ca4ad4829886bb222cad795b118e10a660e88869065230f414c835d176d0a66624832d07824d3c0898c7083ff031c194884f03b61a24226829903fe2d24378842b129e2dc436c95a916c51b665c4856505160ca4196979d07ee25a443986a311761b6445e8b30929f0ca4229881b07b65e0c1b383fb16620ecc45d815330a907fe0638329109e56a40e8868903fe0ca45b1887502262e245cb85650c6e2cc41aec367080a1b5a14cc44d0d12076c194894f05320d749d68159115e1d1c37895a92f9e34a21aec44d129e261414c868906521bc46ad85650bfe1a8c4b3931906ba) (q (ReplayFast.packedGroup 6 0x8dc248815b0bea1a1c0fe81ff06fa15a41a1884f13aa5cbc665437d8cc61a8c4568451132107fe357869d02a207fc1b7c42f2b490c5e3b582cb88561b620ffc15b0bea07fc2b4834302b617d44278d43058f04741e68f2283ff198c35188ad12d2114445189c7062d07f635782370922056c2fa869d02a21a1c331979503fa07fc2b4832306861a740a8870d087a21bc45789ad1146101420183e10862056c33182ca83ff1a740a884310d5e0c8c0ff41fd8d5e056c2fa869d02a2198c0fe8569058e0dbc1a1c84f18310b1e191843108aa03a414684810caa278c3cf87a10176268448b8e9320e6005c20b82c706861b1c3be436f8bea198c4278983089a342218bc857183107fe456843d2f061c340fec8ad08a226620f9c42d0ed60a2c36c41e9865a11e20a1c1a50c4220ca092c3292ae9044618496c4803b00749b6823703fa07a400e81ff028613dc088884f13a21dac50a840f2cd63c3c1b7837d1e9a394c2cc80a1024a15946c08749062e263c0f982172a9e588c3684317942a379410c840d00ea01cc4408504824b3c3c073869b19ca27443b58d51142a103c2bc8125062e085cb11824524c104963b5842b0cc6049403a83f50ab61434a9e437d886e04fc0fa812d0b5a03ac20680fe86df039c78794cd0aba394c6f28075034d08160ae880b2669050e08881fd03d200740ff823713a213dc3b9884f0ed6050c42a8d928287274427b884f1aa20cb41e0815d0bea19f40a185651b0218849b687c71d7e33941fc843d2f3a4c4c44d932c828727444278d51065a108c53d814283430a2c1968423045611e4184934b11d5050e33e8d5103f60284092936d19c904963b58663088e0a2c18485348223439400e4057844a049406c8111073e015c1fd80b9044e0684ae840f1a6b24cd200ec1e903fa08dc1b7820509ee1af40ad81db0bea27443438663003a06344278d5108561dac2248e27115a1d1c45788b51b0223244d68a570f521fa4672828b07ee0cac078840f0af223f4291964a81e310dc72081430c4202e41be962322a9007627b86bd02b6076c2fa84370d0e198c44683d7081e15e442785e70aca36043a4801d0fd2295c4d595e3136100761eb8337086e007441a9727100a17242268ce506421e7407845e782b617d434386630d4622b44b38969087a11344a489ad19ca4cd452b88050fd254b49c995e704964fe2155c80b1d9d081611b81fd03d20dbc27b89d10d7a1dcc427876b10aa103c211815b0bea1a1c331822b079a08142b28d810c420aac3f9823922d90aae8aa9617222d08160ad85f50d4622b44b3896912d60fc498c88c9113a0aac15282050366028418380cd00f6040223dc30902ba44421b7c953046e0dbc4278549031a17d4219856f065211c4be6847b02b643ec88290f7106209c4883447b90ca26ec612436f88660ca4bc1818d0ade213c63a8d6f1a0633140ac830921f507a60fe823703d21e4c1b7438f81ce53321b7d66b0cc627444e784f7015210a42fa81ed1142229c45288a3119a25044b486a30aca0dbc4278d810ed61d241c7840f13fe0f5c3d4964b19c90e3e0ec8aa486df039c05485f50ee604744278d810ed654ccac387490fd2103c310883d07763c8c0a9815d041e116c6a84353879a431a0f4c1fd046e07a4343866313a2273c27b86bd085a22ec2fa88a111464c644b4847d10de1a8c1f8844d0aca1dac36c8ce51b020c1c4e641e9846e213c343866306520dbc1a9842f0e5e0f843869575080610f41c78c25176e30cc3b580a9051654cc3f481e8871f198c0ad8a070e8e22bc45189ad071e22ec5ff8a5727561fa4481438f995e39b49d5859912050d4e1a98c25176e225c215876b0152229c46682232c9630ca1a9c66302b60d4c1c788af1162228c47689c7125a088c23d8bd4871f1ea450343538bea0ca433183db2f06114c20c83fd0bce1594302835317c22ffc3b587491cda4eac42a802d0f321e146068621071e0a821a9c15b138e22844539319119a21bc1f8844d0c7202a43b5953306a60aaa31cc22319a10d4e08e83531e4518165e48c91162e088c64245e782b617d433186a3115a25a422688a32c9a18121b7c32918ea331460981db01521acc4509319044628446818d6f089a0a2caba834d1a7907a6214842f24460de4114811903d2229c46682aa83fb07f411b886909ee213c1b785e70566347a309c7f12f41179e21c80bf2c4e0c9c0fa840f023221543f8875d0c724eacc1d436f909e08dc0fe886909ee59ac4e785e71a3e198c309836f1aa205740ec85f5064e18fc2b28d810e924de435f8621081e1ccc2bc811f114222944f688fe8d7f0dbca0a82648c7f0c9c1b78d51139e1a8c4b4896b1146227435980a1078e3c140d94613939e17d43f487ff081e1ccc2bc8ed28bcf10b42fa86632c5237ec08e88a51156159444e89b71b021d2419387d90fae1d743bb814f108e21543f4840f0c4220cc41e881507763ba46a842b3887202fc19382b3027e07d451d812d0c8203ac4ba436f886a077c22d83d7066e579cb9383771eca3d741b780770bcd13e60ae861289730634882435d916a270cbdb43038b3220d20fec2370d0e213c1ae84b9075a1af40fe843d089a200c67241fd909e056c0ed85f50872198c4378747115a22bc45888b71b0224fc43880bf064e07f49d58e6d081e) (ReplayFast.packedGroup 6 0x236e68382451ae522f63368337212e0ddc08c87e9143522de0b1947f1c4d22ae93c957123dd226e4628286912f005c00597e2912b569c4e0488d893a1512440c64f176902deb9680b70545181668386051ae52196347977690bf0a2c67c48038be2353a327c44317ba303c327886e8e671d7c04487328fcb023c79c47a1865a236c47c884911da56f23cfc45b0ddd1e5e05f80eb0b5a05bc3cb477d81c6008a3bdc68f089e058c40597b72c4227041f995a68ebf1f1c787840502d205bc0cd804f2bd11d1e0bc94948e673c3c073816902de1bd602780fc8db3001c0e946d18aae03fa360c0f729991afe312964f026e0da40e746838106008a338c08f0c56606a331c0a12c49014604780508cab04a409c8022851f0a3caf44535994202a45f9421d843a087c47b44f9ab0a572c7aa43a187421f5a192c6ab1e1e039c4c794cd29ea52fa089cf0f01ce05f40c1893c80bb13e4089805d0a6a0c9435683551a4e11c44188829105e100c3eb94132bf6053a29ac05d022614d427c45498d2a560229ac5350ade262229ac3290d5a56a423883db10621f5c3ec95d52c2e4efa1a6c28b069903b6145844d0699017627c805d083a03b2291c79d0e3d14661e183c916ad0d761ae8e26883b1e7414680e92c9a3224360855c81db03b42a443558e861ddc3ec430388821072076c11309f20174076832706062ccc356940501ce612c7878103007a508a181cb4b064e57245bf868f089e57d45bb851916e618fc2438523137a22bcb92968f02a60d543ea87d90f121e643a1884b041a201418186110d490c0e5b995f516ee5724593832716f215e42f78e270a6a163c5b2883116b210d4181435586aa2de4308959103261baa1aacb270af217bc7138b650b1e2d641eb83548b1f1fc452e4535819a4ecc94294bf05b2249492a452396960c9cae48b2716fe57d45bb844f0a322dcc243863f0d1e076433788a30d665d1c5ac823516f215e447e852323511466afa8b770d1e572459383270c4e21d49d587491cda2de43ae87770f12053c2bc94eb0a3226f4457884b2f6e5c9440285c116ca3a241eb87e914ba2d6228ccb77085a076433788a3135a23f435981eb2e8e211c29185270232163c5ac87e925b610d419d976e81db044c27c805d10a203b21aac3371eba10d43b8807706aa5d541814355866e3d743b880770e3e387c3e483b529aa402c41d948b0c4e508a181c33706a903b619380ed06062d545b8830f078609148c486ad22f220c4aea87d68607439459c40ed81da2dc41e18b5516e20914187842108860c9c23289052632389cafa9415173a48d411a83e681db57245988443064e2d5418780ed07760f245b18435066e3d7418186d509e7053c38f430380ee0c0c30e8f7e860701dc19b83030e7a009c1aac7f71d36579cb93981686070c0c3eb40ed8842119448388a30d662794afa80a102322e5cba38b63086a0cdc1eb83752a9e14d202ec11309f203b42a4958306aa2cec5bf8b332b5a2c9c45d88a126325a3c06685190f3a533402e435589e60d5231fd7bf274a1f62279d5ad10a213ca02ec79d00ba15744928c888a6f0cb475644f3966219c445d80a9114e24c43ce80e9299a0c84349879d01d258049d987d50fae1574644850d0eba13cc4928537282e24aa31cc4371bca04b411381fa81db03b42a4cb7510a22e3a076c11301da2d2c4288b5481db03b459d835590a22d22076c42b0ed60a2c07695ad06aa2c9a076c76b01da2144ad68b3086ab0c2436c4113adaa1524ac696d50f262e2cb6a84f90a9218e45a88b37089a19bc192843103a20eb45968ba106aa2db419681130ef62e4a1aacb370d1e2db4196842703b62e6474f8e271016615c45795d9114626b443383550b7e5e0414495a28a9313e4b6a82232daa15243c98b368a932d145a896d5171613e42a4863992a62d7a2a4c44d03b60a2c211834d165a15245b6832d2f3a240445789b71c4e295c5cc87f117260ca445e454983b61134145834d0a922cb231ac0a92d3622ea159c3b70565181622083bd065a2b140fe45e7a6720d7a2e4c86b1e5115a607381028acf2c9c5bb812316b114d693892750a5a41fa27cd3a70a6a0fdc27c87830ace2d1c3b586ad280a18745c38b95090e46bcad695511c5241b22b3c763109a50142b38b888a6b2e344268b8e89f30c8cae484312b1a11c423783bb08a613e43568b2f2b5218745b088950fe22e5227cc84d16aa2dc41888245282a45e2240d4150ebd10761e1830f08c90fde1fb8b7f10b22e8a1fbc84d10a22df20ffc3c103fd0e7e1e681ff83fe2e421ccc15d02b63102163c13f01d50a6608e811f1a55007600e884f053225f2155c45105550a6600e884f10b6362c14c86830ade25c467b429990b60a6400e82c719ce1d3a163c399003a1d3c00e839f0bea213c69784f9082a358a14cc01d07ee0b1c1cc82370d0e00743a7842f0e5e0dbc4278a07115e228c602832905310b1e00e82c707ef213c63442c787320074163839f909e3012163c15b0bea213c1638d2e873308dc31a801d90b600721bec3cb083611920fec41d0882280a00ec1fd003a1cea0fec793003a07f20ffc11d2dcd07f611b869d02a21abc24885f502b607f421981ff0ad25694ac7818d1ae2505487c82450fc907fe34e81510cc622b421e844d08a2279c1cc41fd8d5e)))) (q (q (ReplayFast.packedGroup 6 0xc1c053885118f2097c04a87d10ea245ac48088df108621147ab91e903fa0f744178ba12442119c32789ff0bce030477942b7812a0c9c1838321014e214412f875122d61cdc3a4873d113614bc5d089f707ba24049018ff51386210c26e84e72742130490391fb287a0ada12fc3272d6e0c84683828b03cf1084183875d03cd07f612f8fff245a09ac8f641fb8516079e15288c9120e07f204ac09505ce054204ac32706520c8404a81e72ae25d14b5b873d03f65cdc4db943100b907ee18390e52db61dac3ab41e7812a0c841948327060e5d14b5b84232db6079c1dd9737136e0f2422d805d19c63674b3493230dde0a2c227876b01ee190419583fb03f623e20f3c3292db60c9cb5b832103ce1b44b0b93f52ade1dac13346d186525b6c19396b70ed6079c19483272d6e5d14115809506420c1c42f920283cf0ca4b6d9745064e5adc04a8321060e1c54b0b956f0ed65d14b5b8423045643940f38ce31b3a3534b4f828b048a3c443d041e7ae8a079cbbd8f110da11c5619496db064e5adc3b58881064e0ca4b5b8321060e1c54440832706525adc1158321118203e4b3680028e2b08ac77684230c0a338c6ce8d4d2d3e2812302c22b1dda5dec38a8605296257548ed88492461230611587a522d61f4446088dfa45206a49d090c9243a2da484d48c193e62822440c32706525adc19083070eba217e65890e50eaf108c11582510e2a338c6ce8d4d2d3e0a2c1228ed90f411c56115977b03ce3b64368c8510c0b108c68389e51ae5079e42888da812b0c9c0f39571012a0c8419483072e8a5adc115860522c9079e04a832106520c9c3d283072e8a5adc11580a70c0a079c9fa80f9000645ac849881b133220ec9d0897e8c0b08ac21183c91b0e338c629969505161dac0ed961f054a0d2c4668f9c83cf0c1c19383290642029c04a86051232585caac82392ade1b443e888350016099c40d81e68c0b0ca41938321012a0c1c053860500ba5d14b5b822b0f4a47a48b58243274226644408faf19623dca302d7452d6e08ac4fb86051232585c11c956f2e421f44005826703cf53d40f389d48c0b47a49008ff522d64e8427498110a5f27bc6be40a7ae6e181204ac32106520c9c183875700f6025439b83bb2e8a1814b5b874907ba108c115805d050e226c4608d8719c62324145963e812b1d5c1908327012a4f4403487d119624e8a04ac307064e0ca419083bb0c0a1d5c9fa80f92e8a5adc1158003103616ec8b58423070203ec42f852f156e361c6718c532d2a0a2c3b581db2c3e426c91491eb20f2476c198832f012a034438a80a68a5f5b648b8852f20c9217e3ab832727ea0ca4ba296b7045645ac07c800308460c1c19083bb0c0a0f7402e80fb0eba1f2cb4688df10be338c14582a5299a055cb2e88cf0dfe1c04a2f887326ce07dc4b5485fae8a5adc11589ef10be1834a7748dfa7ea08ac7d380028eaf0c841948327060e1d5c3e795710e6e0eecba286050e920f7402e889b1942361c6be822b0ed601fc7fe489bae8a3d5c21096b513de08ac232807f1136242a3abc32706421d5cab793a1048626ec1dd8329060e181444083dd00b922061948321064e0c1cba287d10f1222046508d8719c6108c115969505161fbc3b5932e91035d14b5a8a0304565b345054757877626ec1948307064e0c8430283dd00ba1b44ba28a0704522464a06823b2ab208e4ab986c30eae32846c38ce318a635f4211969505161dac0ed807f2c3e41741a78fc48eaf5d141dd96b513de5b643ab881b1066183446f475780160f743f984c10eae27f4414862d023a27e472f88808da30c9c3e88a0712325034368850494175ad4b6c88df8ed6217e2108f5708ca241c46496b510be237a503c329064e06a45038ca114131dac6c34a0783520c9cb5a89f38ed65b62302d74513e65ad44288c7903b61812502c28b0f4127ce650842313e526ee19083270f9632c44dd93a1274601be037855c94075ad44f7822b00fe45ac7fd84cf1fed27fe4c496b5045645ac4f7807f09ca3fea4f7c8511b71237e7ab84212d6a119448388c911be27ba4fcc3fb242d217e152812110bd26ee19389ba93e732846718d9d1a36314c6a696950516076c3d049d599561dac6d1425f93aa097c13b900e93ab49ac12e905884cf2754133826904fe4032133d26904ce415a4f3c9e713e609cc13a905693e740bc13b92cc93db0ca417349e7a40648a413f8ffc93cb0a2c196961e93c7256404949d5a59a40bc135924c89a7412cbea84d3207d273602684a2938f01d40c549c39fea13448fe49bbac2e3b024dbc3cd079e346a4ccd20116d247f24a6c205129a5eda4c8c40d1e1d2626b898d7c93071ca4013497d92fa0c541878d0492fb338c1888d9a92eb553c04949718016051a0c4c0e903120bfa281c0830c2e140a2f4c697018a17a24b5cd8f1a365d1c5f9493d865a212c9f595bc9263023c08342b586460ad2496c3270e65075eb3393e301d5066e0cd86430c82084c108840301be03ac0eb8116925702240cd42058d16081248bd71f03950096190879d00491d4648c8750869322bc1a4979c92070cf409595d092034fd471041e183c202f2078c68b0aee202c0ae80f0834305640d045e7862627e46648d411baa119411581210bcd1d1e1ee874691f332845f9853503b2557a186c4290619) (q (ReplayFast.packedGroup 6 0x15ec33d95ab0c1a016c02386cd090a009c42081e2852321ec11b844d0cb6581c3448857109e0d0c2c5811f1aea0a44c2b464f864611c20a4c133025e20e40a4413d8c1e04f4327485f8e7a1f343e79531004d20e64d486ae90230c8c0618107051e1e8604486828eaf02f4af441498266083c09781488b931f543eb82358e7a01620a4c84f07c210bc59c95a518920f1c2e4413389ee1d5c39d820f025e216c3d082370c320f8cad596610d7a1c2c0998149139e11344e888bb1142053c98c881102ad052611b8327029208d23d0c85b0e9d05261f187ff1e3e04f43a4808f02923a342ee98128eaf13dc41c873b041e04bc42d885f139e1e843ab840e8f43144c34b95ab0af6183433d80470d9a0164013814f12d91d5e34b95ab089a1a2442787a1019a4d94a0487570b32053c5bf87430b161a7c6a893a107ae24423d0c84f085a56ac2268689041222bc45195cf16fe0f8c30c89f70e16053c3d0488185160c24b09485fada60fac04e87fb8cfe02b406087fa908b58543784839825e1af23d0c69707c64f8ca34965d01ba19543d096888f47030c19389310ad91e8604480228f2f5fc441c479581860b223c3c6972c6d1d8606189308eaf0f8c30c95ab12ee4d921b4c337086e04d4b128369122d1b663a49810826718640994493811e0f7c2498f270c2e04e406e86d88c9f5c7c99244938c2e3692107c64f041e254c36b43ab8eba02b2119c4931de65e1c486420f90b62552097c7930465015e02b83ab025e083c3a8d49101fd08ce119871590b61dca388c84f17c11c3e4278c90846706043c9873b03770f8c0cd80e70d361f1c787823306d6100c1fc83352e62032caad851b0376157c38586ed8b323a62368d7db12950616b88837a8303216c0c08793128a007408d89ce8303216c0c0884f0da10606673873b003a06e4216840f023e573c45088a5129222744278ce70e761a6c0739409095206e4207818509ee0604740815d1aa10616673809d030a36044f88d508da31e4c5bf41b983be1a6c24d81b88d97144c24d8e4f28d252b417787d28c9f213c66841b981ce5a9a0cfc0e70d361f1c78783f902d205bc11381b90d96067a302c4b11476192409386450f2d0cd63e384051e1e21b4af4892a821b043419a45e7909e2d8a2b6c0c30ef25ff45434511951210d4288411582aa04c408a949c8303039cb5387950b321a6ca04845b066e0f5c994962d02f606043a480bd106a02ac78b807689371e6428986ed029e016424d96b0846710d43e3875f080608ca1b5d43501ce1a6c787816902de0daa0cdd32b2c4a02e4057819a83af075c09c81d702e602240e6436ba81202f4a34836b29e914be3f4856c8a2b2054bab451187c618943ff8aff2b6620f441b833b2e8110ee3ff96f68803030c3bc8f3f150d0e565b68ba110162e621b2c443148d0d6e3398466859f115c3d141c388665f3200cc0890386006215bc8ab23de1cdc9fa956f20150a0ea0082a484bf45acb0b8e94800f27b40034247a4121bb437341e782d65dfa05bc32d048a389c0b19704814f109c3f8866b050615e42f795fc812b57a43be80fe800f0544ba28327016e32841158d9d0642338c145844f08462adc05381df012a1e9428e8307056e1d448b581e708b6091c5bd8007136e10ec5f981d90ce6047416788430ec21da41af962b11ba238c19888d1118a07f412f42cf83b23b2c152961f2196233c195814b10e6105c33d81ef0a2a3c4a0f3c44f2e6e35340f3832d0f4223741ad88431dd90ade19380b7194208ac6ce832119c60a2c21180a7060e1d7415288c721ca079a141c7f11d39079eb9b8d4d048a079a05bc327016e5ad20fdc45b059d001e22d800683cf0cb41ca40b786423dbc220822b079210840538095060e214405b81e708b607ec42282471742119c60b80078182015c4b18b3f1eee1e1c0268213000e4c7a123d3232cd203dc7bb41e7812a0c9c05b875110a20c847b7828b088208ac1e48421014e0c1c6b9832d03ce210cb1581d91dc2305c1b283e683cf08ac1e48605240502de1908f6f051608ac1e481e6814f02dc62981db1b3a1a3c1938ca10642338c145844f045602543d2851d060e029c12383bb136e2dec4fb8d9512020a0c3a8916b056e211442187610ae202b449b8bf3068e028c05085110a8e539c2428d8f024615e4ab142b793ce566c7fe8749274214bc268921c85070eec21183070eba1f3c05582a52c3e20ec466834b0c4a26cc74e8d8e848f0c1c1938321014e02dc62981db1b3a1a3c6508ce30516113c211822b156e02543d2851d056e1d448b5840110861d843b4962b066215c449b8607048e1e3c3f788d511ae230c4e082830e22212a200c28b0846480c15283dd119e2dec43980ad0a622fca15bc307064e0c8405380b718a6076c6ce8ca119c60a2c2278423045602543ae87cb2c2e02ac152961f240a231c465832b07ba4c644708b7b056e363c3f88400856f2dec629975500b2011c23e8d9484bf15c449c861a83fb091c172870f050502de19396b704560c1c19080a707923d5c210809510a2341c145825f056e07f45768ba108ca241c46480ad016e305c32f846683fb0f24183832706425adc115885104be0adc3e887891a0e0a2c7ab8421120207f412190c905ca234c4649647022107f63d2832107920c9cb5b822b056e) (ReplayFast.packedGroup 6 0x398a2a5c9a90e9e12742b287730a964ddc312859d93a200d4c28454b8a96012c19396de8a9726a43a7849d022a121c2bc87730be619944e887f10b3912ce190802501d21e742ae8e0512490e866fe85bb0e76009407483210f3a1ea412583a10ab90a4e2598bc880af14e41fc8b3f0182015a06fc0df0526447a0e9c67b064610c41f2846908061cbc20280c3058a2044289800f0a95017e0e781d30106017a397c43515fd1b7e36f8ce5088e35422dfc08f1c0a041c06680a10412513c2df47278ebe02ec19a471d8ef248242b646ef8ef248243d146e98e6245ea093c0fd024e1afa366c32326d2101479d46bf81621df235ac5830f210ce619683388d130c64a6142cf863e0b3a341c4252e7d06be00581ae826f21fc09b4671888e2202328c66d2c0901c63ba80708c770f9402846178802438a309c66b0c2515f6221857c84c7221c13145fb81c61e1a15ac431056916de3448864851f083c6664155868a055202dc34500b502c6058828e803b065400e42d3888e0b4a2d3c42712850046a4680108a0718343ee41af801e06ba17ec9192ae6556417e44bb845634da253d57327ea0752245c7f10ed608ac3bf42eb8d126154ba34097811e185c7028107012e02e406281cd05d6140c25d84a70e8a14220f3c61907ca1d1c0bc881b059a3b0c229848b011e02240f39383273916361f294948aff0c74a2843d5811e1d24b904371811e1d24c08862b07a904de09b860f190e51bc02480af0dd203141b8450b87ba1afa1eac50b07aa488204ad4ff0d0603fa043c53907fa2cfc09397ab018221fcaf48095010e1fea2bec451089a3392285c7490c5637fc1ee850a8ac305ac4814517865a5b4471344b384562f82207d3a124410fb61e48a6e87ab0c849d043778ec6326a0b8cef507ba05c21b4c625011e0fb219cc3bf2e0105c622d817103a61bbc044833d0b190a361f1867084d7144c2cc896f299a1512132c93b196d098e1ea836884ab4e0cb0041a78e92023c25998108303206c35a417f8e5a539208bce67022d051631d8d8a82674904810826b2549036e09980db068a0554ac6818e8267036c1a281550266007421a828d16d61cea099c0db068a56340aa40db84ca036c00e834502aa1cbc0c740db84ca0d140aa872f01b6063a098c2632321036e132834502aa036c2f585fb0bfe1cbc09887ff093a1d242b0883301561ea2098c72f022b216c20740db84ca036c42d834502aa1a740c0872f142a48bc08c86bd022a1a240ed840f09ee19942bc813d08a211240d38d5112963c641eb8131127e143406385950156121419c411582fe216c344872f071211240ac80e1878e3bea06dc265068a055409987ff0f520f5c12a814501b60c8408a802301c23c6c149c067020904ce42d834502aa099414983770e5e145c0ad86650d12274c4e8840f023e120c45088a5129222744a081332669145e1a281550e5e13da1bbc72f13a2216c39789d32b56103c24188a1263228441c483d704aa04c440d80590e3a20d41fe874310be1942149c18104ca0d140aa872f0d79069e21b81dd1aa2364c1eb817f026211641bb8d990526056c0d3874d0496201458742f9868a1cbc0aa4265868a055439d842f2c39036e14980db0a2e02cc04f4263a2fe099413182592ace45b2179c2f905e65214082427fa4e6405413f928e893b216c3934377866e2724002837681031ff43fb80810b91063e42789d8826309543fe87f7031e2ba402c80812a61045633d857f026204542d385b6828b19ec24e81450d9a16dc2be80588b4f261c2d3837a8e833a642c584931d091b3624e81452dea5c8a327c4d125e9142e284850b1342261cae9463590560dea2f2c0412f3d162ebf88e9884e3463c13891c28687069c0fa4155868605542c545cb909e2e5a2c5c9530cb5124e36386c3103d05561a1842f2b4a016c1a1812f041e254c0aa43df909e31220aac5bb031a00741f085f50d0a1abc226815b10de22c444e88712c0e089c33388ad07be1ffc0aa84930b1620dc310888f0ad601fc0d983c71e15162e2dd88050b9612a498d855c892719ec28980e301ba02f4446802287bf056c2fa866710de22c443888af127e228c00e85bb0d3a21ec2bc8ecf1d02581408f8a53100a12a43f48595014220dc41a84850c5a1d048b993fd0a8d0d0e42d89450e76016c107812f10b6007435e844d10de22bc451834307be1de4724849287bf17d4226815b003a21bc458889d115e228c34287ff0926615c35981190142243470a83df0e4d124e50a89ce87bf261c03f896506f50d0e35e8343089a103c43788af1146222c4e943438d7a113400e922f0232103c332813d90de22c444e88af127e3b3c099c8050b761a744f5965707761fa4063c835106e1d24316405b8266254c248813300b604f428e89a9018d04f6099805b0a3a031c1ef820f0c9e04d4113873110ae04f44278cca827b18641ef8471060e58cc201842f051610a431a822930c20dd44418b230ffa023c2dc85e50e95016e02d8133041e32d44f48731109e58cc30c842f07be11c41918403027a21ecab58493111e17e48e0917f0ad609146ba422790ae0d0a0a4c1050206020c05e4135a7c604d4b1280af0172089c06280830395016e09982370292016c1948291ab5617240a787430eea1f620f1c14f0b91016e11b820f0522))) (q (ReplayFast.packedGroup 6 0x83c09795b706460f9400180570b76089c3579265085e58cc544840310f61d043f48f0b0af217b4226866702c6389cb3d88ad115e22cc458880b114624fc46b8871199660fc2c986710c663a0205bc22d0dae1abc05b8f0a845b0f9423b86d72f6a3c2a10ec22b0516111c19683bf2c3e210cb15419187f660f20a1c2e1073903b6001873a816f0efc05b4003800626a417c8003135203b40e8886908020074111821c81db000c111805700060ca40a183db01da0a34333819108a65e0c1fd85f5045a056c00e8419073e083c226886f115e228c4d695cf03da02844278d37074e1cf4a73876f01560a82146c09504d60adc1e6871084d7213c5e4830917a908b600e86170cca09ac11683cd073e054c1d983af15e202ac03487d908fe2084412986a84d7213c5db41ff8bd6290a076c0031352050c22983db00ae02040c886b10bce03b4194978307f61a1430b81ff0d4217cc10d8749100107fe04086b10bce03b44278b4916aa08ac18482b723e207ac0a983b3015638ca0f5c44d03b2081c1a4985681db277c42781d9169203b45aa41438322000c4d4832900ae16ec0c681eb0c2e08740a1815b0bea0a340ff826b0cce0e7c4278d1284d7213c5f441ff82b617d43428a1108920f1c45788b11df6228c44e88ed036601fc0ff820f048a11e49ff83e917c234a4ae786211a6d07fe1e3815b03d214dc08e8bd4828717d433283df028607fc116c84f1879087642e86b10bce0efc29b80b716a907ae00e89df010221743588e27115e228c45d81bb909e2d220c8c793000502de22680b6826304c441893be82872e945d48bab174e11ec1158ba482230c2412291e0812b213c1494081909e2cc2006c56705a6251a001c00301b61c54040805713a6000c0c7801d0bea0474b1488a5113a0034178807b06c5003602b89d30006063c040801d0cce16ec0dc800d0d7a15f4c29408190b6015c4e98003031e045406d801d08020644ae788a51282184c3b9400d8f3a0094074982e8007216c2dd83690a220da41f1814300ae274c3338115001a15b4001400d8af217b43a4808f0c565b04c08883b2e421fa42548805090a1b44b1a400386d2050c00183210f3a1ea4074974b010217244c580ab1591000e08a85ed00ae274c21689d106d20f8c1a281bb0d7a0764342820f0afa07ac45088a7263223347138207041203340678003020a0c240668195020646448c480a1038a08741e88111216223d4116800c800706ec35e857d0d0a015c4e981eb11424c6410480cd06d20d1410781150bda10b44e883e3028616ec1d0808901f63a94001812904d63adc04a43a183761af42be868500ae274c0f588a126320824066820702a622944a088a7119a27441b48345041e04542f6842d0af2199c1f181cb01fe046405085971086592a0f5c5bb0d0a06ec35e805713a6050c1b481150bda27442168345041e199cc1f80a103d60464001c57d07c60e84752837b0b321fdc2e483e306f61fdc2cc800301f220ac2ae87d12ff2220a1d0c3090516072c07f8153019a081c45788b31192235c1b882e304862c8a001c3e30e1607548cf9565010603e4001825b04ea45fc9cd91cc86e308a4aa1974f05490da60a18773080227441b881150c4a0da424e85f3080200d478143718ee6015c1d089d28287015c4e9874f02860f8c1de81150bda0dc445d89d1064e103c3a4808f0c5637fa207c115093a1c142b28ad0877b0f8c79e4371914625a4452894100ae274c33386850bda15e43518565093a1d2404796c10a5e5c820a1c05713a61dcc1b88327074204541de86a10be612743a4808f1cda0d54c08802d2e421cac0a1849900ee08fc4d08506877b015c4e981bb0d7a1dcc1d0811506e2109c342841d0c4a0c9c333857d12aa0ef42b285bf09390ef633386a312ce25a498c88a3041207b406680a1252204043d682d901061e649d1925c874317b41a5437180ae274c333868513a222ec451896906e21a842f9849d0e92023cb90891930a10dc63518565093a1d24047972112320dc20ddc36b03750d3e30b9850837706ec3a78773069e24b431283a10d42159424e803506e10e86312859d0ee50d3e3a7805713a60454496958713a10b4e08e812117dd035e713816303b6106c06b83bd065a0b4a0ffc15d03fd0d2e2bc858e80af1a7402b834b2c0e05421a5c34b00ae007432d434b80ae1cecb0384332c16265cab586cd07ca27a4201866510f65c7442b884f1ae2350c665832d077e108c245413d8fe21dac3bf40998fe2543a02bc85b074202640aa840f2c0e1dcc20089d1031e17d434285bb027a015c35e857d02b621bc45780ad0eba26b42be81db109e199467297812f3a0d3c1a58efa8a17213c67297cf1aa104f61d0809902aa103cb038773031e0454332812101a61af42be813c881f0e8404c8155003a063c1948433075a5e0c0e1850b0e92103a285c01d0132063c19487c30d6210ccbc1885d02c616ec0c683ad074205540e18471100217cc1468831081f50549df428da26a445c12c826f225239447e9409990b6021c1d08099051a1d24047862b2e42604420793770a1624649b58ec0881f26a408a954f0bda103a04cc9a90e9e0e8424e85650a9658949958a150336098c44383e32fea02bc05c81150d7a117c4e884870c8e213c3b58d5125be058c04c9149131e) (q (ReplayFast.packedGroup 6 0x341a0ffd235134249ca06bc1af0006001c0fe81ff07ba054442887a91bb635cc06b8d0683ff21440018ddf09660f24683830f231107f6001974283ef000cafb96ba83d71fc40ff41e781862bca0ddc023011206d6193804f020d06be00196b8831f247c4ee417f80065ad20aac003194208ac68d406fa6d601bc9be40b58872329c05a82c4827b46248bc8269232504de0019744826321644288c7a81b7076c213832d2da23992053c00301b50266001866b0af217ac31580991afa14a405341158cd61fc408a892911fe25044d5859b0a5616a208ac66b0fe2148428f84f50b5103b64268ce481bf1d941bb40db8456324a064c00305cd0306b92898516c101c63a4862b00e2218201cc2df007102de1459588812b053c9b240818fd254ca02dc1db0a2d00e61968449116d0076a06957303ed002622b95608007002402d84710012007404080030071016e004801d01020f841074039863a016c107401d868a020400480952c0e089c05b865b079a58a408e88a1263223a406480c1001200741ed845310360254b0384712b4a42cc18e83fb029600e41d840c9810200740048a110d5e032422b86990dae51dc0f440c190ae3c2a05bc009003a02041a280952c0e56dc1f2861903ce0c8c18e84a70dae1cc459197b5011e3c2c447856b11c90256040801d001208dc4f495b707ca1864191831d094e1e0c3988b23110603ec4f1408180120ca44b08009003a26a411b80db010210043878009065200744d4823701b6185c04080950d4211c41dd96070e22199c2f380b70182608205bc01d001226a411b960701b6185c04080b708020ca423881310bce1c4408c811f01be18349b781af26fe15d206fc84f097502de06d85e70e2202dc8b6811f0c1a213c69b4095a31e04548b54081801226a400e82370102114c40d83db06525e0c1fd83b10766088c2898ee7274205fa040c081001226a406d801d046e185cb038329012a0f34b14811d0183229444e80db01be052c30680c101da1a848c7811584e209bc12c873d1fca520c8be40ed836a01ec2ba40c181b6030206fd0ad217242c413786a1036903068b586a1016f45b4856860d0295025600e8009135208dc06d840110ba06ec19683bf04561a0c8b585cb0d4202da040c0091352036c00e82370c2e1004b038081012a0f348b586a101820f6c8ff860d109e0552060c01d001226a411b80db0c2e581c200809522d61a84194847122c645b4098826b1062115417987d6803b000c00e8490812f108c11583cd06bd00760018009135212dc00e960709f6036c2008115065203b4b1488a12632025c34384b5275a037cbc183fb07b6114c3328617018104564278cc481830f34b1488a5113a228498c811d04562cf4b1d916b07de1a8410381b523fe054c13e83b3104a480204bc003001226a425b801d2c0e13ec06d80ed018210043328415059e025c06f40ed909e34f2060c003001226a425b801d2c0e13ec06d8401065258a44509319137223440608687096a4eb4226820702a6037c22983db2f063d641fd85c907660ebc3c488050486212c3f78cc481bf213c6b740c185a2000c00489a9096e007406d84010652105406f84712722185c0988993277e17fc3a48ca8812f2bf463f40098e76002400184f7012e000c27b800901821ea2072c4032ea9030630c8aed059a05e4761881b0e920ab412a4097846e01f60748aa0808f18fc96d401f884604f2004c85b12aa025c023800300b61c544e98427003e063c001805b0e2a58a445288e1113a229c46688c511422344072823708022744145811d10360e0430b834f079a0c2411586a106b20a8c0da83ef043e0cbc19880a5014601f403f81fd001212744af8615101e489a04bc01f01ca08dc001805b0802274438a8617069e08ac3508097016f18348b640978006016c072801f046e10044e887150456063c30b867f01820454090809d0ff64dd424e8043009a29f2023c9550006016c38a801f008e1b7c001805b01ca08dc200818f071227444e98427065a0a2c0ec82f72c51011e36f800300b6039400f82370802063c38a838913a2011c35e81db1422142c457404781ca007c0698236803f216c07289f70c32000c02d871512aa0e2400f832708021d3c04b89d3286a598434b887506aa12742b28637022a15ec02386fd0daa204c3fa97890a061c240278a01020d025e001805b08020c9c07289f70c3204dc51d8649012e045432186410942127424385f904ae091492a401f81ca000c02d861913a2007c38a8617069e08ac763401f8006016c38a89d112aa03944fb86df0e9e007c4e981d90699007e3a789d112aa000c02d871501ca27dc00f81370d7a045422681db0516213c2118d51065a1dac05b40e5800613da05bc8f7135616a202bc427025d000e05b80ed08aa0c743868003041e015c00180b701da039418e95b70cb6089c35785f502b6199c1cf40e588aa0c74ac7847107fa0f6c072415582962cc4606829302420d4a05bc0b702aa000c0f5820f90ae49920f5c00300ae089c33380b70cb61b5c0768b170f261aba097c309043902de42b884f00ae000c07680b72ad60f641fd879f06de499435782270dae114c15a8685199608ac0978153075e0ecc9d0956f15e254440418825282104be115844d05d607ac43d82fd22c902de0768003016e) (ReplayFast.packedGroup 6 0x22406287a10b0660ac2f194cb003202c404480c5008e1e842c1982b039e012c340813d01060a5c1298005047e197401986c50a9e0bfc01040478c1e017a010c5e701621e8409e8021008e094a09ec88519a9011ebad813d0192165a010c0b10f42160c04480c501060a5c02580190206008402380052ec600ccb1c88fb2f1900ce2c18032808f02c43d085830112031404182970096006416482c50e0258e432c8033825600440e286812efa60aa010c23f0041006605880c30a8a011c04180890f42062436386d5068200cc00c80c52c72090400840198a2602c402387a10312161441f80c30bf20ffc2a2871d058200cc32e80830682006436a86cf010e1304a0493ed01d200e421893e508d100ce3d0858501060d0436380890c824dd4252812b00661fd42d941898a8a17e406181890dce3ddc1234189808e02242a282c10bf2030c04386c303124dd454684a502821a240e98038858b0fec7d94189808e022416086c3047e020c2a285f90186021c28980b10c8617cc2fa8925031200e421882c5081610142348019837a00622fac0b10a26011c04486430be6190406185f905821b0c11f8087281203a401c8431058a0f944fa45f3897a17a439494e4808f17e4023424781860ffc12386e7018617cc2a345458bf21d82160c5f90186041c05880c30bf2040c07180e90bfe10d41ff836b0a26023c04487a10bea399c30195df0a8a190cbba816b29a24ee41608de308bd180e05880c30bf2040c07180891cce1cba2ffc0b1027204a43d086bf020117e6193832302a117d60618547241224c42f9d5430f2917b619d83e31c59179e04193a28b970be442882f689fb13f402184a4805f249401793a08b93046402d40c1818230ec6a188510f2634722dfc68d02b615ca060d86703762f7c0608c8f0b7e11c4183831d199e0a2c647929b13b634b456c82ca8b7f4a6c3568d4325363b7c41483db1a7600044058d1081830c8c23881bb17be4a6c19185bf019a040c05086b311424c640828d4308621ab423781c908a603022dfcd432d1e22bc451832303762f7c35980a1020e10c42378395880a5d94051400380060e522d5c0031811167600189888b2f000c4be458f8006236a003c003000d0176001805c8a6b000c29a457d80062da22bac0031d8915c60018e9e8adb000cb9b456b80063d5a2b2c0032f7915860018cb28a97000cbbd453780064eea297c0032d2914a60018e6a8a43000c6b5451f80062cda28bc0031689142e0018c808a07000c61844ff80062d4227dc003162113e60018dcc89ef000c66b44f580062f9a25dc0031a1d12de0018d5e896b000c6ab44a780063532250c0031ae512760018daa8933000c636449180062e4a245c0031acd11fe0018d8e88f7000c67c447980063752211c0031981106e0018c728833000c607440f800637021f7c0031bb50fa60018c5c87bf000c5da43d9800631921e8c00318890f260018c38877f000c62943bd800631da1d9c00316f50ebe0018ab6874f000c6c343a1800635f21cfc00319190e760018b5e8713000c6994377800634e21b4c0031a350d8e0018d4086bf000c5cc435d80062db21acc00317410d4e0018b9e869f000c596434d80062e121a4c00319250d1e0018c20866b000c65043318006331a197c00319750bf60018bc485f3000c5f942f78006305a179c00317f50bc60018c0085d7000c5ee42e7800615c216fc00319e50ad60018bd28547000c67f429380063412146c00319c509f60018dc684e3000c60a426f80063672135c00318f1097e0018dde84ab000c6e442378006341a116c0031991089e0018db8843f000c6d1421d80063492107c00319d107de0018caa831f063cb6141bb800656b469f41758eba21520b8cda710a235da0b7c6911e1e039c3df86aa82d33e440f74161909a31520a1c80b078e451a097c83f1082009a08ac41f06c90426210830f079e5da206dc41f267659fa051c3f92979026603584c080e316ac8cd405b8cf23792023c0c3020d00e600180711b3a2134001807117e6346c6ca80d718a6338c6ce84251b36028c0238d4d1016113402d803906b9011e0018c530d1a001c1ee80b10dde0d5406d80031b0e076468d8d8f024615e408a809910c21d246be84870bde011a04cc5790fe2048c0ec85eb013213e206dc6250ac2017c0ba81ba8147000c0388d9d01ae314c671844d1a362fcc21281d91b2a328414580a31a9a0cb40b1880b014b13fc06d89c511d6050a051c00300e2365406b8c5307ba000c6718ca1051611345f98673000e346c55b815506120adc1a380a10a6a02940518103020e361c07180dd01124fd412f80230ae204240b589370c06058488840d780e24db4001800719c61ccc00190e51a9a346c5f9842503b204bc650407190b201c204dc0031926202c6604071800657dcba195f702a2000cafb809b02e2035c0038851182e376c63c8dc91baa15e43f895f114ba35cc2f783dd00e236e204dd5f702a2000cafb80d70a3a1a0400381f703be1a6c78780e70f8e1ccc19a816902de381448a840901361974bc8855a83ef000cafb800710a2350460b8ddb18f237543f895870af257c452e8cc91ae617ac2f783dd06aa36e43a4886082e3000c1b596d881af000cafb862503ee035c0b8841f03b2001c399936d03fa21446b98cc9025e))))) (q (q (q (ReplayFast.packedGroup 6 0x17e408a833707ae3d7418f831907ae189c3089413058a0d0419794bf219253221a0c2c507ae4fb4197d3a129910c7e31386930e960154715430da2123fac0cb90be85fb441c0cb90bc85871ee43d391c685773ef47e084db1f8504562fc8319282a0b0c08a82ad2bea504c3088627058a0c9c15c89e105750b1607c94bf091a533215dcb23110603ec4ac969901250ae615c82bb12e90b0e4ed85f8822b0c8c193801b022a21641d34115855a184419182ab00ba0b0c1588319060e0634162830d2b92505417e8d5d17c60454620430d87b2103c210836485fb0aac158818d058a0ab418c83232b92017417f818d058617ac87c82fd048a30ac5e78cf1023e28a217fc39902b2318a17ed0f9048a187467742c58556017415883190646337c6a38c4d02b21202161c3cf078e351a158c3270646054434d82ad0c22189c19242ad8d5a17e2155c0050d5a18a400242979fd2470c26e91ac84fb1b8c13e84dd098a410a13ed03909a24b5202ac6452425005600a9618803709f4155805d30de36246e58055085e006c6e182c318ce1144ad28d6110161a4cac08ecf1b79006e02a986f1b12006c6738c668037372c00d8d6108960ac413e869100aa0aac02e868f02b21adc601859130ae36f408c86750ffe4c7200dc2b100aa372cc378d89055601741e9966d18ce114434796111036300c00d883702a61ffcc2b811f1b79015613e82ab00ba0a5cc378d8902a6322c633815b1b861a440ac8d610c220f6c40d883b00aa1bac2f182ad106e1be432b9714852f372c1618c670d1e1144060986f1b120aac02e827d058a14cc60184332e4a22c447682971b9661bc6c482ab00ba15dcad28d60858b372c34784510556017413e86790cea300c14c9856858761bc3c98d8885831ffc28042b18c2209f2155d5f704f90a5eac88dc283ab046c02e41d38182048460541cd909a0d6201bc083011206fc0e280fb01f200da0b9d71f03a903b642c90e5057e1e4c6c080ed0f1605cc5b9816f1a8a1a546bd894d2b0235e20b9c2bf0f2635140768d810f163c3c0b98d7b2f6e26f4464819f0e4e0dac5f58c99061a35da076c79301d905be0b786ac81db2164ac180ec81ab214c06a86ad066106ee2f881cc81ab330c19885eb0c52189c30e8b47195a32f406a8c2303a6071c19882970232048402d81ba852f1a340ad857903a6071c14b8ca3306222c443885c7113a22bc49f81ad099612b214bc4332b4a332c1558c9483a716fc2288cca81ab1e4c777403581aa00d40e381d30d5a17ac308861d183e0d2c60e41d3abea071c1a281950296074c3568cbf0d1e114408e8611197209960ad985683a70474a0297471142229498c889d04ca42ec3088297195e11f465440d5806a071c08e8331068e074c1979747114a227406a81f70bfa0a5a0e9c1d301ab08b408e95af11424c6423e885128c6108c19a80d50691074e0fb811d2b5e229444e81d3052f0f3436d41d3823a56bc450931903ee17ac2fb8423045a2144b929463066a054c1a4947507b600bc488403583a600d4132c5eb0d5900d601a81d30c22189c123c6950649074e3c981ce806b071c08e8345032a42ec0a58549038e047485d8331006a073e0bf8334806b0d140ca814b006a001c167841508e211dc1a895d30e9200fcb9e945e83971a3c2289535040d071e5e481cb177a071c4268bc6839b0f2c0908a28838f0bf4afa81c6839721445e441c7838e1e4c5d241c79782071c5e48b2505fa5014a0986ad0d2619143088bc302b6072c10580cd0652157c2ad81050f3202620e5c8af116224fc4388613040a2ee41b78bba838f57dc17e41bd837a0c7c06481c72e35072621496090551071e18f81c187c203220dec3290526213411b41b596464e6ca0841a38d863b920c4c6772c0505de132876530d105b63b28bbe82d72f1c3b58c028273056c0ae8c46824f39a46f681971d0d03161e0832d0fe2567202fc03f007a4152025d1a31fd6007e0d190be803319ac00f401190a20d62002c1270022031402f8005007210740a84005886a0314399804b024e00640588105020e03a407180bb009e195414b8e6703960dd40b580050562117c20b40c5864e049c0a8404b824e054405880890096020c0478011024e006419384b3007210d40e08e6706f217b42cc871e802300640588697018a1f9409c80890f424f8c2c18007002212f440b85e882730064a4a80c5a86a0064058817702f203140b680890312001c09c9688831302c406280890176041a093c32308e2006601989a9024e00cc193805f00320f8c01c413d851a09142534127883a00ca02fc649009602fc21c812703e9011e3cd87b30f6e1f14986402181c603e432a81cc803300640bb81bd02da013c010810680330064010c3e3000d006630c8021020a038c02381b50b060a5c08380bf00320734c15805f097a246a095c0c902a1011e01080190162041c08280bb017e038c0118297008e28c402f86190399017e2c1812b038e1a0436e4047804204140748107058602ec05880e300461ad42c18923027a3b02010c08f01621e849f1808328be160c34b81c90bc6001cb1c8341305612f4010803387ca0542010c08b10ed00460588089018a255c05887a10112031400c804b008e1a04010858301060a5c00881c53056064c518865d0a9e1f52010c6190162) (q (ReplayFast.packedGroup 6 0x110c346815b0b7e614cc2b8daf1a5204641604297abee089a149c2bb052643a427490ea8527138c26e90f285130f1c685422f811a49d49399271098a05d207ec14b01fa01748598123879e0f341b440fd81fa0d3c1ce8123092103f62d580fd05d503c6179834117d608bc5fc828917b20a4c5948bff109a2ff419486ad12c218740ba80f117ed0a4eafb82f285130bcc14495f716510a265ff834117d60a4caba8175045e2fe4179880b0896339c1448bae85270d045f58bff109a0ca45fe42899d9e57d45fb422f85e6184435682f282eb05d41178d4482eb0a2425a8edf1aaa12d419495f70d5a11c4ad48b670c3a20c46868d5302ea1f62144cd59109a356a117c8511ab507960f280532b5d028eae380a2842f113c44a884a83eb5d1c9a285a883ab25740f140d1929639942e68f5101a212ba01dc7eb066600ea09fc22f0fda1da414140f38a6a0e9a039c07301d7129c42884a080e70acc057853700e502be210842b066901ce08d8319076e0acc50a81e503aa0a4c21b829700e607d409f812d01d61d442d64073856605fc3b58851014202bc05c82a511d623244d682a72e56592452b8229051208dc3f4821706421174079807305f50a9605081e503aa05742a58851056605fc3b582a511925afa152d72b2c920a241f9823707260c8422e82b0852f19bc0ae847f066a1e0413782970af21dac22582051016252c4a888c9127e23cc1cb83f307ea0aa478c80a10a4e57fc0fa42938c6221441f740a7814e12ea12fc20526b24ffa095c2d1061e4e4476e409f88ae2b4a019c793068d00260a88009068a0322004c0c102a200cc1a9812b1e1a0f1c00483e1085e43f4454829302563c34b0c8f28801300cc1a9812b1e1a054c0ac815d077a002431740338066097c04f862f0d1604ac786880b02a20f4c18381bd000e00ac18e8a89085e339cb1982451ba60ef4201857902c61dec3c4878d0f1e0a94457894b1cca17340669094854b076c335833108560a2c0958f0d048a112c27d88c91e32219c199817304e21daca0a80ce84e326b4464842b108e422c1524173885608bc3b482a4819f076c30d860b1272033c173820b0706491a04fc151013e06f41e9409f870a0334002833105160f2c0a880c90c322a2409a8dd304e219b4064813504e210bc9f180052c66100c202817302320f642fd8513017a027c32a43d98662006c2b080a903910f2e00283ca87a756dc0a843cb86120cc21c2c15105a201841de81db02563c3412f844b019204d40028271066211c4435842d0516091433888d311b2219c45a820b02a60e142c680f9213d04ae095836f02a10ab618d937085570184318409791c2025a14bc0610c621a2c13741e783ce0aac14b82ad20810e6622a831d08de0ff41aa8455063a03a4a42857e85ff0bfc1cc8d5c87534a843d592a286ab0f6c1aa423984725034020810686eb1fcc0484355863a11c21a5c331109a08b2169c6770a261f8a006c00d05a62f5a1a0c85117fd074e060811d03a50cbe33a93f0864f4aac95b84cb20510c8e191828d089e09ba191c445088208da18cc3a710a2095217cc73d0e8604ba15cc7750e26016207ec11f071102de10781f7016e12d2030c79300c2001c15c815080c301843c9815105f2039c43e879301fa1ea4185c851046d0be61db879301fa039c43e943510a2152c12782f706b21284116825f078a0c2c45c80db04aa06e423c4295897e0ea2108c3a705be3b7425b41b1848a0a3a0c1c8510b1d05f6428822681fb1a6412780e7286a4af414a8211030603f4beb984a81fb093c95e80e710fa1ea4146817d00c20cd414586990422054c07e82f9052a0e8413784a7089650d41d983070a6e091403f831908fe047c2fe81b11132234447482e5109225ea18cc24f257a039c43e87a9051a05f4030833505161a6498f83f9080603f417c8673052a06e430687ff074e14d43b581c902321c1a161c35509e505f607e82f9049e4af4073887d0f520a3413784a7089650d41d9800706d20cb408e842d0ce6076434c8211020605f40c180a1009e07bcb4883348573039c14a94350d320844c2581030306272a07ec0e7049e4af414a83a110fa1ea4146826f094e112ca1a83b301fa034c1db8495066a0e9c1b4847f051619bc2fe85a683ab07541a740618162039c01587c71e1e10140be818300c2522c37a424f8f261e940a840fd817e12c401580e71e1e093c2dc80fc8563090c17d42659af62fac3468264855b0aac26790508557079c14b84e5099a410a14bc4e909ce193a13bc3eb0ff5079e26997d509d6135497741718c861a9a08ac51928162d62015c1150bf21a4cae482ad05560c9c308861d0c4e079c197831f02e200ac16286aa80631fcca11402b829609f402990b5217a3ed485b803119ba247413b935f215a00ac75182b884fb09f4371876d141905c619382ad0bf20cbc18f81e7022a0aacae4861d0296189c30882b106320c8c9d083410e56504c4ed82c50d82017443c8ec1047e1fcc1868093003605c4161829686830c649d08327055a17e4197831f0c4e184408a84c1001601ac11f8ec0865f17e4156832706321b0c9fb86270c220cbc26080e30b410cbe349834083cf17e415686270c3a1844349832706320cbc9fb870103ce123c1a0d3ed0d550cbe313861d13b6127a08ac327055a) (ReplayFast.packedGroup 6 0xd2c11581fc8697060c8f04347894e0cd414681550221007e270801e868b1ce400f434389c6007a1a0c4df003d0cce26e801e8663136c00f432789ce007a192c5f7003d0c6e2f7801e8633135c00f431589aa007a188c4d1003d0bee267801e85e7133400f42e78996007a171c4c9003d0b3e263801e8597131400f42c189d6007a15fc4e9003d0af6272801e828705740a140f1866e03c215dc31b0a450ae6006856685631a5c15c42af886e0d0a13bcae704ed0a9eb34889082df05bc03042978f921802149c6fb09f90a0e215828284fb1bec4e64017802e25c2132c4d9003d089e189830f0a15087e3fe8796843b5fc4742420f8bfa007a0f5c08f03a61d241ea86d906424e842a041e78d2e130c6db81e70e8607aca0480f9016d07ae34f87fd000d079e34b82b9013a36dc0308513025e0254013820d029e01b498790a10eb61f449cd85dd081610141fe8411271a03dc0038547161e05a425283e32835079640986d283a700540044047808e1ecc1d487b30f621ee495341cd80ce0dd2007c00f002e02420e0c02b2bde040a0bac175003d06f60e98315001906ee049801b037646548e287c523a106ee0dd87b90f76463a0ddd1ad2326470c3e0852b0035068e00f8293131a27f20c5d0e51322612a0c0c00b001e267c0c54151830227da00ac7a5002a0542064c701278901e60e3844d0a6500563d281c108e2001c1f0842f037a11b418887a5019210bc168824f080a101c204845307c22134250858f04d601e4adb81bb039a00540ac83c7226501e63d2884d05a2114c2c784a101920f8403c81cd078e50548bd40798f4a00ac1a5828b0eca213416884530b1e03241f0843d08060c442178a8908f219ac13888d305ca0b8c3c487af0f6a033403c82512afe068c8e84079805603241f080790f06498203cd36524c2497c2ae950900f21bdc15e8e970c7506eeadb9235078e0732006c195001906863ba8059025e5ea20bec8bf00b105d6193965f204a13449544169930e61020b3c85102fe0f3c12a83130ed606ea078c3d7308101fe03f801e802300441d940ed89263cd205bc50903ce007a04fc50504fa007a04bc487003d014e4d88121012d00d646488a302d1007e0be801f006a3602022c59f0e3100d600f817d013e312c0298d7b008a05d42258034813f007c0be83a10d2a0c94029c17d003e3b7c1d04045803e05f48728c4b08a21a3c1d081a101e257dc01a8b731af6206c30886a5282e054c2b98d78806b16ec0d080f10ce605f400f83a12bee2dcc13298530b7e046468a82c11af1007e04f8035003e087c0d080f119ce15240f24035806a007c04f821f034203c40f2861d0d5a027a01ac09f043e038401a836f02ea056410f83e1041e0ac201ac01f013e087c0d080f1166a14c4ad7888b186a04641608c58803f02dc04f8035114a25044509319043e068407880ed0b7601140b38c35085a115c645854902a6014c0a58d210576200c32883bb108611b400f84312c2e09cc856416781da0f8467385bb043e0dbc0b382b081db00d41078d2319ce087c691842f07c256941bf82b0806b228498c8035041e03b40f58045043a36ca022c47d008907ae10f8def170d03b604f820f043e068407880ed00ba2e0c59a86770d2a152435481eb170103b61078227008a22944a08035013e152410780ed109a184c6d64227841e00d462f821d909a011205bc09f043e038201ac0b7013e0d144528941043e014c1078035034203c4339805d17022e0c3f881f50af2290c3ae859b0bd61214a1b4035806a027c1ed8345043e06840a58053079a42ca107cedf013d00d601a8175013e228498c821d2bea083a10ec175065a087c0d080f1055e4d3a107c09f1b423c546db8c591c4e36a201ac1a101e219cc0ba832d043e147402e83c1269e087c28e805d0f4a228498c81a101e202dc6d7946318b2004c57e8034816f57d404fc20f013e10540ba409f844e087c1a6809f043a0684078853111424c64212820f03b20e04a3183e9059e21a405b409f841e087c1a681a101e210bc0928329013e05d41f481590892089c34783e10e1a1644c2b84032b62127210fd5f71352083e15f800882934f8c0a440ed81da36ca0d0c20f2c0e0682107c17d0742276c0d0d5ad052e05f41d08009034215bc10741f7916223b40f441a182fa0e8414b8009043e0eb40be83a106521e4c1f4843303ee1dac153821d2b6e5e0c1a681a102e90a9e0be895307410a5ead682be848f0f3c06d41bb91720fc4165417d90a2011476f817c81c3276c02e40538232562c0294045844e57d412380f1052e2e246da82271b5e03846c080451a5206ec17340459b6a0a5c5c4824701e236bc0708d81084219ac2bc85f1044e19e421b82a7066e0f5c0228c6103b61a34c1888af127e26b447e850d05e6046484b83792a861fa442385930eba14942a18da685e717c41e78a28854f17c411382a705cf042c63042a782ea0f140ae82270d1a172477f40e19b6a0a5c5c4824701e217c411386790f2650acb088c61023205d41bf868d08920382123c297171236d41238d81054e34a41f08ce718c2056c15842bb8be2047cb5795ce85630dbc0ba818d2e310a9e11386730a6222944a086131b5e15246308b17073233b2152c15d078a200a123cdb5052e2e2411382a5048e3182152c673044e))) (q (ReplayFast.packedGroup 6 0x4fc3f487ff01e6213467e40f381820c7401580f3109a321209fc13f106903ce00380550d5a03043b2842b0af219ac21783e108da100ca028325063a00ac42389b112821944b2b85930232025c02d8a4b01e62f3a060c00706520c740158c830d5a3b7cafb861d1a022d4c67d812102860302090c42b04560f3409087f12b9a184a0a1cd0916a63404217836f07c2339c0c68cd908da050c2018823027f124c74c4135800e10bc01583e108da100c2c5882b0d59043e087813505ba0b648974135a10a0b6c844410fa24244e41709086816b00fc0878067036e02d40a3411b8d26074a079c9870492059447340d185ee22ec11640cfabee0172057d12d108644c2056c83d10760d343eb40ab841e01fc14f4095812a31bc4268c70812b31c404a960f01590256055809507c2313a055cc71015602b64288c4e815730dc638849907321ab41948c2d1dbe25844188c6b18861f5c3c48338812b214463840518e5660a201dd0e50a6d00d605b85a5013d0086216842b038d0056b87910a800f00d401581d3065202bc1908007060e0c8c028801510a205fc250823705160f0c01083590706172c0ee843700e6117c0d781db040604241b280cd120a0fbc46888f72b561bc4195878902ae60b46d886c512b500860e98015006a214425083c30642163c015817f00a2001c1f1802104aa1dac0f58589012e5fd492292b119620942010c1d30652005401a885109420c840158323015e00ec01083ee8077074c00383e3002a00d442884a107860c842c786e880430084346803a804308dc010803b86d609aa010c1631e8a0c0a00ac0510cd6074c1948321064600d401580af002a001c183813d04de0cd41d784a7051a0a2c09f80ab0a3a02b41f193110b96076407980210c621a2c2bc821700761e3c3c68607123a0daca0a83bf02c6033c78c88af01a1008600383e303a656ac30c870b012a079c06e802081e70a340e98307100a212440582e50c62234c30c873110ce20ec1c387cd249d02b600381d3065200d4190813d04de014425385370766097c31880ab00560cd4056811b0b9502b624188a12632518c03083be8157074c1908329051a00ac19a828b006a129c13780510cd6001c18383a70ed603cc29b83b3015601cc1df815928c622cc45888d711da02b2079c02b03a60ca419a83a70ed60c84146828b006a129c137813d00a219ac2c48323015e001c18383e301e604d40a887e92d82025cbfa963d24b21f3c658968d276d054619a83a70ed60d4c33196dc826b0c1c8ed87cf196220d412887e924a649b413a828281e70cd4145884910160b9431888d3026a232407982a881570cd42e580f3023e0722028c1d3065200d40158321000e0c1c028813d04de129c23f8a151512172c29b83b3015607ca056c6f110920bd2055c0ab023256bc450931911d2518c9ff82ab077d02ae3ff843b1c2a18c403f859d02ba227c9ff405183a60ca401a802b015e0c840038851094208dc23c83c3142a2a242e583590ce60c0c0b389071212228c4d6889d300a56bc0508119046610ec03f83ef02ba0c940d9403583a60ca40038035142a014404ec47910a211fa028c007006a098c10981d3086e02ac190833707ae00ac183866b00a221440bf81af046e0d641458109120e0eac13840518cd600d400384370156153408c81d306520f5c01580af015a09dc028809d0af218c2055c007006a084c1318437142a074c194832106460cdc1eb802b015e0c1c02e80ab10a205fc1e7823708f2095414584650cd61dac13889068157098c21b833707ae0cd4146847f074e02ac145866b0ed656ac40d821d1d321fa4b6e814f0142055cb2e80dd055d02ae335805d04de0cd414683bf074e18c43c0828b0d1e1dac0ad857904e222bc4a5820b266a171c066880509520874376855c806b074c190832900560c1c2e58185006a07ca028c75d0f9e02ac41a883b0fd217acb2a403583a6001c1908329030a09bc87283bf0d1e0a3401583350516172c339832307ae02bc18380510766054423f87ff2f3618c423e815b115e615c163803482a30a2c2df84830c62228440d89811d5101460e98329030a0c1c87283bf000e0c84137828d00560cd4347828b0b960c8c1eb80af02a22a24318847f040e228446395af00a21aca0c2d0e503a60ca400383210b960c8c1eb802b015e0c1c428817f035e08dc1bf8151151216dc1f7847908e609540158a89051619cc1eb8321060e081c45088c7300a56bc028c0a1023206141ba80f901c606d40288370830b1f2c2cc8184840f15e41eb802b060e4c644688949040e08240a980cd06ea1e243e687cb0b320b9441a883d048620142f582ed0b8a261c25494bf2c050dfe1bf838390a2091c1ac437f8ce621440bf8359046e11e414583cf02ce1ffc2328907114600d4ad782c7814204649b0890c8427116c11286390c82084c98f817b01ee0b1a1bac57902a20f5c190802b0aba12a49d0837506360dfc0a9848886ff0f5c1da956910320fe426088bd001653b477e87d086eb023c1ea84ef0a810d4e19a83a701e65baa1a8cb232afe50420f9c335074e07cc146434d8fbe260a051c40507f2028a0fec3dd07ca07f21a5c35112260af41329257250e09649074347a47a48e4167923683fb00140fe87a903a507f61f18e5127ea001c1a3822702fe) (q (ReplayFast.packedGroup 6 0x4aba054c611000d00c68e182fd0622175c8dc4021866646b200dd1530666452a006c01b001a0c8407c8037000e0c1c01895f50042025405484ab048d02a6010804b90a22eda010c42103cd006e00386ad036e008400d800d064203e4049802b000e56b46728e7b115e228c0a24021806203e400d815b2e4a22c4438889d115e232422885eb02da1a340ed800d0642024c0158007060e189c010873f0096071c5e68bef051606dc03f81730af23b3c78c82050242219c5f681ad1012201c287810c809703e400d815b2e4a22bc451845102da024c01585bf193a22ec0db8d82803700dc003801b2bea025200dc0370126315c345802b183600341908c29051603e418385f10af206dc626866900622eb40ec8429023e02a40e4801b03dd00c6ad680068037228445288ff128214942ca400d800e003400d867902361aaa006c031000e05bc313861d005600340db878301f207540ad85bb006e03540ca91090fe608049d8804a81ab03e40ca8037000e016c6f3812d2212271c0a34031800e05bc313802b001a06dc3c180f903aa056c2dd8195006e03eca36801b0062442200dc1b703aa16ec07c802b01be05dc0b5983101aa22bc45188bb10a6006a0eec1dd20a507ae418863483bb0c4497b400d800e56b4183802b012603e40ea802102da079c00681c717ae04845f7400d812603e4006815b0d1a615cad78451114a07744a086131b25079e1e7836483bb024c68f41d583aa00dc09841d5806e024c0b0c16118ad05b6003861d02d903e607c81b793b6001a067c0cf25e6413c17392e082df1ab4003416d8cea4ecc003410b82164b0a0a3cfeb235e0b9c8dd413586660c9c972410ba05e0ccc95840f9826a017207bd3f52ace03b4ab240cf819e4b64188903c819f0ccc0a340cb879e02aa01bc0070d2a39fc00380cf000e1a5401b80f7263e116ca8c810b005606540b78e531e9a032a01bc86d000e1ab434a816d01f200dca8c931f001e116c76f949082db5014003416b82d6071c3b3816c81bf024c01580df19461d943b5801a82a305447f241b58c82190c30894c6836755445818106803f007c9429291066640620c2c81b161d02960528185235a0b2c8dc418586620bec8d3417f844e0a34184833482e3116407480250f3a59bc12594cd0431058e2e58163056a088c0e9416382fe071c003817109ea058c17595b7069e06143c983de830b0cb422381db2f3a22bca3182f682c7001c21783e108d20f840c283df085e05fc0b884f5000e100c17b81d32b6e0d3c0b19463116223b4457800703660a4420c880b12f506ce0e3828b05e23a2c3b5830904e106be15881d4830b0b440bf81c7000e05c427a847712f105fe0bf866103a505fe0b88005069e004c175958d056a05fc17b4013849e004c004417f89ea0f7c0b181f728c505f696092ab05c64ada0b8c41503a5058e27a815907bd02968da91a905c6470a001c05d01c20d7c001843103a61de4194974b0faa0d6427f87892f0619841ae83390739000e0708093000656a41ce400381c2145c0e9822309fe0a2c3c9851f02c611441af805d2c0e0d3c214856502e20d742b88003065a02920b8c09312c1059e9ba8889278a041a0b1c0e106b10346068825482af0454a05828882a3470c1a191a8828f411c165904e81ff530407f4143828e050c00f86fb0442055c1938df702ce05440b1416782ae0c9c6fb801f0df6051c0b3814282af007c37d814702863cb40ab8167931a002c25284a315ee074c3ea85530d95055e0a3814302ae058e00f8163282e1a4451993a482c7074c08085570fa9055e796801f0df608840a8c0491686129200fc01f064e0994809401fa02e007c9414147a2c6050c3928827105a058c80b902320420994809814728c21f6c37986f704421d74014872502a2055c0e981010f92154480f86970e2e21240be85a3101a4e947dd899b0b120d5ca6f41638dee08843ae80290e4a0c9c00f928328c205440ab81d30d2e05f49d2802f0a0d055ea0b81710d220e6cbdf415185de04020a3c5bb0b8260a47e541438286405c18a928a82870bcc193901481ff24941da40c18c32123a049c143000e030402a802b280a3b7cad689db28260b1407f93d301ee0ca4356861d0f060c7404993f7093d024e049801a828700ac19480c1000e1ab430e8edf13b6504c3c1801b280a4fb4360848f012503fe3958557098260dc07f413f909a3122060c00713b6030409f878b065200ac3c18793000e5014afa95ad28263b7cafb86ad058a050c217836f07c25fd42368403112e052c04f814729ea287a0a5c82b0b15051e003831d282a504ca028edf058a099a0a1c05d0f06052c0a183db106206341868763068a05b417f82992155050e3c1804b15b201fc1e687bd205104fe194802b0f0605dc09f8007280a0c74a098edf2bee1ab4162805d068a01fc82b905b27ee0c7a09fc007280a1e24a0985a127da3b7c17787b52f9103ce122807f1f9103060038edf000e276c18e80f3000e501409a8b4f00fe03040158c7f0eca0ca43c18cf1027e56b45e8413f815241b407d8fea826b57dc00340f3800e57dc00380e101e604d4003831d027e57d467e413f909a030209ac0c1063a00ac0038135109a048464241358f26309c66884510b7e56b45e540f381820c74015842f06de0f8409a846d0806) (ReplayFast.packedGroup 6 0x14ec0d0405b83a600dc03e80050c3217ec0bf8513034e1a5c00380610aae016c00f8101028a14fc17c87d880b7155c0bf800700de4fd402d916280df001c0a440618c321a5c00397a7035d00de0e981a70c32130c34b80050f5200dc037936b22d2536412b40378c32001c0bf803703fa010cab3898702de224a021d16304a62564021806104ca49dc12d923c80c309b493a4043a4e2096c91b4037803e4e240398507064e574a00bc3d7102a1fdcad58515018d004e054825b068d00263c98013006e005c127800921ca4db4418873d04a2010a009c0370026005c310824f001243949b680070fae1f64aea93bf0d9201040b281c129e5010e29b811322f500de01b80168077010cbf64013802e004c01bc007309606fc78740138026005c030862c8027001c00995a9002e1854315803b006e058c872842d0022034c42880eb013a0a941f74017802e1e4c0384043800e010c0db4017802e0f8c0094071802e0eec87280eb022601c413783b3015a029c4df88ed27fe0aaa056c0710766005c872803702c610b41dd806101a5029e038826f21ca03ac009824f0012001c3ff80e700c218c4bdb81b90f121f54736838f1316538a038c01702264394075803702c610b41dd801326da001c4288143046e1ffc1878303120e242c45188c52b5e1acc08c80a10b6a01c4b18917880e3093c872936d000e040403d8e51050a48f491d909d0afa0af42789238802f005c009824f00124394003806101da02b200bd36d0026029c872824f0012001cabf874900e214dc0eb8017027a0c6c487413d8026029c87285370a220272089d0e526da035e2c78851027901c68ce919f049e00243a482f3064e09947ef824f0012004c3a482f9014e077c06b8071150a53844ce92a881af1cdc127800926da001c14981c724e25424089817e814f001cb504017a1ca4db400386310a4211d41514013814e035c009936d049e002419190e50ada100402e8017006e058c339842d03b205b414684a706d209bcbc7832d05ae5c049a7863102aa11fc306943a82db0c3c0b6828e82ab439406b80a700260f9c2b6824f0012100402e803702c619cc0038f2f045205ca00bc0a7000a093c00480a7080200dc0b190e526da001c02e80130ada0f9c1918137023a0d6c86a813d002e591206bc005014f00dc3c980a700c2035a053d36d0f2605fc872856d049e001c1f39275056e02e405381ff20ee15f479840a7a6da05fc872803702c619cc0aa80a70a52119c0d841c9a74260942ae41b5a1c6458a09fd5c32eb21f6209cc56b21ca152a097c15d027e04e2045c5790be2104a02cc57b00b2022cb3a97dd025e1d542ed4179839205e40da95b483931d1c0e489f708b229a20e4c697067a1e8428d80dd0ab6074cb0093a10599071e95c82932551043608681c71f1a0b0470341c7864e0af4707410d821a382a0dbc049020d02b601680ac835b13dc196828e833f073c1899163045604da0cdc51513ad06567ef88311fcd062e27b828f046e004c0d58502802b15c40c68014830708dc74784f682ef001c238417381d62af409b416f82de09941a0929282df4a0c15e928682db0474ad788a3120e0df4187830a82870c8c428823708f20c3c1c141338ae212e2095c20f064a13e2091c0ab0915034e23f84a7160e18c201bc0d3006d036603b83b881730e74115851680e740048b18ff304b6404441881432031016e0b68154806f067c3c9805b000e04ac0b780370076462201bc03700b610dc095813300e618e4320816f26da001c091917901720364153818281b3036407a82ae82475b2c4fd93908173001c8bc8fdd04ba1b248b18e77020d016e01b805b000e0edc0c54037806e01743c98177000e02e4091817282df4db40b74177806e02fc9b680b902df089c09940b9817e503405c936d0f2619e4174816f07ce0d420abc3cf02ad05ce8c490e507cd05be07a82152a321b8498940738a724db4113824f0012001c112807303365f348b1816d90a205ae116822b06c501ce3c9805d00e65f341f38851045a2cf41b141338f260cd41278009000e4db41468309003a066c0398225054e18e406c8641055e02e40fd401d866a0a34184836902aa458cab8801d2ab24fd4ab7867d02661fc423f412ba62a28ec302865f00ba4394127800905664db430280bf0962589c0038793029a4e441f38123023203ac095847f06d204f43f88427018a49443ae8372825721440958236828b14f40f0412d800e041a023c7d3008e002207cc0f9025a4be41659304825b0cc417192f081f34ba496b82fb25bd024e049928281b70fe4acb40a9a4e249cc16792768127405c173928a806f001c2b4402b9b1a1fc468c400d98a205646a54007800e1a4cac080072b5a036c015842102de03e401b8007001a025431380ca801b036c049802b0152003407c8307088604b41238dce825b216401540db812600ac00680a90b79024e01580f9079e036a015c00d0152024c5f8802b001a02a404985628057003401580a90126327c183832119c20a2c0db83171b09036e190812d006e02a400685d501f20c1c06d85e0825b02a4006812190a2374208dc2bf026a4e9498540a9800e02a4356410d9f120afc7cb40fb9fc20cc47f440df9f860bec7df40d581be035419983312059037e955902906864b0206ad025057e)))) (q (q (ReplayFast.packedGroup 6 0x47406280250c1a1fd437594e2806700241e480170a06001c00a87d70e8608ec4c98032806b005c0048503000e19841f08037006500a6003815302b256a400b8007000624d427b84a1002a1f5c39e8e6d0faa12ec0148163075a070c4c983488053109c1e6875d005214c409188a10af6183498c968f0d2e60ac06681e5285e533402c400380ae014c00a80351352000c00387d70e8601840ad8007002a1f5c3a1805300ae018402f841509410186004800707a20744092823b0066264c1e4405f800e005473689a9000601fc01a83250396001cbe9405780a6005c20a84f680a7001c00a8e6d1352000c01a83250fae005c00483810aea06340298237101611c4413883122b1014e00380150fae005c1c0957f001226a40c685751cda000c01a8325078e09148918831225100d64d48003000e1f5c3a18e6d002e002415180350ae20634abf852101e6043c12283c72a1201948939123224a517cabd95a9105a20c4179871b06ed00d600b82a3000e0744092823b0846264c1bb40159352005c0048789006a000c20a85712c1e0eec1f08015075a058c0c5852f00ae014c20d837703561482029c0090d16014c1e885330975014e122805280af002413583630b6e14ca029cfb12f6d005620a80172baa001c00a8789082a583c1f08057002e575400489a9006a06342b880070f9255c441680af226e017c02982592235017e3c484152c1e0f844d48035000601f41b3843d002e00240c6882d0ae257543e480af0b1e0eec019850b0692026c1cf85b71279014e00b80070ed60a7425b811105bd00d600b8007006a114cbc183db10360fec0c883b1030e26ba01ac789000e00d4ad48056806b01843a98007006a19841f0870d0f0a32c4381892e806b26a402e80610f921d4c00b95d50f12001c01a96170f0a014c38086ff0106001c23886151052021c04f805f00e1021e00384bf0aae041402f8090810737841a5407190661854a11809101c60a5201ac0610f92005caea8007006a094cbb1900a806b26a402e83ad02c610b403081930f920eec01a88330c1a18540558024806b0eb40b1842d1d1601840c984310eee001c3ae80290f921fa44178847136a21cc0f680a100e25eec13d8035072a349a038c7f50ca61a5c340971480c31e244d480070fb21d0c39e806100ba254c038807d08621f8420584050eb2177c235824118fa009a03ed57100a501c600387d90e860d9c201847110ee20b435d894e80c3001c1488057ac0e26a400b80070c2e100402984ff073a264c28b405382c6005c0298033045a0d240d5839e80a7058c029828f0976211403040538012001c4c9822b0306140a017c01709fe0d741ce80570a2d005e00b879d000e1f5200bc0170f51009600889a90012122c04a849108f206ac1c44017802e05e42598017804a093422c8007005e005ca62874315d25932017c355005e01c40e78025049a1d7400381372c2e0fb402994c508b2066cb26407186aa001c09d82bb0c46100428a80fc805f00941aa875d07ba0e941eb83a300e21d244188137005e0aec311851502c607d404e402f826e1d740039617039e067c1158053005e51d44d1863080a70ecc19a836908fe16a43f8805280e3001ca62406f902a5e2a030c00906c612eca3183c88087058c23f81f506d100de1849234805b2144210813900220024003826b06b20f3c01680e908b2074c012879d04860ab4116831308ca0d94483890b07de228c462807d1f4e034403f817102d60a02016c1d3001209ac1ac82370212242c4628907135a10841e7830f06ca0fbc0088007005a1cdc3a4807f050e46241eb882d02d6207402d402d90361a5c2108139000e24cc3eb802d0fb21d74014803707ae0d8c1ad85a902c611e433e849b0af6125c30681a529c500de00387d90eba00b441a82a10fd23a7423c40158fb21b24a7993be8023001c00881d30f52010ca0a80d722f100460e980370f52505429b801101ae45ea008c009006e1ea4a0a845f000e0f9c00a801100c21d24413883100b656ac3fc812b026501869df96bd0601005600480070206038c08383ff07ce10d43d4941500b61fdc19d95ab0bca15c40c68015012243e487d8e750e920964887405b800e0b0a021c7a902fd00ee4c6800b223100de0e98037000a001c3d4817f282a00ec8b185071fe61d240398273064e295441895d280771ea4a0a800502fe00dc003898707aa007c01d80432016185c4c380070e8620944158e7703c63a6c32193748087261c0bf80070d7209e4108900b066614b473b8fac8077001c1f18238806f00dc00280070f5205fca0a803b00b6010cab394f3008d010e041808f03fa001c0218253038a06fc4128973131a018202dc005006e00ec3d4941502fe020c047808903fa001ca7a805b0086094c0e281bf1ada2094030c1eb0ada08ba02dc08f011207f400380f72ace261ca79823d037e03e4249808d06921dac25b403b8f52020c047808903fa00dc002808700722a2401d859900b603dc752898729e607140df80b3017a1c6408b405b86f63adc09487570ca900ee003803b0d9e1b0c0f1403b8a26130485193ed01ea578201bc005000e074c01b807d02fe016c9b280dd007607f43d093e30ada462201dc07d000a1864261817f0a26069c34b8007003e018417c814100750186003810d008e) (q (ReplayFast.packedGroup 6 0xe764807f0062009401180030a2600e401685b10ba6020a012c07f004a00c67d08f6b0df60882012c02500a64b7c09a807f25d250748a6802900ba0674418810a804b00e4029807f1d92009401b806310c64e949828327023600c402340379d92123c01d8037260a1974193859f261500969c48025124a00ec0d440258c8a014c03f84bd004a61240279541008e4e9487a819722b500967648085004a4c12042d3a504fa063a029c07f2076415c37d8085093e128c01b800b131a013c02940858df6384c764801d00c20124252859f004501fe03f903b004e02142eb80872a820c340234087810a173c7098ec900c1021670987371d9202144929389035101fe8d7807f05820afc97f805b008d0216041859f00c1020e00e80610092129436386c30c9a161a023c05d008e030200fc06b003d020606f8fc080fb0c6417d8fc080f32cac03c8be480e7440c039910080f305740ac8bb280ef025c6204073859643fa01fca97081a00fc22d817b03f101be03791b080e346748d08331233101be8e4833123a901a67e88fcd06623f52033c0072a120bbc08240038312000a032d3d30005018e197800280c30b4c001405580aa000a02fd5ad0005016e4ed800280b32d740014057a85a000a029d3b30005013e3048002808f187c00140438c3a000a020c611000500e63498002806f19d400140358d2a000a019c6ab000500be33c8002805b19dc00140298c52000a013c6ad00050096193930a80472bdc001401f8006004c57b801f2702008c07a94f516b9008e001867726ea03d44d3401f800619dc0038693003e269c07a83050b62059a00fc0030d2601ac27680630b61007657980028033151c0dd40178c4e000a00ac0e10005004e14d80028023504c001400982ae0452002c13102c1000e0e98007002e004c00180050012041c05d80c300ba00443a49825223201fc7ee8fdb1fc23f9413082650329004600380030d92001c00181070012005c9d090c9013e02dc023815f28c1002600180070209001600280128007004c02d8011002a004c00b86cf30ea002400189f7102a0cfc35d80070fae39b4416800f00de0ed41fc8187009e0e52004c013000e004428a8017000a1b1c00a840112421b3cc3a8815067e006400186bb10ea024405d804105921f24129882f0695000e0098005002e1b3cc3a8011102a0cfc36a86c7002a0024003800301761fcc4fc839501b1000e00c8013000a005c367987500220cfc28a86d50d8e0054003813f01224eac3ae8003017e028c06c80b501dd000e0098005000600b402140198026001400380110a2a005c3679875102a0cfc36a86c7002a002c033806500d6053409f89f901b252fca6c80db072a07c43f3875d014202040b140118006004200ac0030022004c00383d7124e005400c808f010a007400983d7066e3d740588023003e053c2cc88152f11007e3a4801307ae0cdc7ae84350012001c023877100ee0ed439a93f91c5a009a00ec019010a005c009800730ea26bc367871e80330054009800707ae249c19b8f5d000a004c00481cd012201a41da8819102a083200ac013000e0f5c493801713ee0054048942100d2244200ad5ab00260f5c19b8f5d0c2a130c10640138006005c003817f002a00441eb80132b56006400e93a1003e086c01298750e5a011c1588cb0804b09fc05b861505f60c4480d401f800e1cf4c129875020900761eb83371222094c0c2874907f2425c0a581690b72007a00cc81b13ee0f5c19b8019122200740c2900b07f2559402094210c2a087a009c0150006005c00883d702fe001c0098019003a402ca7987d8803b261c1eb83370e92559c00f814b104a0fe45874019930e4e8400c809f29da002c9cd401995665592009c003002e05fc0039163003209d4139801d0026406cc3a872d0fad004e00b801d000e004cc128104803b000c00b817f000e458c00c825b04e6005400883d704a64004009c003002e05fc0039163002a00441eb833700121d2439e950930ea007441588210462004c1fc80f080270054001801700220f5c0bf8007002500761bd8a9705d9006600a8003002e00441eb817f000e462200ac003002e001c008801513ee00e400e8239033d0056001802d0006005c003828d066a0da44c996172ae21f62001c0072b52001c00a8e6d13521f543eb8003005e01fc014875d002e002400c81d108020eb438f819302c63a2c216818b00660f441e4811d018a00940728d26806711841b184bb0d1e0f1c12285912d4600941959754803326a400380150faa1f5c001802f00521d0c17c8017006600d411b850b051e114434783cd045614cc0b183672c0e114c3c282df035a1d5400c86e508f500d600380150fae1d0c11d89a90faa000c0178e6d00fe00a400b8009006a0c240e4965d00e6024420a941b21f500d600380150fae002429789a90faa000c017803303b639b403f80290e6e08b41cf868f084e0f3403c836708a60d24122832d03d223ac47788f110ce231445a828505aa082a017c017000e13fc02e8779046a145cad58309017206d2014c003000e00543eb87d5135200240a989350052147c02e81db0ef208d4ad5802e8053001c00a87d7002e000c0a989352afe1f543ae8e6d001200a41e88503078e091401a83c9084e00cc20083ad0e3e064c74581630b02) (ReplayFast.packedGroup 5 0xbc029807300722094017802900ba014c00b8041008617ac006805f001200740188007001e01ec01b83b500f200acb94948c8057107c015803b0332118c86b403ba48a0a7c1c88d64806f005c0298041001e00a40218f4b1df207ac2d783cf00a900c6021815b012a022c025401d805e3c3a004c0410012003400b80430242025c2ec40098052017400b804302b60574018800900ee0252004c01700a60034004800f82ea118c00e4009807200a402f8825105600bc0bb80170086003c994863d0002100c2e180370012466a018c02900ba056c02f800d005e10fc014805d002e010c04a809717621084065402ba56a0664876400d80be00bc787802900ba05dc00b80430bd600340ad8095175a047c018400d80722094415802f005201740bb80170082010c2f5800d17e236146c683b50322025c08f888b114a25041b0802b2bce192cb94939a8073014c00b80a48063056c04a8bad189a15e4335888b012e1c8a017c039008200bc54b8035007d00be00380390052014c0bb8017008600ec0189513005e07ac02b80550572466c4ca82cb2339015687090dd0596437a01dc007007200ec8c7805302ee005c0148043014a42e4a89802f03d6015c02c403b8072014c0bb80170052010c052803b2a2600bc0f5805708c60ae485b82cb216900be02a802e80730184029809f00aa0a5c01c4061802e014c04f882b019e210c001405988c60ae2023c0471f9d01160229151057e453a024c049009a015a002c3f702b60012029c0170086001c02d81b2809f056c09740479faa0bec7e8403d810200f4878831121e500e601c8558807b020403e82bf21dd00b64d2941f091e0db402c85d1005a004c2aa40238046509c021812d0092129436385d12aa2001c082801300da596403040238086001c01e809f0bae60a403a89250072612c361804700524fe40c081a3009e08041ed823f004624cc00a81bd1fe5013e00389252015011e01e809f0bae001cc258046807b001c0df9421007a15a40df81cd0bae0292023c0290319006e034801b06860afc8a4402182a20afc010404586220c648a94031806205f200ec007003a024a01dc007231e4634165918a806300c41658331257100de1bc837b086a559a018d2af05f64aa2017c0f500c90096a7a87d6804700bc019401d803a0b2c1999014803b404c18892808007008c00183112389000e0188003208a413417981dd1c2600940a38ec9006e0074018403780925fb402280608063000c0a38025208a413417981dd00864e92012c003004a411482682fb20ad009601282bf06224be2012d30506324bc2011d1bb00073fac00183332389))) (q (ReplayFast.packedGroup 3 0x4418809f002e010c02d95510259000e0048001105e20c400b80410052010c009800f0006123c00680831d56049a001c003108601ba007c00709da01ac00c94f5002203d4a66400d80a200b2004c0290029000602d805302ee005c020802900860174004801b001a003c00e94c100d603fca468071033242d4000838d079e1c8200ec0d5033a03ec7f24005800a158a00dc01700125074011400d801a003e00b804100ce0022006c053002e006c00b8009008201aca7a80ff29820034492800f22820cc48a1400f802e010c00783312256457c8ae838b109235a404b8d62801f454c1349126801b014c87f4009802e) (q (ReplayFast.packedGroup 2 0x2e04c801f10f1002600b80410016130402d8878800b000c00480011062005c021800d013e577c9c58049006600d400b80011062027c026803d0086010401487f3001e00141f083db009e16ba007c045008d003600180011062005c02180c90149000e00680011062005c001804300b62c0c052400d8006) (ReplayFast.packedGroup 1 0x1380030082005c029800110620014006800700d60092002c001106200e2001c0011062005c02080430006001400495df001600360a8802101f5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38844 : (runProg 6 (evenMask 217) (s38844,get4 s38844 0) p38844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h62 h64 h72 h80 h84 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38844 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2992,Z6806,(R u1 Z3 1)⟩,⟨Z741,Z4130,Z7516,Z741⟩,⟨(R u93 Z1488 93),Z5160,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2263 u60 60),Z5992,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨(R Z163 u8 8),Z3373,Z6987,(R Z163 u8 8)⟩,⟨(R u20 Z1010 20),Z4450,Z7643,(R u20 Z1010 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2381 u126 126),Z6212,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3596,(R (R Z7298 u16 16) u80 80),(R (R u72 Z402 72) u104 104)⟩,⟨Z1198,(R Z4671 u127 127),(R Z7799 u104 104),Z1198⟩,⟨(R Z1865 u104 104),Z5573,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2554 113),Z6414,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z555,Z3811,(R (R Z7417 u16 16) u80 80),Z555⟩,⟨Z1360,Z5014,Z1360,Z1360⟩,⟨(R u109 Z2121 109),(R Z5716 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2783,Z6580,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3080 124),Z6826,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4187 u127 127),Z7546,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5217,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u124 Z2282 124),Z6032,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z247,Z3451,Z7107,Z247⟩,⟨Z1114,(R Z4510 u127 127),Z7673,Z1114⟩,⟨Z1760,Z5459,Z1760,Z1760⟩,⟨(R u64 Z2452 64),(R (R Z6293 u16 16) u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z475,Z3647,Z7320,Z475⟩,⟨(R u72 Z1237 72),(R Z4719 u127 127),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z1927,Z5610,Z1927,Z1927⟩,⟨(R u113 Z2602 113),Z6450,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z575,Z3856,(R (R Z7438 u16 16) u80 80),Z575⟩,⟨Z1391,(R Z5050 u127 127),Z1391,Z1391⟩,⟨Z2170,Z5754,Z2170,Z2170⟩,⟨(R u103 Z2832 103),Z6656,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u109 (R u93 Z3151 93) 109),Z6849,(R u65 Z64 65)⟩,⟨Z934,Z4240,Z7575,Z934⟩,⟨(R u29 Z1555 29),Z5249,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2313 109),Z6078,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u72 Z288 72),Z3509,(R (R Z7199 u16 16) u80 80),(R u72 Z288 72)⟩,⟨Z1139,(R Z4550 u127 127),(R Z7706 u104 104),Z1139⟩,⟨Z1815,Z5494,Z1815,Z1815⟩,⟨(R u49 Z2505 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z503,Z3710,(R Z7345 u104 104),Z503⟩,⟨(R u93 Z1299 93),Z4959,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1970,(R Z5646 u127 127),Z1970,Z1970⟩,⟨(R u124 Z2662 124),Z6482,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z601,Z3884,(R (R (R Z7461 u16 16) u80 80) u104 104),Z601⟩,⟨Z1416,Z5095,Z1416,Z1416⟩,⟨Z2199,Z5802,Z2199,Z2199⟩,⟨Z2856,(R Z6756 u104 104),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3319,Z6918,(R u1 Z103 1)⟩,⟨(R u20 Z994 20),Z4356,(R Z7607 u104 104),(R u20 Z994 20)⟩,⟨Z1606,(R Z5276 u127 127),Z1606,Z1606⟩,⟨(R u45 Z2330 45),Z6148,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u72 Z332 72),Z3566,(R Z7240 u104 104),(R u72 Z332 72)⟩,⟨Z1167,Z4600,(R Z7745 u104 104),Z1167⟩,⟨Z1833,Z5536,Z1833,Z1833⟩,⟨Z2522,Z6357,Z2522,Z2522⟩⟩,⟨⟨Z530,Z3738,(R (R Z7398 u16 16) u80 80),Z530⟩,⟨Z1335,Z4987,Z1335,Z1335⟩,⟨(R (R u103 Z2028 103) u104 104),Z5676,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u62 Z2743 62),Z6542,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4086,Z7489,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1452 124),(R Z5126 u127 127),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2237,Z5954,Z2237,Z2237⟩,⟨(R u113 Z2927 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3016,Z6811,(R u1 Z18 1)⟩,⟨(R Z748 u16 16),Z4146,Z7520,(R Z748 u16 16)⟩,⟨(R u93 Z1492 93),Z5173,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2269,(R Z6000 u104 104),Z2269,Z2269⟩⟩,⟨⟨(R u72 Z178 72),Z3384,Z7064,(R u72 Z178 72)⟩,⟨Z1042,(R Z4466 u127 127),Z7649,Z1042⟩,⟨Z1733,Z5434,Z1733,Z1733⟩,⟨(R u45 Z2386 45),Z6238,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z406,Z3616,(R (R Z7302 u16 16) u80 80),Z406⟩,⟨(R u20 Z1202 20),Z4680,(R Z7808 u104 104),(R u20 Z1202 20)⟩,⟨(R Z1869 u104 104),(R Z5583 u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2558 113),Z6422,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z559,Z3821,(R (R Z7423 u16 16) u80 80),Z559⟩,⟨Z1368,(R Z5020 u127 127),Z1368,Z1368⟩,⟨Z2136,Z5721,Z2136,Z2136⟩,⟨Z2787,(R Z6602 u104 104),Z2787,Z2787⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3088 124),(R Z6831 u104 104),Z35⟩,⟨Z883,Z4202,Z7552,Z883⟩,⟨(R u29 Z1508 29),Z5224,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u124 Z2287 124),(R (R Z6042 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z267,Z3456,Z7181,Z267⟩,⟨Z1119,Z4515,Z7688,Z1119⟩,⟨Z1765,Z5467,Z1765,Z1765⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z6302 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z488,Z3668,Z7325,Z488⟩,⟨(R u72 Z1247 72),Z4911,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z1934,(R Z5616 u127 127),Z1934,Z1934⟩,⟨(R u113 Z2612 113),Z6458,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z585,Z3868,(R (R (R Z7445 u16 16) u80 80) u104 104),Z585⟩,⟨Z1400,Z5060,Z1400,Z1400⟩,⟨Z2179,Z5768,Z2179,Z2179⟩,⟨(R u64 Z2842 64),Z6676,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3216 64),(R Z6856 u104 104),(R u65 Z68 65)⟩,⟨Z962,Z4318,Z7581,Z962⟩,⟨(R u29 Z1565 29),(R Z5257 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2317 109),Z6090,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z293,Z3528,Z7208,Z293⟩,⟨Z1144,Z4562,Z7713,Z1144⟩,⟨Z1821,(R Z5502 u127 127),Z1821,Z1821⟩,⟨(R u113 Z2509 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z507,Z3716,(R Z7354 u104 104),Z507⟩,⟨Z1310,(R Z4965 u127 127),Z1310,Z1310⟩,⟨(R Z1974 u104 104),Z5656,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u124 Z2671 124),Z6496,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z611,Z4051,(R (R (R Z7465 u16 16) u80 80) u104 104),Z611⟩,⟨(R u20 Z1424 20),(R Z5101 u127 127),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2212,(R Z5810 u127 127),Z2212,Z2212⟩,⟨Z2867,Z6766,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3324,(R (R Z6936 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u20 Z998 20),Z4378,Z7618,(R u20 Z998 20)⟩,⟨(R Z1653 u80 80),(R Z5284 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2334 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3572,(R Z7249 u104 104),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1175,Z4606,Z7754,Z1175⟩,⟨Z1837,Z5546,Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z6374,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z539,Z3759,(R (R Z7402 u16 16) u80 80),Z539⟩,⟨Z1347,Z4995,Z1347,Z1347⟩,⟨Z2044,(R Z5692 u127 127),Z2044,Z2044⟩,⟨(R u62 Z2752 62),Z6550,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z693 u16 16),Z4096,Z7495,(R Z693 u16 16)⟩,⟨(R u29 Z1469 29),(R Z5137 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,Z5962,Z2241,Z2241⟩,⟨Z2946,(R (R Z6787 u16 16) u80 80),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3025,Z6818,(R u65 Z22 65)⟩,⟨(R Z772 u80 80),Z4162,Z7526,(R Z772 u80 80)⟩,⟨(R u93 Z1496 93),Z5179,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2274 124),Z6008,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R Z191 u84 84),Z3417,Z7083,(R Z191 u84 84)⟩,⟨(R u93 Z1077 93),Z4471,(R Z7660 u104 104),(R u93 Z1077 93)⟩,⟨Z1737,(R Z5442 u127 127),Z1737,Z1737⟩,⟨(R u109 Z2409 109),Z6254,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3633,Z7308,(R u65 Z441 65)⟩,⟨(R u20 Z1208 20),Z4693,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z1894 u39 39),Z5594,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2577 49),Z6429,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z563,Z3842,(R (R Z7427 u16 16) u80 80),Z563⟩,⟨Z1380,Z5036,Z1380,Z1380⟩,⟨Z2156,Z5734,Z2156,Z2156⟩,⟨(R Z2810 u39 39),(R Z6610 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3098 124),Z6836,(R u1 Z39 1)⟩,⟨Z908,Z4212,Z7557,Z908⟩,⟨(R u93 Z1528 93),Z5230,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2298 45),Z6054,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u72 Z276 72),Z3463,(R (R Z7190 u16 16) u80 80),(R u72 Z276 72)⟩,⟨Z1127,Z4527,Z7692,Z1127⟩,⟨Z1789,Z5474,Z1789,Z1789⟩,⟨(R u49 Z2490 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z495,Z3675,Z7329,Z495⟩,⟨(R u29 Z1261 29),(R Z4920 u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1943,Z5632,Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6466,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z589,Z3876,(R (R Z7450 u16 16) u80 80),Z589⟩,⟨Z1408,Z5064,Z1408,Z1408⟩,⟨Z2184,Z5774,Z2184,Z2184⟩,⟨Z2846,Z6737,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 (R u62 Z3268 62) 64),Z6863,(R u1 Z89 1)⟩,⟨(R Z984 u84 84),Z4334,Z7585,(R Z984 u84 84)⟩,⟨(R u29 Z1569 29),Z5262,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2321 109),Z6106,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z317,Z3536,Z7215,Z317⟩,⟨Z1148,Z4572,(R Z7733 u104 104),Z1148⟩,⟨Z1825,(R Z5520 u127 127),Z1825,Z1825⟩,⟨(R u113 Z2513 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z511,Z3724,Z7364,Z511⟩,⟨Z1321,Z4974,Z1321,Z1321⟩,⟨(R u103 Z2016 103),(R Z5662 u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2693 49),Z6510,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z615,Z4071,(R (R Z7474 u16 16) u80 80),Z615⟩,⟨(R Z1436 u60 60),Z5109,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2219,(R Z5842 u127 127),Z2219,Z2219⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6771 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3333,Z6947,(R u65 Z127 65)⟩,⟨(R u20 Z1002 20),(R Z4418 u127 127),Z7633,(R u20 Z1002 20)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5297 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2338 45),Z6186,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3578,Z7259,(R u103 Z345 103)⟩,⟨Z1184,(R Z4620 u127 127),(R Z7771 u104 104),Z1184⟩,⟨Z1848,Z5553,Z1848,Z1848⟩,⟨(R u49 Z2530 49),Z6384,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z544,Z3767,(R (R Z7406 u16 16) u80 80),Z544⟩,⟨Z1352,(R Z5001 u127 127),Z1352,Z1352⟩,⟨(R (R Z2054 u8 8) u39 39),Z5698,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2764,Z6560,Z2764,Z2764⟩⟩,⟨⟨Z714,Z4104,Z7505,Z714⟩,⟨(R u29 Z1474 29),Z5142,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2246,Z5974,Z2246,Z2246⟩,⟨(R u62 Z2965 62),Z6793,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3034 124),Z6822,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4171,Z7532,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,(R Z5189 u127 127),Z1500,Z1500⟩,⟨(R u124 Z2278 124),Z6018,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3432,Z7089,(R u65 Z226 65)⟩,⟨Z1095,Z4492,Z7667,Z1095⟩,⟨Z1753,Z5454,Z1753,Z1753⟩,⟨(R u109 Z2421 109),Z6270,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z459,Z3641,Z7314,Z459⟩,⟨(R u72 Z1230 72),(R Z4706 u127 127),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5602,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2587 49),Z6436,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z568,Z3848,(R (R Z7434 u16 16) u80 80),Z568⟩,⟨Z1384,Z5042,Z1384,Z1384⟩,⟨Z2160,(R Z5742 u127 127),Z2160,Z2160⟩,⟨(R u103 Z2819 103),Z6632,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3102 124),Z6842,(R u1 Z44 1)⟩,⟨(R Z930 u84 84),Z4227,Z7569,(R Z930 u84 84)⟩,⟨(R u93 Z1534 93),Z5242,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2306 45),Z6068,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u72 Z284 72),Z3495,(R (R (R Z7194 u16 16) u80 80) u104 104),(R u72 Z284 72)⟩,⟨Z1133,Z4534,Z7699,Z1133⟩,⟨Z1799,Z5488,Z1799,Z1799⟩,⟨(R u49 Z2498 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z499,Z3691,Z7339,Z499⟩,⟨(R u93 Z1286 93),(R Z4936 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1956,Z5638,Z1956,Z1956⟩,⟨(R u20 Z2647 20),Z6474,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z594,Z3880,(R (R Z7455 u16 16) u80 80),Z594⟩,⟨Z1412,Z5089,Z1412,Z1412⟩,⟨Z2188,(R Z5782 u127 127),Z2188,Z2188⟩,⟨Z2852,Z6751,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 (R u62 Z3279 62) 64),Z6871,(R u1 Z99 1)⟩,⟨(R u20 Z990 20),Z4350,Z7592,(R u20 Z990 20)⟩,⟨(R u93 Z1590 93),Z5270,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2325 109),Z6130,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u72 Z328 72),Z3542,Z7231,(R u72 Z328 72)⟩,⟨Z1154,(R Z4588 u127 127),Z7738,Z1154⟩,⟨Z1829,Z5528,Z1829,Z1829⟩,⟨(R u113 Z2517 113),Z6349,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z518,Z3732,Z7381,Z518⟩,⟨Z1328,Z4980,Z1328,Z1328⟩,⟨(R (R u103 Z2024 103) u104 104),Z5668,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u113 Z2720 113),Z6534,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4079,(R (R Z7480 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1445,Z5117,Z1445,Z1445⟩,⟨Z2229,Z5853,Z2229,Z2229⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z6779 u16 16) u80 80),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3352,Z6954,Z139⟩,⟨(R u20 Z1006 20),Z4427,Z7637,(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5306 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2359 109),(R Z6202 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u72 Z385 72),Z3591,(R (R Z7294 u16 16) u80 80),(R u72 Z385 72)⟩,⟨Z1193,Z4654,Z7782,Z1193⟩,⟨Z1858,Z5567,Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z6406,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z548,Z3793,(R (R Z7411 u16 16) u80 80),Z548⟩,⟨Z1356,Z5006,Z1356,Z1356⟩,⟨(R u45 Z2084 45),Z5710,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2776,(R Z6572 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R Z720 u80 80),(R Z4119 u127 127),Z7510,(R Z720 u80 80)⟩,⟨(R u93 Z1484 93),Z5151,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2253,Z5984,Z2253,Z2253⟩,⟨Z2982,Z6799,Z2982,Z2982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2997 u126 126),Z6807,(R u1 Z4 1)⟩,⟨(R Z745 u16 16),Z4138,Z7517,(R Z745 u16 16)⟩,⟨(R u93 Z1489 93),Z5161,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2266 u60 60),Z5994,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u72 Z172 72),Z3375,Z6996,(R u72 Z172 72)⟩,⟨(R u20 Z1011 20),Z4451,(R Z7644 u104 104),(R u20 Z1011 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5427,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2382,Z6222,Z2382,Z2382⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3613,(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1199,(R Z4672 u127 127),(R Z7800 u104 104),Z1199⟩,⟨(R Z1866 u104 104),(R Z5576 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2555 113),Z6416,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z556,Z3813,(R (R Z7418 u16 16) u80 80),Z556⟩,⟨Z1362,Z5015,Z1362,Z1362⟩,⟨(R u109 Z2122 109),Z5718,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2784 u126 126),Z6584,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3081 124),Z6827,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4188 u127 127),Z7547,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5218,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2283,Z6034,Z2283,Z2283⟩⟩,⟨⟨Z255,Z3452,Z7122,Z255⟩,⟨Z1116,(R Z4511 u127 127),Z7674,Z1116⟩,⟨Z1761,Z5460,Z1761,Z1761⟩,⟨(R Z2457 u16 16),(R (R Z6294 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z478,Z3649,Z7321,Z478⟩,⟨(R u72 Z1241 72),(R Z4720 u127 127),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1928,Z5611,Z1928,Z1928⟩,⟨(R u113 Z2603 113),Z6452,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z579,Z3857,(R (R Z7439 u16 16) u80 80),Z579⟩,⟨Z1394,(R Z5053 u127 127),Z1394,Z1394⟩,⟨Z2171,Z5756,Z2171,Z2171⟩,⟨(R Z2835 u127 127),Z6660,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u62 Z3169 62) 64),Z6850,(R u65 Z65 65)⟩,⟨Z936,(R Z4250 u127 127),Z7576,Z936⟩,⟨(R u29 Z1556 29),Z5251,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2314 109),Z6080,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u72 Z289 72),Z3510,(R (R Z7200 u16 16) u80 80),(R u72 Z289 72)⟩,⟨Z1140,(R Z4551 u127 127),(R Z7707 u104 104),Z1140⟩,⟨Z1818,Z5495,Z1818,Z1818⟩,⟨(R u113 Z2506 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z504,Z3712,Z7347,Z504⟩,⟨Z1304,Z4960,Z1304,Z1304⟩,⟨(R Z1971 u104 104),(R Z5649 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 Z2665 124),Z6484,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z605,Z3885,(R (R (R Z7462 u16 16) u80 80) u104 104),Z605⟩,⟨(R u20 Z1418 20),Z5096,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2209,Z5803,Z2209,Z2209⟩,⟨(R u64 Z2857 64),Z6758,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3320,Z6921,(R u1 Z104 1)⟩,⟨(R u20 Z995 20),(R Z4366 u127 127),Z7612,(R u20 Z995 20)⟩,⟨(R u64 Z1624 64),Z5279,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2331 45),Z6152,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3568,Z7243,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1169,Z4602,Z7748,Z1169⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨(R u49 Z2523 49),Z6358,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z531,Z3741,(R (R Z7399 u16 16) u80 80),Z531⟩,⟨Z1341,(R Z4990 u127 127),Z1341,Z1341⟩,⟨(R u103 Z2029 103),(R Z5679 u127 127),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 Z2748 62),Z6544,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4088,Z7490,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1455 124),Z5129,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2238,Z5956,Z2238,Z2238⟩,⟨(R u113 Z2933 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3018,Z6812,(R u65 Z19 65)⟩,⟨Z750,Z4147,Z7522,Z750⟩,⟨(R u93 Z1493 93),Z5174,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2270,Z6002,Z2270,Z2270⟩⟩,⟨⟨(R u72 Z180 72),Z3385,(R (R Z7068 u16 16) u80 80),(R u72 Z180 72)⟩,⟨(R u29 Z1044 29),(R Z4467 u127 127),(R Z7652 u104 104),(R u29 Z1044 29)⟩,⟨Z1734,Z5436,Z1734,Z1734⟩,⟨(R u45 Z2394 45),Z6242,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3617,(R (R Z7304 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1203,(R Z4690 u127 127),Z7818,Z1203⟩,⟨(R Z1870 u104 104),Z5587,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2574,Z6424,Z2574,Z2574⟩⟩,⟨⟨Z560,Z3823,(R (R Z7424 u16 16) u80 80),Z560⟩,⟨Z1369,Z5024,Z1369,Z1369⟩,⟨Z2150,(R Z5724 u127 127),Z2150,Z2150⟩,⟨Z2796,(R Z6604 u104 104),Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3092 124),Z6832,(R u1 Z36 1)⟩,⟨(R u20 Z894 20),Z4203,Z7553,(R u20 Z894 20)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5226,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u124 Z2288 124),Z6046,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R Z269 u8 8),Z3458,Z7182,(R Z269 u8 8)⟩,⟨Z1120,Z4518,(R Z7689 u104 104),Z1120⟩,⟨(R Z1786 u39 39),Z5468,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R Z6306 u16 16) u80 80),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z489,Z3671,Z7326,Z489⟩,⟨Z1254,Z4915,Z1254,Z1254⟩,⟨Z1936,Z5618,Z1936,Z1936⟩,⟨(R u113 Z2613 113),Z6460,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3873,(R (R Z7446 u16 16) u80 80),(R Z586 u16 16)⟩,⟨Z1403,Z5061,Z1403,Z1403⟩,⟨Z2180,Z5769,Z2180,Z2180⟩,⟨Z2843,Z6680,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3237 u61 61),(R Z6857 u104 104),(R u65 Z69 65)⟩,⟨Z979,Z4322,Z7582,Z979⟩,⟨(R u29 Z1566 29),Z5258,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2318 109),Z6092,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z298,Z3530,Z7210,Z298⟩,⟨Z1145,Z4563,Z7715,Z1145⟩,⟨Z1822,(R Z5505 u127 127),Z1822,Z1822⟩,⟨(R u113 Z2510 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z508,Z3718,Z7356,Z508⟩,⟨Z1311,Z4968,Z1311,Z1311⟩,⟨Z1975,Z5657,Z1975,Z1975⟩,⟨(R Z2677 u84 84),Z6500,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z612 u80 80),Z4055,(R (R (R Z7466 u16 16) u80 80) u104 104),(R Z612 u80 80)⟩,⟨Z1425,Z5102,Z1425,Z1425⟩,⟨Z2214,(R Z5813 u127 127),Z2214,Z2214⟩,⟨Z2870,Z6767,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3326,(R (R (R Z6938 u16 16) u80 80) u104 104),(R u65 Z118 65)⟩,⟨(R u20 Z999 20),Z4402,Z7620,(R u20 Z999 20)⟩,⟨(R Z1654 u128 128),Z5292,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6178,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u103 Z341 103),Z3574,Z7251,(R u103 Z341 103)⟩,⟨Z1179,Z4608,Z7763,Z1179⟩,⟨Z1838,Z5547,Z1838,Z1838⟩,⟨(R u49 Z2527 49),Z6378,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z541,Z3760,(R (R (R Z7403 u16 16) u80 80) u104 104),Z541⟩,⟨Z1348,Z4996,Z1348,Z1348⟩,⟨Z2047,Z5693,Z2047,Z2047⟩,⟨(R u62 Z2754 62),Z6552,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z694 u16 16),Z4099,Z7496,(R Z694 u16 16)⟩,⟨(R u29 Z1470 29),Z5138,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2242,Z5966,Z2242,Z2242⟩,⟨(R u62 Z2952 62),(R (R Z6788 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3028 124),Z6819,(R u65 Z23 65)⟩,⟨(R Z773 u80 80),Z4163,Z7527,(R Z773 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5182 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2275,Z6012,Z2275,Z2275⟩⟩,⟨⟨Z194,Z3422,Z7084,Z194⟩,⟨(R u93 Z1082 93),Z4486,(R Z7661 u104 104),(R u93 Z1082 93)⟩,⟨Z1749,Z5449,Z1749,Z1749⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6256,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3635,Z7310,(R u65 Z446 65)⟩,⟨(R u20 Z1212 20),Z4694,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5597 u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2578 49),Z6430,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z564,Z3843,(R (R Z7428 u16 16) u80 80),Z564⟩,⟨Z1381,Z5037,Z1381,Z1381⟩,⟨Z2157,(R Z5737 u127 127),Z2157,Z2157⟩,⟨(R Z2813 u39 39),(R Z6616 u104 104),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u124 Z3099 124) u128 128),Z6839,(R u1 Z40 1)⟩,⟨Z926,Z4213,Z7558,Z926⟩,⟨(R u93 Z1529 93),(R Z5234 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2299 45),Z6056,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u72 Z277 72),Z3464,(R (R Z7191 u16 16) u80 80),(R u72 Z277 72)⟩,⟨Z1128,Z4528,Z7694,Z1128⟩,⟨(R u103 Z1796 103),Z5476,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2492 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z496,Z3677,Z7332,Z496⟩,⟨(R u29 Z1267 29),Z4926,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1945,Z5633,Z1945,Z1945⟩,⟨(R u113 Z2617 113),Z6468,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3877,(R (R Z7451 u16 16) u80 80),(R Z590 u16 16)⟩,⟨Z1409,Z5067,Z1409,Z1409⟩,⟨Z2185,Z5775,Z2185,Z2185⟩,⟨Z2847,Z6742,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 Z3273 64),Z6864,(R u1 Z90 1)⟩,⟨(R Z985 u84 84),Z4336,Z7586,(R Z985 u84 84)⟩,⟨(R u93 Z1580 93),Z5263,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2322 109),Z6114,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3538,Z7221,(R (R Z322 u8 8) u39 39)⟩,⟨Z1149,Z4576,Z7734,Z1149⟩,⟨Z1826,Z5521,Z1826,Z1826⟩,⟨(R u113 Z2514 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z512,Z3726,(R Z7371 u104 104),Z512⟩,⟨Z1322,Z4975,Z1322,Z1322⟩,⟨(R u103 Z2020 103),Z5665,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2708 113),Z6512,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4074,(R (R Z7475 u16 16) u80 80),(R Z616 u80 80)⟩,⟨Z1440,Z5110,Z1440,Z1440⟩,⟨Z2220,Z5843,Z2220,Z2220⟩,⟨(R Z2889 u104 104),Z6772,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3337,Z6949,(R u65 Z128 65)⟩,⟨(R u20 Z1003 20),Z4422,Z7634,(R u20 Z1003 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5298,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6188,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u103 Z346 103),Z3579,(R Z7266 u104 104),(R u103 Z346 103)⟩,⟨Z1187,Z4649,(R Z7773 u104 104),Z1187⟩,⟨Z1852,Z5554,Z1852,Z1852⟩,⟨(R u49 Z2531 49),Z6394,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z545,Z3769,(R (R Z7407 u16 16) u80 80),Z545⟩,⟨Z1353,Z5002,Z1353,Z1353⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5701 u127 127),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2770,Z6562,Z2770,Z2770⟩⟩,⟨⟨Z715,Z4106,Z7506,Z715⟩,⟨(R u29 Z1477 29),Z5143,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2247,Z5978,Z2247,Z2247⟩,⟨(R Z2970 u60 60),Z6794,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3035 124),Z6823,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4172,Z7533,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z5211,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2279,Z6020,Z2279,Z2279⟩⟩,⟨⟨(R u65 Z227 65),Z3433,Z7090,(R u65 Z227 65)⟩,⟨Z1107,Z4494,Z7668,Z1107⟩,⟨Z1755,Z5455,Z1755,Z1755⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6278,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z466,Z3642,Z7315,Z466⟩,⟨Z1231,(R Z4707 u127 127),Z1231,Z1231⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5603,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2589 49),Z6440,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z569,Z3852,(R (R Z7435 u16 16) u80 80),Z569⟩,⟨Z1385,Z5043,Z1385,Z1385⟩,⟨Z2161,Z5743,Z2161,Z2161⟩,⟨Z2820,Z6640,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u124 Z3103 124) u128 128),Z6843,(R u1 Z45 1)⟩,⟨(R Z931 u84 84),Z4229,(R Z7570 u104 104),(R Z931 u84 84)⟩,⟨(R Z1552 u126 126),Z5243,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2308 45),(R Z6070 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u72 Z285 72),Z3496,(R (R Z7195 u16 16) u80 80),(R u72 Z285 72)⟩,⟨Z1134,Z4535,Z7700,Z1134⟩,⟨Z1800,Z5489,Z1800,Z1800⟩,⟨(R u49 Z2499 49),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z500,Z3692,Z7340,Z500⟩,⟨(R u93 Z1287 93),Z4955,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,Z5639,Z1967,Z1967⟩,⟨(R Z2649 u60 60),Z6476,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z595,Z3881,(R (R Z7456 u16 16) u80 80),Z595⟩,⟨Z1413,Z5090,Z1413,Z1413⟩,⟨Z2189,(R Z5785 u127 127),Z2189,Z2189⟩,⟨Z2853,Z6752,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 (R u62 Z3280 62) 64),Z6874,(R u1 Z100 1)⟩,⟨(R u20 Z991 20),Z4351,Z7594,(R u20 Z991 20)⟩,⟨(R u93 Z1591 93),Z5271,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2326 109),Z6132,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u72 Z329 72),Z3559,Z7236,(R u72 Z329 72)⟩,⟨Z1155,Z4594,(R Z7741 u104 104),Z1155⟩,⟨Z1830,(R Z5531 u127 127),Z1830,Z1830⟩,⟨(R u113 Z2518 113),Z6350,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z519,Z3733,Z7383,Z519⟩,⟨Z1329,Z4981,Z1329,Z1329⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5671 u127 127),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2731,Z6536,Z2731,Z2731⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4080,(R (R Z7481 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1446 124),Z5121,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2232,(R Z5856 u127 127),Z2232,Z2232⟩,⟨(R u49 Z2895 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z141,Z3353,Z6957,Z141⟩,⟨(R u20 Z1007 20),Z4430,Z7638,(R u20 Z1007 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5309 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2360 109),Z6206,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u72 Z391 72),Z3593,(R (R Z7295 u16 16) u80 80),(R u72 Z391 72)⟩,⟨Z1195,Z4655,Z7788,Z1195⟩,⟨Z1859,Z5568,Z1859,Z1859⟩,⟨(R u113 Z2551 113),Z6408,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z550,Z3794,(R (R Z7412 u16 16) u80 80),Z550⟩,⟨Z1357,Z5007,Z1357,Z1357⟩,⟨(R u109 Z2110 109),Z5711,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2779,Z6574,Z2779,Z2779⟩⟩,⟨⟨(R Z721 u80 80),(R Z4120 u127 127),Z7512,(R Z721 u80 80)⟩,⟨(R u93 Z1485 93),Z5152,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2255,Z5986,Z2255,Z2255⟩,⟨(R u124 Z2986 124),Z6800,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2999,Z6808,(R u1 Z6 1)⟩,⟨(R Z746 u16 16),Z4142,Z7518,(R Z746 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5164 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2267 u60 60),Z5996,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u72 Z174 72),Z3378,Z7055,(R u72 Z174 72)⟩,⟨(R u20 Z1014 20),Z4452,Z7645,(R u20 Z1014 20)⟩,⟨Z1712,(R Z5430 u127 127),Z1712,Z1712⟩,⟨(R u45 Z2383 45),Z6226,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z3614,(R (R Z7300 u16 16) u80 80),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨Z1200,Z4675,(R Z7803 u104 104),Z1200⟩,⟨(R Z1867 u104 104),Z5577,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2556 113),(R Z6418 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z557,Z3816,(R (R Z7420 u16 16) u80 80),Z557⟩,⟨Z1363,Z5016,Z1363,Z1363⟩,⟨(R u109 Z2128 109),Z5719,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2785 u126 126),Z6588,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3086 124),Z6829,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4194,Z7549,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),(R Z5221 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u124 Z2284 124),Z6036,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z264,Z3454,(R Z7145 u104 104),Z264⟩,⟨Z1117,(R Z4512 u127 127),Z7675,Z1117⟩,⟨Z1762,(R Z5463 u127 127),Z1762,Z1762⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6298 u16 16) u80 80),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z483,Z3651,Z7323,Z483⟩,⟨Z1242,Z4906,Z1242,Z1242⟩,⟨Z1930,Z5612,Z1930,Z1930⟩,⟨(R u113 Z2604 113),Z6454,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z580,Z3861,(R (R Z7442 u16 16) u80 80),Z580⟩,⟨Z1395,Z5058,Z1395,Z1395⟩,⟨Z2176,Z5757,Z2176,Z2176⟩,⟨Z2840,Z6664,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 (R u62 Z3172 62) 64),Z6851,(R u65 Z66 65)⟩,⟨(R u20 Z941 20),(R Z4251 u127 127),Z7578,(R u20 Z941 20)⟩,⟨(R u29 Z1557 29),Z5253,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2315 109),Z6082,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z290,Z3512,Z7203,Z290⟩,⟨Z1142,(R Z4552 u127 127),(R Z7709 u104 104),Z1142⟩,⟨Z1819,(R Z5498 u127 127),Z1819,Z1819⟩,⟨(R u113 Z2507 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z505,Z3713,Z7348,Z505⟩,⟨Z1307,Z4961,Z1307,Z1307⟩,⟨(R Z1972 u104 104),Z5653,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2666,Z6486,Z2666,Z2666⟩⟩,⟨⟨Z606,Z3886,(R (R (R Z7463 u16 16) u80 80) u104 104),Z606⟩,⟨Z1419,Z5097,Z1419,Z1419⟩,⟨Z2210,(R Z5806 u127 127),Z2210,Z2210⟩,⟨Z2859,Z6759,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3321,(R (R Z6932 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u20 Z996 20),(R Z4367 u127 127),Z7613,(R u20 Z996 20)⟩,⟨(R Z1627 u16 16),Z5280,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6158,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u72 Z334 72),Z3569,Z7245,(R u72 Z334 72)⟩,⟨Z1170,Z4603,Z7749,Z1170⟩,⟨Z1835,(R Z5541 u127 127),Z1835,Z1835⟩,⟨(R u49 Z2524 49),Z6362,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z536,Z3756,(R (R Z7400 u16 16) u80 80),Z536⟩,⟨Z1344,Z4991,Z1344,Z1344⟩,⟨Z2041,Z5687,Z2041,Z2041⟩,⟨(R u62 Z2749 62),Z6546,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z671,Z4094,Z7491,Z671⟩,⟨(R u124 Z1458 124),Z5132,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2239,Z5958,Z2239,Z2239⟩,⟨(R u113 Z2939 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3020 u60 60),Z6813,(R u65 Z20 65)⟩,⟨Z767,Z4148,Z7524,Z767⟩,⟨(R u93 Z1494 93),(R Z5177 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 Z2271 124),Z6004,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z182,Z3412,(R (R Z7080 u16 16) u80 80),Z182⟩,⟨(R u93 Z1070 93),(R Z4468 u127 127),Z7653,(R u93 Z1070 93)⟩,⟨Z1735,Z5438,Z1735,Z1735⟩,⟨(R u45 Z2395 45),Z6246,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3620,(R (R Z7305 u16 16) u80 80),(R u1 Z414 1)⟩,⟨Z1205,(R Z4691 u127 127),Z7833,Z1205⟩,⟨Z1871,Z5588,Z1871,Z1871⟩,⟨Z2575,Z6426,Z2575,Z2575⟩⟩,⟨⟨Z561,Z3830,(R (R Z7425 u16 16) u80 80),Z561⟩,⟨Z1370,Z5025,Z1370,Z1370⟩,⟨Z2151,Z5732,Z2151,Z2151⟩,⟨Z2802,(R Z6606 u104 104),Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3093 124),Z6833,(R u1 Z37 1)⟩,⟨(R u20 Z895 20),Z4207,Z7554,(R u20 Z895 20)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5228,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2290,Z6050,Z2290,Z2290⟩⟩,⟨⟨(R Z270 u8 8),Z3460,(R (R Z7188 u16 16) u80 80),(R Z270 u8 8)⟩,⟨Z1121,Z4519,Z7690,Z1121⟩,⟨(R Z1787 u39 39),Z5469,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R Z6308 u16 16) u80 80),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z491,Z3672,Z7327,Z491⟩,⟨(R u29 Z1255 29),Z4916,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1937,Z5621,Z1937,Z1937⟩,⟨(R u113 Z2614 113),(R Z6462 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3874,(R (R Z7447 u16 16) u80 80),(R Z587 u16 16)⟩,⟨Z1406,Z5062,Z1406,Z1406⟩,⟨Z2182,Z5770,Z2182,Z2182⟩,⟨Z2844,Z6719,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 (R u62 Z3266 62) 64),(R Z6858 u104 104),(R u65 Z70 65)⟩,⟨Z980,Z4326,Z7583,Z980⟩,⟨(R u29 Z1567 29),Z5259,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2319 109),Z6094,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z300,Z3531,Z7212,Z300⟩,⟨Z1146,Z4567,Z7718,Z1146⟩,⟨Z1823,Z5516,Z1823,Z1823⟩,⟨(R u113 Z2511 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z509,Z3719,Z7357,Z509⟩,⟨Z1316,Z4970,Z1316,Z1316⟩,⟨(R Z1976 u104 104),Z5658,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2681,(R Z6504 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R Z613 u80 80),Z4062,(R (R Z7468 u16 16) u80 80),(R Z613 u80 80)⟩,⟨(R u20 Z1427 20),Z5104,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2215,Z5838,Z2215,Z2215⟩,⟨Z2873,Z6769,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3327,(R (R Z6941 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u20 Z1000 20),Z4403,Z7621,(R u20 Z1000 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5293,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2336 45),Z6182,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u103 Z342 103),Z3575,Z7255,(R u103 Z342 103)⟩,⟨Z1180,(R Z4618 u127 127),(R Z7769 u104 104),Z1180⟩,⟨Z1846,(R Z5550 u127 127),Z1846,Z1846⟩,⟨(R u49 Z2528 49),Z6381,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z542,Z3763,(R (R Z7404 u16 16) u80 80),Z542⟩,⟨Z1349,Z4997,Z1349,Z1349⟩,⟨(R (R Z2052 u8 8) u39 39),Z5694,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2757,Z6556,Z2757,Z2757⟩⟩,⟨⟨(R Z695 u16 16),Z4102,Z7498,(R Z695 u16 16)⟩,⟨(R u29 Z1471 29),Z5139,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2243,(R (R Z5970 u16 16) u80 80),Z2243,Z2243⟩,⟨(R u62 Z2963 62),(R (R Z6790 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3029 124),Z6820,(R u65 Z24 65)⟩,⟨(R Z774 u80 80),Z4165,Z7528,(R Z774 u80 80)⟩,⟨(R u93 Z1498 93),Z5183,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 Z2276 124),Z6014,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3427,Z7085,(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),Z4487,(R Z7662 u104 104),(R u93 Z1083 93)⟩,⟨Z1750,Z5450,Z1750,Z1750⟩,⟨(R u109 Z2412 109),Z6258,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3637,Z7311,(R u65 Z447 65)⟩,⟨(R u20 Z1219 20),Z4695,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z1905 109),Z5598,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),Z6432,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z565,Z3845,(R (R Z7429 u16 16) u80 80),Z565⟩,⟨Z1382,Z5038,Z1382,Z1382⟩,⟨Z2158,Z5738,Z2158,Z2158⟩,⟨(R u103 Z2816 103),(R Z6624 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u124 Z3100 124) u128 128),(R Z6840 u104 104),(R u1 Z41 1)⟩,⟨Z927,Z4215,Z7567,Z927⟩,⟨(R u93 Z1531 93),Z5237,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2301 45),Z6062,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z281,Z3465,(R (R Z7192 u16 16) u80 80),Z281⟩,⟨Z1131,Z4531,Z7695,Z1131⟩,⟨(R u103 Z1797 103),Z5477,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2494 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z497,Z3689,Z7336,Z497⟩,⟨Z1278,Z4927,Z1278,Z1278⟩,⟨Z1948,Z5634,Z1948,Z1948⟩,⟨Z2626,Z6470,Z2626,Z2626⟩⟩,⟨⟨(R Z591 u16 16),Z3878,(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z591 u16 16)⟩,⟨Z1410,Z5068,Z1410,Z1410⟩,⟨Z2186,(R Z5778 u127 127),Z2186,Z2186⟩,⟨(R u64 Z2848 64),(R (R Z6749 u16 16) u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3274 64),Z6866,(R u1 Z91 1)⟩,⟨(R Z986 u84 84),Z4342,Z7590,(R Z986 u84 84)⟩,⟨(R u93 Z1581 93),Z5264,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2323 109),Z6120,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3539,Z7227,(R (R Z323 u8 8) u39 39)⟩,⟨Z1151,(R Z4586 u127 127),Z7735,Z1151⟩,⟨Z1827,Z5526,Z1827,Z1827⟩,⟨(R u113 Z2515 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z513,Z3729,Z7378,Z513⟩,⟨Z1323,(R Z4978 u127 127),Z1323,Z1323⟩,⟨(R u103 Z2021 103),Z5666,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2713 113),Z6516,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4075,(R (R Z7476 u16 16) u80 80),(R Z617 u80 80)⟩,⟨Z1442,(R Z5114 u127 127),Z1442,Z1442⟩,⟨Z2223,(R Z5846 u127 127),Z2223,Z2223⟩,⟨(R (R Z2890 u104 104) u128 128),Z6773,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3339,Z6952,(R u65 Z129 65)⟩,⟨(R u20 Z1004 20),Z4423,(R Z7635 u104 104),(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5302 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2356 109),Z6190,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u72 Z380 72),Z3581,Z7278,(R u72 Z380 72)⟩,⟨Z1191,Z4651,Z7776,Z1191⟩,⟨Z1853,Z5555,Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z6402,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z546,Z3771,(R (R Z7408 u16 16) u80 80),Z546⟩,⟨Z1354,Z5003,Z1354,Z1354⟩,⟨(R Z2056 u8 8),(R Z5704 u127 127),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2772,Z6564,Z2772,Z2772⟩⟩,⟨⟨(R Z718 u80 80),Z4108,Z7507,(R Z718 u80 80)⟩,⟨(R u29 Z1478 29),(R Z5147 u127 127),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2249,Z5980,Z2249,Z2249⟩,⟨(R u124 Z2975 124),Z6795,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3041,Z6824,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4176,Z7534,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),Z5215,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u124 Z2280 124),Z6022,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3434,Z7095,(R u65 Z233 65)⟩,⟨Z1108,Z4495,Z7670,Z1108⟩,⟨Z1756,Z5457,Z1756,Z1756⟩,⟨Z2435,Z6282,Z2435,Z2435⟩⟩,⟨⟨Z471,Z3644,Z7316,Z471⟩,⟨(R u72 Z1235 72),(R Z4708 u127 127),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1924,Z5604,Z1924,Z1924⟩,⟨(R u49 Z2590 49),Z6442,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z573,Z3854,(R (R (R Z7436 u16 16) u80 80) u104 104),Z573⟩,⟨Z1386,(R Z5046 u127 127),Z1386,Z1386⟩,⟨Z2162,(R Z5746 u127 127),Z2162,Z2162⟩,⟨(R u103 Z2823 103),Z6642,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u124 Z3104 124) u128 128),Z6845,(R u65 Z62 65)⟩,⟨(R Z932 u84 84),Z4231,Z7571,(R Z932 u84 84)⟩,⟨Z1553,(R Z5246 u127 127),Z1553,Z1553⟩,⟨(R u45 Z2310 45),Z6074,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u72 Z286 72),Z3501,(R (R Z7196 u16 16) u80 80),(R u72 Z286 72)⟩,⟨Z1137,Z4536,Z7702,Z1137⟩,⟨(R u103 Z1808 103),Z5490,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2500 49),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z501,Z3707,Z7341,Z501⟩,⟨(R u93 Z1292 93),Z4956,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1968,(R Z5642 u127 127),Z1968,Z1968⟩,⟨(R u124 Z2659 124),Z6478,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z599,Z3882,(R (R Z7458 u16 16) u80 80),Z599⟩,⟨Z1414,Z5091,Z1414,Z1414⟩,⟨Z2197,Z5798,Z2197,Z2197⟩,⟨(R u64 Z2854 64),Z6754,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3317,Z6875,(R u1 Z101 1)⟩,⟨(R u20 Z992 20),Z4352,(R Z7605 u104 104),(R u20 Z992 20)⟩,⟨(R u93 Z1593 93),Z5272,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2328 109),Z6142,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3563,Z7238,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1158,Z4595,(R Z7742 u104 104),Z1158⟩,⟨Z1831,Z5532,Z1831,Z1831⟩,⟨(R u113 Z2519 113),Z6354,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z522,Z3735,Z7384,Z522⟩,⟨Z1330,Z4984,Z1330,Z1330⟩,⟨(R (R u103 Z2026 103) u104 104),Z5674,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2734,(R Z6538 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4082,(R (R Z7484 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1449 124),Z5122,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2235,(R Z5859 u127 127),Z2235,Z2235⟩,⟨(R Z2916 u61 61),(R (R Z6781 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3355,Z6959,(R u20 Z149 20)⟩,⟨(R u20 Z1008 20),Z4434,Z7640,(R u20 Z1008 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5422,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2362 109),Z6208,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3594,(R (R Z7296 u16 16) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1196,Z4656,(R Z7797 u104 104),Z1196⟩,⟨Z1860,(R Z5571 u127 127),Z1860,Z1860⟩,⟨(R u113 Z2552 113),Z6410,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z551,Z3795,(R (R (R Z7415 u16 16) u80 80) u104 104),Z551⟩,⟨Z1358,Z5008,Z1358,Z1358⟩,⟨(R u109 Z2115 109),Z5712,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2781 u126 126),Z6576,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z722,Z4122,Z7513,Z722⟩,⟨(R u93 Z1486 93),Z5153,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2257,Z5988,Z2257,Z2257⟩,⟨(R u124 Z2987 124),Z6801,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3011,(R Z6810 u104 104),(R u1 Z12 1)⟩,⟨(R Z747 u16 16),Z4143,Z7519,(R Z747 u16 16)⟩,⟨(R u93 Z1491 93),Z5172,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2268 u60 60),(R Z5998 u104 104),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z176,Z3382,Z7056,Z176⟩,⟨(R u20 Z1015 20),Z4454,Z7646,(R u20 Z1015 20)⟩,⟨Z1723,Z5432,Z1723,Z1723⟩,⟨(R u45 Z2385 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z3615,(R (R Z7301 u16 16) u80 80),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨Z1201,Z4676,(R Z7804 u104 104),Z1201⟩,⟨Z1868,(R Z5580 u127 127),Z1868,Z1868⟩,⟨(R u113 Z2557 113),(R Z6420 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z558,Z3817,(R (R Z7421 u16 16) u80 80),Z558⟩,⟨Z1364,Z5017,Z1364,Z1364⟩,⟨Z2133,Z5720,Z2133,Z2133⟩,⟨(R Z2786 u126 126),Z6596,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3087 124),Z6830,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4195,Z7550,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5222,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u124 Z2285 124),Z6038,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z266,Z3455,Z7176,Z266⟩,⟨Z1118,Z4514,Z7678,Z1118⟩,⟨Z1763,Z5466,Z1763,Z1763⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6300 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z486,Z3663,(R Z7324 u104 104),Z486⟩,⟨(R u72 Z1243 72),Z4910,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z1931,Z5613,Z1931,Z1931⟩,⟨(R u113 Z2605 113),Z6456,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z581,Z3866,(R (R Z7444 u16 16) u80 80),Z581⟩,⟨Z1396,Z5059,Z1396,Z1396⟩,⟨Z2177,(R Z5760 u127 127),Z2177,Z2177⟩,⟨Z2841,Z6666,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u62 (R Z3183 u61 61) 62),Z6853,(R u65 Z67 65)⟩,⟨(R u20 Z943 20),(R Z4252 u127 127),(R Z7580 u104 104),(R u20 Z943 20)⟩,⟨(R u29 Z1564 29),Z5254,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2316 109),Z6084,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z291,Z3527,Z7204,Z291⟩,⟨Z1143,Z4556,Z7712,Z1143⟩,⟨Z1820,Z5499,Z1820,Z1820⟩,⟨(R u113 Z2508 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z506,Z3715,Z7351,Z506⟩,⟨Z1309,Z4962,Z1309,Z1309⟩,⟨(R Z1973 u104 104),Z5654,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u124 Z2668 124),Z6488,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z607,Z4050,(R (R (R Z7464 u16 16) u80 80) u104 104),Z607⟩,⟨(R u20 Z1421 20),Z5098,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2211,Z5807,Z2211,Z2211⟩,⟨(R u64 Z2860 64),Z6761,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3323,(R (R Z6935 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u20 Z997 20),(R Z4368 u127 127),Z7615,(R u20 Z997 20)⟩,⟨Z1637,Z5281,Z1637,Z1637⟩,⟨(R u45 Z2333 45),Z6170,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3570,Z7248,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1172,Z4604,Z7751,Z1172⟩,⟨Z1836,Z5542,Z1836,Z1836⟩,⟨(R u49 Z2525 49),Z6366,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z538,Z3758,(R (R Z7401 u16 16) u80 80),Z538⟩,⟨Z1345,Z4992,Z1345,Z1345⟩,⟨Z2042,Z5688,Z2042,Z2042⟩,⟨Z2750,Z6548,Z2750,Z2750⟩⟩,⟨⟨(R Z692 u16 16),Z4095,Z7494,(R Z692 u16 16)⟩,⟨(R Z1460 u84 84),Z5133,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2240,Z5960,Z2240,Z2240⟩,⟨Z2942,(R (R Z6786 u16 16) u80 80),Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3023 u60 60),Z6815,(R u65 Z21 65)⟩,⟨(R Z771 u80 80),Z4151,Z7525,(R Z771 u80 80)⟩,⟨(R u93 Z1495 93),Z5178,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2272,Z6006,Z2272,Z2272⟩⟩,⟨⟨(R u72 Z185 72),Z3415,Z7082,(R u72 Z185 72)⟩,⟨(R u93 Z1076 93),Z4470,Z7654,(R u93 Z1076 93)⟩,⟨Z1736,Z5439,Z1736,Z1736⟩,⟨(R u45 Z2398 45),Z6250,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3632,Z7307,(R u65 Z434 65)⟩,⟨(R u20 Z1206 20),(R Z4692 u127 127),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u45 Z1879 45),Z5593,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2576 49),Z6428,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z562,Z3841,(R (R (R Z7426 u16 16) u80 80) u104 104),Z562⟩,⟨Z1374,(R Z5028 u127 127),Z1374,Z1374⟩,⟨Z2152,Z5733,Z2152,Z2152⟩,⟨Z2805,(R Z6608 u104 104),Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3094 124),Z6834,(R u1 Z38 1)⟩,⟨(R u20 Z896 20),Z4211,Z7555,(R u20 Z896 20)⟩,⟨(R u93 Z1527 93),Z5229,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2297 45),Z6052,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u72 Z275 72),Z3462,(R (R Z7189 u16 16) u80 80),(R u72 Z275 72)⟩,⟨Z1122,Z4526,Z7691,Z1122⟩,⟨(R Z1788 u39 39),(R Z5472 u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R Z6309 u16 16) u80 80),(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z492,Z3674,Z7328,Z492⟩,⟨(R u29 Z1260 29),Z4917,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1940,(R Z5624 u127 127),Z1940,Z1940⟩,⟨(R u113 Z2615 113),(R Z6464 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3875,(R (R Z7448 u16 16) u80 80),(R Z588 u16 16)⟩,⟨Z1407,Z5063,Z1407,Z1407⟩,⟨Z2183,(R Z5773 u127 127),Z2183,Z2183⟩,⟨(R u64 Z2845 64),Z6734,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 (R u62 Z3267 62) 64),(R Z6860 u104 104),(R u65 Z71 65)⟩,⟨(R Z983 u84 84),Z4327,Z7584,(R Z983 u84 84)⟩,⟨(R u29 Z1568 29),Z5261,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2320 109),Z6102,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z314,Z3533,Z7213,Z314⟩,⟨Z1147,Z4571,Z7724,Z1147⟩,⟨Z1824,Z5517,Z1824,Z1824⟩,⟨(R u113 Z2512 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z510,Z3722,(R Z7362 u104 104),Z510⟩,⟨Z1317,Z4973,Z1317,Z1317⟩,⟨(R u103 Z2015 103),Z5659,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2682 49),Z6508,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z614 u80 80),Z4070,(R (R Z7472 u16 16) u80 80),(R Z614 u80 80)⟩,⟨(R u20 Z1430 20),Z5106,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2217,Z5839,Z2217,Z2217⟩,⟨Z2879,Z6770,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3328,(R (R Z6944 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u20 Z1001 20),Z4404,Z7624,(R u20 Z1001 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5294,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6184,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u103 Z344 103),Z3577,(R Z7257 u104 104),(R u103 Z344 103)⟩,⟨Z1181,(R Z4619 u127 127),(R Z7770 u104 104),Z1181⟩,⟨Z1847,Z5552,Z1847,Z1847⟩,⟨(R u49 Z2529 49),Z6382,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z543,Z3765,(R (R Z7405 u16 16) u80 80),Z543⟩,⟨Z1350,Z4998,Z1350,Z1350⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5697 u127 127),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2763,Z6558,Z2763,Z2763⟩⟩,⟨⟨Z696,Z4103,Z7501,Z696⟩,⟨(R u29 Z1473 29),Z5141,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2244,(R (R Z5972 u16 16) u80 80),Z2244,Z2244⟩,⟨(R u62 Z2964 62),(R (R Z6791 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3033 124),(R Z6821 u104 104),(R u65 Z25 65)⟩,⟨Z776,Z4167,Z7529,Z776⟩,⟨(R u93 Z1499 93),(R Z5186 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2277,Z6016,Z2277,Z2277⟩⟩,⟨⟨(R u65 Z221 65),Z3430,Z7086,(R u65 Z221 65)⟩,⟨Z1091,Z4490,(R Z7663 u104 104),Z1091⟩,⟨Z1752,(R Z5453 u127 127),Z1752,Z1752⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6266,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z455,Z3639,Z7313,Z455⟩,⟨Z1229,Z4696,Z1229,Z1229⟩,⟨(R u109 Z1906 109),Z5601,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),Z6434,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z567,Z3847,(R (R Z7432 u16 16) u80 80),Z567⟩,⟨Z1383,(R Z5041 u127 127),Z1383,Z1383⟩,⟨Z2159,Z5739,Z2159,Z2159⟩,⟨Z2817,Z6630,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u124 Z3101 124) u128 128),Z6841,(R u1 Z42 1)⟩,⟨Z929,Z4219,Z7568,Z929⟩,⟨(R u93 Z1532 93),Z5240,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2302 45),Z6064,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z282,Z3467,(R (R Z7193 u16 16) u80 80),Z282⟩,⟨Z1132,Z4533,(R Z7697 u104 104),Z1132⟩,⟨(R u103 Z1798 103),(R Z5480 u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2496 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z498,Z3690,Z7338,Z498⟩,⟨(R u93 Z1281 93),Z4932,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1949,(R Z5637 u127 127),Z1949,Z1949⟩,⟨Z2628,Z6472,Z2628,Z2628⟩⟩,⟨⟨Z593,Z3879,(R (R Z7454 u16 16) u80 80),Z593⟩,⟨Z1411,(R Z5072 u127 127),Z1411,Z1411⟩,⟨Z2187,Z5779,Z2187,Z2187⟩,⟨Z2850,Z6750,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 (R u62 Z3278 62) 64),Z6869,(R u1 Z92 1)⟩,⟨Z988,Z4345,Z7591,Z988⟩,⟨(R u93 Z1582 93),(R Z5267 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2324 109),Z6124,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3540,Z7228,(R (R Z325 u8 8) u39 39)⟩,⟨Z1152,(R Z4587 u127 127),Z7736,Z1152⟩,⟨Z1828,Z5527,Z1828,Z1828⟩,⟨(R u113 Z2516 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z516,Z3730,Z7380,Z516⟩,⟨Z1327,Z4979,Z1327,Z1327⟩,⟨(R u103 Z2022 103),Z5667,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2714 113),Z6526,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z618,Z4078,(R (R Z7477 u16 16) u80 80),Z618⟩,⟨(R u124 Z1443 124),Z5116,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2224,(R Z5849 u127 127),Z2224,Z2224⟩,⟨(R (R Z2891 u104 104) u128 128),Z6774,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,Z6953,(R u65 Z130 65)⟩,⟨(R u20 Z1005 20),Z4426,Z7636,(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5303,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2357 109),Z6194,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z382 72),Z3589,(R (R Z7293 u16 16) u80 80),(R u72 Z382 72)⟩,⟨Z1192,Z4652,Z7777,Z1192⟩,⟨Z1854,(R Z5558 u127 127),Z1854,Z1854⟩,⟨(R u113 Z2549 113),Z6404,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z547,Z3773,(R (R Z7409 u16 16) u80 80),Z547⟩,⟨Z1355,Z5005,Z1355,Z1355⟩,⟨Z2083,Z5708,Z2083,Z2083⟩,⟨Z2773,(R Z6570 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R Z719 u80 80),(R Z4118 u127 127),Z7509,(R Z719 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5150,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2251,Z5982,Z2251,Z2251⟩,⟨(R u124 Z2976 124),Z6797,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3051 u127 127),Z6825,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4186 u127 127),Z7537,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1503 29),Z5216,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2281,Z6024,Z2281,Z2281⟩⟩,⟨⟨Z244,Z3437,Z7096,Z244⟩,⟨Z1111,Z4496,Z7671,Z1111⟩,⟨Z1759,Z5458,Z1759,Z1759⟩,⟨(R u64 Z2441 64),Z6286,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z472,Z3645,Z7318,Z472⟩,⟨Z1236,(R Z4718 u127 127),Z1236,Z1236⟩,⟨Z1925,(R Z5607 u127 127),Z1925,Z1925⟩,⟨(R u49 Z2591 49),Z6444,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z574,Z3855,(R (R Z7437 u16 16) u80 80),Z574⟩,⟨Z1388,Z5047,Z1388,Z1388⟩,⟨Z2164,(R Z5749 u127 127),Z2164,Z2164⟩,⟨(R u103 Z2829 103),Z6644,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 (R u93 Z3150 93) 109),(R Z6848 u104 104),(R u65 Z63 65)⟩,⟨(R Z933 u84 84),Z4235,Z7572,(R Z933 u84 84)⟩,⟨(R u29 Z1554 29),Z5248,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6076,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u72 Z287 72),Z3506,(R (R Z7197 u16 16) u80 80),(R u72 Z287 72)⟩,⟨Z1138,Z4538,(R Z7705 u104 104),Z1138⟩,⟨(R u103 Z1809 103),(R Z5493 u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2502 49),(R (R Z6321 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z502,Z3708,Z7343,Z502⟩,⟨(R u93 Z1293 93),Z4957,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,Z5643,Z1969,Z1969⟩,⟨Z2660,Z6480,Z2660,Z2660⟩⟩,⟨⟨Z600,Z3883,(R (R Z7459 u16 16) u80 80),Z600⟩,⟨(R u20 Z1415 20),Z5093,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2198,(R Z5801 u127 127),Z2198,Z2198⟩,⟨(R u64 Z2855 64),Z6755,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3318,Z6878,(R u1 Z102 1)⟩,⟨(R u20 Z993 20),Z4354,(R Z7606 u104 104),(R u20 Z993 20)⟩,⟨(R Z1604 u127 127),Z5273,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2329,Z6146,Z2329,Z2329⟩⟩,⟨⟨(R u72 Z331 72),Z3564,Z7239,(R u72 Z331 72)⟩,⟨Z1161,Z4596,(R Z7743 u104 104),Z1161⟩,⟨Z1832,Z5533,Z1832,Z1832⟩,⟨(R u113 Z2521 113),Z6356,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z524,Z3737,Z7386,Z524⟩,⟨Z1333,Z4986,Z1333,Z1333⟩,⟨(R (R u103 Z2027 103) u104 104),Z5675,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u62 Z2742 62),(R Z6540 u104 104),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4083,(R (R Z7486 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1451,Z5123,Z1451,Z1451⟩,⟨Z2236,(R Z5865 u127 127),Z2236,Z2236⟩,⟨(R u113 Z2921 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3359,Z6971,(R u20 Z161 20)⟩,⟨(R u20 Z1009 20),Z4442,Z7641,(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5425,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2364 109),Z6210,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3595,(R (R Z7297 u16 16) u80 80),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1197,(R Z4670 u127 127),(R Z7798 u104 104),Z1197⟩,⟨Z1864,Z5572,Z1864,Z1864⟩,⟨(R u113 Z2553 113),Z6412,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z554,Z3799,(R (R Z7416 u16 16) u80 80),Z554⟩,⟨Z1359,(R Z5011 u127 127),Z1359,Z1359⟩,⟨(R u109 Z2116 109),Z5713,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2782 u126 126),Z6578,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z724,Z4123,Z7515,Z724⟩,⟨(R u93 Z1487 93),(R Z5156 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2260,Z5990,Z2260,Z2260⟩,⟨(R u124 Z2988 124),Z6803,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38844 ok38844)
