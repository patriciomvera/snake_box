import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s39738 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 1130533259848810532) (lf 57349)) (node (lf 6715398561535624495238) (lf 1144024269602144328) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 1144000075715805212) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1080963977804906542) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140924421) (lf 12080930832) (lf 936838891573641224) (lf 1140924421)) (node (lf 61026184060967) (lf 954849988058529808) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 918821193724297246) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662171752) (lf 116560312827982) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9346855575561) (lf 107215269904414) (lf 9002803822876323872788) (lf 9346855575561)) (node (lf 100617327796375) (lf 116561118134288) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728667) (lf 139650191917182) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 117660629778510) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1286173) (lf 95663954616366) (lf 1108015264664830060) (lf 1286173)) (node (lf 1614019) (lf 8855211860285916020764) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 105565331488812) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 1130500272620437512) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 1130531061630828592) (lf 7158066364012550996100)) (node (lf 1044931881915957412) (lf 8322138179) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12249124496039062568972) (lf 819749700784979998) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130307900154029) (lf 9371864819434403758126) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 8322048016) (lf 9002650696090946486284) (lf 13624254603)) (node (lf 131403384938639) (lf 11275304976) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443482325) (lf 1080950779504492574) (lf 16443482325) (lf 16443482325)) (node (lf 132507057856689) (lf 12080611424) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1220629) (lf 1144021518340046878) (lf 7305703376888051138596) (lf 1220629)) (node (lf 516139) (lf 8322138128) (lf 516139) (lf 516139)) (node (lf 14832803997) (lf 1144024267790205000) (lf 14832803997) (lf 14832803997)) (node (lf 114852565098911132447113276) (lf 1144024264971616328) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14966579351) (lf 12080382019) (lf 14966579351) (lf 14966579351)) (node (lf 7822338331541218279556) (lf 105565197139996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 1144019870012129324) (lf 15369543845) (lf 15369543845)) (node (lf 3227943) (lf 138002669076492) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 1130533262130511942) (lf 13221568645)) (node (lf 59926672416805) (lf 139648916504672) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629901) (lf 783713203023888414) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574767) (lf 1080959575597514798) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81000834017453136196747268) (lf 105564056289308) (lf 936857583540027404) (lf 81000834017453136196747268)) (node (lf 1369155862660481040) (lf 105564793585680) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 12618104422856248573974) (lf 94569275293740) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880243) (lf 112162400632908) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087519248516) (lf 13087604860) (lf 1098992669428711462) (lf 954862087519248516)) (node (lf 9224227824150015983770) (lf 139646433460240) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 117659019247702) (lf 17114587295) (lf 17114587295)) (node (lf 17047617728) (lf 1080980466318344270) (lf 17047617728) (lf 17047617728))) (node (node (lf 1351717) (lf 13087719548) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 100066028126236) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 954857685445673004) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 1071941932995690510) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 1108015261108060268) (lf 2617434119)) (node (lf 97318390243469) (lf 918820090991050768) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644899552838074382) (lf 918834390145531934) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090799) (lf 12886376526) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 43431850270727) (lf 107212853706780) (lf 8781442890692871716878) (lf 43431850270727)) (node (lf 16308936883) (lf 117659824472080) (lf 16308936883) (lf 16308936883)) (node (lf 1753288) (lf 12080971854) (lf 1753288) (lf 1753288)) (node (lf 8523800663) (lf 131953610063968) (lf 8523800663) (lf 8523800663))) (node (node (lf 963870386419851410) (lf 1080971124496269356) (lf 1062963874422947908) (lf 963870386419851410)) (node (lf 17114341567) (lf 918826693429919772) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 7895990184446622285868) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 1144030862041382996) (lf 3227913) (lf 3227913))) (node (node (lf 8412526037914533249156) (lf 13087801440) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 85770229104668) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 900818893198131246) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391821) (lf 1130511268676403222) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1130500274633703462) (lf 1204357)) (node (lf 8486322024707295297670) (lf 112161125564492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 100066833711134) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478797) (lf 105564793847854) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 110512261111941) (lf 13087801360) (lf 936845488643506184) (lf 110512261111941)) (node (lf 91276186993368266130636814) (lf 86869740339216) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 46734814781461) (lf 86867861684254) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792527921200) (lf 12080611406) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10035244958226898321416) (lf 918841536971112478) (lf 9076861015148939018260) (lf 10035244958226898321416)) (node (lf 135802505322663) (lf 139650862661648) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 116561118822484) (lf 1810525) (lf 1810525)) (node (lf 958569) (lf 963886881375436884) (lf 958569) (lf 958569))) (node (node (lf 10478164998020038606860) (lf 1144021519413788718) (lf 9076897092324469669996) (lf 10478164998020038606860)) (node (lf 1613893) (lf 819750800162406428) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 954863188104085548) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 1130512367248523272) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3228009) (lf 1130538758212337712) (lf 2483101701)) (node (lf 1044931881915941000) (lf 1080980471888609364) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130306155323595) (lf 7895981169550786134046) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 1080959575597367342) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7453250302387237781643) (lf 92369916755996) (lf 936831195260567564) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 100067101212688) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443416725) (lf 9372026940224896368670) (lf 16443416725) (lf 16443416725)) (node (lf 16175145169) (lf 139650057355388) (lf 16175145169) (lf 16175145169))) (node (node (lf 5704491029) (lf 12080971939) (lf 1044949473765949476) (lf 5704491029)) (node (lf 1548467) (lf 1080980466318344208) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 1080976072030158924) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544902398014) (lf 1144026463994495052) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1294492) (lf 139650057658494) (lf 1294492) (lf 1294492)) (node (lf 1630279) (lf 954862087518715932) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 7896125292435443646508) (lf 7986815079) (lf 7986815079)) (node (lf 3391789) (lf 1130537656284774412) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3506545) (lf 138004280246376) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 131954482577520) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 100067639017502) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076637231) (lf 9372026949020989390894) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 95118293049477) (lf 918841536836894748) (lf 1098992667683880972) (lf 95118293049477)) (node (lf 106114751783081) (lf 954858784151683088) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038151) (lf 105564794585134) (lf 14967038151) (lf 14967038151)) (node (lf 8389566579) (lf 116560447045710) (lf 8389566579) (lf 8389566579))) (node (node (lf 2080563207) (lf 878297596391964716) (lf 936856486444302384) (lf 2080563207)) (node (lf 12953559221) (lf 819742004069253148) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818524) (lf 131952670539872) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227907) (lf 117656066375758) (lf 3227907) (lf 3227907))) (node (node (lf 1315106069256880132) (lf 109964048269379) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1646665) (lf 1144019868938387484) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 963864884700430380) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 1130494775867523092) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 1130538762775740532) (lf 10134560903)) (node (lf 103915460010125) (lf 85768349646864) (lf 103915460010125) (lf 103915460010125)) (node (lf 16107839688) (lf 100066162114590) (lf 16107839688) (lf 16107839688)) (node (lf 140203773452463) (lf 131954281709680) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 43432789794827) (lf 92369580482590) (lf 1062963870799069198) (lf 43432789794827)) (node (lf 8929043885775664726162) (lf 139650057355280) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761931) (lf 131953476305008) (lf 761931) (lf 761931)) (node (lf 140204310421719) (lf 1144046258962284656) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1543675913) (lf 1144021519279570988) (lf 9076861041537218084932) (lf 1543675913)) (node (lf 12819226783) (lf 92369446502428) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 9371729710346070769708) (lf 1892547) (lf 1892547)) (node (lf 3522827) (lf 1144031961553010774) (lf 3522827) (lf 3522827))) (node (node (lf 1324114368627269666) (lf 13087801468) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 13490512009) (lf 8855392004271011168284) (lf 13490512009) (lf 13490512009)) (node (lf 1080992019110461640) (lf 963869287981432878) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408207) (lf 1130533258909286422) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1130531060959739942) (lf 1204359)) (node (lf 97318121824393) (lf 112163273277516) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 954855490583167006) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 105564794224686) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900812293645844612) (lf 5235040272) (lf 1044949471886901256) (lf 900812293645844612)) (node (lf 91277957943850287122137102) (lf 12080971792) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544200348022960848916) (lf 7896161313535881281566) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16175194345) (lf 1080980470881976404) (lf 16175194345) (lf 16175194345))) (node (node (lf 1225005488064790536) (lf 86867861594142) (lf 7305703369191469744150) (lf 1225005488064790536)) (node (lf 1107989974220161174) (lf 954875276826345488) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321693) (lf 139650863005822) (lf 6510321693) (lf 6510321693)) (node (lf 1040507) (lf 117660629860438) (lf 1040507) (lf 1040507))) (node (node (lf 14832345229) (lf 112162266964044) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115941660810297348) (lf 783712102304301084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 100067101868076) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 1130534357481406472) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 138002669535300) (lf 4630618117)) (node (lf 11611234443) (lf 117654187327555) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 9371720695450234617886) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994218401956012) (lf 954858784957300782) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 42333143932939) (lf 783715955829489692) (lf 936839991353720844) (lf 42333143932939)) (node (lf 26941189365777) (lf 954857684640038928) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761367) (lf 105564660367404) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 116561118937172) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 99516339626117) (lf 109964250382408) (lf 1107999868549251108) (lf 99516339626117)) (node (lf 1564843) (lf 1080981565829988368) (lf 1564843) (lf 1564843)) (node (lf 6376054863) (lf 11275075662) (lf 6376054863) (lf 6376054863)) (node (lf 17114718431) (lf 963882478765523020) (lf 17114718431) (lf 17114718431))) (node (node (lf 303139) (lf 109964250497096) (lf 303139) (lf 303139)) (node (lf 47834057990151) (lf 98966516498460) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927751) (lf 9371864818334892130348) (lf 7449927751) (lf 7449927751)) (node (lf 3408175) (lf 792718756098211854) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3449251) (lf 138005219770486) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 139651063988348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 43435743043599) (lf 98966650339358) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438094895) (lf 12215287886) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 774704907278172292) (lf 963856087936163868) (lf 6493929531958414721038) (lf 774704907278172292)) (node (lf 132503030833321) (lf 95665833492496) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430036119) (lf 963865989043896366) (lf 14430036119) (lf 14430036119)) (node (lf 134706483601589) (lf 139650191573070) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118208171532435) (lf 105564660326444) (lf 1062963873080770608) (lf 118208171532435)) (node (lf 12685058205) (lf 8855148809891132719132) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 139649252049020) (lf 843877) (lf 843877)) (node (lf 3416479) (lf 131949717749838) (lf 3416479) (lf 3416479))) (node (node (lf 125905692598437) (lf 12885540931) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259970569) (lf 7896125283639350624284) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1080958476085887020) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 138002669142036) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 89620666875920) (lf 6124958618387998687240) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 92369580179472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7718215763) (lf 918839887703670814) (lf 7718215763) (lf 7718215763)) (node (lf 1144046262788374702) (lf 109963243159624) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 81605370723237347941498886) (lf 98966649987102) (lf 9003056021156922195982) (lf 81605370723237347941498886)) (node (lf 103915996881045) (lf 12214452240) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608356753915930) (lf 109963377967176) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310323383) (lf 112163071574092) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 153933104447496) (lf 107214598946862) (lf 1098992671576195142) (lf 153933104447496)) (node (lf 12953559217) (lf 6420241642551826022428) (lf 12953559217) (lf 12953559217)) (node (lf 1925283) (lf 918833291573428268) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 1144046255204171888) (lf 3375377) (lf 3375377))) (node (node (lf 100617059377319) (lf 918844288233209928) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012101) (lf 8855401011470265925660) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110232232) (lf 1144013273076580398) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3342675) (lf 1130500274499485732) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1130538757541249062) (lf 1335435)) (node (lf 128104984289445) (lf 117653516173379) (lf 128104984289445) (lf 128104984289445)) (node (lf 59929625468997) (lf 92369580949534) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824881924623630630956) (lf 7896125293534955274286) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1006739467) (lf 6442999824) (lf 1107999866670202888) (lf 1006739467)) (node (lf 96218744414351) (lf 11274928144) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416787) (lf 9371900839435329765406) (lf 16443416787) (lf 16443416787)) (node (lf 16175194289) (lf 1080981570393604182) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161191059) (lf 89620801880094) (lf 936856484699471894) (lf 14161191059)) (node (lf 516157) (lf 1144026463994478608) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 963880282695057480) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 12885917792) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960965571011592206) (lf 116560313475156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 8855220867485170778140) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 954868685662224428) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 1130493675819008012) (lf 3309861) (lf 3309861)))) (node (node (node (lf 78582687194285503361908741) (lf 3244399) (lf 1130537660042870852) (lf 78582687194285503361908741)) (node (lf 8633859947400709554314) (lf 131954482479200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301325) (lf 7527055295275178770462) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826572574827) (lf 963865984212058158) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 42334217707533) (lf 98966516031516) (lf 8560081960708442816524) (lf 42334217707533)) (node (lf 1369121227842879504) (lf 94566321848336) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 65426780905495) (lf 954857690277511212) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 12886392956) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733704834072708) (lf 116561320149076) (lf 936856485773213734) (lf 810733704834072708)) (node (lf 2056371) (lf 8322285584) (lf 2056371) (lf 2056371)) (node (lf 6375989279) (lf 116559507619924) (lf 6375989279) (lf 6375989279)) (node (lf 2081008) (lf 1080976069077368908) (lf 2081008) (lf 2081008))) (node (node (lf 1351843) (lf 117660831891542) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 954863187030343708) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1080958476085739564) (lf 6912794663) (lf 6912794663)) (node (lf 3211569) (lf 114358738968590) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 1130538761970434152) (lf 4764803079)) (node (lf 95119232770189) (lf 783712100156669968) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920488879339946054) (lf 1080962877219536926) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 110621361578709332567638062) (lf 12215287932) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 918828892453707908) (lf 1080953531236483100) (lf 7305703364793423233038) (lf 918828892453707908)) (node (lf 1466419) (lf 109963242962960) (lf 1466419) (lf 1466419)) (node (lf 14430150857) (lf 12215287976) (lf 14430150857) (lf 14430150857)) (node (lf 134706416484532) (lf 117659958771798) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 118209782210711) (lf 918841537910636588) (lf 9003074054247129382960) (lf 118209782210711)) (node (lf 8523341855) (lf 783718704608559132) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 7379481350381815316524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 1080980466318442580) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 117660629778499) (lf 125906229502117) (lf 125906229502117)) (node (lf 1477237857281671176) (lf 9371864809538799108124) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 13282160193960349040712) (lf 9372026947921477763116) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3342663) (lf 1130538756333289492) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 11275624464) (lf 6124994647185017716744) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 100066161573904) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430150867) (lf 918821190637289502) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 112162266415180) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86871016292486) (lf 100066161877022) (lf 936831195797438484) (lf 86871016292486)) (node (lf 1098981675319574676) (lf 12214829072) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810587) (lf 117659959361622) (lf 1810587) (lf 1810587)) (node (lf 1144050111280365750) (lf 1080976073640771660) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1286299) (lf 963865983540641827) (lf 1071984268622545000) (lf 1286299)) (node (lf 565315) (lf 774704903049543708) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 98967590010924) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 1130484879457419272) (lf 3424537) (lf 3424537))) (node (node (lf 127005875314855) (lf 109964249792584) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399305) (lf 85770229252124) (lf 14027399305) (lf 14027399305)) (node (lf 16040960235) (lf 100067235708974) (lf 16040960235) (lf 16040960235)) (node (lf 3359063) (lf 114360216412196) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 1130534359360454692) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 112163272900684) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5302231115) (lf 774711505488019486) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 100067236085806) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 4899086345) (lf 13087703056) (lf 7305658325498614562824) (lf 4899086345)) (node (lf 34637904994319) (lf 963857187447488528) (lf 34637904994319) (lf 34637904994319)) (node (lf 8929188018558074372242) (lf 9371864810638310735902) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577312605488510992432) (lf 117659824472142) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 26939175854093) (lf 900806791725080606) (lf 936856484565254164) (lf 26939175854093)) (node (lf 135801968418983) (lf 117660629778448) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056395) (lf 109964049055816) (lf 2056395) (lf 2056395)) (node (lf 7986913385) (lf 12885688398) (lf 7986913385) (lf 7986913385))) (node (node (lf 10478020865789331144716) (lf 107214061436974) (lf 1108016364176457838) (lf 10478020865789331144716)) (node (lf 1630403) (lf 774704906136551452) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 900819992575541292) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 882780298318929928) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3342691) (lf 1130533260654116912) (lf 1089541)) (node (lf 8560081976655523119240) (lf 13087244366) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12249124504285601153036) (lf 7527046288075924013086) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057823949) (lf 954858784151945262) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476787339) (lf 13087244304) (lf 936830095748923404) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 139649252048912) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832803989) (lf 86869740879902) (lf 14832803989) (lf 14832803989)) (node (lf 16175177937) (lf 139650057355360) (lf 16175177937) (lf 16175177937))) (node (node (lf 1946329107) (lf 94569275613228) (lf 936845490522554404) (lf 1946329107)) (node (lf 516123) (lf 139646433083408) (lf 516123) (lf 516123)) (node (lf 14832738461) (lf 112161460961356) (lf 14832738461) (lf 14832738461)) (node (lf 2089087) (lf 963882476215320652) (lf 2089087) (lf 2089087))) (node (node (lf 14966579343) (lf 13087703136) (lf 14966579343) (lf 14966579343)) (node (lf 8412634141899923931268) (lf 900818891990171676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 900814491796176940) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309863) (lf 1130531059214909452) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3408241) (lf 1130534361642156102) (lf 10000375941)) (node (lf 59926672416781) (lf 139651063988320) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132676) (lf 8855220868584682405918) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856700463) (lf 95665833902126) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95118293049483) (lf 105563585798172) (lf 1044949472155336716) (lf 95118293049483)) (node (lf 97318524526761) (lf 900815587817930768) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134471) (lf 1144008874627416108) (lf 14430134471) (lf 14430134471)) (node (lf 16309182643) (lf 1080976072969683020) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 139649252048931) (lf 1107999868683468838) (lf 1237015)) (node (lf 4094009373) (lf 756691609286066204) (lf 4094009373) (lf 4094009373)) (node (lf 139652943757470) (lf 1080981569588297814) (lf 139652943757470) (lf 139652943757470)) (node (lf 1966272) (lf 116556554731598) (lf 1966272) (lf 1966272))) (node (node (lf 1315075282931302404) (lf 139650191876222) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1035937878814244998) (lf 1144014371380248604) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 8855392013067104190508) (lf 16577847527) (lf 16577847527)) (node (lf 3391803) (lf 1130534357884059662) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764917767) (lf 3539325) (lf 1108015258960576620) (lf 4764917767)) (node (lf 130304007577765) (lf 85767141687312) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178579145) (lf 100066161967134) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058031) (lf 116561118920788) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 25840603766799) (lf 1144000075715338268) (lf 9002803819577788989454) (lf 25840603766799)) (node (lf 12282388627) (lf 12080381968) (lf 12282388627) (lf 12282388627)) (node (lf 1736904) (lf 116560313516116) (lf 1736904) (lf 1736904)) (node (lf 7986798679) (lf 12214829152) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870385950048390) (lf 94568939749420) (lf 1071971073677705284) (lf 963870385950048390)) (node (lf 12819292335) (lf 92369446354972) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 783720899605282860) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 1080981565830070358) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113556504708) (lf 131954281570416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035271) (lf 1144000075715428380) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388457) (lf 918833291707645998) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457357) (lf 1130512368188047382) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1130511269750145062) (lf 1335429)) (node (lf 97318121824421) (lf 112163273048140) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758980235) (lf 900812295054622750) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478765) (lf 954868685796442158) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 92368171745412) (lf 109964249595920) (lf 8560081958509419560968) (lf 92368171745412)) (node (lf 91277957943850287122169894) (lf 1144001175226662928) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132995510293) (lf 1080950779504345118) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107241) (lf 139650057355342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224988445433233416) (lf 107212987547678) (lf 936838892513165334) (lf 1224988445433233416)) (node (lf 135801968320663) (lf 109957605818384) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 117660630450262) (lf 6510321749) (lf 6510321749)) (node (lf 206716105818216) (lf 116561118232660) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10537312397) (lf 12886376611) (lf 10537312397) (lf 10537312397)) (node (lf 97926681115943860034904130) (lf 864786796436111388) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564517) (lf 963870387358842924) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 138002669043720) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 891820483057057819) (lf 4630585349)) (node (lf 1400875) (lf 116556554731587) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 774706003769131038) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218402152652) (lf 95665833754670) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1155085) (lf 107213659275292) (lf 8707538819708075819020) (lf 1155085)) (node (lf 8781505959783715618958) (lf 105564659351568) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330671253) (lf 1144001175227432990) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175145137) (lf 109964049170504) (lf 16175145137) (lf 16175145137))) (node (node (lf 99516339626131) (lf 12886278307) (lf 1062963872275464228) (lf 99516339626131)) (node (lf 1548459) (lf 116556554731536) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 112161461338188) (lf 6510338127) (lf 6510338127)) (node (lf 14093884496544365527102) (lf 8855392030659290234956) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12886196380) (lf 12886392995) (lf 12886196380) (lf 12886196380)) (node (lf 47834058006599) (lf 963869286773473308) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 918828888426643500) (lf 7047274567) (lf 7047274567)) (node (lf 3457325) (lf 1130485979371716622) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 138004548681836) (lf 13221666949)) (node (lf 90673421184014633310388236) (lf 1144046255204073507) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854107422429315212) (lf 105565197156382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291535) (lf 1144009971320455214) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112710479093893) (lf 85767142006812) (lf 9076842996352382992396) (lf 112710479093893)) (node (lf 132503030849705) (lf 963865983540641808) (lf 132503030849705) (lf 132503030849705)) (node (lf 16577716439) (lf 900815594260594734) (lf 16577716439) (lf 16577716439)) (node (lf 68727329415253) (lf 12214599758) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5838725143) (lf 98967590559788) (lf 936857585955946544) (lf 5838725143)) (node (lf 12953559213) (lf 711654508266242076) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818524) (lf 11275305056) (lf 193520556818524) (lf 193520556818524)) (node (lf 3293443) (lf 1144031961552699470) (lf 3293443) (lf 3293443))) (node (node (lf 10773348923200854310916) (lf 112163071557699) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259987013) (lf 9371846795140289593372) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 8855401020266358947884) (lf 16577781927) (lf 16577781927)) (node (lf 3195205) (lf 1130500273425743892) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 3473791) (lf 6124949611188743929864) (lf 11208302727)) (node (lf 130304812884133) (lf 1080949679992307728) (lf 130304812884133) (lf 130304812884133)) (node (lf 131955422757064) (lf 1080963976731164702) (lf 131955422757064) (lf 131955422757064)) (node (lf 1144046262788374758) (lf 12886376572) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 43432789794823) (lf 774706001822973982) (lf 1071971070053826574) (lf 43432789794823)) (node (lf 99517816152213) (lf 12886392848) (lf 99517816152213) (lf 99517816152213)) (node (lf 778323) (lf 12080971900) (lf 778323) (lf 778323)) (node (lf 140204310421687) (lf 139650191573116) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 188437) (lf 98967723819043) (lf 1044949476047650886) (lf 188437)) (node (lf 17114325167) (lf 1080956280015552540) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 100067639132204) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 131949717749856) (lf 3195149) (lf 3195149))) (node (node (lf 10847144907794593103878) (lf 139650862964862) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595147913) (lf 954848891231698972) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461608) (lf 98967724228654) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457359) (lf 1130534358420930582) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1130533259983028262) (lf 1335431)) (node (lf 128104984289447) (lf 1144026468625399884) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710789) (lf 963862689837924382) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 1144019870146347054) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 109962438189190) (lf 13086867472) (lf 1062963870396416008) (lf 109962438189190)) (node (lf 91277957943849737030778894) (lf 12215189520) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308438262509879316) (lf 954849988864278558) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192074449) (lf 116560313155668) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570207763) (lf 107212987695134) (lf 936845489583030294) (lf 5570207763)) (node (lf 1107986125593821334) (lf 112156629106704) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820749) (lf 918844286421270600) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 1080981571198910550) (lf 2089211) (lf 2089211))) (node (node (lf 8117414155484147122316) (lf 112163273736268) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115943859833552900) (lf 7822203199355556839452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 1144014372453990444) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 1130537656016338952) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 1130531062973005892) (lf 2483200005)) (node (lf 15772000427) (lf 117656066375747) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323589) (lf 810743601041883166) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 8855392014166615818286) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15944059559941) (lf 878297595318222876) (lf 8707610877302113878028) (lf 15944059559941)) (node (lf 62125695688749) (lf 963864884028997648) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426781003847) (lf 900814494748966956) (lf 65426781003847) (lf 65426781003847)) (node (lf 1990771) (lf 117660630564950) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670533) (lf 112161460944931) (lf 9076861023945032040484) (lf 117108525670533)) (node (lf 2056383) (lf 117656066375696) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 131952670539854) (lf 8523604055) (lf 8523604055)) (node (lf 140204310388959) (lf 9371909871923351961676) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 319523) (lf 112162400469027) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 1144013271868620828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 954857684640317484) (lf 7449927719) (lf 7449927719)) (node (lf 3457327) (lf 1130500273023090702) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1130533264412213352) (lf 1006706695)) (node (lf 97318390292645) (lf 711654505045000208) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028197556239) (lf 954862087652933662) (lf 61028197556239) (lf 61028197556239)) (node (lf 110621361578709332567834702) (lf 117659959459926) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 918820095354028164) (lf 89620667432988) (lf 936831195394785294) (lf 918820095354028164)) (node (lf 132504104607917) (lf 1144009971319816208) (lf 132504104607917) (lf 132504104607917)) (node (lf 16577650839) (lf 95668786692142) (lf 16577650839) (lf 16577650839)) (node (lf 134705544077493) (lf 116560447144020) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782145171) (lf 107215270019116) (lf 1071971072335527984) (lf 118209782145171)) (node (lf 12684992669) (lf 711654511353249820) (lf 12684992669) (lf 12684992669)) (node (lf 827459) (lf 810743601981407276) (lf 827459) (lf 827459)) (node (lf 3424517) (lf 1144046255204073550) (lf 3424517) (lf 3424517))) (node (node (lf 99517145063557) (lf 13087801422) (lf 99517145063557) (lf 99517145063557)) (node (lf 1477237857281687620) (lf 918820092333621276) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7584161895) (lf 94566322274348) (lf 7584161895) (lf 7584161895)) (node (lf 3162439) (lf 1130531059751780372) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 107212852920336) (lf 6493893499862860808200) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 774706000279355408) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7718232147) (lf 105563720253470) (lf 7718232147) (lf 7718232147)) (node (lf 1144046262788341934) (lf 109963243389000) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 96217938911371) (lf 98966986539038) (lf 9003074035555431710734) (lf 96217938911371)) (node (lf 134702322458773) (lf 117659958689808) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 112162401222732) (lf 1810643) (lf 1810643)) (node (lf 140204310192311) (lf 954875284074168396) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 237595) (lf 105564794544174) (lf 1107999870830952518) (lf 237595)) (node (lf 1581245) (lf 810742501396021276) (lf 1581245) (lf 1581245)) (node (lf 1990851) (lf 98967589863468) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 137999849668635) (lf 3408145) (lf 3408145))) (node (node (lf 96218610196615) (lf 109956397858883) (lf 96218610196615) (lf 96218610196615)) (node (lf 13490495625) (lf 963856090486456348) (lf 13490495625) (lf 13490495625)) (node (lf 1080992018976014504) (lf 105565331505198) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3375445) (lf 1130511269615927332) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 1130511270421233712) (lf 1597579)) (node (lf 128104447385737) (lf 6443089987) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 1144006674933071902) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 918829987938271278) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 80396297311661228071944203) (lf 13087014928) (lf 9076861008551869251592) (lf 80396297311661228071944203)) (node (lf 131403384971431) (lf 116559507521552) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916693) (lf 8855401012569777553438) (lf 14295916693) (lf 14295916693)) (node (lf 132507191877809) (lf 117659824783446) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 86869740642334) (lf 1062963871335940118) (lf 12013723795)) (node (lf 499755) (lf 117653516173328) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 109962437853256) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347516) (lf 139650862661728) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551960982613777399830) (lf 116561320247380) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377215173) (lf 783712105391308828) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 963875884916981804) (lf 15906676901) (lf 15906676901)) (node (lf 3326245) (lf 1130494775330652172) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 1130538759554515012) (lf 9463472261)) (node (lf 1417261) (lf 10939760736) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 783713201815928862) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574823) (lf 8855401021365870575662) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 42333143932933) (lf 107214464581660) (lf 8707655913298387664908) (lf 42333143932933)) (node (lf 1369155862660497452) (lf 1144008871808172048) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12618104422856248672326) (lf 963864889532268588) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662547) (lf 1144024268729729096) (lf 16443662547) (lf 16443662547))) (node (node (lf 954848892909928580) (lf 11275624544) (lf 936857585284857894) (lf 954848892909928580)) (node (lf 1400987) (lf 139646433230864) (lf 1400987) (lf 1400987)) (node (lf 8523603999) (lf 1080980470076670036) (lf 8523603999) (lf 8523603999)) (node (lf 17047617728) (lf 9372026965513663807564) (lf 17047617728) (lf 17047617728))) (node (node (lf 1368227) (lf 12215148640) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 963870386285101084) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 94566322126892) (lf 16040927463) (lf 16040927463)) (node (lf 3244337) (lf 138002669092878) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1130534364192292972) (lf 1543626759)) (node (lf 130303739125925) (lf 98966515712016) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322848423038629232654) (lf 98966650716190) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 110621361578709332299202606) (lf 139650192015486) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1171471) (lf 1080971123422527516) (lf 936845489046159374) (lf 1171471)) (node (lf 1378164161560985618) (lf 112162266251280) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 14363033800) (lf 12886376616) (lf 14363033800) (lf 14363033800)) (node (lf 134705476960436) (lf 1080981570527821910) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 118209782145159) (lf 107213927071788) (lf 9076861030542101807152) (lf 118209782145159)) (node (lf 12953575607) (lf 98967322066972) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 7527055302971760164908) (lf 1892581) (lf 1892581)) (node (lf 3383707) (lf 116556554829908) (lf 3383707) (lf 3383707))) (node (node (lf 125906229436549) (lf 117660831973462) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614661) (lf 963856087936253980) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 1144008871808827436) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457353) (lf 1130494776001740822) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7305658333200028598407) (lf 107213926793232) (lf 6493929528659879837704) (lf 7305658333200028598407)) (node (lf 1433647) (lf 105563719712784) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 7822338308443889827870) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946225) (lf 1080976072835465292) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 95667109314694) (lf 107214598815774) (lf 936838892378947604) (lf 95667109314694)) (node (lf 1098977826827436180) (lf 139650191573008) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056415) (lf 12215189600) (lf 2056415) (lf 2056415)) (node (lf 1144050111280234678) (lf 112163071950924) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1302683) (lf 963877534318641198) (lf 1108013065641574504) (lf 1302683)) (node (lf 581699) (lf 7822194192156302082076) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1080962878159061036) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 1130485978969063432) (lf 3375389) (lf 3375389))) (node (node (lf 127004935774343) (lf 1080973874818842696) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035209) (lf 1144000075715575836) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 954863188238303278) (lf 15906726091) (lf 15906726091)) (node (lf 3408215) (lf 114360216150052) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 1106053) (lf 3440987) (lf 1130537657895387172) (lf 1106053)) (node (lf 8486285992611741450374) (lf 954875284275494988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302214667) (lf 783718704742776862) (lf 5302214667) (lf 5302214667)) (node (lf 1941613) (lf 1144014372588208174) (lf 1941613) (lf 1941613))) (node (node (lf 9740205138888510980100) (lf 12886237200) (lf 936839991085285384) (lf 9740205138888510980100)) (node (lf 61026184060943) (lf 86867861291024) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 954849988058923038) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171696) (lf 12080382030) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 26939175854089) (lf 900827138461597726) (lf 1062963871201722388) (lf 26939175854089)) (node (lf 135801968418967) (lf 12885688336) (lf 135801968418967) (lf 135801968418967)) (node (lf 1663131) (lf 112163072311372) (lf 1663131) (lf 1663131)) (node (lf 974965) (lf 12885917774) (lf 974965) (lf 974965))) (node (node (lf 10478164980977407000588) (lf 95668451377198) (lf 9076861061328427384936) (lf 10478164980977407000588)) (node (lf 1663171) (lf 9371720694350722990108) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 918834391085056044) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 1130511267736879112) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3178857) (lf 1130534360165761072) (lf 872488965)) (node (lf 1044928033423917192) (lf 139651063988302) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124504285601103884) (lf 774706002561171486) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057823917) (lf 963865983540903982) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624270987) (lf 139651063988240) (lf 8707529812508821061644) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 783720896249823248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443416773) (lf 1144001175227203614) (lf 16443416773) (lf 16443416773)) (node (lf 16175177905) (lf 131953475944560) (lf 16175177905) (lf 16175177905))) (node (node (lf 5704425491) (lf 107213927809068) (lf 936856485638996004) (lf 5704425491)) (node (lf 1007679) (lf 963886874261880848) (lf 1007679) (lf 1007679)) (node (lf 121510263619740) (lf 954875282463555660) (lf 121510263619740) (lf 121510263619740)) (node (lf 14093884496544902529118) (lf 1080976068271784012) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140077751713934) (lf 12080930940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 918833290499686428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 9371846803936382615596) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 1130533258238197772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 1130537660177088582) (lf 11074117765)) (node (lf 59926403915789) (lf 131949717749795) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 783713204902936606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324303) (lf 1144009971320225838) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112710479093899) (lf 107215269888028) (lf 1062963870664851468) (lf 112710479093899)) (node (lf 106114751783085) (lf 918829986595848208) (lf 106114751783085) (lf 106114751783085)) (node (lf 16577650899) (lf 98967724818478) (lf 16577650899) (lf 16577650899)) (node (lf 9224480056519836713138) (lf 112162400862284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080563219) (lf 139649252352126) (lf 9076843010646034153510) (lf 2080563219)) (node (lf 8389107757) (lf 6346391615862070296604) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818524) (lf 117659019477078) (lf 193520556818524) (lf 193520556818524)) (node (lf 3162371) (lf 1144030862041055310) (lf 3162371) (lf 3162371))) (node (node (lf 1315106069726666786) (lf 139651064447102) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 8486466154191170060422) (lf 918839887569453084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 954857687324721196) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 1130485979774369812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 1130538762238869612) (lf 4765048839)) (node (lf 103915728511117) (lf 954848888546885648) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027423944) (lf 954863187164561438) (lf 14027423944) (lf 14027423944)) (node (lf 140203907735727) (lf 117660630548566) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 43432789811215) (lf 1144021518205829148) (lf 9076590795872761413646) (lf 43432789811215)) (node (lf 16308953267) (lf 131953475846160) (lf 16308953267) (lf 16308953267)) (node (lf 778333) (lf 117659825143894) (lf 778333) (lf 778333)) (node (lf 69826975260759) (lf 139650191573088) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 963870386419851398) (lf 107213927448620) (lf 1098992671441977412) (lf 963870386419851398)) (node (lf 12819292319) (lf 954855490448949276) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 8855220876281263800364) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 1080981566635507798) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 12886237308) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 7896161312436369653788) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108474212521) (lf 98967724081198) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490125) (lf 138002669158422) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1130512369261789222) (lf 1597573)) (node (lf 92919941079177) (lf 1080976073842098252) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772246155) (lf 918826693564137502) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930661) (lf 963875885051199534) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 109960357789828) (lf 112163272884240) (lf 936856483759947784) (lf 109960357789828)) (node (lf 91277957880799342247591950) (lf 94569274638352) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 64327135043605) (lf 86869740732446) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194349) (lf 963886880570130516) (lf 16175194349) (lf 16175194349))) (node (node (lf 1225005488064806924) (lf 954849988058832926) (lf 7305658333195195957270) (lf 1225005488064806924)) (node (lf 855784546461073558) (lf 109959484866576) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321741) (lf 12886278240) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 116561118462036) (lf 2056315) (lf 2056315))) (node (node (lf 14832345237) (lf 12886376515) (lf 14832345237) (lf 14832345237)) (node (lf 97926090784102505085681668) (lf 7379481341585722294300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 100067101638700) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 1130531058946473992) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1130512371275055172) (lf 1409392645)) (node (lf 3154485291) (lf 116561319788628) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 8855211861385427648542) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218402152620) (lf 1144009971320078382) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 15944059559947) (lf 774708756574732316) (lf 936838891842076684) (lf 15944059559947)) (node (lf 8781505959233624260750) (lf 918828887084204048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 98967590600748) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506789224625) (lf 112163072426060) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117108525670547) (lf 13087801512) (lf 1071971071530221604) (lf 117108525670547)) (node (lf 2056381) (lf 1144030862041055248) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 1144026466813460556) (lf 8523620447) (lf 8523620447)) (node (lf 17114783983) (lf 954875279510765644) (lf 17114783983) (lf 17114783983))) (node (node (lf 1573022) (lf 12886392899) (lf 1573022) (lf 1573022)) (node (lf 43435608825863) (lf 98966516269084) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274535) (lf 8855355984270085161004) (lf 7047274535) (lf 7047274535)) (node (lf 3506477) (lf 1130493675953225742) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221798021) (lf 3309943) (lf 138004682899566) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 139648916504700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 900818892124389406) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438291503) (lf 12886393012) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112711552835717) (lf 107212853329948) (lf 9076861010750892507148) (lf 112711552835717)) (node (lf 132504104607919) (lf 95663954444304) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038103) (lf 95668786544686) (lf 14967038103) (lf 14967038103)) (node (lf 8389566565) (lf 131953610063950) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838659591) (lf 107214464712748) (lf 8707755012281399296048) (lf 5838659591)) (node (lf 12953559197) (lf 7822131141761518780444) (lf 12953559197) (lf 12953559197)) (node (lf 23623114846) (lf 139649252048992) (lf 23623114846) (lf 23623114846)) (node (lf 3326211) (lf 8322285646) (lf 3326211) (lf 3326211))) (node (node (lf 99517413531813) (lf 112163273834572) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 918820091125661724) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 963864886579478572) (lf 15503777959) (lf 15503777959)) (node (lf 3227973) (lf 1130511268542185492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 7305541231908302716936) (lf 13355786375)) (node (lf 130303739076749) (lf 85770228695056) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 100066162343966) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 139650863104126) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 43433863667727) (lf 878296495940796446) (lf 1098992667818098702) (lf 43433863667727)) (node (lf 134702322573477) (lf 109963377180688) (lf 134702322573477) (lf 134702322573477)) (node (lf 778315) (lf 139650057699454) (lf 778315) (lf 778315)) (node (lf 135805995245751) (lf 963880284305670216) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 188425) (lf 98967724777518) (lf 1062963874557165638) (lf 188425)) (node (lf 17114325151) (lf 92369446731804) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 105565197271084) (lf 1990891) (lf 1990891)) (node (lf 3162383) (lf 1144046255204073568) (lf 3162383) (lf 3162383))) (node (node (lf 1324114368157466630) (lf 139650862661699) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14027399365) (lf 9371900838335818137628) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 1080962878293278766) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162451) (lf 1130537656955863062) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1130534359494672422) (lf 1597575)) (node (lf 128104447402121) (lf 116553870327875) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 92369580720158) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792429613) (lf 900815588220796974) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 109962438189188) (lf 116561319460880) (lf 1071971069651173384) (lf 109962438189188)) (node (lf 97318524477583) (lf 12886278160) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262509764628) (lf 8855392005370522796062) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507192074417) (lf 1144030865665278036) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10134659219) (lf 1080950779504255006) (lf 8707655918795945803798) (lf 10134659219)) (node (lf 1107989974220062870) (lf 1080976068271767568) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389369941) (lf 109962437705800) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 117660630089814) (lf 2056435) (lf 2056435))) (node (node (lf 1302559) (lf 12080234531) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 7895990175650529263644) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 918839888643194924) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 1130538755527983112) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3162479) (lf 1130533261996294212) (lf 4630683653)) (node (lf 11745452171) (lf 117660831416406) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 819750800296624158) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994217999302828) (lf 954858786836348974) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 24740957921293) (lf 98966515769372) (lf 7305703363693911605260) (lf 24740957921293)) (node (lf 62125695688721) (lf 94564442800144) (lf 62125695688721) (lf 62125695688721)) (node (lf 47834326425623) (lf 918828893258481708) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913395) (lf 12886392928) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136348821) (lf 112163273637964) (lf 7231916401692590342182) (lf 117110136348821)) (node (lf 1466539) (lf 1144031961552699408) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 11275305038) (lf 6376054815) (lf 6376054815)) (node (lf 9408965512754617893054) (lf 1080976068271931468) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 352291) (lf 112162401181772) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 918834390011314204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 963864884029276204) (lf 7986798663) (lf 7986798663)) (node (lf 3506479) (lf 1130511268139532302) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1130534363923857512) (lf 1543577607)) (node (lf 97318390292621) (lf 92369445945360) (lf 97318390292621) (lf 97318390292621)) (node (lf 61029271330887) (lf 963869286907691038) (lf 61029271330887) (lf 61029271330887)) (node (lf 110621361578709332567834670) (lf 12215287904) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 918828891447050372) (lf 85768349966364) (lf 936838891976294414) (lf 918828891447050372)) (node (lf 132504104607913) (lf 12215287824) (lf 132504104607913) (lf 132504104607913)) (node (lf 135804116066455) (lf 95668786921518) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706416615636) (lf 1080980471016194132) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 100615985488007) (lf 900827139401121836) (lf 1098992670099800112) (lf 100615985488007)) (node (lf 4228243487) (lf 9371657643955939688476) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 819750801236148268) (lf 827427) (lf 827427)) (node (lf 3449251) (lf 139646433460302) (lf 3449251) (lf 3449251))) (node (node (lf 125906229469349) (lf 116561118134339) (lf 125906229469349) (lf 125906229469349)) (node (lf 1477220814650114056) (lf 8855355975473992138780) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584161893) (lf 1144008871808598060) (lf 7584161893) (lf 7584161893)) (node (lf 3211591) (lf 1130533258775068692) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 86865915133968) (lf 936826796945555464) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 783713199668314128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151123) (lf 900806792127774750) (lf 5839151123) (lf 5839151123)) (node (lf 1144045712696983726) (lf 1144024268595511368) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96217938911367) (lf 98966650249246) (lf 9076861011850404134926) (lf 96217938911367)) (node (lf 846776247694688404) (lf 12214599696) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810635) (lf 12215189582) (lf 1810635) (lf 1810635)) (node (lf 135805189939383) (lf 963882483328925772) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 253979) (lf 900827139535339566) (lf 9076861042636729712710) (lf 253979)) (node (lf 1581233) (lf 819749700650762268) (lf 1581233) (lf 1581233)) (node (lf 1990819) (lf 954862088592457772) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 138005084799003) (lf 3457297) (lf 3457297))) (node (node (lf 127005338443943) (lf 109964249645128) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595131529) (lf 9371909845535072895004) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 900819992709759022) (lf 1925227) (lf 1925227)) (node (lf 3391829) (lf 1130512369127571492) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335443) (lf 3228003) (lf 1130512369932877872) (lf 1335443)) (node (lf 128104984289417) (lf 131954482479182) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249124504285601153092) (lf 6420241643651337650206) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507057873101) (lf 8855355985369596788782) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9597722763) (lf 131954482479120) (lf 936826797213990924) (lf 9597722763)) (node (lf 131403384971407) (lf 117659019165712) (lf 131403384971407) (lf 131403384971407)) (node (lf 117112149942421) (lf 963857189998084126) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175177961) (lf 1144031965176905814) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161207443) (lf 107212987924510) (lf 9076861016248450646038) (lf 14161207443)) (node (lf 499739) (lf 6443089936) (lf 499739) (lf 499739)) (node (lf 8389369885) (lf 1080973873006903368) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675216444) (lf 1144046259633373296) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960982613777399822) (lf 117659825102934) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377247941) (lf 9371729701549977747484) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 105564659777580) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 1130500272888872972) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 138002669551686) (lf 10000343173)) (node (lf 59926672416811) (lf 8322285635) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793800333) (lf 7822203200455068467230) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856897071) (lf 963865986091106350) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 42334217805837) (lf 100066027659292) (lf 9002803818478277361676) (lf 42334217805837)) (node (lf 11216124826914795126800) (lf 98967723819024) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12617996332616565440534) (lf 94569275064364) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443662515) (lf 112162400485452) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087519248530) (lf 13087604832) (lf 1062963872409681958) (lf 954862087519248530)) (node (lf 2056363) (lf 131949717749776) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 116559507849300) (lf 17114587351) (lf 17114587351)) (node (lf 2080960) (lf 1144026463994871884) (lf 2080960) (lf 2080960))) (node (node (lf 1400995) (lf 13087719520) (lf 1400995) (lf 1400995)) (node (lf 127008023044231) (lf 100066027896860) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 1144008871808450604) (lf 16577798375) (lf 16577798375)) (node (lf 3309873) (lf 1130531059349127182) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617368583) (lf 3441021) (lf 1130537662727225452) (lf 2617368583)) (node (lf 130303739125901) (lf 100066027339792) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879339945998) (lf 1144013272002838558) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110621361574202983892762670) (lf 109964049154120) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 17043571204107) (lf 89620667662364) (lf 8560081961807954444302) (lf 17043571204107)) (node (lf 12282405043) (lf 12080234512) (lf 12282405043) (lf 12282405043)) (node (lf 1753300) (lf 109963243749448) (lf 1753300) (lf 1753300)) (node (lf 2023543) (lf 117659959001174) (lf 2023543) (lf 2023543))) (node (node (lf 819742003734659206) (lf 954870334929666092) (lf 936857587298123844) (lf 819742003734659206)) (node (lf 12953575599) (lf 100066833694748) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 783720898397323308) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 1144030862041153620) (lf 3178761) (lf 3178761))) (node (node (lf 6641602578041397330052) (lf 12886237280) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 85768350056476) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404841) (lf 100067639148590) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162443) (lf 1130500273559961622) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 107214061027344) (lf 7305586267904576503816) (lf 1122313)) (node (lf 34637904994343) (lf 918821190502694928) (lf 34637904994343) (lf 34637904994343)) (node (lf 14295916691) (lf 918821191845249054) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913457) (lf 112162266644556) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95668115988618) (lf 105564056305694) (lf 936845489448812564) (lf 95668115988618)) (node (lf 9002857884217955877012) (lf 109964048269328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 131953610522736) (lf 1728715) (lf 1728715)) (node (lf 1112522164304265398) (lf 1144026468424073292) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269907) (lf 95663954444323) (lf 1071986467645800556) (lf 1269907)) (node (lf 614467) (lf 7895981168451274506268) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 98967590240300) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 1130493675550572552) (lf 3391773) (lf 3391773))) (node (node (lf 100617059360903) (lf 109959484866627) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638012041) (lf 1080949680798302236) (lf 15638012041) (lf 15638012041)) (node (lf 15906726059) (lf 963870387493060654) (lf 15906726059) (lf 15906726059)) (node (lf 3424599) (lf 138002669273124) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1138821) (lf 3473755) (lf 1130538757407031332) (lf 1138821)) (node (lf 8486322021408760414342) (lf 963882483530252364) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291179273090748661770) (lf 98967322083358) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930667) (lf 918839888777412654) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 110512261111943) (lf 12885450768) (lf 7305703361494888349704) (lf 110512261111943)) (node (lf 61026049777679) (lf 1080950779503951888) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158341) (lf 963857187447881758) (lf 64327135158341) (lf 64327135158341)) (node (lf 1657386792662138928) (lf 131953475846222) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 26939175837705) (lf 918821190502998046) (lf 9003056024455457079316) (lf 26939175837705)) (node (lf 105015642742935) (lf 12885917712) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956932425629850) (lf 12886278222) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 974953) (lf 139650862661710) (lf 974953) (lf 974953))) (node (node (lf 10478164998020038606868) (lf 107214061666350) (lf 9076870070726705397868) (lf 10478164998020038606868)) (node (lf 1728707) (lf 810743600907665436) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 100067101491244) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 891787497707888648) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1130537658700693552) (lf 1409359877)) (node (lf 1044931881915957384) (lf 116561319559252) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912724082885) (lf 7822194193255813709854) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 95663954706478) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624500363) (lf 711654507528044572) (lf 6493929530858903093260) (lf 13624500363)) (node (lf 8781442908838841073806) (lf 98967589584912) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295802005) (lf 1080950780309930014) (lf 14295802005) (lf 14295802005)) (node (lf 132507057660081) (lf 1144046258828066928) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1946329093) (lf 95668787241006) (lf 936857585150640164) (lf 1946329093)) (node (lf 94905178124558540946620442) (lf 116554675683344) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 112161461108812) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529086) (lf 112158508171340) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12953313437) (lf 13087703164) (lf 12953313437) (lf 12953313437)) (node (lf 8412670172895966150788) (lf 98966516121628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 918828887218683948) (lf 7449944167) (lf 7449944167)) (node (lf 3375405) (lf 1130534357749841932) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 1130538759688732742) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 131952335093872) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707800064226900869260) (lf 9371729702649489375262) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324271) (lf 1080959576402952238) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552835723) (lf 900827138327379996) (lf 1071971069919608844) (lf 112711552835723)) (node (lf 132503030849709) (lf 95662746484752) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134423) (lf 100067236446254) (lf 14430134423) (lf 14430134423)) (node (lf 2007157) (lf 1144026467752984652) (lf 2007157) (lf 2007157))) (node (node (lf 5838659603) (lf 139651064332414) (lf 9076861025044543668262) (lf 5838659603)) (node (lf 8389107741) (lf 810734804814512156) (lf 8389107741) (lf 8389107741)) (node (lf 193520556818524) (lf 1144031964371599446) (lf 193520556818524) (lf 193520556818524)) (node (lf 3187075) (lf 1080981565829988430) (lf 3187075) (lf 3187075))) (node (node (lf 10773348923200854310916) (lf 109964049014856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035945575395639430) (lf 105563585888284) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 9371900847131911159852) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 1130493676355878932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 1130538762373087342) (lf 9597689991)) (node (lf 130304007577741) (lf 963856087935844368) (lf 130304007577741) (lf 130304007577741)) (node (lf 16107839692) (lf 963870386419318814) (lf 16107839692) (lf 16107839692)) (node (lf 140203773485231) (lf 12886376544) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 43433863553039) (lf 92369916772382) (lf 936857583674245134) (lf 43433863553039)) (node (lf 16308920467) (lf 12080611344) (lf 16308920467) (lf 16308920467)) (node (lf 761939) (lf 12080971872) (lf 761939) (lf 761939)) (node (lf 13798732086116386390102) (lf 131953610162288) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7896026205551422750854) (lf 1144008871808172067) (lf 1107999870696734788) (lf 7896026205551422750854)) (node (lf 17114325175) (lf 963862689703706652) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 783720901484331052) (lf 1990887) (lf 1990887)) (node (lf 3391755) (lf 9372026971011221946454) (lf 3391755) (lf 3391755))) (node (node (lf 1324083581831888902) (lf 12885917763) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 15638012103) (lf 954848889352650780) (lf 15638012103) (lf 15638012103)) (node (lf 132506789159081) (lf 954862088726675502) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359055) (lf 1130531059885998102) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 138002669289510) (lf 1138823)) (node (lf 128104447402149) (lf 112158508154947) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053954476615417994) (lf 92369580572702) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930637) (lf 105564793995310) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 900812293645844612) (lf 5234778128) (lf 936857583271591944) (lf 900812293645844612)) (node (lf 91277957943850287122169870) (lf 95668786282512) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308438262509879364) (lf 1144001175227056158) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192107217) (lf 116560312926292) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1225005488064806920) (lf 963857187447791646) (lf 936839992024809494) (lf 1225005488064806920)) (node (lf 1107989974220161190) (lf 112155421147152) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389402717) (lf 12886278268) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 1144030866470584404) (lf 1024123) (lf 1024123))) (node (node (lf 12684861581) (lf 13087801524) (lf 12684861581) (lf 12684861581)) (node (lf 97926681079912863791333380) (lf 7527055294175667142684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1080963977670688812) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 1130533257969762312) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3178861) (lf 114362363895876) (lf 2483134469)) (node (lf 11745468587) (lf 1144030866671910996) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 774706005648179230) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855504637150434525356) (lf 7896161322331974303790) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 24740957888523) (lf 878296495806578716) (lf 9076536751577721241612) (lf 24740957888523)) (node (lf 1450033) (lf 94563234840592) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 100067102228524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16174948529) (lf 12886392910) (lf 16174948529) (lf 16174948529))) (node (node (lf 117110136283283) (lf 109962437656611) (lf 1098992669294493732) (lf 117110136283283)) (node (lf 1564851) (lf 117654187327504) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 116559507521614) (lf 6510338079) (lf 6510338079)) (node (lf 17114783967) (lf 9371900864724097204300) (lf 17114783967) (lf 17114783967))) (node (node (lf 1573020) (lf 13087801526) (lf 1573020) (lf 1573020)) (node (lf 56630687948871) (lf 1080962877085319196) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986864231) (lf 918828890305691692) (lf 7986864231) (lf 7986864231)) (node (lf 3359023) (lf 1130494775464869902) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 138005085552756) (lf 7231862348606289805445)) (node (lf 90673421238057828838834188) (lf 139646433460291) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028197556295) (lf 918833290633904158) (lf 61028197556295) (lf 61028197556295)) (node (lf 61029808201775) (lf 112162401321036) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 112711552966797) (lf 954870333855924252) (lf 936830095883141134) (lf 112711552966797)) (node (lf 106114751766697) (lf 1080959575597105168) (lf 106114751766697) (lf 106114751766697)) (node (lf 16577650887) (lf 954858789789138990) (lf 16577650887) (lf 16577650887)) (node (lf 8389566549) (lf 12214829134) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615985488019) (lf 107214598930476) (lf 1044949474571255856) (lf 100615985488019)) (node (lf 12685058221) (lf 711654509474201628) (lf 12685058221) (lf 12685058221)) (node (lf 23623114844) (lf 131952670638192) (lf 23623114844) (lf 23623114844)) (node (lf 3350935) (lf 139646433230926) (lf 3350935) (lf 3350935))) (node (node (lf 95119098552453) (lf 12886237262) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 7822338307344378200092) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 9371909854331165917228) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293509) (lf 1130512368053829652) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134610055) (lf 112163272884259) (lf 936825697433911304) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 1144000075715018768) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 1144014371514466334) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913796782) (lf 109963243012168) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81604190059559036492267526) (lf 878297595452440606) (lf 1107999867072856078) (lf 81604190059559036492267526)) (node (lf 134702322573461) (lf 112162400469008) (lf 134702322573461) (lf 134702322573461)) (node (lf 680011) (lf 12886393000) (lf 680011) (lf 680011)) (node (lf 140204310323415) (lf 109964048465992) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 172041) (lf 100067236405294) (lf 1071971073811923014) (lf 172041)) (node (lf 1581247) (lf 1144006674798854172) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 900818893063913516) (lf 1925315) (lf 1925315)) (node (lf 3244303) (lf 139646433460320) (lf 3244303) (lf 3244303))) (node (node (lf 10847144907794593103878) (lf 139651064529022) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107132035269) (lf 963856088607408156) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 98967724458030) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3277139) (lf 1130538756467507222) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1130537658029604902) (lf 1204363)) (node (lf 97318121808009) (lf 116561319460942) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551710733) (lf 1080956280149770270) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 918829986730311726) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1138699) (lf 117660831105040) (lf 1098992667415445512) (lf 1138699)) (node (lf 131403519221927) (lf 109962437656592) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916741) (lf 954849990743326750) (lf 14295916741) (lf 14295916741)) (node (lf 16175194321) (lf 117659824554070) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013707411) (lf 1080971123556745246) (lf 9002803823975835500566) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 112158508154896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 954873083440300104) (lf 6241820701) (lf 6241820701)) (node (lf 2056427) (lf 1144031965982212182) (lf 2056427) (lf 2056427))) (node (node (lf 10551816850382935736334) (lf 116560312827939) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125907840344261) (lf 783712103512260636) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 105564659630124) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 1130481581190922252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3211631) (lf 1130534361507938372) (lf 4630814725)) (node (lf 15772016811) (lf 131952334995552) (lf 15772016811) (lf 15772016811)) (node (lf 130306960662733) (lf 7379481342685233922078) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 9371900848231422787630) (lf 1957999) (lf 1957999))) (node (node (lf 42333143965709) (lf 98966986522652) (lf 936845488911941644) (lf 42333143965709)) (node (lf 62125695672337) (lf 1080958476085461008) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426781003799) (lf 94569274916908) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986896979) (lf 131954281726064) (lf 7986896979) (lf 7986896979))) (node (node (lf 117110136283269) (lf 11274928163) (lf 936845490656772134) (lf 117110136283269)) (node (lf 1466523) (lf 131948912312336) (lf 1466523) (lf 1466523)) (node (lf 8523604047) (lf 139649252048974) (lf 8523604047) (lf 8523604047)) (node (lf 17114734785) (lf 112158508318796) (lf 17114734785) (lf 17114734785))) (node (node (lf 417827) (lf 112163273752652) (lf 417827) (lf 417827)) (node (lf 98531217821735768159698950) (lf 100066027749404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798631) (lf 94564443078700) (lf 7986798631) (lf 7986798631)) (node (lf 3178801) (lf 1130512367651176462) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 1130537662458789992) (lf 2617319431)) (node (lf 130304007577771) (lf 774704900767711248) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028197523471) (lf 98966650486814) (lf 61028197523471) (lf 61028197523471)) (node (lf 110620845065368920025317422) (lf 131953610621040) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 918828892453707914) (lf 107212853477404) (lf 936839991487938574) (lf 918828892453707914)) (node (lf 1080969475564880044) (lf 12886376464) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076798001593970114710) (lf 1144009974139043886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134706416615604) (lf 1144030865799495764) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118208171532423) (lf 918828887084204067) (lf 1107999869354557488) (lf 118208171532423)) (node (lf 8523341871) (lf 774711505353801756) (lf 8523341871) (lf 8523341871)) (node (lf 876647) (lf 864786797509853228) (lf 876647) (lf 876647)) (node (lf 3482023) (lf 9371909876321398472788) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499013) (lf 116561320345684) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477237857281687560) (lf 918820094212669468) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7584161865) (lf 1080958476891324460) (lf 7584161865) (lf 7584161865)) (node (lf 3293511) (lf 1130537656821645332) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 107212987154448) (lf 936830095480487944) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 98966649946128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102158438002440724053245970) (lf 9371846796239801221150) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974385) (lf 963882482523619404) (lf 1974385) (lf 1974385))) (node (node (lf 783713206178758790) (lf 107214464598046) (lf 6493929535256949604372) (lf 783713206178758790)) (node (lf 1098981675319574692) (lf 131953610063888) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056413) (lf 116560447733844) (lf 2056413) (lf 2056413)) (node (lf 1144050111280365782) (lf 112163071721548) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 221195) (lf 107214061289518) (lf 1062977069367787624) (lf 221195)) (node (lf 1597507) (lf 7527046286976412385308) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 963869287847215148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 1130481580922486792) (lf 3522833) (lf 3522833))) (node (node (lf 100616656707719) (lf 954873085252239432) (lf 100616656707719) (lf 100616656707719)) (node (lf 15638077641) (lf 1080949679992864796) (lf 15638077641) (lf 15638077641)) (node (lf 7449976939) (lf 918834391219273774) (lf 7449976939) (lf 7449976939)) (node (lf 3424597) (lf 114360215437339) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597587) (lf 3260771) (lf 138002669371440) (lf 1597587)) (node (lf 792726454291169416) (lf 10939760718) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12249052438445024641036) (lf 810742501530239006) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507057873069) (lf 918829989817319470) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476770955) (lf 10939760656) (lf 8559928838321111941132) (lf 11476770955)) (node (lf 105015105872015) (lf 11275075600) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832804037) (lf 9371909846634584522782) (lf 14832804037) (lf 14832804037)) (node (lf 132507057856721) (lf 131953475846240) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7748434236364146507923) (lf 1144001175226966046) (lf 936839992964333604) (lf 7748434236364146507923)) (node (lf 1007677) (lf 131948912164880) (lf 1007677) (lf 1007677)) (node (lf 14832804045) (lf 109962438082632) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050138345532) (lf 139650862661756) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10671546511) (lf 12080930912) (lf 10671546511) (lf 10671546511)) (node (lf 117111747289221) (lf 100067639001116) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 105564660006956) (lf 16443547813) (lf 16443547813)) (node (lf 3211559) (lf 1130512367516958732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 1130531063107223622) (lf 11074084997)) (node (lf 26941055082509) (lf 13087244384) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 7895990176750040891422) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574799) (lf 9371909855430677545006) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81000833945388945089052676) (lf 107214598799388) (lf 936856484028383244) (lf 81000833945388945089052676)) (node (lf 1369155862660497424) (lf 100067235446800) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12618104422856248672278) (lf 1080958479844114476) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880275) (lf 963882482657837132) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087049461892) (lf 11275624572) (lf 1071971071664439334) (lf 954862087049461892)) (node (lf 2056347) (lf 1144046255204073488) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 1144030864859971668) (lf 14967038111) (lf 14967038111)) (node (lf 17047617728) (lf 963886874261880910) (lf 17047617728) (lf 17047617728))) (node (node (lf 1466531) (lf 12214829123) (lf 1466531) (lf 1466531)) (node (lf 1035945575462789314) (lf 1080963976596946972) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 7896161321232462676012) (lf 15638257863) (lf 15638257863)) (node (lf 3277107) (lf 1130533258372415502) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764852231) (lf 3473789) (lf 1108015258624950299) (lf 4764852231)) (node (lf 103915728511141) (lf 105563585478672) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920488879339913230) (lf 900819991636017182) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140203907735787) (lf 112163072409676) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 25839664226311) (lf 85770229014556) (lf 8707655914397899292686) (lf 25839664226311)) (node (lf 12148170899) (lf 116560312827920) (lf 12148170899) (lf 12148170899)) (node (lf 14363033800) (lf 112162267005004) (lf 14363033800) (lf 14363033800)) (node (lf 8523800691) (lf 1144031965311123542) (lf 8523800691) (lf 8523800691))) (node (node (lf 963857191810515078) (lf 107213927219244) (lf 1044949475913433156) (lf 963857191810515078)) (node (lf 12953575583) (lf 900812294920405020) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 7822203208151649861676) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 1080980467123880020) (lf 3211529) (lf 3211529))) (node (node (lf 8412490009117514285188) (lf 12885688387) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147973) (lf 1080949679992717340) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 105565197287470) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244363) (lf 882787998591647766) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1140924423) (lf 12079882256) (lf 936831194992132104) (lf 1140924423)) (node (lf 26941189316623) (lf 86866653331472) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 8855355976573503766558) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695729) (lf 1144026467618766924) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 95668115988614) (lf 105563720015902) (lf 8707655917696434176020) (lf 95668115988614)) (node (lf 1098981675319459988) (lf 112163071557648) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056403) (lf 12215189628) (lf 2056403) (lf 2056403)) (node (lf 1144050110474928310) (lf 116561118134350) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1269899) (lf 95668451147822) (lf 1099008065410072684) (lf 1269899)) (node (lf 680003) (lf 774704904257503260) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1144013272942362668) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 1130494775062216712) (lf 3440925) (lf 3440925))) (node (node (lf 127005875364007) (lf 109964250021960) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560226109437932765320) (lf 9372026939125384740892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 100067235856430) (lf 16040943819) (lf 16040943819)) (node (lf 3539287) (lf 1130531060825522212) (lf 3539287) (lf 3539287)))))))
set_option maxRecDepth 524288 in
private def p39738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c986c18b25714c2e014802521594c262da84b907694c1e4048762a60b01a404843158b9201b41e2431386260cbc18a530380764b1a93cc1b124f14c0636a82e10c694bd60d992f481df06cc13f81eb01de1e8497fc84b0edd4bf62b9856725f713441e252f9801200140ae52f7800a057a97ac5ad00c207b21dfc383077d4bce1fe8092a5e301cc1e142ff83a604dc17dc2ff06520bea8fac07923e94bbe26783bea5db39ac1a28d6c82cb00ec045800f01a905860b2801102c107760dc804503b91b6e07280e718091b6608a81388c6b1b6c2af86d88c6318d42ae8630a5d71c3c28c80b90f16185c12692e990be1eae42387aaa5cf1e743e981eb01ce4aba972c5a103c54b8e24e8506a5c30adc42152df813a034296ec6b90dad4b6e05c90c4a5b30d8c18652d7822a057a96ac0e70c8643aa8d6c28f0e2246b2969c7c510594b461778138838f06c40178245038d4b3e35c92bca59b045409f52cb826a0be2964c09d01ed4b1e04e80d48dff1c4c39e46fb8df6159c37f52c5a2a2454c33c914ea58706ec960c5cb041110961ae8424a57f03ec118809d04ed4af62e1872d0df14aee13882790462034a95cc09d01a54ade0bf817901a511ee23d86c4a56b027407c5295a52a453a959c1bd0462008294ec05925394ac60098576a55f16e4956c37b07654aae1bd806507694aa616e8340a54f012c09d52a58376171c2bb52a38ce61d72950cae70d9e2b7a3cac0850f2a21543af47bb90961eea94fc5d903d619cc412529b90a61eda948d2912536021294ec37b076602143e9929b90a61d72928c01124a14a6611782a2a52f21743fbc8510fed468e38791a2a52b45543819156a5270e041f9804107491afe2bb87150d7e141a948c1b30f3a07b2947c3f10bd14a362dd85ea839706c48f181ca8ea31d44427c80d0a911d563aa884ea517143c38c528986f20e3a943c8530fa54a160d881c68e371c3c38d528380d20232940c221045207cc046527f8b7617a293dc71524f549f6337822f068149ee35d8506a4f3160401981c8a4ef08bc05180f6a4eb045409d52738806143420f40d781ae001c06c52718a3e0e54222526f82ea0d54076819ca4db1c4437087248f170d1430b871e884b08bc16282a8884310842748424828314d40ba814b033204f625f91e50f15025609e80090281024e04a8005012549ae02583a0a4d317fc20743c780ee0f1a933c54b0e5649968cc880a8ef321443bc524f89a2493a1e3c38309aa17241e3526386d61cd2930c595041e17b2916c3832459497e25484dca4bb1a6c338525b899e0f1292cc1bb0b82084c1025257861648c292ac19f24a7057c928c01701f1493e1f084e0a49b0b941a0524b8a3e1122924c2dd061d49160cf924501ed491e025813ea48b005c0af51e782f2479a921c11502c549061ba81ac8e6b1c4c39a523f86e20d0291ec4790a0d20d642988349f833f0c7e08506a477168402683a28f9f20243e75239833e057491bc01701ed48d642a8794a467067c07e52318d721bf2917c5bf245148b626883e1078946ae08b83408f37067c8d5474f8e9e1e6a054c17f015148ae05280f8a3cf141c19681928f0f479c3c343c187060f02914c383078548761c1921ca44f073c0105211a4221e1a912c6370551488e22d92218eae1e323adc75b0f0d1c663878718a35703e400b815c8fd746ac3f5521f8e2608242e385cb0e6948762e683c2a437172c10352198376082290bc11b02b9485608a815ca42706040d747e78fce4846433880aa41f04cc0968020a41b1ba43778576a4170e0c1e35209a3d2152a903c3830b9a0f1a902c1bb0b9a08228f7c62723dd480e31b8684a4031cdc78c51ff88f212ba8fecf350e6e3bda8fdc8670fcd20c64258830a3f31ae436a51f790aa1f2a8fac5cd040d47ce418884b0f9947c640587f990ce1fe28f7c463088d47b63be880c8eaf1d5c3f547a990b61ea23adc75b23d7202c2a551e9a34220328f3c86710ad47963aa87fca3c71f3c4048798a3c30d2c8e151df8f96215441351dd82f605fc07c51db8bf218b2432c8650d09476611782a4a3af16f42f451d5845e18a40e882708be7164436b85670bd117c62f8855b0be5474e2b3856d0cd547462ad855d0cd5473e3ac8860a39b02ac30291c290cb21944338840a39746cc308885f0d0a21163ab8844a3670d0c8d951c98e2214dc31f8724a38f0c5c19a82aca38b06f40df8340a38708bc13a519d8e1e46723bec85b0ef947060e691bf869e09ba8dec385070e141a8ddc42b0a0d46e62378492a36f11bc25f51b58c2209328d9c51d0c221c7a8d8c2dd235f08bc1a7834090b305cc28e818690871c3c1a286110d0a2104421875b0ea21f9c42c871f232b13948ca519d8a3a1c7240cc59d074919ce429879c8ce319c42b2867281ff03948ce40fd81fa003c07f47478e8e20642ac51ada3521caa8d5c84710d546a643587b3908e1eca3d7c8670f5d469e08a8020a34b03140658020a3471a1438f88432343216c42c519d8e2246728cfc8670f0d467629c81750c7e0d64395819d233721b43c7c8150f1d46664338864a32f02ac13a519589d211728c9c34f04e11e0e2ac882510a620623acc7590f0546460b980b50312463e086877d10b61dca8c6d0c5216e19ec863518b8a56152a2a7c409088515362a784e50a99) (ReplayFast.packedGroup 6 0x115c95643eb8ada19ba06cd12901b242041f58afca4a700f40464afd95fa03648409129224e4bcc993910b042a087488f912324a64ca61fe808ca4a716e403281b3000e00ec856810321aa067c07b925304f64cda993c3fd011a4c6601e931782d643ea1f5c3830b7e0fac1e151f5837647d298ac34b04dd2bf606c908115fa44a21d2c38107494c2e01e808a95fb0ff4046803d15fa2bb297dc55d0cdd2bf656c8afd25370b741a482f4a4b700ec0455259a5361e722aac55f0ded0ae601d808c81b344a415c934f01b115462aa855103d910f61c08047262d036606c91268413115c32b40d981b205b40b7910b21f604541ef9335215a040410490d5223e067c21e815f09a644c21efc4a709520f7c892443d80ae4c3499c910b0f4a4ca421e483d8bee186a3b1c18b01a519760d981ec887f16fc1c183e725f50a560cf80f88413041c08091230412435206cc0d924b5082614a925881b3197410480230056009c9859357224a43ec891843f0316099c06c43098ad215ac0104209841244c402c83090ec510f60cf85b500b2494a184c65d0b1e082489885c1061210f232ec0812256082489880590cba1d8e88f930d221616d441e90ad020243540cf876324a70dec1da84b124a54c361bd876326114a4699387d6907b082489885b500b220f486a92e710a61f24948483da61a1d8e9a087d68cbb082489885b500b210f492c933304f64d343b1912d0fae17dc404883d0cba195c39186770aa70dd43a0443d837601647fe8ff92246041408390d5215a027498687d510aa1f2c94880230056009c89290fb0702154c010843d085a046428381a326294a461bd9290a61b0dec984910b0f7b067c95a42098f7a4c342de82090b1e0c2498c530da61a448a98bc43f07454c363de931726194d5e08390ad0056009c89290fb087e154a986d30d223d4c5e08290d502da442c18584d3262d4d1621e842d0a0d082610487bd8f7a449a986d34906f6015c083930d21594cee0cf92c88413082498cd11f02da05bc88590fb09a64c6496b90ad033e040486a5319a6920dec02b930da6721e7c42a87cb252305b40b7910b21f60454021818b269604ea947c48d225d125e1c0859307e2011c1d183a5087a10b424b850709961382104c20924b74d3c89347bd870616f41f3925a841306ec2de820926ae081a3b1d333269a44b42d892ac8aa7010c082930d21a908261099123020a041c86a820921590a7e0c5804301a508261099123225616f43b186c103763ff47fc855304120a6414f834106e6063c0d7476380b206ec2a9820926761be495e827b0fae1c8c89688090bee19ec2d8883d0ca9154e04e81f101f50ae689482b926890f7e2c4912e8613084c35085ea85734d3c15c430386060c241a042b98aa2449c02c9291224e4da402c9349010a1d8c40487a326b60f7c2bc935d07be15e49478213224601649a4808503761d8c40487bd0ebe21543e583df0af216248978553041209ec34e9319057244b411d91da8aa744c402c8553269202143b287c50fb24c248858551076a12c494e83df03e21a749af912d08ae43540b790fb26d7067c96b5369a24e01641ef85530aa24d2404287650ec61f1440487d90f460ed4258935b0af24da48978589251f449434e928ea6d31ae49ab86fc87bf44ac2c2912507024da42df83dea6d34da489352918b82447c9a49290a6d344ac2c291250b0644bc2a9855100b24d241f884a5010a1d943e287d9076a12c426f484d90aa206c2ac46e78b6a0dec98484b90fae1b9c404884ca6cf06ec10353658d5617c29b1c09d01f50956021818b013e09540685345a2524d3c9a253518366015c9a8536186f200ac1c8535f8bf219ba9acc68b0b7619ba9a2d12926b24d129a3c381268d4d669ac9126a6bb1a742f5535980b24d24042876310121e8c9ac935ba672447a9acc059269202143af88550f9617049a4837b0b1e1a74947912507220e3c242841126b244c4382912f26374c6c3155359a6ae05b40b7910b21f6134c921535786164caa9a2d129269e4d129aac23706810f7e1ef83c2a6a706cc9a8c5b703d94d3e2df838307ce0f0a9a2d12b22524d14893534da6660a54896845721a94d1e02593468ecf1d9c04d534580b24d2404287650f8a1f641bd9345226216d41da84b100b24d24042875f10aa1f2c1bd816f21f613749a5c485094e0e44892534580b24d2404287650f8a20fc9a2911f265617040dd830b09a6081c10486fb042609ec39191230e5a44b42fb867b0b6219529a4c0230056009c9a4534580b24d0e9a2910b268602140b4802300564d2687d9125094e0e042c9934787e20e929a2c5b9036601640f6879d10a61d74042816f004600ac98590fb224a062c2539274a6871d8c9a0c8090f464ce299fc69122594cf613f81eaa6770dec37e92bd096244b42d883b4a67306cc2dc81eca66f1f5c99381eaa66b062c0219274a6670a5c92c52e783664b9a998c2d10e850996132825506814cbe26984e0a65b01dc995c16d22154ca63e287d8a64f20243d153258b861cb495e856d0cd94c8e26684c70a0d4c869438824a63f0a040f5531d8c5a4c6e2b686d4a6330de415f82b90cf608ec895862d0c6215b420886d5090a0e3298bc19f02c14c568918105256a4352989c07924394c462ce84a5252520661c08818a61f)) (q (ReplayFast.packedGroup 6 0x3640348ffb00be4354999808a9ff73fdc89381ed00ca447c02f90d5092e03640348ffb0f3643ee0ac81f101f93fee24b8ff7224e07b402f90d524aa03627fbc49701b20fa49a642798cee19aa06cc49722163fdc035816b21f6494c885849707d20364031912684e709cc19582789fef442c88f806101b120b603692289037062c09c801701a11e961f4806d071f171491440d981b2125c0f692d3062b0fa41c184cf062907b624b80d9224e1e940f683c907964494988912f0e06206a0f6c7a50286036489385ab092e3fec7fb87090e0e44bc4169311224a448c88f81ed26720e3c87d5123a65603623d2d10b262e449c24b80d90f4a0f2c89293110e1244ba3d2d1270f4a07b488f47a58f4a448c24b803d225301ac9ab47a5a24e036489483c907961e92894c0d9224e16ac8949321105a036438487070bea44bc898912b09524c7a894d129224d10f62cc843ca6bb01a404551b186c646c2896c11526b920b624b80d90afa15fc897931122491e9689284a709c50f7e3e287a483db0f7c06c85ab06f61c24383912f226212a435c931f225607b43d287c50fb220b41da85d9096219e4245912ca25303642d5837b076a12c4894532b8e0e44c42e584d326554d961b481aca6bb0c2c0b1535b807a4a0a9abc21101150f7e24b80d90af215fc1ef533f80824a7e033808c8fa7022c3e5c00701f5122e2e1933e876706cc140867d253d0e3e01a837b0f3e1e9442a87c50f961f641c74391806a0dec413882510aa214c3e587d3071f0e3c1c883b50766122c244853108061ff627887fd097d486e0dd830b243549560349254a69f028c07d534d89a21382977c5c925dd4d2e03c9228a69320343fac85b0fe94d1e0c5934186ea06ba971c1190a0d12ae25592e2a67b06cc14381eaa66f0de41c841ed836616b40f6508183662bf41439336892f036424b910b267a42040b7912921f54cfe39686f6a67b134c969532d82020212995c30b26554b0603a81bb06164b02995c0d90e121bf435c912ea63f165c8fc52e783664c7a969c70722611ff63fe88511009499e2d68ff8a40f0284283512981b21c2492f912e9ffb15fc2d3867d0bb120fe08380848ea31d443fa48378bf21cb4335481ba65e44c23cec079240d1dbe2fc862a8d431d9496985d88beb19fc2ec449b8f4a15643e28822887f01dc21f43c38936141a104c38300ee13541e240ef8cae156441b88551035036607791290b7e03641e48383041201b41e14209a10203bc99680ef01b20f24917912883df14b493340efa24e03bc3ce908100d6447c2dc806721aa01a4885805106f644a499c87a50f8a1f640f785bb0b7a44b4898845709720eda0f7c0ef0f3a4204034910b03de448c89485f5224a081c98b41efa24e03bc3ce908100d6447c2dc81b300ce435402880d9079244a410e85f10cee1a54350912d22560a1c2fb81ef0ede08222fac0ef0f3a4204035911f00d2442c89385b900ce4354028837b225209fc99c87a50f8a1f6441f8ffd0bea44c425c83b708ae44b497380d9079244a4993c6910bd13ff606c83c9225217c42f7858f22563ff499f45f581de0144893879d210201ac88f93390f4a1f1441f806721aa09fc2dc91290bea163c2f1912b1ffa44b4949c72d23a13ff622b85f70cf6195a2fac0ef0f3a4204028912700d6447c99c87a50f8a20fc3cf88551036019c86a827f0b7206cc009801506f603641e491290bd217d435986b9225e16242ac86910d3a3ff22fac6770aee17d4104933e8edb214c3b64839909620e2947c2430b0a106c41e50ada4b20af2576c3c9011903be89380d9079244a4077879d210208749b247c1807a02423ced28f224d1dbe3d287c5107d081e2c987c081df081c88f85b900ca06cc1bd80d9079244a4891928f21024a4c9a085610ac6156c2ae85930b1e4494895933d21aa09fc99581eb0f3e1e743d0885510a6212c3e587b70ede4c9c8568aed21f6045401e8021012e03bc078819508ae485489691d10cde0d9c11a82a295db164c892857915da00d41c950ad883642b29a1c19f02bd4d06103928f2102447c89185b900ca06cc06c83c922524cf486a827f03d61e743d0885310961edc3b7932b264e17a42dd912d08ae03c404c90aca67b4a3c840929301b20f240469333800e0a52995c10321594c9e33b80d9079244a434e82bd2256090c856c2b921594c66020808ca5274a3c84080d90792494c98b910aa51f03641e483cd224a138c253816f21f5081e8949293040e44c494792e78b221c148975293a21644a406c83c902da420410a931901214a3e89485c101b20f242f7821521020f34892816f21f61f06253934689bf219c3e08326840f44a42e081bb01b20f24269830b040e085484083cd224a05bc26f84a721f5125e0b6908081b3036424b806d265a420224bc0d9092e44a21efc3df252644927fed12d0bee44aa7fcc1b326792bb62c98591251e449224bd127264e01ac88f85b900ce4354034910b06f601440028011001e3ff47fc83fd02d643ec049821d15da4c3497391232262214c08187c9215a125c0c591250276034c24283df08220e2a576c06b223e01a403390d5043a448c576827f15862b6416e92d8a64f42048938051265601d4037911f21aa16e49a4837b02de43ec9a1810125ce42b442993350f920f7c9a54afd8b62) (q (ReplayFast.packedGroup 6 0x4ebe2df93aea76316cc012810127614ef62c581c88c07102430153bb85ba0c429dbd3b723014ee61f19174a76f1ab41fb8468a7171e9484d938b079a011c8b453b582de44229d9c19f00de4ad29d8c2872547021495181eaa43b487488e53af87c644c29d6c16922394eae03c922ea75301d49c253a78f4a05b484d539f8b9a08129c5c7a521360f241e6938aa43b05a488447cb8f9602323d2c7a5230144a69bb879e8f4b1e9435487a507fa11a23d2d1850e1246249889169225245d41e587a4a25344a48a3806b23020fe490e47a5a252451c035918523021c248c4931122d21e941fc939f24a611942349109082219dc01a91dfa512477c2ec5129a30a46041fc870923124c448b4912900a201b4033917521ea0f2c42393a6a25346148c083f90e1246249889169273e44a48ad925322124de48ba83cb00ca0ecc9d3d18726fb1a5c2345379a6f246023d2d37d230a169c2d591870f4a45d29bed18107fa4df48a38215274b1aa42f8537d87fa16e49be402f805e08fc94253a3806a07229d0c0610cb94e7e2bf857d22d24c448c4539d80d6494a9cdc55b24514e6601f8090a72f0d3c8e15395a46a4e4e41385d8a7234da43c9538fa33a451a9c6c43523014e2e8c091690b26125a993c5bb264d4e2601f808ca70f00fc13951e38b1a4a148f19336a70b17042ca9383a6ce08140f091b103bd4e062d081e0842308440495129a30244a48a38211267f0fe404952e58b42077a93cc26103bd44a69c08093267e43d402e91292212087410b9185226616b493c92e50f254df68ba937b80da48ba894d12922ea01b41f49252a25300f489491472702494c0498069043a085c1899185226646742c0879f246a4dec1e5918122d2129c1d08435039200bc866537b86ea3aaa9b9c03f01154cfe0339383043a461499f9169270a4dcc1e5918122ea494c8849379a49e05ac88e5373a70a4cfc8b49383042e44cc10e918526e64334017858104224df49bc803d230219dc9bd5385a70602249be533f87e64cfa9c1c09327030fe48c0537da6fa46029bfc7d10e9e07229bec06726e14dee88492790f321f3c944841108d54de60178581228e16b48da882726ef48d40e45375802e04fa9b9d18100ce00ec9b8c3f901194dbe21a846a889b00dc0e44447888e13d4226536d8e5a216a9b4c67323394d5e31386b0a69b0a8499cc5c72431214e15088528787128c1e152578b96495a12ec25d0bfa4c22995c5490f7e2032990c2dd05e94c762e58204a62f08dc2bb530d8c024c2604f8238a5fb0d9c1a052f180d24b5a975c33525b14b96339865ca5a704bc08f52d18b124cda948c65d25220ed2957c4a70749499e93380f0a51f01042c983a2a4ff0b7417b526f8b7a17ba936c2df023d49ae10a926980d6023a933d2ff000520662568818a4c315040d25245881602a28e3c363238d48ee3a587a2a47346d42bf8035104e47dc99b521fa33e066a8eac05d24cd472e2d681eaa36b15fc2ec51b3a52246728c8c6b9091544b62cc83a2a1030d8c1874867a3a249fa42dd1d3091521561ef81ea90a7171c10243c58b9a0f12428c70f2395212e1a191909037010c40d43b38b5a0eca2fac57b0be9211e2d890808dcf018c373483b868a4baa411c06f2471208603792448f3701bc3cd481f8376487a40ec3452369125e1c08496902b01d489648138cf64a3a404c0571ff115460308550900f0194986480586f64c22401c11725a11e2e387878a900314cc936418782e6061a0cbc175032d06760ba819c8e431c3c39041c5836207120e1c1b1038507260d881c8831305cc0c4418382e6060a0c2c17303090e2e1bc838a871b0de41c6439386f20e4a0cdc175033506660ba819883cf06cc0f343b586f60ed20f5c1b303d507a60d981e88e4f1c4439347298e221ca2392c7110e491fc616191d48f8f1c3c8d9471d8e1e1c721dbc37b076d1c7e387871e8e571c44395409b8f8e026a3c8c7c70f211e163e387848eef1f1c3bb47e5902a204a3e2c8150fc91d363e2874c8ecb1f143b2474b90121d2a3ebc8090fad1f8e42387e28fb7211c3ed4775908e1dd201cc85100711efe42d87be864f216c193476790b61d9a3f0c85b0fc11f0e43387c28ea720ec3a942db90760b6a203c84b080d1dae42a876a8ed3214c3b4474990a61d223a2c8530e89156641185588fdf20842ac47ed903e15623efc81d0ab113c640284f08fbb201c27847c3900213c23dfc80309e111de3f884768ed31fb423b47538fde11da203c7df080d1d263ee8406864f1f0c19342db8f7e0b6a04dc769013500e63a9803880071d2400147458e8a000a3a5c74b00051d363a68002a45b165c98e4afd80be2bf290dc07725f94816034925aa33b019499c513187064bc22c3c1b925c911ee38a847a838f161c0e3512f80ca4aba895c38524d1449e29c926ea24b0e04935512380ee48b288fc5c124c1047e0be811e8d8b1c543624239837a08e2102c1bb0409080e0dd8202881f0e14207419382f2064a0f1c1b903c507860dc81e083bf06e40ef4201837608021d0c38107410e9e1c083a68c071c5c30143c587060f12174c1bf05d1120e1c38482834b05ec0d2510b868e46721d1c3810745435603a921a841317241044ffb80f248127fbc3812475125e21a83a283db0cd4198830e81b33fdc89381ed092e) (ReplayFast.packedGroup 6 0x451c87a82bf23aa196a264c3ed26dd10fe2d086a084bf1e9484d93c70f4a426c12f915b099244cc0148ff9230a43d40298105087e1d7c91a93bd231205bc8848207095245a499a858d005e4332226c58d089913263d2909b1ff246148329061041e10c426493a8a55f083c0f0528d8d7a0ba292ec20523624d9a8c3c0490b3e0bcc0f04ff9857e171c8c38ff922e948fe1ee92aea30f1e9484d923f22d249740148025226643349c69186a4bb1e9484d83cf0b5643d4029825f22b60414042875d250e0ed4258918107da138291fc5ab0f4a426c1e7825f22b643d40828053005615fc042875f0eba47dc9439337076a1214905c4b109b9461e7fb912b87da4602831c581005d417e2d0804d074d3fe603c87638f4a426c90584d1278d1a56050912a8cb71a448c244c980924ed214bc5ab079e00a42c084c884cb180411c425f857e0a5c2e3825f230a084c34a8265251910c69d3911c84cb0afc34a92fa84bf0afc2e390f50f4a426c12f826507920f3c9a5917484cb0afc14b85c70f4a426c83290610ec643348c0869b274e447403a9219060e0c040b7826522120b5c12a923e84bf0afc14b85c720ca4184218913304160814101800523021a6c92e866f06ce157430081df03c2097c95444318f4a426c1edc5810052196a1c8c4a90c690afe8c382bf230a0e4486683db086244cc90e915b20c6451c7fc905f21e93fe615f9185230e0f6c21891330722433490e8ff922b548762c085a70cfa4e5401750638f4a426c8c3805707b60e4486693b121ea3fe69d38ff92239417e9d3911d07b60e4486691870f4a426c3b1875d23024a1c57e906322e91d8e0128053265910c63d2909b0722433401283db20be1d7c8fb82bf230a10c48b4857f251210443b191810cee119a218d181274e4474832906107da3fdc2188427264613823b1d05f260e20ac3b19180a0bf4e9c88e87a52136417c02b8059228e45d48c090638b9a448a82fd3a7223a0f6c3d2909b0722433401280850202041c87a915b1ff3067c920476387b6461c15f91850b4e17648da85790afa45a48c483ed094a1a8602683a489931a8404243db89920f6c88e44c9857e46143d2909b23020f3c927917487b70f2415f91850f4a426c8c083cf22ea0f448b4906520c205a488484a7224a136c213843107431324261850687230afc8c287a521360e441e483cf07a246048ba9169008e10d41ed83a10ab6129c891921c8cb74ddc3af4391a3020e448ba93a7249e44721f7d335090a4dfc99b43db87b6125a1c8c7a5213601648c382bf230a169c82f906307de008c0238045008645a489991090afe196c2ec81690721196e15f91850afe460433b865b0f9e4a2420884668cb70afc8c2857f0f324e8a1f7c7a5213601648c382bf230a169c1f790f5108e2bf422b91470faa48d432d929d020a456c3b191330edb16040e44763857e4614130820b03be167c38491888cb746043d2909b005200ac899916908ab16841f6849687df02743d2909b07de00ac013916922124e343b143ef87de45a48c083ed086a11921f7d187057e46142d3857f08aa47dc41385d907de19f4884934722b5115604e82bf230a15fc94484110ec644241f7c2bf230a15fc3d2909b00b2461c2d3905f20c605a488e8391033e176433e924122b50afe8c083f7057d0e360378294857f1e9484d93b722b611548c08107219a0fbc8b4802b057e4ebc8ba938b071a0114899858d0eda011489987d10e9e196a1c6c7a521364edc8ad84552302041c86683ef22d200ac15f93af22ea4e2c8c385b100b23fe48a3828103d61e7c3d191f70fae0ed4258846508220e3424284da9ff31e9484d83ef22d200ac9d791752716419483080710cb244cc2c6865b0f321f3c3b6d2890822119232dc58d0f4a426c01581c887df164c1f7849688ab0afc3d2909b0cb645d422a83c927160f348b4820722121e9484d8169223a067c27181a9035a127c1a6819288ab461c32d91750b621e9484d8059276e456c22a91690b261db48a3828103d646043d183ef260e125c042802521991db622a91690cb645d43d2909b00b20afc9db906520c201c47fc876d23013fe602686588edb164c1f78497219a456c3d2909b226600a4042875f246a08fc0e147618096206224bc047092d11568c3865b22ea16c43d2909b00b20afc9db915b20be418c015929d010a113c22a875f0eba47dc91a8673250e155c1da91470ec244cc2c6802f266e4a24289846f08461f8c3ee476180e21e9484d906520c219640249109275a01c483290612666196232dd3c1057d196610793848aaf16cc97343e383164b7a15fd0f50f4a426c15f802b004e45a41039108857f1db486687a521364edc8ad8105230e0a14029843f0ebe1d7491a8673250e20d432c91470b82196c8ba93b907c60afc2ab8677223e44cc31d93bd2311196e9c58afc8cb316cc404463b8b2217a215fd3b722b6461c14287a521360414029843f0eba1d843dd82bf07c619cc31d8ff92756451a2abc6590aae196a9dcd3c507c70f8c8c0476d8f4a426c9db915b020a461c1428053004a026421f875d0eda03c422b93c52772460221fc7a5213602140b6816f223a442421f820722ea0f348b453c58f4a426c9e29186a78f05b488e53c588ae05b48ba911d278701dc91753c1a75e46029dfc58d2511)))) (q (q (ReplayFast.packedGroup 6 0xf3495654138076023aa08c03b01a51e563ca92848a0b14140bc84f902fe035c06880470885503e02b8084a81b14ec0ce540b8a3a0d1c38f539f80f24e7aa04c51d0e3d501e3c288630e3d42b614090ad0aad105620a87c2a80b038c6fe5403839e02329acc45712ed1ee62fc93588387070c3dc540184de18c29ffc59b0bf21a3c31642ab80920aaa9fec5bb0cd50a5e02c8296876701941d948378d1a170c41b53fb80b20ed22ccc5f9254910ce2cc83ed08660e8a9fcc69d0c5d0c260be817f0611072e0e59288838748d40e153f782f205ec0d453f58f2e1eec160483390661f3c94453f38a1e09462978250a7e3133c18853ef829606629f6c08703ee089a311c0bd0311187630e86230aed206628680bd031220649f053eb8e2e17fc28353e9837a06ec15153e782a2055c01053e589ae11e427142ab85e60aaa9f1c23505514f86286934aa35b08b407391aca7bf14a42968f16a35b0ac41ab865123594f7628893cca7b714ac9ecc511279a4f5e8f6854aa7ab03940ce93d3a42215329e8c54d021a1dde3bb8816a79f032c0c942518eb60672125c2510636092a9e5c2cb27954f361a180b5031142468af9091079a45aa9e5c1f1054d4f2634a8506a6d314643ee93688557167c0f142a785560cc4153478b8a1a48243c553c7a76e087a9e2c1f106254f060f893b983da0a929dbc59503c54ed6328828e8407172c10153b1845a0ac441d53af8902047a9d6c07104014eae10483c5061d4e9e1ac853b0e554e8e2cd81dea72b048489253918a321c7a9c7c6c1017d489606d9224a71b0a3c9c5c78f0f694e1621184ed0a894de60f882a4a6ef1cb4187536f8a1615129b5c12109254da630b85190e414d3628c878aa697100c21148658a6e21929a3c1fd25b14d0e3a587eea6671bac378932d8c4a187c2bb515b8a66456a8b4c53722d14b9e4319078a5a3073416f82f4a52314e41ac9168a46f190439551a7839a087a8c4c2dd05f146160fb830ca303202420e51758b8e080a8b4c63f0e55456e3708728a28f09bc2cd81e0a2670d1c28e86050e3d44ae0e682f6a24b1b1c17c511d88061172886c07100414426307871890cb219439550fb86b21ca487ad19b033943362e186f6a137194439547eb8e561fac22e5083866a09c283ec5150d9e1c7283cc6cf2215419630b8bfca0c31fdc2474ff986ba0aa224cc4990a0d214e3aa885c90331f8c3c048098f8a2182401c40f0a0d1f7642f87e308451e96137876d846618aa3b1c1430dba0c423afc1f105451a4e05c80e305620674264c10d095b1dd43c6405580aa12b4032806320f112b602a908300c241f202ac05500ae016488642bf8b2a0a5601f81de804f0afc14a802723021a4c234443180de469a1c8c5b903d50a5601383f72301045e01781070f29009e3d2909b004e01643af9174804f009c8ba811726f2442208bc76322664614384918905e60e4205fc11705d1009e3d2909b017e008c0159169004e442401290cd0ec644cc2d091850e1212b205fc7a5213646141e785ab0ec644cc14a875d0ce64a1c05f83b487b701c49a64167833e01bc91b816686e301bc9a140bf896202fc3d2909b06e24e9c88e816f26d644221b8c0bf00e24e3a14ac0bf0f4a426c04283db22b6041c8668371017e027414a843087b70f6c05f87a52136082c8a3816d02de4474884806f09911d8e1ed80bf0f4a07043b1807104491d8e3af91750eda451c9c887628edb1e9484d83db017e0afc9a682a102da447487d88208ebf02fc039875f057d1d8e8c287a5213600a43b643db857e02fc1ed855107c246021edc7a521360f6c89980290ec61f743c981c88fbb45d415f80bf04aa4da48a3476387b644cc2c09185057e15e42dd86910bd51546039838e87b70afc3d2909b07b615441e4838f22ea0f3c8c291810b7616542f6c6930bd915461ed82bf0aa245d43afc5c50ec515463d2909b0aa24ed232dc48d25a1154615f83db017e09548a38431099304542dc87a52136015c05f9343089b12c494843db817e0dc6037843084bf1d5c3ee425580e2214a05fc25f09921e9484d90f500a60f6c8b4802b04aa02143ae86730ebe1dac7fc82bf0302062c8668099017e10448c084670d36196c8ad425f89921e9484d90f500a60f6c8b4802b04aa02143af92351ff2097c02491330b1a072212fc4c90f4a426c87a805307b645a40158255010a1d7c91a91f71ff2097c0b6911d24ea11342429133266e0bcc2c4918884bf13243d2909b21ea014c1ed916900560954042875d0ce61d7c8fb8ff904be451c04a86d9090a44742a8933684ab43d43d2909b020243347fc810522b609540c5804309920f6c8b4802b20ca41840d481af06be0dc41a08117100604ec09c9189090a0bac2c4933726fe44ca264c7a521360f6c8b483d1230a460415f8693079211a21edcff90f4a426c87a80531012433410384a7230a2064899802907b6132404283c9271a4492264c2bf0f4a426c082915b23021a6c26448199ff2129c40490cd271a417a256d18905e612b40f183a7019e0252404d2e7230a3fe4025912b103246242be825f228e16b43d2909b21ea014c15f84a7074a156c2ae85a122664cb43cf81eb101209ec8ad91810d3619ba996c7a5213600949bb43eb8ace0faa973c2071ff31e949da909a8d4301140ef465b84be) (ReplayFast.packedGroup 6 0x53f4a51509b8a6e426aaa8cc2b194251f45a7554f9dc251f45de5451865e0cd4a28554da882552e8cd819a8ec751043b1819aaa9306fca7355479a924e446935225a74e4894a0655458156550e38f91cf2861550638b82330681531629d94c4aa7f019c047553d8c2208b41245503aa063902a6fc0cf29bd54ee5a780e3172d54e61a7834105ea075c95955378d8e44aaa9acd6329022e5aa8dc3ab08b553ce033821ea9c30d540ce5499a3421c7aa49c17d05be46baa1bc51d068e54b40c353ed8f6a1e3c0cb4ef781ea53ca053ce670e7a4fb475a80a70359197e3798310814f367405385410cca498c37586f113ba278478188091dee50dc68640a79b3a383ca708ef708c605ec1b382dd0e26524c32f81af06a2148c1a0868d014d524e6ce8e0f29c23bdc231817b06ce0b744ee89e10e26528c37886eb0c3a06bc1a885230682534ca8d4809a69a2024a4c543788c61874a4953cf82624f3a9f6ceb5035a0b743898367069e05ec1a089e1035e34342f382d1039a4fb411482f5011250daa99c22100d608a2a98c1c105e952460718355292154be03880faaa5b473c885552b8f561e0227ac4f5032554a62319356aa4f075c95c552581920082a91c6c70e39548605c90baa8e30d3c12c9470aa3f09dc352826ea793064406793c8aa3b01d4102551b8892110c0c58397072a546636a82f8aa2f03ec93051f3a3e6186aa8ac12b02620082a89c335054954461ca8446aa1f1b1c965c3512595526628c8617293154362fc8270aa170d3c19a82eb04dd54260fb92b2aa0f0d3c17b82f903b20634a82d1bd0aed540e0718ca0aa0304d40d754ffa582207c0389260a5f7156c97d54fd87b6207c03a81a4a9f708ac1a054f98ce607a2a7bc33506560cec98b54f5866a0cac17b54f381e60082a78c0f5034a0aa415383350656205417c54ef81ea07cc15654ed85c21b12a75c2f705f201240ef54e98c2236aaa73c2df00415396333866906d61c4c0bd8541237a538e1a791af238a0b842bb538da24e0d549c654e1856208b41a285190c2e02e4a3a87ad0f8a5382a03c3450a3a501ca4054e1a6963c0aa6fc523032553761a094d30a0d536e36382fca93b1bc4a4e54d9846a0082a6bc1f301ea0a9aa6ac2a5299a0aa2a69c409081608e2a68c36d0359533e1b587130de21bac98bd1c5262e0d02986cecb01ca31a2053d30d0472029c22454cd80e24d9aa65d27725924702a64c01b01f5531e17083409413146450454c581c606721cdc39b0da6168aa61c55f0ab61bf2a3cd47905f953062908192a97f0d048e282330aed52f603a881ea96f52dc71380e5188152ee693943d16d152e60ec8272a96f038c0738c88a96b0d04a59c23101f552c68de92b2a95f022c1ff46db8db634c2a56c01702c552ae0339260a95318dc39a54a7872a110aa52c0e50a720672a43c51f290d528e2a0836d0e69528609a8192a93f19a42bb549d8dd615daa4dc65904e5526605c934aa8eb185ca3a54978466180aa4ac18b0895524e33285e705961ac2a48c5350339523e1a980cf04e952363338602a9170d941a0548985a20734a2182f4a4f3011493c5487835e52161a78135019e064a9c8c60f2721520e0ea8228a90314749e6547f872e168aa3ec7c70a3a473c9e6547b83aa15daa3cc33504ed51de1758276a8eb02e4126547383aa0882a38c18b05e951be0e68228a8db0d3c16381d9045e09c2a35c6610cc615da349c3550d2507be38881eea8bf1484a2f53d58a564f5240cc3431031519e2858492a753083c9d4523786ae48daa27c2c7289d4fbe29491b6a55b016495651ad8a6e46b28f1c53527dd43ee29d90faa2570d3c8954769806e478a3a9c37f0ed111de1bf875282ef0dfc23b409b82ee026a3b3c1770ecd0b6e0db82da880f0df4203474986fa1d22a2dc2c328cd188e1a18622a88314eca2d5431868e51029dfc06d2861495e01b93be872301941c8465b806a196a91fc4d324ad012e025923ea55f165495752ef87064bba402c063100950d622b867b0b620a142fb8656a5cb166ca1a528f809a4b9215fc21b057d0fd61fa928e878b01e41e24587809a161aa34d29124ca462aa33c36b0cd207d48ec54658a1a152a311c51b0c45518e7fb843d04dd51860fb80670445517ea0c859b03c251760998192a8b70d643945395868e14743be91a1030e4e54885521f8286487aa2cc51502520d1c0c3545783e24b62a2ac517279950f628d943ca8a714b42a4545185be4432a27c1f50cc64762a26c5290a22152209ec13d033512b60ce84ad021d512e29a814b0335512615b884aa88f14bc388854b03de202c31b919f084a036c0ce54458a924994394475f86c61d7aa21c33506520734138510d854a0aa404e910ca1070d3c84182f6a88314740c4543f80e24b0aa1ec0b7031150ee25987bea8730bd4a1bc12b256549861b69260a86b011413681e2a867165c2cc46558bee19528e5c057239550c61f29412a85f00dc2c69336a48701a4921542d899e1bea98dc5972635072e2c681ca908f0194423542b806e163494254298c4e034aa13c07125694ac600a92b0a84b18ac066862ca84704a452d541d8b865072a10c411283f15fc944541d8bf21cb4346866ca8371bcc26b5209a4121c7aa0cc0450b3609b40ef54178b8619baa0ac2632745072e01b81caa55b)) (q (ReplayFast.packedGroup 6 0x1c403a81a902f24a5c89582f52b4a55040c581350aee09cc98f86b30d3a18ec39c83c90e4652dc6ff95ad21ca436437390d0a52f073439382290b82486403881a9066a510c8e0869d019e062ca5b8467219e05bc83a51a989b21bf2393c1cd03760d3c0359577243215a40d48293ab0e470419a943882133c64998834f040a55140e688d3037605ec0d388d7172e2ef416e81f92256550417a86c70242042411495a50aee1ae43688311266a2f9c0ac82730a2a2fbc30291b9252e1c62084c34f2a8a069c0dd817b11ae073416e82f5225607e40fb81e500fa0854abb808d02120a4c15a8bf70e6e563c959814f0622069435c853f0ded0a4e46b82930db7039c5ee429385ba05ec1a78fb321ba0d0438392b321ca053c09784dd09960692084c34f02f60b74aa081a711ae036c0cf83110dba1ae42bb8597073609cc13892bb17ce02ac1158109056a2fdc39b952917f618dc1ab829323521c9a084c1090ee21dcc3d791a105120c6483e4205aa0e4cc44698cd3035233ec16e820500ea51c41884205869e33ec16e82050b960c440a181a902f2079436d8c1506aa065c3c6878f0f6621b407e95b5296a1cdcab98d4cab6b3ecca7d8288ab4b0d3cad2550799a6234c1a78f1919f60b740d395b50622172c102807124c2069429f9506ab6b234c78c834f19f60b740d380750616056410285c72946541aad9c6d505ed541e5b48d4d1a824e54434959aa96b0ad46a448d3869e4cc478c9507039a087c11095af035205ecaa288d711a62e5ca5a82dd061e44acaa085bd0d7216442bb5545839a0d3c1a3954522560bd436381212216473c42c55458a3a0d1c19a944323821814aa255afaaee07341a795b322560bd42c8818b026a04ac8e082730daa06f4118869d0ace15ccad755b3aaee06fc19a82df288647042c7869d019e030c315856f0aca56be01080870bd154e6034815ca96b4cc4a8381cd043e55dc110834f02f6069ca9c95af22560bd4aa08591296a0054008801300ce04ec93086d10e7256c62ee8576a96b0d3c0bd93312b5e02342f387390e2652d493055af82f606fc19a833905be510c8e0869d0e7215049308067013a4ae40108441237954e699881cd043e55dc1108069033e02341fd85e72a7256b615a8ee0aa73436c0738ecaaa0f334c67d82dd061e4cc478c9539035251c61a782dd02f2550436e893d12761b6c60a90fb1a9a1c4ca4e86f10dd61cbca3881d92b5a541aa9cc2dd061a0c3c0bd81a7029e05640aa9538ab5b165c1395539869e0b74aa0893d12762da46a0939510d2566c6a687130e6e52741a095392976076431492b3008609caad5c5bd0e6956a693b92c904e955de0e6834f007a00ecabb54858a425212ad3c53f0df556960ec859105ed568e2e58071040956862de86f8a5cf0d1c42c878525cd567e00380f6ab3b0fec2f844838906141aac4c3552b11566e1ab915aaa8f1c1425f54bb868e0604a5d91cf2a8d56661758340ab2f1004211533186ea4cc4686559582aa053c0d7817b069e564495980210682030c281819f015156461a781d702620bd23e9c0670fa5561e06495909ddf020c777556baad601a40b15331859e4cc2ab7c03b04dd54269fb91b0a99708bc15191d901b618dcac3940ca10707648414f199e32352a9f6c06b26cd3d6ea3686610cc65654a354f19a7da1ce49f68f6f039a0d3c77182dd05ea3c641ad82cf1eb6328c51f8a3b2ade390c07190fb0dba0c44187956b00ea07e40d4817902624accac753ed9e320b3c771835b1eb6073451f87132a12087c0f88ee305ba44ac0e68f19059e28fc7ad835b069e1c4ca8482290b22087c0fb81e50e6e3dac6518a3b1c860d5407182b529963ec4aa08341293a08ac188828902864fb2a84c1cd069e0b7417a912b007a06a40bc818b026a04ac1a08273263e5422acac71529c556461a7818b0186539c17a5525a382030ca924f5b839a3c641678a3f14760d3c0bd835f034e3b8c16e912b05ea5504ac887391eb6087c11481f90bc61a742bb955d0d721b4499a83109eb73dbc51d8a3f02f61ce4ab78e4306ae07341a782dd05ea04848c2912b17f200f404685e7044207940fc958f04564acc0a7812f06223d6c35c931f0a2e1bdcaae92bb0a7e02aca9481a5030a18dc06d877b0f5e0a4aac8ca3b147e05ec1af834f05ba55040e6912b059e564410f822903f21644a4e857706221b44ac9c15909b956460bd834f05ba1c4c1a08a3f230a073417a803d2566053c09783110de61372ac7c27106821c54996558d84520884961c06b25854ce6035933887df00dc1f7558b807a0beaac4c641298a561e8cd93a6a30b05548c2555b86d6556aac2c533246d5426a84830eab074be49ae558186d246baa36c62528d955fe064826eaafb0da4332955529a955ee0738f4caaf305641885577a3820cd417a5575819e5572a50c521294155ce84d8d30aae3039c087556f86c608bc1a781cd03e209c48ec868b0441536e42c910b0242536aab6c23304e153f62a0836d29f955ae16f811505e955a63798734aacf30aca628d62a8e305e4a388340aacb2dfcab1d1ad17b9558629b8e26aabf07d41525531aa62091aaaec1cd05a209caaadc6690cce538aaacc0e30219555e0e982f4aaab0dac33482a52aa7172ca5154ff86d615048de85771dee19a415654fda9fe) (q (ReplayFast.packedGroup 6 0x476a3bfc03917790a3e5bf8bf917ee18441a2822d05622fec7b683570c820d7c3bf828f0f621ecc8d0886b2b2a1c7a3bfc6410562036c3bf91992b0a2ef4ac78bee8eff18444208684893b00e40c18bf7172e04245bf822d05622d3ca9d954e83071cdc01c810903062dfa1c5c15921c9060e5cb956317f500e60d786db02120d2401c838b2a96060c6e994e50f01060e08480390716552c1a486db093a02d4116818305ba051a24ec51d068e0e2c01c83490db604246e8898105ba0d6c17b82f9009204843bf885925ce37543c28dc10e26218c9c8871f1b56181428f81a902f615041a094dd29a612744be498182120e2caa1497d8896027c068438b80720d2436d81090716374ca7282b10f0308b4abe814786860bdc17c81c10242051a1c5c039069205cc36d870f068e0e2c05a82b1045a52043bd87810f56091c0e082f705b20b7426f87372aa10e2e01c83490db6042432582dd05f20e2c3bfc347024221643bd919902120d5cabb464b821236321c5c7371ba9060e11680b50212552ca4087810f5620747704147aa56060a01cc3490db604247218d632a6a0d1405a877b0f021dfc3c291990ff21eac3ed886317ba06a41af87372a4a501c83e934d1c8a1b3436486050c1637fc16e82f7038200e412383212ac24ed201cce310db60b7417c812f05ee012409081c11c36147c3bc898312fe0424a6d91850042102c01c8e27028e4b7c253844a828f14dc04b898112fa563c71c86e11002192c2ac8147028605c425f808100fe11d43a6414785ba05ec0d2831121ca13ec1818659013e1c2484f4039930625fc01080970ef226044be80db020a389c070958f1c7220040b8864b08ae1c240a385590fde0f5c3a687cf071600e29dad15b0e5238e436e9578a32b14fc0d24bdd9c86358ca3e8e408db71b6c0d7477186ae039c9da475985ba55e236dc1092a8a5594aa5875917f22dfc5fb86db17ba190c421475982125514ab2954b0eb202d4ab98f6b2af61dc48fd8f4d0c864654a2455ad8a3e110aabec2dd1dc555ceaa295652afa1d66084954b0d8e374c1a395732216217c43087750eb2043c0b78858ab57175c34455a582524b9aab2c7372ac955f6363952caacb5514abe8bfb02125592acac4e50e55563e29f8159034955f6aa2957d0d8e54b47b791ad1e99561e2e486f8aafb04246e98dd506ae0424363910b10ae4664abbd09b1b6d55ce08480e71b6d55461ab8ee4aa9f2f749c6c643271955362e586f88ee31dc4086553383ca0a227b6d54d2a0e552ca998f6d17f656245fb4f6d845a02d4a40877b0f02467c3d594c5103a3db2aa6cdd5185656246e8554b856a0ac46e8538b9e3653140f2938a9f633ec416e8f1b298a07943c687b32b6954b6a969480aa5754ac12355458d8e0424a925543aa9e3632149c785052554ceaa88ca2aa4b390c5cb952d2a6954267218d631c4e202470d550786aa0d5c652538ba7160a22a72cdd3016a2fe2a6dccd3056232f275ac2dd1d69099e06182672a660082a68c5412379532e2dd95aaa977039c08654b5870e0e0425752bb80864aea09ec535027952c611782c304e151c628b9470a95706840aa814f29611fae29b87eaa8e304a40c3543980ce01ac1515429866a0bb413843a7825246e2023c3a720be011c1375331869e075cabf525d8ad215bc33551dd869e075cab74f5b9c8a310478dc53b06b20b7418790e518e71b740a1954c948302dc0c24787868e50f2084c1090f0e0d84a6849e1868e21623c3c73d06de04260848a4118e6497478d89e113ba06b4389817b23ba46bc0f98787035d3c6e520873c98e72904084925d23b23d6c63986650e8531ce78d8c729eb7042492e91d9148227744f0817b1eb61d0a78dd2971e354c7e1ac853b2a964e9a92eca4102120b1c3a14f1981ca043a520ca4103760424162822f1e3249740e681f1238207cc0d489bd2b0d497678c8109148206ec0d4817919f607fc8d887130e7251b449e95090e2a1c5c2bb4f1982120b145208f19034e4974aa281f117794976084817b069e0b1452081bb23ba1ce4a368cfb05ba07fc8d895410e2a24f42bb51dd82f608bc389955523624974a66807524c143661e5908e9483436408482c51482073410f82212b5e06a2520c109058a436408491d9045e0a8c98f8a41045e0a8c03790e519f5290699891dd14814cc6117834f0e2603e48ee92b5003609bc0ec955aa63f305494bc3592995436608482c523b208bc1a790d9039a08848e082710d22163c2fc862b0e721104a7250d9821208bc16282a3033e4364872c2dd0619436608482c5045e069c0bd91d91e324364520957d0e2608bc1a7893d16d2556ca5d81d90c5209c2520c739148629047ad50d9845e0d3c39187390d1a09c40dc89bd1eb5234e03494aa8f0f0cd416f95248e4f0d1ca6d46e7868e1474aa1463baa5a50c2149c8630e410816a14826e82134cc41a7810913c227741498d0d039a18ec16e81f705ea06bc09882048c7704240d68109052653f439e429382123ad40d682dd061a27744f09594840b07341a7829282134cc478c834f11a608140e681090c760b740fb912b05ea1b1c0d481792b22062c09a818d02564704139833d2566181498f8983122646f4513831101c6149c28a814303321e1c38c463b839a06ec1a78ffb0e4e08a42e09219002a) (ReplayFast.packedGroup 6 0x3294a2b8e1b056e2fdc51c8a370d8e0be417b8049022a49d49fb81a91dee389c3af833d19a5386e1ae82dd03e20c3ca2b834912be1ce4389872d0dd61bc437982a5054e53dc0cf81d51eda4bc410f4d418c760b741a4803906ba1cdc70d8b69147628fc6a58f6f03e2515c78d8ca31c86389c0cf814f05f20bdc3af804929b12da61a4803906ba1cdc16e93f70352390c17c82f7009206e47228eb50c6e198c5b48e2703e2515c187819f02b249d43af86f7067a15cc6694b6985ba353449e8b691c724e5409788691dee2004ac78d409d6b0b74707893d1c7204bc77b82a727c607f40104e4586920b7417b81b905f201240d493f7007254b427588d71c4e515c70781d524ea51ac38a8cd29c871b1c27581f128ae383c1878159232138c60f88f1a9c370b7401c83490212374c6ea8b7f272a21a46e4c1a91c36515c70781590c6e20046e44e1b821232f2707d457033e4f2a31dc63b1c1e192a669c35d0692471417c8341025e536231dc63b27ee0d2401c835d0e6e386c3258e311c861a440d48cd31c822fee37d92bd0a7e15cc1708dc105f20bdc11a80490aea0a745fd4e418e0a3902721c64b1c361cdc31d81a919a63b8c01c93f702320d2467d8e43066a06f4a7a82f903a61b3c4de8ed3025e3bda721c7051c862ef208cc35d06924fa415482a727c60cd419e94f505f2012467d94d703ea07544de8021262e045408c81a52b4e1b12721d3f7069200e41ae8dc1054a07d437c9407048242bc1078e418e12432a71cc6cf1a7138c605a8bbc9c37192c7718ca18d8e54b45de463b8212035c1a4803906ba18ec6db92df01a232849f4801b02fe08d49f18dc11bfe3634707c2b71dc137fe348868d28d60754a3f92809b831c54a634db78086011417d463b815604243638cd30c75352619a823501a2010caab4cd3977a54b47714bf79ed654b45fb463b9ba618ec5bf44eb89d6352a652ccbd056e3522649cc930551328696f80d1001e08d49f18c938546171c9b34c7d8a3e48f2132c0a304c92d3e84490db020242da4c0c5d10d1125fe05594a08f4f0d4439081310076064a390c8d301191b6e2918351279d197e985925b032513aea968b68892b0db40ac865e88770d44098955680731b6c3a181090db610ecaa58039034e12545a78dd2892b00e40d3897f06c2042436d843b2a961c4c1a88179130208b41a2883b0f4e18442758c7d0a4631a416e834129a61c8442e885f0fee1eac7a68bdd2942064c363922d19260484225851509291c8683e871b2a1e324a275c611068a08b4387835102f205d4071835509d61c8442b885f233e1ebc26f87ab032e0a2416c814303ca3d3487294a11da51c860ba83450e1e1c7c38d84e50d8e06743c487a9064e0b645ee44eb86aa05d43088345045a1c3c1a8907d10ae217c8cf84df0f56067416c953d09d60704390818d05e91e9e1a2843b045a1c3c08486db2a9625fc01c83511942540c65287a710ae41f47ac94a11e9a0b747704ca586aa05d48cf84df2922065c77082d9194a3d8a4c0c039034e25fc1b081090db610ecaa5871306a205e46e88c2b01c6363416e8980994b050c32f443b8db600e421d84ab834e1d0a21dc6db12fe00e408481ad1ac6390c7208611056e1c4c1a8817906c20dd42558e1b01fa52dc86f90db08765284718922d0d9e438a390c3450a2a1b3c83e872110ba02ac3fb936b032512ae6b18e431c820adc41d822b09560d0236dc97f24023294084897f0e6e1b6c01c80a70e6e334c1a283511b6e52841a2822d1dde3c0cab887730f523ad47a64db79dde3c0c785957120fa46843b94cd382123672652c97f0e6e383a644c6c7024246e2505c179237a148c50546a19eda1a8417a497f92fe00e44c1c1a70e7925fe0d6810913060dbc6ff897f2a0e32946e98c891edd3296a8382dd06de00e41a88cd3068a08b46448ca51e9e449c3c487a9234241f47ae8f4d2941322611691ad1b823222669c3751b6d25fe0848dff1c8625fc6694dff9bfe363477291ad1d9512561c484949b83038c9c54db7aa0e0b7401c8351021230ac6ea956701c63c6c3b1878d1f62079442b87b300e20a24964831b294241f46e047638a760d643b14c4190ae41f24c1c10929b642ec84f918512fe0ac4a838dd51b6e559c8cd909a92ff52dc16e803906a204244bf89831ac6310472295091eb60d141ac940d21f607dc3c486dd0dc246841888e3920fa054c71891a5294146166e982b11c851d8e8cf91990ec542ee1ad909f9b1a0ac46ff4f6d85ea167c17c4f4d86a202ac0c595308e430d1412692e90e41389e1b291849b570b74a454bfba7ce069236dc6db1c1d2fbe116938c97cf467c8f14bdd85ee0d040e0822b04912f4e09a92cb05f60b84a3d4981868208ac4c04b4f99463dac11680e3271a3d324c0d38d1b6d25f617b859b29d521661a2907c90830884114806b24311ec6a6983408eff1e3478d87b32a651b6e1588d9c89570b746ff4147a9f6051a24ec86d0f1e512a147c375217500e601c81ae83070794187403980722fe40848b7f068a2e5c11682b10db60d240c18bf70c220a3c3898361093a05ec2a0883b17a61dfc16e82f705f20d040e0804929a654f43d387ab0ff2217c38f871b20fa142427284e717ce5374255847917de1ec405192df047217f422547b1a4c2050caa347818b36))))) (q (q (q (ReplayFast.packedGroup 6 0x5e438d8ca1007204640bc835106ba0aac38d881d05ba2da40d381090e6e1a44489883b28d61b5495281b904421aea41dc64b0072167c369883b03e2088241dc34505ba1a0a40ec2dd0d722fec6e046839a721a0c620471b8d8e0aac16e803906ba04641a881a702f2042438d87390e260d04115883b0ae615844af8a390daa25fc40e483b86a205e416e87390e260d0411a822b14860e9407c82a703e2329435d922d197a20ec46b86db1e6a119c30891508e3700e41ae8a43055604640d381090e6e244c38d4a43837a06ec152491385ba15cc2b0891314861b5478d81f10d751c6e08c873700720aac16e83a506ba069c08489bd0d761c6a4dec1f127960a9411a80f88e3704640d3803906ba0aac32582dd074a042446b86db0e35235e1a8817917ba04ac0c6818b004208d49f180a51b821b542cb859d1087112c38dcd311012349a341cd4d0ec63052325c039021230ac6ea8f1b03e232f21d2c1fd268e01bc15342ef85ba15844898a431c6253aa155cee30232069c155864b05de3b8431b82b7261a210c76542ef85de00e41ae811906a205e415587390e2647141d28521294204d49658db7296a51421d2c119055600e41ae82ef0c960d140d383a5066a0aa41528071242e31a47708ed3056e1b3c83e911710be05b43ba8f191d950e9608c817906a2069c01c835d05561ce438982ef0c9647140848b6905f20bdc0c683a503aa18b44de853d24c646f490643a586a205e40848ca512fa235c77042ef80720d7408c835102f20aac39c8713238a04241778637259e199c39886690c960e9429086d30da254121d2c3450d8e48b477082b70c221c6c013885f0e0e211434142ef80720d7408c83510556069c32583a5066a0aa4152807105de4ad4a5042ef80720cd415482a500e2485c1778109245a3b8415b861121fe05ac88a43a58c961b1c01c835d02320d440bc82ab0e721c4c8e281a702122da41a0822b046a33ec1d2862d17f252840558ee1103b0d1415b8611103a4ba438d4bf98daa26f435c8a3f8a7a1cd21d2c561074926f60b08c691dc23b6415b86110296445235dc351294204d435043a588760d447b6859f02562fe401042ab807204640848d8d137a0aac35d8a3f1d821b6c1d281bf05c237fc67d43a586a200e41ae81091b1a1aec51f8ec10db6148c34886970d1a26f40bc92cb05f20bdc67d812b031606e40ea8449088e37fc1d2840b1b82008414d8087044d1aee0d38351137a04246c6803906ba1aec0df833505c20aa4152807119f607d407c92b52456001ca508a3f1d82148c30e84490896118c354843f250128fe4048eca8d770d444de81091b1a00e41ae817925962da417c82f7026204ac0c581b919f6075451f8235004207cc1538067044e1a742f386a9074a111c76080b90c2e4312155c119034e1cdc15586371dca31a4986863ba74e0d6429d90f4855704640d383510212363401c835d05560cd417782a9054a1aec038921719f618ec66994a12602165c852816b2155334e1549427054918ee19a82a9054a01c416f81bf137a181430b8ec10a461b6c301945119a50aae08c81a706a226f40848d8d00720d740bc8b6919f610ec31d8135025606340c582ab17f235046a485750ac61b526a4c35102f22da40108235068228fc2cb90231f4a08fc8004d41937a181430b8ec119a6006407c93e899a7008411a840b147e16742254bf983e653cc1534bdd85ea3db40ef463b82320d440848d8d0d760bd40e081b91eda00e41ae817916d21b1c1a28a3f0c7608ac127c71b25d2093a35dc0ab0172064c2918ec08c7700e408c835d06a205e45b48f6d05ea06e451f8235067a10ec3638109034e36341a286050c2e3b04291819317ba15dc36886bb10ae18ec38e46bb8d7606e45fc802101f2047c153814327521ac4215927b0a4e31a48cf930d03312fe60f982a700ce089c5fbc5e709c52f762ee81f5054e089c5dec067256928fe1a881791b820a940fa8576946f166c31648d78c220d148118bdd0f56217c38f863b8a2a3b4a275c1f5054d046608c81ae828f18dc39241198c7600e4084834906ba28dc08c82dd035205ec46b94e517f228fc2758d4b028e07c4a2b8715061e056424544eb8d8e13ac72181f126ee1ce251fc03906920d7408c82dd035205ec46b8bf9147e28dc31d8109177a334c39c849517ee528a669c8d700720d7408c834905ba06a40bd81090c7628dc5fc8e4317792da638b935491af06a40bd811905ba00e41ae834916d2235c650c7390e261cb41a08bfb85360c3a46bcb69035205ec08c82dd146e00e41ae83490c76042439c87130a821254a518bfb05f20bdc5de94f10092235c66984dc97f70b7401c86c72a5a235c5fbd4cf24be3db25dec2f905ee012405a8147067a3e7496f82a896d304645b48a3690cb0a6496c41199dc6046408495428a0b18fc43241199dc60d2439b803906ba06a40bd8a37021204643488cfb19422fec2828bbd016a3904a964505869235246db8504823328dc0d4863b1a822ef401c811901b62fda08cc73702f604626a0cca1146d14161ae83490d1a1a5c06b92df01a214149f4801b1b8237fa5fbc51d109528de01c81090c9628dc70d8cbc96ff05540a78020946f00e41a4810916fe374c32582dd272a21a439b8dc91ba918ee0d7803902120d2431d82dd1a82) (ReplayFast.packedGroup 6 0x165417b552b8afe0ecaa92c50f0a163c32a8cd1e90e3954469ca8a88aa131444286850b179d541e9ca8b8896cb14442858b64a8530d3ca1454458a5a5112241c2df0905541652a8aa12b4a2a6a241c33905c2120aa81c3512a920be417b81b92a2953ee2918442a6034c0417d54d983725362a79cff705f52f9e5f3880aa9e30b741b3830ca5a70b7c96954e98ac615c431942958b360a523adc52f0eb60662a73d0d5054d53964de80d2a9bf1b4c17b54dd8a1e14442868bd688f71b4423d54bf8a1e143458b4499894212629bac34f297d2fae28785110a162faa9b5d37526d5536e3be8188a9b306ec10f54cf8efa188aa63c3670dd63d8aa62c06d273152de297875b033552d6a4e8734a5fb1c4c16e92fc823f067c08f54ad80de01c4872549f8a1e1434640548b85623832a3fc50f0a1a3beaa3dc35102f250368e294e7068132c6664940d196151762b3855b0da951460dc81bf0aea158cad9544986aa0942484c90911da4d3448e5427a69a2a22a06c2b115295026287850d0a163cb29f4c193004213cc08f53cf85f21ae49dccf6d2a314ed63f2854ca753020c1ea538d8a5212ea9c5cd57068a38429bbc00f29594da61a29368a6eb343c1a28cb0a6d7342483e8d0e860b05ec18281a4a6cb0d1c3be91a128625024055909ea6ab190c870534783f2089a3b4c3cb0ed14c362c791daa5e3167c36b5159a2b23a82974c577001a078a967c0672b3e023295ec59b03c50c161828340a503163c1105225839e55fa182c305244949ee01d92b89c1f001c707525f800e001407c523d83c200442af82e881ef005c00880f6a4770ba41a052258236488636082e8a41b1ea412347b38a6e039c3d9520186a6537a8fec52106a60324a2e51cd80ea485a256c0e3095946961ab94c4a30b488488e429186c60a428acc6cf1d1d3dae024826e8d7f172435f4f37807e4a0a6e9c627291d31ce1fc92528f67194488e47898ab6166c420449d86b212748ad42d9800e4dd2144c36303e20d6429d945718e60c3a0c1c7890f1a0c9c3d982d903060a22053c0a71e6e374c3098f6a814f029c30794e8814f029c6e84fb1839e3ec288bc0a5215544560e88272a157147c22590ab089143fe0e88220a1eb178cad850df84de17e4865c59b0c5518f600c801301ed174e31e85d30d0d42ee052840ea15f005c00880faa1570e5423450a59eba1cb469c442d8a3e141c21684aea13f181413946bd8d7a1b5a5fdc34717f53ec6066826e8d871b0c24082e89ec70b941874f5d858607c41b191d885cf1c5417383409eb715ac2b8866a9eb3005c00480d2982b467c8cc8c149e9b002495c4f35856a043278dc1b903760882785c2330ce93c0e0e780cd04e53bbe07d81a49dcb46648ad4d4b86f6352a76cc0e523c53b4e31b82ac9d6b18dc1524e458d721be2721c2c9054d39061b395689c7316fc2bb4e318c86117270dc46f0921383e00280fa9bff036c6e4c3652b1d36760f8875f054e1c6e19a871a9a97019491d83909a930d8c0f882c91a921e3c4369441274e1b7431b93b89a930b241ac853b103a066c06d8143053b0a743af4d418332050c9e294570e5a544a14ec33528ad099614e82649a730b24693428b83ca0a2a693c1f103da4f140cf875e9a1b01f40854cfb86020a8a652c045194716540f04291a33e46643b1833518290a361488321051932862ca827298d3118c1ca8605088d3106231951098570e742d14bf9868e14743be91a117f130561ac922497f71e1c8e7939097f350c48e6871e947301349c04a278b221b5a505c0090022022a149c51d068e0a4ca1849bd808a010c17a497f8cce527a4bec0050275257e93a8bdc92270be402482f691af062c350484380360034068483b8a760d640cd481d86b250323d3c51f089613f4257468397ba00fc17a42aba5f24a0a053c6171e6900e601c82ab014e1a0c16587428d070aac68642ef846a031492242ab86ea029a0aac56d0aca1bf208cc4010895029e15580a70e7a1d0c0d682dd007219947078d0c821305549a340a7814e0aac3a140a79dc6029c19a867705de0aac08c8039021206b434186650a820aa43d38d9d1e0620248fe47a785be0ce40df84110db6282c77b41db83b60bea325c5cb0df9029e77182ef055604641a8817900721a0c3898665238a0d0411a81ad0a82029c17c8131025606348de8ef70042498403a82a6814f00e433294a30a820d440bc8713068208d48e280a702121ae432585610ab63db437e813102564f9c77b81a48c971ae42a0871306a205e436a85210d761e9c8de864b2996172c113468385561cf2325cb6913ba15da177c2ab26ca00e2155c11906a205e401c81a706ba0aac16e82ef0d061ce438983410c961c6e3968bfa8c970d440bc82dd0e260d0411a83a501f2192c153468385de046401c835d0556069c65192011ede3c6c325c1f11a950bbe01c811906a20d740bc82ab05ba2da4084871b25960be417b8131025606e417787390e260d0411a864b004207f49bb83a48c9715844af8a39144e18b415b86110d9e4562177c35105ba0bdc0dc82f9031606340958131259600e41ae81a702121cdc177864b103a1a4434181f128ae0754187822728d61bb49784683868a1a0a40ec2dd05ee06e41d289bd004225f494793e3014a210a38dc2ab05ba00e41ae811906a2)) (q (ReplayFast.packedGroup 6 0x4030c3c91e6d000610d800104f2018481f42798002086c4038673041a467480840618002086c4038673041a404410b902100c23ef413f805d03cd018610d820d042e000481088070ce640440308fe7078e47e2030c7170e2601849d085570b4a079caf890548003201c3398217041a4024000827923aa16b497a8fab233a07a47f1828107d215447f54279841a0ce41998001061a085c4039009250e00fc38a87131fb609e4afb900d00c620141da901909621c042e195eb1f5e019c9b8900e84f300fc03683e9011900061068217100e402413c882723ee00042d285ad1bea57da000c8070ce6000432e820d1e6e0fe48074df586720ccc1068df5061e0e0c38b8715037257cc2bb900b0b3e405c32d8fc909a2490a6fad5fb041100066fa83151bea083410b8807201219cc38b8713000201947cd81e9050257d48214f9b84f607a2000c20d1bea000410b8807201209e441391f7067a0ccc7e182a50b8657cc805941f0b8657cc805900d00be3ebc03487170e2a1c4c0dc819f256a03e43358f9b003651ac20d859b20253f0e806805f24663eba6fac20d042e201c80486731bea3f0cafe900d00be3ebaafed1d500ca3eda7e1c33906663f0aafcc6050e3147e619c8333041a3f0e187879a9beb0ce4199820d061e085c40390090ce61c5c19e871323f20a8c6fa95fd23aa0a04afc8fc2abfb1c5c3898faf050a57e480a4df583d257ec6fa51f986720ccc106830f042e201c339833d23f207a441182a50aa257ee1f2900eabf3171433a51f984f60ce4199820d061e208a804c67323f24022af7c707205147e63839029062a467480e4807842e086c3e4880720421c24813859f0e0e40a4988901b23f215fc2429337095200d47e54807904a083410d803f04f24044af7903f2bf2201c7f3904907f24a0aafcc21b041a085c4128279202257bc81f85b900ca4164afc81eb0f461f5c95584b12bfa170cafd55fda0220cf41998339054a41544238fbd209203f40cf830d07f237d2afdc7150e261bdaafcc21b20b2083480887170e2609ec14090552beb170c33a55f38e2e1c540dc83810b4215daaf7c21b2bde0c5482c55ef8436083410b83830e2e1c54199833903721b7418795ef0aee167c3829056abe309ec33a55efa0220cf419985c5054a415414083e91be909e638b8503067e13ec27b81b904f20e0c42d85a10d7e57ba42dc3830e2e140c38a833f09f613dc0dc885b0d7e15dc2e295f10e0e40eaaf8cffd283b1c1c83350cda0b63ff481a485b8b36167c2be85ad0e12405a2bec5f50e12417213cc7170e2615f4af995f7283a09ec42d900b2be246d42e1827890b717d4389885b2082570481e485b8e2a1c4c1c887a30fae4aac258885b0e0e433481d485b8bea1c4c8da87070cee216cafa541da83a57de2d585ad2019507638b87130bea57dc2e1866d0cee46d4a0e9034abef17d438987072beb009cae09050abe71c5c38a81b9070216842bb85c32bdd57c63839018abdf1c24988870720d115f62be90431ffa1c248169311208915f62d5857d0bea416c38995c1209915f62d587130cfa3ff42ec857b0afa57bc81a95c1206157beaf780650aae1e8c3eb92ab09620fcc27055efa622405aaf6d5eb1f6e3ebc1d98fc2abd74a1c33991d5202a2bf480655e9a07e40cc1e68f8cabcf01ac01f820d011d4fd612093f52855579630795bcabc7578c59e86171629578e3098611162d57862dd85c70445577e17580be99f70cd467d55dd8c8207baaedc0e327e52fbe0768beeabb30d1430895bcaab71c4caad55d786962fe2a5ac3632969575609489e123da5132942c02b0b0a4cda2c5c0330b164a12a09c3f92825574e106925aa4b30194140855724b20aea078c099050e03c241fc025107d4aae2dc92aa9067106c01888331025574628f844a92fb00444be55cfa7ae06123a8c50b0a521d448dc5479869e0734a3c55cd8a3a15148f4910aab971b3c28c870f08de14a49b7880b101a1fd48d0848f0e3a1c6418e84130f85572634288451021571e932854cab8b0d648ad55c38a521522520c3572889146e28d8a40a9df0da4a7755c18d461ce2a46c2372919426e1ab909aab7f00a406c544786b2511a886ca43221956f62879208a75701dc9d542e782fa0b9aaddd5a51931420e2c89082ab730d5c47755b7a34256d61a2871cab67143c28888e0ab630d0c0c455af8a5a14bc60d55a7919e1b3c470559fa29242241e6914aab2b129cad6558f8efa5162ac2c4a505f151260719448aaff14b42978a8aaafb473c9a6557b80ea4b5aabcc77d286202ac1a78275066a4e528cbd39528620cd48cb46c585c21b443625577a69a2aaaa70c0e329c155ce6ed8787170941be5a78105020641baab8c5cd0aed55a61ac81eeaacf04141428a8ea9e753cc25755658686061aab1c2b11b4155868ab870522a9550e0dc9542aa4f0d3c138952704e9417e82f83feaaaf36dc95c53ad80e24eb2aa8c50f0a2229b2aa7cffb044d552e00482df025e2f72a50c35129414b4e2f7926f0b7e4f9223ec47d25a511ee170847a9b5705ec6d5484b8a22212aaa3c13b05f555169ca880caa8706f4138553d8a1e142c516553b8b3618caa9acdb7258d4fa61a895152a924fa29d6d3ad263a4eea588c50d0a162c42a99c35904a1509ea138a72aa63177490c552d8b22) (q (ReplayFast.packedGroup 6 0x26e47bd8055041e11540dc85f50b3e17344dc8f9a9ef71c240b68fec9373448c8ea9048907f168422a805f00aa40b481887a18b9a05b48918fe08b43017c02a81b90b4217d410c903c8beb1c5c38a83832ae1115602f8055041e000438b871503723e347c483830b9a3f142bb41678d2e19aa031c33d06664b1c154405f93720154107800108aa3e342d5820b1f021c4c7c5805f0fae20ac2fa95c11f1d017e0dc87150e2e4064000805508aa083c7c689b900c63dec02f81670aee007c00d8075071a058c7bb81f115fa1e847c8416783ea07e42e38f9115fa059c7bb405f8b561c5c38a84b1076a017c7bb883f0aee07e43cd483f80360e32031c9b900aa083c00084551f1a16ac0318805076a3e54258883ea0330154107800108aa3e347e2c59f2031086602a820b065a0ce41f68218894b129421f49b980aa083c00084551f1a082c196833907920f2c7c28f8b0433086421f44a5894e561222ac3a900aa082c1078001065a0ce47e28455079257a421f90490433129425382f90431115602a820f1f8a01641d49069215a1f643b289b9004a3e8c22a9048a15b3f1402a820f20d257cc2e590590e2e1c541c085a1254a41540fc81f50b4a4fec57e880509623ef40b38fe6a0d30154105820f1f8a01641d49033005641a44dcc0550416083c81089b9020e04140b7816d1f463ef47e98fe7033e125a834c75d250e41a482c88051fce01d4856905515fa3ef48249021062a1a8c82985851066067c95a8fa2a15b1c5c38985c70cd61a5c82450698e2e1c5438985cb107e1be425881f127f616c433a90549f8b1c2402a8fc502da3fb438390691fb3134c41f4fc580aa42b4179816f02da3f1491f87071fb142b638a92f0907f1c5438985cb0ded1e8e38a87130e011e8638b87130ce91c062e484cf0ded13562bf83d126c108662c3804d067a0cb410c4497831606a2219c717067a0ccc38985c50aa20a8c33a43b78cf642b210cc455086609d2078d01100ae408419e8333054a41542ab88470f463ef4983806f107e4d8c7d14055876e490c02a87170e2a1c4c0dc80f104320e0c2bb859f20ae125c26a86f6892f1c1482c4219876e490c07895f32022000481f95e9089a1c02078c21924860edc808805700aa1c4c2d285690ab61c042e485c3207e415426986fb0cba1e8497f84971f4603c47de819f1f5749441b849b9800202141e495e902de3eaa078c0570202115c0784497a0aa40fc00089b91f7a211c1e495e9092e41224dcc045037201bc04e802116fe4942380d243076e086482c87150e0a415c97882f302de3f4a1dbc9b90372165471c821900aa1c5c38a95f30aee0edc38083c926e240f2380c7150e263f6c1998339061e26c41fb903c876f0edc1e6870106720ccc18783150bce26c2380c7150e263f6a1e3d1b325550ede18a86a9206108669218055000206e47c682190b2a38e47c487011efe16e40328f81067a0ccc38983390bba16f42dd830f1f2a0a947c8935305021e8c70083c71c0a1f5c258863f076d1c0638b87150e2615dc3808f951fb7134c37b444d8b72019438a8713089a1bda380cf811efe1c5c199871306721b74187950713623f6c2f38700aa0f0f247c593718d5217a271cc7170e2a0e0c71c42638d4e098a988c7170a060cfc27d84f7207640b41c186bea48700042e88227062a0b5437f51f98d5e1ce28eac709209d411e2d087151fd140663848f92a0131c1c0134fef82de3f3a7edc33d066618dc14082a512e13f26ac2843e84f3106c944405584f2086402a8fc91fb63e6a7f4c4a50da93f6e38380549faf05b47f442638e2e098a7e4c21900021c1c7c64f378e2e19dc33c8f8f04c7098c51b47018cd63e4202ac27904320ce4199830d00021c5438980550e02561c7ca47018e02172479b470187061c5c38a8713037215dc2cf8f9b1f92133c3804fc98e1241a27cdc16d1fcd015619c8333061a000402a8f9a9f870f3c1e8902c9f371c543898f9b0df23e527cdc16d0e2a1c4c37c8fee80ab000402a8f7f02da3f6a02ac00100aa170c7ca8f3782da3fba02ac00100aa09e410c833906660c342e785a50432000432e87a30fae3cdc2588f9b1fc605b47c44f9b80020ed41e48f9b079e3f9caf4816b1f5710fc2538fd29f370f240008f8d1ef60f2c0b58f851ef2129c21f4f378e261bea4e2c16d1f1909e6000822704f226e62ee8314878f37f43708e0484f306e419c8333061a0004113859500c21c5c38a95f30aee089c27d84ff0706135c19c8333061a26e413c83c71f2a411c1e6903a878f1c4c1e349b98bce0c521e3c9c50dc226e218ac7130e7109e619c8333061a26c2030c7150e265682000c20d0002018413c83c707920c5479b843f062a3cdc25393110e123f5c0b58fec9e6f0ce4199830d1e6e0f2c7f087150e261c2437c90390ab61b540b584a91f993cde19c8333061a1c543898fe302d63f3c38486f9208a156c6fac4a90da90f1e13c806100020f241e38df50e0e411c1e5903a9beb10fc25387071fde05ac7ec404b8b42012a403d03d079640c2030c00100c2086c10690111fce0ccc19e8217007e00041e48339061a4a7c151871320423ef413f8e0509f6069461a853b06b2380c196880720ae1c143678ddd0e5237ec965950710d1201e38a92f105e605ac7e943c7800201b41e4938884f3) (ReplayFast.packedGroup 6 0x3eea2f6c7170e2a1c4c68989350aee176c39c43a9800210fc8c380f123a90596000843f230e03c432283a90096413c0b285ed1f421a6c1ff86ca8d3700048c3904f0a261f3482545138b2a1c5c28945ed8002461c078904f0b1219140258717067a1c5419981b92832412c2f6901f0d3616543658783128215dc2e085bb201e0a94826828119a91e0e38b8715062a176c2bb86cf12711b2e68b86cf1a3d1a6e1d4837b20920ffc2d5867f1a2e24bc68f8d130bb21b2c30487828bdb03c432283a90096000493c82610b2a0ffc68f8d130c2e32ca0b2c43f01e21914000869b203e17b47d0826102c917b60788645087e17b48258001230e413c3e6c41b0d4334ac3678d248d3703c4322857d8bda00048c38049009615f497990488afb412c82785890b5615f441391f704f23e84045800f053d09e601882788bdb00048c3904f0b12012438b859b282a18ac80f869d209217b4346904c8bdb012c00083b3201e01ac9b945138d3a18aa21fc0f11fa1082e22787c281e3082c38480f1087e4164000871506661c4c19c85130ab61bdc37c84d31fce0c340b6869b1f19144e078843f20b2082c00087170e2a144c02486a10b963f649588fe70bda2712350c04b00024044350933f1f191a8622685c320aa211c7de816d1fce134c08a83708a2740cc3638001065a13dc19c84ff05f212bc7e9848d19c5135635783148417082c21f90570b3e1c5407890590daa135482992f10002461c819804b0a060cb427b8513204249e47d1844b0326106c6958b610e16214c8854513890a3f4c01a8585266e1f343dd87c9250e0cb419c83150d2e19dc82a883315fa3e8c7de86a104760aec13d82812b46404226ac7132b81082e38984d50afe15ec10544d581e2012c000870d107e209c41291f70ce64a1c26a8f752072144c7c9919d0d36405a289c5ab00564d840b693fb255a4a2423785310806144c3fe44d581e2012c00081b90b3e461c26a903b1f9a20ac1fc816f1f0920ae94386730e2e1c5438989311a4215dc2e585c3201640dc89786510721135600091870b3e012c38a86d5090a4cdc26a8035105520fe2d5804b0bb219dc18a482ba67e3de2356c03919cd03c618a86970e0e10fc000831510561ef43568f8d0d5e012c07887bd8dba0ea427d8333067213fc7f384d7062212e467c40f1a0421a8c82990550b0a20cc7d1883f01e201d43de483fa0aa408419e83331f7a0aa4ab3482b887e1c1c8194701861e33c2356c03f07f24c1234dc03f07f249a22f6c3f9012110fe1fb843e88ab176c69d443f80024e9203bc2811995012e1e4807708aa10fc7fb804b0b5a3e2c1e690308097012c22a85ad2079126e2dd85ec887f11541e4849b087e16b4322c0010a0613dc34d449b8002140c27b849b0c8a1a6e22294190885191622a85ad8e261aa439c449b8936081c22a449b88aa0f24000832d067217c424d8ca52b0a115400083c90be2126ca0c850309ee1aa4221449b8002140c27b849b251e111434f844a89370cf4281832d09ee189c22486ad04e9115624d807700960f24000832d06721154af445a19f863e241e58f848937012c03b83c900020cb419c849b1f120f2c22a8f848937012c1e48001065a0ce41e883cf205a11562528a38877b3e2c1e7903c80ef0f24000809280ab06cc6a5404b80aa01dc1e483bd087e000451c832d0672012cac243bd8e2a1c4c38387012075082eae0903480ef0e0c38b833d0a061c5419f84fb066613dc389833903720de402a857f07a211542fa86bf0aee16942e2820b00a201dc039806d077a0c5c1568f771efe3e547c88287036637f46fc8e0503d61914372849a841701541e881b908aa17d41e485a10e2a1c5c1c185770b8a3e4427d84f70a060cfc35f8f8b00020ccc19c924f062e082c79b86af19f9082e7c88f7f067a0ccc152820b1f011686000939888ab01541e883c9000210cca628f8a8867167c2cd855b0afe0de4898939b00a201e40368f7f1f1e3e4c7bb85ad00be3e442fb828708661e8c7ca443383661ad442a8558878b0004048405580aa018e0dc85951c7101561e48001067a0ccc824924f00aa47d4808805f20aa018c8108219854a082e1408cc680c71abc234405f8e2e1c4c2e284330d3619aa02ac7a306660ce4989831680a747d49f883c48003015402983c92626014c02f8055041e00047c4903f07a240f410c902c80a7017c02a820f137240fc02981d51f89014e7bd883f00aa083c02f89b9207e15fc81e820b203a115401585a11fda3f847f781d3203241a48218ffd104e20ac8fb9307283e02140b6841100a2014c7f1806326763eda834c7170e26171c0b35019a0821c5c281871509ee3e7c22588330486106c821895925493fbe7f68fe11372017c820883f00aa083c81f857f0416407438b87150372078c97480450b8e3e7c41990429fc30154105805f1372083c81f80011fc13f3e99a8fce9fdb0154107805f137240fc22a883f0056082c00087171fda209c8fb84d5283e05b4242841102de3f8c3198fcf28de073c9664fed80be26e481e805504164074107903f107e3ff47e29043039a4ffa7bdc9b900be0154105820f207e00047bd8fe1a8de3f1638a870925e241127bdc9b900be115402a820b203a041c7cf8045020a3edc96f818b1fdd26e60dc80550bea167c2e68455041e)))) (q (q (ReplayFast.packedGroup 6 0xf140c0852512b2128c250893528f2264a1e2c3850702112c1e2812113c210663be8413901a15321e2c3c507f74ed443043c5868e0e041c3910b20fa1b1c2578a04876f1b3c8b243938ad215cc39786f6829b02bc30587450e8e05341d886e309810cfe44d803913450af68e7940a852b1df48d089e1091a442a13cc27913e20a541a3851d13f21524406877d287a222a13cc279052b27e429589f484f327e41a383810a9a573440686c70efa46844f094312816048405586050f4e51c44fb4263891a0e4a130c5f90bfa0aa20f4c28103d1097e671812916b5081e02c80290f2907762c085d882cf06ec2bb92b1001a4e0a0b2c3450c22143c38f40f1858a575a042c58504f1018e12183b680bf00dc99b404b80722a7a000c001009628e4196833900be0fb4252405f80c6017c82440638002012c51c832d06720fc41038fc880bf4754823804a80a71c4c2a9404b810a1154029804b00be40fc12f8f8c80bf00042ca80631f120fec24d81672085012e0298455010a012c2d6903e8097014c22a806300960004199833907c23e6c26893ab19e1014e078845500a6021482186970629014e078845507c2017c1f0804b00020ccc19c81652246014c1868cf082cb1724a0e40f188aa03c42bd804b000217dc2d3816504c6077414a901b1f020de4130816d1fba1c4c1f084d11a4224bc1048d19109a1b94814429588aa05940ee80f10cf2012c00083e1086509862d386790af6012c9c941dd84c603c4042902d203a3e2401585a70cf215ec0258001065a0ce48da882723ee09e4a0f8f9f0822098406b88d703b9098e042825f07f2059e01f86370096000419e84fb0666579ca9f808f201a3edc1568069050e385456181a501ca30da0b2c45502ca059c12fc03f00da0f941e2416788aa05942d380f10cf215ec02581671f0a1764412867304be1e84805425f8502472a0b3c16700960abc7fe8825106a209c8fb845502ca169c07886790bee000419e8333250a097a0b3c04b055e3ff4412883508aa05942d380f10cf217dc000833d0666059c12fc25f0caa195c1f0829484bf09ec140939f1efd059e0258ffd10521eec4128835104e47dc1bc845502ca169c07886790bee15ec04280010e1a1c4c015941f082610640b3810504c6250c32a86530e8e353413d82810a56116c238939f1ee6097a131c7130002012c22a80f10cf23ff441487bb104e47dc015941f02ca059c0828419082620941bc85a70bee15ec0428262852b18dc3289313054a332a131c263106a1c3449b86571a621d1c13d82810a5a152c238939f101a3dcc3df42638a6e116c3ab88110a961ab20b3caa11546185c54c86510579059607886370af60214025902d10663e7c7fe8827104a47dc0b38f89250a1214025816d1fc60594822865b1f9d059e078857b00960004a09806700d657b2078c08502ce40b4820800128323e7c0188295207e098c80e833f2086012c7fe882723ee03c219fc7130d1e1ce214ac263203a0004a0c8f9f0b36012c38b87150e2606e434f82951f12041c19f900d0b8215dc92e8893113a229431f9042867f041c38b871300ae503c3ae86730aae4ff48214295800256720b3c04b00021c5c38a81b90706018c0b3903320a650642cd82631f4617d42bb9021006240442d285c520aa0a0414a833f1f190a5608380572545059e38b8713052a17140b3405fa626017a14ac4d5052910ce3578d1c867f0f94a6242958bda167c19f804b00021c5c219905b283228dc14a85131f4e3e442318107152d10ce02580011ffa209c8fb8645086600ac0188f8f277e3e92219c6450afe012c00093370d36077c2ad83e122463f5c219469b8096000419684f7009201147ea819307c204a45af4645809600049d18513004650822f6c085037240d42cd87072621167e02581b90b3e0cfc866859b0bea216a19fc3830e2e140c19f84fb09ee06e4811859b0d7e57ba2cfc04b0002209c8fb859f204650647ce803101e3507c20886a301e1167e41286730372167c82d859b0bea405497a924f1fd5167e02580010cfa167c1f08d1c8b3f2094339859f07c24c4a2cfc001067a0cb4351827520264efc14091cb1f1d1156042903d00c6412422a8085207a018c82483830e2e140c19f84fb09ee06e42cf86bf0afb1c1c82845138e2e54ea22ad04f0e061e8c828443f8b8e19d21d4c06b2ba503c638b90ca810b03c481883a90b2a10fc2c28085006a03c4322804b000206e422a8513090a4cdc3e4928702de3e2c01f83fd260a49bc7f2880520a1144e38a86d488ab048438b871509ee13fc257904f0d9612343508d3d1272183c22a8576875310fc042812101e21914025800109ee13fc1d4859f095e41242d5904f091a34f4692860f24710ea607890490b5610fc2c280f10c8a0dec02580010e2e1c5438981b9075249e42898fa10cf2106c13c904d1a5624d44998d2d0f92181c2bb87470b861b7c82843a98b5610fc04280f100961c5480f867f0751144e2c285ab0bb2209c8fb82791f4110fe04280f10c8a012c38b87152096166c31586770d3a41242d583a9a472121424686d5209d059638a859f0da90216000843f230e0594242804901e2191402583390372413c2c483a92092165465185132596412c2f6841b1f4249e480f857d1f16016401593610fa21d9404281052aae) (q (ReplayFast.packedGroup 6 0x17ac4fc856f0ad20b2433749f9a4ba0d842b78569070600541c3801b09ba14f40d3872d01f2135c3378cfb242d233e467925c9113249449a878b128113e692e871309f205e43a18889140e27e2444d25d0e2605e44448a178a4227e639891bc911322242b785610c5649741a9856f0ad219bc162871302f2137429e89f8912f247444b88a2940f148c23349f9870e4f248e145eb8ad215841c18015001a0e042f548cd859e51ba27cc4f9119a15bc2b4866f067e2384117850f0a56151440691a111760d3c46282c51156073413895f924ba1c4c1c286c72b4e22ac89581cd066e0bec39883c289f315bc2b4866f09f2006c00680d3035e08bc2b7856106960b144ebc62b04e913e62b785690cde08bc92e836b0e261d0c1a582c500c6275c27c8341134e27e4a21894093f311048e0894093af018c00a801b0e5e03e44e0875f12812716ae4854c9373536c40649a3800209c22f5c5eb295d266e1e483c512871684af4493d8686090c0c4493994a2018c47249378f9a069c46b892f0a9624ce296852f124124be405880d2332468448493a70bb2294246bc001067a0cb41628270919f1c4c233889b8e621e0a44bca352922261a44ac0e5223922261c283810a46033c22248198c262062441c2c50b1121be2b785610702210c316844690b7039451148559166018c4c3485380c6228a426c3830702213484883cb079f0f3c846484d87060e048ae80bb22d51f8e2a387e31021211e0a594b6907f0f24271482b826a12ba414c8a327ba25923fed4cf10191cbe0bd872e8fa323340318a228f2b1cdc49687950e6e274c29581af035a4fdc39785090322148c2908547139a27a44eb880d0d9e4684404928b12a61814aae898e8f9b143c2868a108f4714ac297890a8f43039c88e47958e6e22223c1c1790a4646f23b2c381070e147c257475d8a221434464474f90161532256c35509591d1e0ce94a50e8b038c4bb472f8e265342347c3850702189c347470d8692462237bd44322551b9616e835b06191b8e20c86228d97018c0948a2c8d7f036c0cc46ad945a018c46746a1a23a47ec3bd469b90ee224c893887c8d1f148c067844a8cb704a4ae74657828605a40d280db0215194e93285448c8b086c0f04609923a29446a489c08bdb0b148f045d994264d344b445c980024004829905b1f4a487481145a593fe018c463459f8b3e283430b89608b3f183c30889588b1745348908245216916261ae9298894b091425245538b664e8226ac3671b39129620d89588937069c0ae44898a7a141a238c89d1146184443d4433a24a56d21bbc129070a0e04a388185068602ac8f7896484c71b3c50241c78bee47ca042c5690ac217a2031c06306ee10cc042833e81770f4486c408587021534406877d234202ec4f094312216502c01680ab0b12181422382630fa21d3c0e380d9132607344ac94811119018e1bb8085079215a42b08383002a00341c0915d206240bc1e2908d00b20f3c8af85e9264e1aac34e91632292458419f854d101a1df4a1880ab020e018c1219139293621ea219c08507920054006809106ee021423883c90ad215841c18381211a423c1e5843288e30ddc49e841307021df48d084712862502c0558605088e24d2238c085079215a42b08383070202ec8ae83cf086717bc848437786ee0cfa15ec2bd13c1105eabe862286ef0ddc1c084170a9a20343be91a113c250c4885940b024202ac36386050f4e2254a408470882f02141e48464878b0054006808c864f06d40db8326876f0d54aed4377867e044e089854c852b0b1c9cb427989121f0a0d9c0e51039059e2f3808a810b021419f414d869202c616e9394810b15340a68085016209e41c0880d0efa468414a89e12862442ca05812101561b1c30287a7088e118c44a8a2928fa1b1c24d414d8162153440680bb8efa4684a18841b281502162a6886f016209e41bb880b101a1fe43be91a1052a2784a18910b2816281409080350156021436385890c0a1f2426c86c9140e264c09185291406053405d89588227563c40640b1867e10cc05583c504f215841c28573070202c40898a0324e21b541db8a1682270cfc1e280ab01620e0c1c0915d04f20d1c28e83770a56152c406877d23422784885940b20fa048401686c70b061b24302844710de28144c984d9140e048c1d783b102262564057860b2685044e1c08447017751e449a40b1867e153419f80b1017a02ec05b80ab078a0d1c28e81730e1e202c406877d23422784885940b20fa048436385830d92181420b8609112621ec441947907060e048ae902f206215bc2b4856106ee15cc29587c30226129406c8167227206cc03285b92685129608981b10b161e4c3a283b10ea50f161e2833f08671064a1843c5867e10cc13c83470a3a02ac1e284a5111a135444e86af112614ac2a5880b101a46648d0907d112a136444b85530f1621ea2a9c88303024e5c43e959b114a144e39b81ae89ab0d1c28e95e52722183c2769180894b0e1423190ab1126115444a44a38d9e57321e2c0ab067e10cc05b80b5078910ce28e856f0ac21814351940b0c561ce443084370e261f942a585270a5e14ac8de817b12150f1619f85610ae60f14219851f0daa126e2a68347101a1df48d089e120fa0484238c95d133651e449c44558d9e14acae64433867e) (ReplayFast.packedGroup 6 0x128426c849900be1cbc1c987c902be009c9438805223500c6006801b01aa0ff42b7856102ce18bc1e4833f02ba0e0c1c0859f22da45f48b090c5212616c401885eb020e0dd48a845eb911a21ec451929d0bb314ac3c545a5834e23b20b3c33f0f2a0e0c1c0816707fe179c2d245c98b0a20ca0b3c00d002a059c16a808a82cf003400a816709491696444852d128d15fe128854906b2203452891a10bb112960ae856f0ac218cc3584471802a532222bc403038f0d5c32880e70fd500d644688a30c2e21ea015c4a50b5a172422b84a50ade15841c180150702006c015862d08c603e41e281a712861692015c4710b9210442528383070217ac4cd8411000205741c0802b206e406c7f990330cf209044b0846312a900ae000815d070600d401590431fea19e42d3857e806b161400090551ffe408433d92570482071a015c5850002057400a85ab00563fc481280370cf2477a015c5850cfe15fc8ef8001005600d47be8c731f8d17ae000815d07060e04811904120b6400481a90530cfa16c449244718b92115c06d84a509ee0cfc1c1838507020abc23885eb0d4e112c820903520a602ac1e5869e8d4f15bc2b086a70c5917ae22b84a50b9213dc2b78561002a006c231862d01f2069c2f5447188ae129415785c901b613dc19f83850702181422580ab0d96118c9e884708d970f141c283810b9213dc302844b0156115c15780db067e0e0c4a1869fa7a2222a2e4c457002a006c18a88b3094a115c18a856f0ac218cc34f85c90d521b2c1fc83c48d97000411486ca920327c44aa861713fd17263548381206a0e0c820815d002a006c82983cb0b9222ce16680fa8d3f003400d80d488af129434f8467067e1a7c3e6856f0ac218cc0ae84a500020cf41998713070219dc48085ad0d5e0aa449a88b30a56151440591fb129216c422b8fad1f6a3ecc4978241126e4fd24a4c0010e2605741c090372006415481283cb0b5609049fa857f126f25a43d98948926b057419e83330552416c7df902308ae0a144bb4901870624d4820469f870612944808fb70d3e410418a89358d5e0e0c0008ff51f6e0574821833d06660aa480e8241050a2522480c4a512020c541c3815d070a13ec27b8fc10b620e047da8411125f19dc0008fad0b5a3ef4492c3cb0afd24061c28383094a13dc389833f002a0e0434f844b12022894511895b0a5a143c2a2880d2342059450e846313ea16b415c894292030e141c084f70d3e112c2528843062a0e040ae8457206e00542318901079a0ae47c84901911603940d389048d3f0e0c0ae84a5067a0ccc2b78561070218b434f86a708c60aa41e2894313ea222c0738974894b13dc389833f02ba0e0c1c28381094a110c302904d207a24047dd8457144a288c4ad852d11f52406252838109ee0e142228015003628e442148fb8a1e0d1490444a58ade1584319904b001a006c06a80010702036481884a51f4123de00080d90482407a459ca231406185c4ad4861867a268a3aec75d10fa0394477475d81da039c43b46cb926a250430b892482bb0cfc0ae86cb0eba14344e6475d8d96057431b875d0a5a152c48089cd135e202c4ed8dc923f6036c88e89d28d27261c50889650d2624720aed3f70eba14b4365815d0f2a18dc34c868d0f9a07bc2a5831906b20d5c405880d233246844598861034e24dc49788fb236223da430c7cd001a006c06991e110c2018c38f88c90c2e22ba459c52d13de261c0d38063116524be3e6892e93df4e9cadc872a925f24bc2a54901aad22402472c13f032522966fa82f48ebb05743ca89ef14a2229403188e5069a1b2c5098a2d07021d741c18a170d220ffc346850d0c6e15bc2b480150cea28942958403101215144b4880b238608bc8fd827108ba574c06d85889473069c07c4a2d8d32057250bc75d02ba1e5450083c502ba1a44426409181222132503c52b1449276e3888637101620348cc91fb0e561c9419189cd13b6274c201943b08b1233e2968724913702dc32d48618f9a284452888e112ca14b446746cb82ba0e141c086cb0eba1a34a7d46cb82ba1e5431b8385070224e4296875d10c214440f7854b063220343be8189030e02ac222851f0d9521863ae815d0f2a24e42968637070a0e04470850f03de152c18c880d23421c7438f86052b5a569a3aec69702b915fe2bf803723bd05760ae874289f315bc2b0862c82bb057444d925d09f205743ae85610ade18b419f872d0c6e1ab42a6880d0efa281c2388a170c22218250bc96528aa2382503c0270a9a204442289f98e0e1a023aec15d24ba1cb43ae48cf8ffa151244dc8db00c629223aec4f90ade1584316833f0c6e210c399859f004e1d7446d8a1d113a4f6c4b0475d8eba2594430c063115d1d763ae889b02ca0d1442f8861234621143f282b70d021514439888d0e0613b405e93689137228c15b89c48b3f167c52489650c262842399c385070257422f5c00d070a0e0400d80d10895057692e8713113649740ae84e302f21c4c29091bd0a7a13820aed25d069a05e41b087130bd60d04399925d003615bc27c8239034e0a6c1c1801f002a0e1c26e853d0e5a135c0f6815c8e6749743898179142d17ae92e88cf09f2003400d80d50bd605e4389856f0ad2007c00a857313f2148426c94a10e5e46f40af82e90e664f1433749f9919e))) (q (ReplayFast.packedGroup 6 0x5201ac00d125900ae006898e802b1d0c006c00d002a069c02f4015801a00ac19f815d002a006c43b889301f2109443e875d06aa4fcc451401fa8860ba2006c00d003e069c19f850f0a1205e4015815d002a006c07c8425006a1c4c8de853d0a9a202c8cf8896806b00340d3833f06ee153200fc00d034e00d4015833f02ba005400d80f90f46152c212880b233e46640b3801f00c6245c477890b056a190c1ba90e080c7152c405919f07060e1c3a3875b06aa050c4b891e312f614f4a0d401f8eba1d14485400d801a00d439c400d805608ec0ae83830e260d840d4817b2946150439783cb10aa11c40d283750fa24b04073800d21d6439c86d90d725aa4962006c03500560d2c00f800d08ce110421c851f04ea04ec19a93cf134e018c45d447182ba06a4389836102f6528c39783cb08e111062b78561086e18aa1e5c02b069605742b4801f002a00342b982c5084a08bc042834106060ba49b391c12886110495c43c586b64eea1d9c52d246d0e4e1ab95dc810b0d7416291d8806b0cfc3ca802b02ba02141c98035127214b42a4880b23321f4484d88551eba2504015815d1eba018c4554393810a0cfc3ca81a71266152c1bbc80b233e46640b3c02b02ba005400d80f9084a1a6c0b38a251312449c490416782ce242c8d2897682cf06cc84d88ee810b00ac19f87cd0d1e56ca01ac8bf00c62702015c02b067e00d40428063115e236c06ac3fb02c9021602f88e112ca4f6c5114035867e1e540158843127214b404288af11c2143c1a2854b101a468401a934d0e3a181446487332b4d00be18c916880570cfc015879506ee00bc41f81a70a9a20348d080d508c62424047953d0afe059c1c9885b1145059e0b3887a87270d149a6907d140903564aa89ff10b227da015c375034e0ddc19f854d101620348cf91a1005621ec4b288ed12ba41f418c94a512b500ae19f83770a9a00ac39c880d2342202c8cf856f0ac218b4006801b0726228c52482b70766167c06a952114210ece3c1853d07950e4e0b2834520fa28a21c2c6cf2b690dde1bb8179005614848de81a7067e00bc233879508ca13642a143778726069c290833f0ade15841c283810c5a112c0c587650d8e0f1426c854d101620348cf91a106ee0f2c28783b30e3a23b44ad831927a90f2e48e8a231db228d21e2c469005d0e4e0d3833f0f2a153440691a1072621ec1d988a287270e4c2a6880d23420ecc528891d05aa288a1d9c521070a0e041c3850f068a56d438f86c70c0a5254257439392d223b416a895a86ef21ec45182bf8a1e56d2131c3750451059e072895a810b144403193d71051017e4298872806b1df48d0805f10522382017c02f0ade15841c28381006a21bc31694fa806b00bc01a833f070a0e043ca896512d2143c2968063115e53ec3028549101a253c8d0928b129a1b1c36782dd2596257201ac035005e0cfc1c28381010a1114223927102ce142429186050f2a023c3568549101a1df48d0805f06ee2382042c035057e0cfc3ca802f070a0e04006801b01a253ec302802b0f06098c29380850ac200542b9801b0a7e03e426c83930daa28bc5288a2512421b3c07290ec872702141c988fb14450e4e2a6880b101a467c8d081b3123a143c1a2871e857f003400d82bf01a10b561ac93d4857f0e14017838109f253ea131c1a70a85077e2879532806b00bc01a81670156077c4aa89fb10de222c0d38905056e098c2a6833e84c7204413187752ab225d2131c15d10221dd44d8810d1262036c10bc1f11c85077e0ef80350ad215842f4884c83bf00bc01a8167002a0ae20b3c38109f2111a048c34328e1023e2968a0680bf1c7ca058345115d00d60478035005e00341c0801b01a2017c223408f805e0e141c094fb006a017e1e2805e810b21ec47d88a280bf1a744264035867e1e5401783850702255450089ff0a5a143c1a28063118e53ec30292088063143c2a5402f80620e0c00a800d070200d4048916d22c200bc047805e805f0e0401a809122c20e0c8b68085006200bc10a805e805f00d4048838122c2059c06c858d02ba45f41c1916d010a44f403281df043a454414085570f3e48d401790c5260643a4153935883bf0e0401a809122c20e0c8b6803100bd059e01a8091070645b41c09161010a00c415f805fa1260f3402f4091810a15bc2b093f8810b15bc2b08633006a00c41c1838122da45848bb83cb00bf27c44aa800d0036035496d888a806b00d40188015001a167c48084a505aa024201ac33f00be1e543e6803512ca25a429685451016253c4a6835b05ba018c3b185a5115d00d619f805f0f9a1e5401a8a13142214b42a2880d234256d44db86c704c6264c16e80632596232201ac03100be15842b485ef067e1f343ca861714a214b42a2880d0efa0cfc30b8a510a5a188c47081a7006a1824349405f810a00c62b78561070600341c0801b0792059c317803107fe017c06c81df041a085c06a84a107260ecc8af90c30b92453a1c9c15d218e454c1218392876715ec006801b01aa0e0c33c8a0d12c2227405c90c1216e0ecc85844a182ba0e0c1c0916d22fa45848bb913d2a5645421c9c15d0702458c006801b12b2106c06a90c680bf0e041c180310ade15840b3862f079200ac00f8015070a15cc2cf93f722da45848bb858d0e721c248bf86d5090a) (q (ReplayFast.packedGroup 6 0xa5e006861c847f00349074209801a4aca0efc00d254907760068576804300340104059807e1912014c3cb06721c4c19981dd03be082402c80290ba200041108093077a0fd42d0420984120c34a1641df805215f401483cb0e0e00040ee80290ba2088404980591f2a0f441fa903a80bf143c29694450a920c64a8c405983ba00a42e88001065a13ec19984f700b2017c112822106ea06b40d2806926b6077a02fcd1b03ba0ccc19c833f0e260774690852d1a3e143c2a4880b2332016419e833314821c947698cca80b300a40ee85d100020164112805f06ea340a02fc713005207742e8800100b208946908d1f067a0cb402f826f1966045c1a286051a36081e287852d2411017e103802903ba17440008059044a1c4c6908d1f0316084468d8b5f26ca143c02f421180860f8a103c0290ba20774000823f00b300a40ee85d100020cb419c8067040e08843e08058840f019c19684f724a6077e9a082b90325077610383cb0052174400081dd0452077c1c082110e26067c1c34207879600a42e8800103ba08a40ef83812a3a171c7ec82110e26348468f8ccb2626140c27d84f709fe57bc68a86512136410c8018f911f8221a42c081052342346c1038165052d0e061e580290ba200040ee82290422077c27d83330e260ce41c08071034a0e1a0eec06b079608440ef80290a0613ec19984f709fe077415c925323ce02340d480071ddd077621e8fd900d64c4c0ee819f259d07761c195ef283a000433e81dd104e0fbc91a8ff520c60ae47cf41dd80020774383900687df00044138825246a4a1c57e8fad20c60ae47cb421180524c4c38983ef042247e41de43ef8052140c27b843500d60c541f786a305720234020844b08c910f638b8713087d10d601493130ba2000411483bd12860fd62208001065a1c4c19c831509f21a8c17b8ceb19da32b467381170a5a10d43c58cde83bf00a498985d100020cf4196833306720f2c18a83f5045210f41de89430d2e1a8c27c84410dfe0aa417b80db0e2632b40ef8117034e10d406b443d801a00a41e585d100020fd411481bb0e2e1c54196833919e207fc2bb8cdd29be138a1fac02926260f2c1fa83ef00d60ae4271800d067a0cb4000826f00d606ec38b871509ee13fc9298093011a07d40f880410aee12bc2cb81171b050fd60358315067a140c38a84fb066613dc38984ff0d2e0aa404982b924a613840fa81f123ce1be40d4819f09ad0fbe03593130ba24c6425243cb86ea1bfa0efcceb19da301c0ef8ce6870716a42d3906687034c741888200847f0894196833900b30bd466e405380a601646b8860f1af5016630b86111cf5014e73e8d7d0c263a92014c02900b21aac029405980521c5c38a8059047e16b418a869d06ee000419e832d04e211146564377801a536487a423f80020cb419c838105ed08662c78076822f00041e58ff11f3a0914811405980b200a2030cc81068a308a02cc06100d201640008503065a13dc389833909fe16b418a83810e7a138c34e82f708920fd4257803d022e045436c83830935018602c850309f60ccc27b833909fe16b427083150702138c34e844907ea12bc08b830d00c24dec26b411780d608543e040778d3a18b202cc333067200ec935808d00da01a418684fb09c201849f2402980020cb419c854300520164110806b00ee0bd415c8fd300023ffc810833d0a060cb427d84f70e2613fc7d1826f23ce08fc6be8d7f16e605ac28e8fe71fb235e482c852d0a9220348d08705221501de014800100b24e741104059812600a60008fff20420cb419c8f8d045200a402c82f720ae4ef466e87930ce601dc08b93131285045e81080011ffe11046568241047e10f203bcf8d0e2e1c4c808805726a6155c82c90550ad2170c81f84a107221a5c13d866c80b3016410c904880b300047ff8f8d005208a4810903f0ade016403b8561206616340b781171fa63e8c1bb905907de1ef21bbd0d51f3501de810833d066640441bb9059089a170c03b905484333e34199833904324c4c2b4830e8433000411491f5043240422b7c4f912850866000822920420cf419981e5062a1a5c10c90548ad308247cd456180021c5419683390ec2167417a86d68a871c4c8fc9048887b3e8c21e905289f31c542ce8fe8894b201c82444a1877a4122238cd5d154a039460e444591ee412a1e5c001088a0f2c8004445848208fc7d2444180020cf4196826f087a218221cc001067a140c19684f7088a50021e5c2431f310e1e6058d21199600d468a4077854a01da1c1c71506661c4c19c830f061a16f47ed438180021c5419683390b222294513437786660ce419fc6dd0e010cae09481848473003413a8271013a489a105c361147d06c619a832b05e90136026928f272e4e020b3c00d0b3616620aec00925ed023e00694c712fd018e849816f220900d684d919b224d00ae0d8858d006e4d0a00dc2dd0ec50056299871108de142c2a2880b23321fe4394872509760c8c105400d867e018c006856f00362314015803506a226bc16e801502ce0bdc895800102ba36ac11c959328ad005600689e90d8e00ac00689af05ba018c4628351006a15842b9850f0daa04d400a82f5011e073440695b712a5059e1c083870a4220aa0aec00d0359023e047854880c70034909405f901a514a00ac33f0f2a) (ReplayFast.packedGroup 6 0xcb478d893f037e06e417b82f528a21b1c0908135286e22a22f7c3730bdd17e6005801901a117be0de81bf05d516764d286cf1331149e0de81bf06960baa102c34b001606f40dc801905a60814aa145098c56550a24cc1bb037e420224bc9e312e60ad42b8856b0026006407d866f139e039c9aa444382f20d6c1a691c4886b0d8c11782a902f20d4c1a082e305ca059c06180c900410fd60e7821e8707199439a429383e249220d1cb4f20de41d4083909c81e302e405b8b848117578c5568ab70c1e2ae2021d3f701160d74a49822f069247146e091af23620e0c05582930346464ca2181d9008a0ef431b8435067e010c06780c70942110c0788b6f01e214b41fa84970a1e55445f080ff16a5125ea238b4881e31444078852d03de152c18c89b881e3144424b880d01e23baa24bc54b0a5e462c647444386ba08bc31b843d054601d40d2852716ba14442a5880d0efa03c40c4831903de35421fac3f50a22143c5fe43f58a9620343be83f51ee203c45ff43f583de0c640c48bbe808708bc04591b107060d748d781a32886464c0228349238a07646e09493077a0cfca14804307ea119c061856128720bec03a879b0b110bee17d907f02de43e217dc16b02da41da0d1c38306ba022c11783491b82010ca49826d05f6165c1c38443077a033436a8cd30862068c24c444384da0bec2cb91c5292617e434694250c5610f406781a8870f0aa41c382a287eb4ae42f58c9285270d7404591af0526510c025429387060d7411783490116010ca49826d05f6165c14980c7019a188425083bd07ea50e4af0804a8527010c1c1826d05f6165c3638605088602ac1ae808b236208bca49862b0bf20ef4064803914ba0a4c57c4443870602ac1ae822f0692370404591c5292651b419f8039084a0ef406480cd1b6e549c59c8a690d8e18141494383811646c41ae822f069247140219493272e4704137860503ae0e0c64980db087a110c39b8627092e00e457a4497892e14bc28482510a920c641ac880d29323baa284c5090326537224bcc6d0a1e1c3c6378c6318c214b4103918b08060c741a3880d26562d243f091a12942107438c848718c9110e04591b1045e47041ae83831926125ca668565272e0d24137859b238a075ca49843d0086110a24bc35d069208bc8e0826f0706075c04591b1192647149cb9493087a02142fc868d092d13ee08787770a9512a601c8b0a87070d24117826f03ae0d7404593971b824714a49838302ce17e4346843d092f0d240219397045e09bc2cd84438c5648040d44383884a01c40424043845e022c1a4835d0086542c175d3f70681010e1ae822f0086464c1a4808b05d60d040bd8496808708bc1ae83830c524c3c151858f0ab6022c9fb91b10086524c1de868d031604ec221946f282206a405087390a820f0a221c5eb26cd0e0e1ae808b27ee08bc1a48dc1238a010ca4983bd0bf2062c0ef8589087a06a2045c34906721c5400082f7011621842cb86d506920ce400082f509520bda045c3490672000417a82f70e2e0cf4281871509ee1c4c1ae808b0316084406b82a90546077c1c1859d08861a5c39c408b8e261ce41a4833900020bd409082f70e2a022c098803d026e1b54a968597045218ca045c35d06920ce400082f5024200a417b871509f6022c095812f022a06a436a81a52a5a165c08b85ef05421ac430e862e8bdf0884317408b86ba0d2419c800105ee0cf438a808b0daa52840d486090d1a045c2f746098552290c21e408b86ba0d2419c800105ea0bdc19e85030ac654b436985970276045c0d386452872008404580a904420a84304464580020cf43898229198632e465e8c030a5a4dbc60a880a8c67045c317ccc119724b9c5ab460980520ce400082f505ee1c540d481350daa54b42cb86b1022e182430ec3f9290518263898a8d198632dc65e82d5180517be00087170e2a077c19f86910442248a2f5c00f000a034a2e4c20d27d916b638785150f7d16a6350943c8b4f14c41d5845e84d73adc0d38c6b1dc22bdc1358ee905aa3b32135c1a718d63b8457b826b1b1e1664700852f06ea0dbc0bc87131dce143c1a28549101620348cf91a1269a56d483e8ec30d8e395c76a86db0afa04d4a5092cb066a0ef4398842d1d9a11e407291e31db509ae0d38c6b1dc214bc57b837506de09ac7748ee70a1e1524405880d233e47ec8d094e11c02395c2d38ed520fa0c649ea8ecc8b4f08bc998871329265214a508ec3077a18dc44a8ecc84d72bdc77081a704d631aa2d2c1b30b4348448c5426b84d60d640f782510c6e036c07184251c01167e3bb810e8b3314bc2c0d3d329c115fe294936e8afb005c00885608af71bbc37481dc8aef14bca70426b8a222efc766826b034e2bdc16a8c6a84d71c8c3a04167845e0a8c8e1816704dd096e12d826b068115ce2de86c103b90f0603983c08adf4fcc18c95bc83d316bc0f444318bf60284207400d801a10c22b4c00d2969158600695028a8700349ba44f9801a5522252c00d27d11286006940c89370034a3d444d801a5452222c00d16fd1106006897e887f00345e94267801a099a21ec00d1ded10d6006955a87eb0034a7143ef801a4c5a1f1c00d29ed0f46006949c8797003499943bd801a44321c3c00d0b310e0e006943287030034996433f801a51aa199c00d27cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3324683844d1a2118be14b81a48aeb00e4582409f86a2069c0bc8575013e0b742cbd4a1026a0d4435d858d84b20bd22bdc039167115d697e873c813f528409a82dd06a210ec17a80011b56027c2b8833f08f915c616e843b1c4e0082194c22f06520b8c13886f9008a00822b5d19f233219b22b4c0e527a606622b1c42725c6491a0e3c44d09d2071a28cc2d1039a5632284c51928a513261a395bc89530b0c3af44a585420274a974077806e01da24cc36305924f020a3c35b0592515c9e281f1066a1b740a382a4889b0d5c32881ee888b189c2f644418a1a514a21fc4a91ce110f62cb85fb031d002e005857a886b002c21a4239801608e2047c00b011d0036005800c87a3002c2b443cb801612921c0c00b08990cfe00584448667002c22042d7801610fa133c00b04cd0a5e005843c848b002c1e8423f80160f2a102c00b0d3507760058380837f002c19f41bd80160cca0ddc00b052d06e6005823e831f002c0ee40218016008203bd42f0b1a4dfa00ec4030c79002e0058077003a06ec0dc818f0696550c9fb869304421a7439c418f835e002c0dc81bd00ee00741a9826f2a861a3c00585710ac60d4c067850880ef24ac0dc800b00ee0d2c0de82710c0a06fc49f818f01561b9c0d388a8837f239c495893f001606f40dc8077031e0d2c05582710c0a06fc37388a8837f002c03b834b037a4fdc3498945031e02ac067893b10f2091410294530992202c493835d1829063e00581bd03724c5403b40198c22143c8d1400b831e002c1658730802714bcaec400b86ea1cec0058375031e0b0c495400b86ea06fc389818f06d606f400c80130016126c1ba898a837f23044a889e3110a51f44f2418f86ea0b5c39d818f06ea49041b681bf0ad6158c389857502f6150c4c542d7831e0b4c168892a848b143c504418f86ea063c4ee888511fa27944b98577233e202c24b89ce831f063c1ba89dc831f18bc0c788b1034e25ca0c7c62f031e22140d38870831f18bc1ba8951118209140c7849913d646b44e7424586ea0b5c35786a512a2004c0dc801901f609144e7462f83021ccc1ba862e8e670dd4442424581ce4274874824501b11cc61ba892a8e5f0d3c97e471b83a252c2183d43d27ba36ba180c227007e088204cc30706020d0202dc05b0132499a38bc5c705424d7a380c2e3275d1be616391c28db3002400281628d970fdc270451786ce1c6a10cc51f0431096e000825a8657145c19546ad82f65602197c32f19f51a9e1598bee8cb3000432c4573837e15ca345c68b26191a8601e935c87070dac1c1457d801215f21f1c35b24910cc619883e2886309ac5df442f885e10c202cc59500b10cb619688608beb06ec2fa469f8c42525a34dc17b29fd099e064826686770ceca55448382f24f2219bc337090519162c787888c7b14c4a8d45f9868a51d2293c58f21050f8e19e83e28887143c2938d45088630645508d350b1303945f3854c8a4f143c2218c19154213942748d0f0a4e354429e83611a6a03942a6880b23f633fc22e86f32951149e287844318322a841ac93d51a69110e287851116da069c687427d845e374a102c6450a4e16241a582af2a8606f40dc826f040a033c2fc896d0d3e110c9fb86930376069c31e827d0d36267a13ec27d05063eba34dc5630ae218ac4c881bb0d3626a234fc5710ac618ac9fb86930376069c31e896f138626d44dd83570d37143434d45f9840a0abc0de81b9069609bc0678019053e17e2349c1bd037e1c4c1b08340840b1a4c4c28205113e0ad45234693855e06f40dc834b04de02acaa186050dce22c44388205056a23622c4c645037a06e4157869f0c0a19142b885630d2627942c4862b055e24ac347c00b00261a3c04685e71e351a6e0f78281050a1a8c86b46938c8a06f40dc82af0d25162605580cf0dce2302293c645037a06e415785890302149c4f2869b0f0a218ca0586050d3f464c4c5469b837a06e4a1880ab0d2746fc4c545278376021429382050e263d6a2c4c6450ae215ac0dd81bd002606e41578693010a149c1a585890e2609bc33592b5034e0812349c6450ae2158c0dd81bd002606e400c82af11820d4caa1826f019e18ac34682a7054a0da407c468f837606e434e82228cf30dac1a04645855e01dc322466d903a0a149d3452786ba149a322c2af003a24aa319c2b101ce212a317c8c112a24f6c4e7461d82221dd4408854c899315dc07184c88bf306fc0dc834f05e90e2e287884686cb0d941c543d781060f5a24cc17b093117be29780308b3b0a1c142913689331c4c1b691c4892f143c8c5401d9e3601dc0dd81bd003a06fc2ce89c70bce26ac24c86dd092e1d7c96c80db06e2067c37988fd21f627aa24bc077092e221224cc8850932125a2ced4d90016004c576407786de01da10cc463294d01de30e85ef00ee17e4440800b0032086406881170c0a501c45b42198bde00a403b8713034e08642ce89a911e6127426c899c843317e403b85630aea17bc36b857103724014813824120ba086478d89288c3b17bc03b85f911021c4c5268a3b005218740d3891906b24f5450f461d8ac615d436b85030ae2002c00c80d111ba045c05a862d29d23ea423192710b3917e64a580778c3a17bc19685710ac606fc0dc82f705ea514403b86c7024204d42fc811712c650dc456461d8bde) (ReplayFast.packedGroup 6 0x25e471e8d610bde143c1a2880b296e07bca228207028a16bc36f860b047a18543f682db09bd15ae158856b1b9a1f0640585ee8f7b30a41588c3e8f470f14abd83e28653077419445398a72190c0769185224d0de61bc8b2f0a562c6a1bfc34b25fa09140ec94f486f30de4597437d845e3d743af863701b6447208dc11b06f90de6581837f06f11e5683e91e926dd0dfe1bf81a715051e2608d82c511060cbc1bec07502c50de6aa88a6716660de45598b1b23162b8440684c90efa468430289e12862442c09080ab0d8e51e454e437996660de43c4873716050de659a8b3314ce1cf41be880d0efa46844f0910b15e6048436383788f13576459844bb86920b74aa2437f89762cbc59987a314ce05e43ca8acb0f120dfc3898af323622b823d1cb3316061e54565850f0f120d2c1628bf9109d1e5658d879186aa03b49f9478996062cbc297878916622accaec8b328f131cdc1bfcb3506fe2b2c01a8b1a85130b74144437f95c22cbc3b28b35032a06b4299837f15e6142c6a482dd0d762c921bfc359296e51141bf8af28f071ff4a324765832a06a2299c2c5008512ee29c8b1a86ff1b740a183c486fb1474a29437b86b6006a1bcc70d15c10c96005869a80630de43c180310a220dfc1be83250e1e05cc995852b2b4a28521bcc32509761e0c018851106fe0df43878173265612141bc837b0a9a20443ed93a90a6512ee3c180310a220dfc1be870f02e612ec99545338f0614ac294879114310c963c18533064a246c01887830a220dfc1bd854910161fe43b28143097a28cc0ac89be8ecb00c43c185110a9220343be837f06fa05cc995831f28e228ac0c388110fb60de41bd88a1287a4ea450789fd072a05ac7ef475d8de60f12192c7830a5e00c428887890a920c9418f880d296e1df40b581868e67244c19f45ad86ce1bac39a457f88fe53b2247d4a308f215042bf926088c31bcc1c1441f8a7e06f40d243dd818a032c010403187ba11840188783083e1ccc287852d0e221e242d6850f0a92203440887db0fea0de41bd81a710ea4ea448184d9091e24322d6c75d0a1e14b42d685488ebb275428787330a5a0de41bd854910221f6c26c89c92752221a399c7110e461ccc4c1890e8e67143c3c446e79a92110a26dd5c72521107e23089e70062069c48d83590e662282018c46107ba00c451e83dd08c200c420f84da8d3714f423c836d037a528c0d2857f89ae13642a8441f94421a6c20f857e89b70f74230803109b6279a299c52b1441136e0d3891b11421e241928732883f03943b285328063107c51889d900621d7220fc783083e00c448f81a713d9107e3c18031083d12ee2958890883f1e0c25d88ff083e1cdc48a441f91ea107c48684db091d107e287837906fa5284055854d101a1f848d0841f02ca241ca4288ea89771b9c0d3870f0a1e14f4389817906fe0df44c689d508f204d4a5089d1015614ac8c5932b0976203418e89cb2342548c21646e7891e1fdc42e907d063a1b9c29581a713a11d661b686f30eb11e4650a84d913e51e261bf837d02ea14bc995478589020544095926c89b74d242a6446191aa1e1446a84610a5a1c441ee837f06fa4cac2a4880b23f623440ba88a71196235429980db1b9222f2230c8df11c61e2446a84db114e14bc230478991aa1e1628788de806314bc01847658fce153226dc8d50a9a202c8fd84db24c2036c29988ca8ec30dd40b691108a670dec1be852b08b5136e1ee88d102b222f2230c70f08c100c60ba837d06fe1c3c28787bf101a00c2230c37f06fa05d499543dd88c2136c0a183dd117a230c46f850f0a520dfc1bd8549101622e43fc878907890f761ee846109b61d843b2853313a91d961ee846109b606b43b0c14b0286069c48688f90ec2528447a47618a5202ac25d8907018a032c1ad837f06f6153440588e90ff24e3436e831106260b8c0fb802089770de41be850d09751a6e28788a089b7136c2304533935a027c4c644db86f60dfc29484bd23ca203c2a6446191aa136c23044f18cca3d7226dc5350d361ffc3c8889923c6039450d43dd89e20f7446a84619222069c4ef43dd88c214cc24284b106f20dec285876107ba40ac26d83e90eca3e0a1eec4850962136c23087610a1614cc1bd83dd0ecb15241bc837f06f6202c40687f90fea12f40b4849087bb0f741f98f868ec3142c299871106fe0df4995457f9236069c4f344bb8fc6107a230c4f106fe0dec1be84bb11aa238c45385290f0a15fc36e880b294647ec3fc8637097a050c93080db08c2232a25dc4bb0eca1d8448847898dba4e323c2c37f06f64e348f8857e8ecb069c3b24783934200e444c476593be1d86294936f0b5b20343fa848e89770dfc1bd837d147a293c48d852926de202c8fd87f9097a12ec0a186dd24c2528c06d863708c22882278c37f06fa05d429a814b0d3616b43ff91e50f22066c19284f10a1628f23aec1a7121d1d1e090870c891f0de41bf848e8e8b10240c7473b82b60c4a399c91b144203941bd837d0a72488c0ce47318a9e063a2d6c53502ea0dfc1be85ad0ff61a6a37cc60f28151b9e28a86e6891f1b3c28a848e8dcf0de41bf837d0e1e1b3c83084f08d370dfc1bd814b09791a4e1a492a88d1f1a3c07380e319151a3e71480e5188519b60c58f6b027d18f616881d10bc608a2025c04b0886)) (q (ReplayFast.packedGroup 6 0x3c043a38d9b038e3c5c24b880d2342143c0bd8e65039a3acc220872e8e8f125c4088775101a468470680e70a56143c1a295d929164ec4ada871f1e2652ec0878ef50c0a02ac0418eed18821b3c784461b815652822b5c23d1e29113611e81ae84cf0914a51423d847a15ac1bc423d803608f4226861b034e1cdc133834b058a1d1c4028bf9101a125a3a3c2c500862eaa133c73706f21d24295849704ce20345be877d0992044cae6943113c21d1c3028dbf0d8e02ac09087fa8e931f8c5ed4019868a006230dc44d047a006c1bc8749034e1f24162861a8f931f245be854d101a35dc0a68d8a8e93113411e801b034e0b3430d83788e8f52043c38da88c371d243a3861b06962fe4209461b8c364f6c6bb47478086186c29593db092e2034ae6877d1b161b1c3a389e08c37186c7a548278a5a4f623a4cbf517b614b424b8bab101a0d245dd91a105ba04240218b7d068a0afc3ca86c717ca1c3448982f7025e000401082351b55113611e801b0e9211323e6c401015642aa3a4c1a70e6e1d243e648258712201e04185d707b11f361bc8bab100a14ac24b8113101620348fd877d23423a64a188787281637a43218e8d015639dc30280e72156100422e47498e6e0de43e68379100a125c406877d234250c4a2c89e10f0e442ca0580ab02421b1c302870d0e9238bc3fd8e188e93125c40691a12216502c30286c70efa2784090943101561d24a3c8cf8900b0de47a3854d17f656944068f231e7e1ffe3be91a128622784885940b0ffb02ac09086c70c0a1fee3d387f7872a13823a4c3790fc614ac31980e7092e372c4058bfb0c8613248fd860508ba10043a447e39e8e51f46da47cd972a2fc42a6880d102246843ba884502ca2df45ed82b50c86039c343810f0ba22d9c03e88cc8f83125c073880b0f5e0a323a9d0af05d11d266da8da9092e20343be943128b202ac8558dbe889b08f400d83790e72069c287844d17ea1d2424b8f4a8e933a741a3880d0efa4684a4094310e3e373c05586052aba351a30dc52d0f991136287861b1bd21134741461b8a1e14b42a5880d23421df43e0861b172a278488581210d8e1c346fe461b8476143c296854b101a46843be880b233219dc3878357089a07bc394864717b605cc3c3943128b22784885940b015a048c2c186b50c3620bc3a487530f851f0629687c1172a4f646b047c18a1e14b422687c10f9b4f646da47c18a1e1f023e4c2670a5a2fd4a3e8f668f8311345ed423d80360de411e8e9b0a9a20343be85331b9a4f743e6423d86f2006c11e87371eca153440888450eea20343be8e3d034e2fcc9ee8e9b1b9a0dd47a482b50c86039c343810f0ba201f4a378d44847b0de400d8f690f823d943e48e3d034e3da4296823d058a010c74d47c986ae577428887cc8f830de400d87c10f921f360d38bf28f933da474d82cd0a5a4f640218dcc8f833da400d8e3d034e2fcc288844d1e911ef608882850215006e00d81ac81df00c41a283590a1e152c0f7880b101a467c8cc91a103665104ada871f0d6a16bc2c1860b01dd099eaec93d917e108f65f993d91b99060e5fc880c80370de42b5801b27ee08f40c187c104ce1ef41ba87c90a5e350caec87cd0a5e57643898cbb236233923e4c52f0a1e0d743e495d90a96202c8cf877f0f9b362c0218e528f93143c76d81f109aa036c3ad814329e23a623dec52f1ece57646e782c500863a72133d3f70352327c1ba8c9b06f2304c13382b70f7a30a23e0cc9d1ed20dd46a2852f06ba1534405919f1dba1dfe0f884d501b635020c1c23d003606a49fb837903061dfc3e083750f9217bc405919f0aee33423e4c52f0a1e0d342f7880b101a467c8d085771c7637a4aec8d61039a37f422092fc8f830edc71f477f9936327c1ba8c3f056a304c133c3610e26143c1a6854d101a20448d0884502ca30a462a81cd088247041a0827105be18144c08266888353d40d886c70316427c38c423d8352006c11e877f08821cdc297850f059a17bc76f880d23423a7402182dd1b9e0d14ada87950d8e4b2c7ab477f8e6e3da211ec01b047a11043bf87371c7d1dfe287944906f1110639b8c9e847b0de40c1cc9d1c7a0d543e6401b86f215ac00d83790882060c162822f06ba08f43bf8c1510161f023bfc2c50f79060e0c1850f0efe1f04405919f234a06cc71247c18a1e514a3bfcc3f0726326a220c01b03520b4c3bf822f06ba09f422087c1182a202c28484971e451f0616987bd80863152220c2d304fa0d741178c9d1e62305440584408eff0de43bf87bd0f921f8c8cf87c08fc746946fe47c98bde202c8cf9199234a20eca2081430dba0f146f447bd8efe143c61f844d190d1dfe64e8e3d006a3d2200dc379003615ae01c8e96847b32747b280ff1e91060e64e8e3d2b123d9200dc3750352006c3e483590306143c11e8d8b0bde511440687050f7908f614887c083073b746a48d4480370de411e87c906b215ac00d8edd0a1e1f8a00dc35b0efe0d140c185ef1016006c6f4418386b205d438891a501c608b487d86dd030515ae2b58d608eff0d646e68e3d045a4694071877f1d351f8ea0282508fa303f486847cda7aa3d223e4c52d193a30a462a850f068a15243ca880d18ce32448d082dd25961b1c15f47bda3420afa2b5cdcd2bb630a211ec0310e221ef40ba83590ad6) (q (ReplayFast.packedGroup 6 0x237a487c07100ce089a050c53f034a055c046841f0142068a486c1cf0441242e162822f0696451c2f649098002098a483c7f1045e089c11482a103ea073c304869f05ce063a482d10b0e322f643078bfe839703640e59102886f2dac69d81131a9d095e1378273067a095c21b4903833e06a2480cb5f1a2634842848d1e8cfb19f496248ff866a08c4a724887845e221c0b39245039e0b9c010426186ba08bc1a585ed0b360984315467d91fe45dc33e917c91ff19ec33f9178913b1a3c44e92d52892323247ed0d32152040c88948fb83520dbc8ca417d82fa46aa47cc1a3019a031c47bc1a906de107a3d2c7a504e5239e0a188e691eb0734a7a91c091e7500c11047cb80ce1f2a3d9d5af0a8e202c8fd9449181e30343d98c1a91df3314a248c0691db43f408290ce881b08cc010840d015123ae44081a291d30dd4064459b84ea166c13746c38e96224a27fc4ff0d860d02054c021105602a2473c52f0a96202c8cf875b107623960728e2c91c7143c2868e1e91c338142d28df891bf11fc3619541031d23760a9820901311d362f1874c9137542473f8e8b1d2a2ecc295889a91b7426c58448d982760bea32cc2a70cb21ac246ac15b02a621ca468c34f039a0b44aae92bb1189232e3078a6a919308cc0c748c7839a0224aa348c5869e52221c7c68d0d320e3c2f5827491831cb446048c3912652e2460c69f0015116e295840308b509e628881730a5650f405b84030a360c7c13c9272917f1bcc18944618a7a118245ecc5118ba071c61948bb873e033422348b98b2a17a2451c4cf114522de19a951e9167011495c4437886e141a064c0c9035d21ce43980c700412256a118ade90df14bc2958a7e8cf308cc13a44a58e2608bc33c40c9835a1cf444a8521094a5214a8094a10f0a032441584d911a621ba252c4a50e7922c639082fa915f179c168872d0d6122b6aa0800a915709d41398049041122a62ad855f0aba0ba493e40c986a603240c948a7999e30441db8d3c914b1c148b248a3a946154493045ff8bfe42ea450c15b02a6008244fc1cd05a2464a44ac8950359227671580e518890c5e1fb822684ab095418b48958e7a2254252c53d06a6393472086f31b9212540ac83130e860cd4252889d0d3209d244ac89528121cf42a6880d23421d643a1889d1d7233bc0e682d10882464a44ec61f0c4a002c34694a2912b1e1439e836d0e260d4c0bc80cf24021b6c0de92610e86189c44a955d0682082403890e519dd226600584d6912f0ba42b39366819303240d64895866a51da18bc2dd062d224e3148621031d21ce43980209123143c2858b2a911b09f407e488b8dea1bb4958488982f2138c1e1840b0371221e11782c304dd22169dc93cf08fe135a440c18b05f521f637a85ce90f7167c2a648798d9e124a43bc0012b310f3e8fc86a304e902ee84880bb079e4572064c0c3019118be279848111c910a61b4862e84af10a412b81a290eb4fac34f41bd82ae067c0de887384124912438c4790a7e135c36e944490df119417d40c9819206f242dc22f0586216a431c08d05f52186989855123b1200e00b84811005217606481cf04e5216e1a9922490ab071c642482b818620aa429c22f058e09ba427cced198a071c6704203a2ea080c105484d8156565a3b6c26f04e6163c3b6484b8dba34e2421c511107f10649e648338a9a49941d9413f8022001409f48298852119a246d0c9217e1234851441d817220a220dc1fd238d0f662eb95ab0106107420d83d8905f046c151482b81920082414c6130845093605c86130499201612d82f68fdf0f1c14647e3839a0b743f18daa8fdb05ec0e682dd25fa1f8e0d88e272b2208c409580208fbf14ac073864322391b061b193788c970c0c360864a80b7160c02d45098f0e47b4284405b80b620f23e4c22f0d2e1a8ca6a82710ab607822b8c5710df91f063be91968e9b0b4487f474b8e2a493213bc36b0e2608bca4782c32402033c1a981790e9609dc2af8dc1009207823a5c17906a6033c90083412bbe09da02dc8310e8d00c6018805a805700c401540038062000a3a4c0310e991d1e01887de8dfb00c43f74559806215622fcc0310fd915c6018874a8ad7020c0874487856208b42fc444d86d205ec313834f045e0b1ca3682951b820cb406681bf2926182220ec08302210e0e8c79430847b190c07392e0803708f400d8f1084fb0b1c13e433785c60a5a102c22f058e0da40bd87130a820e0c33295550682476436083030df9006e2b5844d047a006c1bc8f010e8e15c46cd8497101620348cc87e123421d2478987c11e2e3994295850f0e1e081477a860f2bca100c9f08719083a0c7405587c32942121c784420586d21c4ca49822f06a605ec6e0872f0682150406792010a46521436d95df066e0a5c13b840b0812498431484a100ea08123e0c22f0a5645a418c95bd2bca181477a948f0586342a3a4c5711b36399408fc2c7045e0d4c1b4817b28da370499881bf05521824095949305be13fc08f45719cca143c1a28497101a468438e86c710123bd468586db0afa0a5c17785711d651d1e1bc8f010a56060470680e7092e202c40891fb0eea1d1c6cd87492976043c012807d01063bb468587c91e26190c3e0911d08ba117c95584050faa1dac06047c98bce0b44a378e648e930de47068d0b055e) (ReplayFast.packedGroup 6 0xc4c44fc6f30e710aee6e4846b26b653040d4401f83d2064406482cf003e1cdc26c889f11f647f4046806b034e1534405919f117a04d415d48bd85760734462869d04410aee45e88e30575146672292dd0bba146244fc191019207a400f84d90e6e0b3c1a5806926b64a0c15c91fd039e547c0d8854d101a227c9b28ea91d9e071c701489f970e2ecc0e38ba6803f07a40c8847901920dbc167834b0e721c4c29e800509b24fdc941808d11f6003c008806d0a42135c28386e9081e17ec00f95408cf319e43374005807600140e7881f0f6f09cc94087a483d303241b782cf03d21edc6e489450c4e18f478188d5123e1bd449c948f03511ede0f480c9125a07a406481910f6e227c16786a928de189c49a873706de0d2c13a8231083e23e62a6880b233e23e445ec577117924fe0e38caa91f30aec2878e02913f03240f482cf11f11ede167892d0346133e26c846883d3064406482cf03d21364266846503451336235893303ee0c4c267807a88d7056c49941e9832213640f442bb91c230ca0f4c46501920b3c49780c9059e068c2358935256e18f41d187370cee00a40c8836f069608ec49f81a90bd6034c0a88231068207a4a37869d113d07a605582e92442159c2b6921b243219d42a6880d099a567c4a382bb0f6e19cc0419095210a07a484c4947810642541409084927f11e4290818b018612bc991842f081e231435e9540926b0b3c00281cf04c654c410f446b81920dbc167846b125e0f961f28738814314fc0508506924b0b3c00281cf1252098c2e0821e87cb14f4a5e8227299622e20c8c0c90696064449289351b92251c49681a92402252401e846307ca235449f4949925a11a4313955d027e494a4a3c935124a0644064836f059e138c23189458e72250629e8e410de625044a1c8d5123d25060e78f032bc24d7a49ac191126a250245bc2cf000a073c45b4941924a0644271846301920f841fb8739125a0dbc48e82cf128206a40a883f5000e06f24a0c2cf034e480497c9215259a01d48d3492583220324492894107f211924a0cdc903524fdc1b782cf0696119c39b86a30d5218f4196885d044e07e40fb88dd12660f3c49cc33504660c44376818e924b0644492893587f2138a492c0c9126a50240c886a90e6e0b3ca37889b034e249249ac467032122de131821f0bbe48621fac3f5083d064606488b70321247e189831105c607dc439491d8a7a0dbc167834b04c6089ca3781d1103e23040fd93f7122d16fe7fd85be916f0b3c1a584e3125a068c1f980870112111c1f488730c4e005c45b873911ee235431748b7859e200c1b781a307e6021c044844710e6191400b8481122a1ce447b853d1182480490a84d690070f9c40144f581762034266ce7307771df4a188ba2832303241b782cf0696138c48e87370bce064405483bb1276021c49983cb0dda1bd40ee82751e161ac21e5c3130622083445b43bb87760fa449981a2815337240d482cf069613440ad8153127624cc0448209238219b427a80a88323138c48e85e701921cdc167834b032223ec0d383cb0316200c49d808710564b44266480387d2553a1e5c4e30346021c04484cd079608c48e044cda81224920c8c4e3123a179c064873727ee0dbc1a584cd098e1344269893b010e022448f93350322246419c800105ea226a0c8d3350696069c0c8882b242e4b44aa0863510064144382904e923f138c064891d0bce134449d80890e6e0b3c48f88f70462470444d491f810e50241a581a7242a54e49688924923b138c48e891f126607dc0ad8087077601ea48fc91d0156138c064834b123e23ec0d3818b0a9a20443ba888100fa021c30e810b10561a3c9688938923f2474064831527ee1334263891f126a00ec48c493581924fdc48e891f0352131c26682cf062a24d244dc89b1c9e394422b8ddc9277417c13149358e7224641fad4fd07e9247e26984cd062a138c1b7834b034e064448f80872a72485c49a491f859e0d2c39c820b0c6e24ec03a8227043e17440e6854d10222114135891f0d021a1c30782b51bdd24ee90b881f0682096410f491d81920b3c18a84e327ee0d2c0d183e9010e022448e8dc9035224ec49fc7390c5f14f437984d7078a18ba49dc34b09a6054c46e81ed081a09d42cd862a923b138c06482cf0346022404383fd07d24fdc1b7834b123a23ec0d3854d1022211440691a111fa1ce4a04853d103e08840e681d10c5e135c992800b0466550413a938f0c0a05ac347889d216e24e615a8ddc82d705ac867489d8d1e22740818937a51624863848688923b138c06482cf034602241f983fd0696134c49088f724ea08c413a91c126364a5448e89370919248616781a3010e0d2c0d392152a724b44a0486351242123494a8937820643b438290ee925b03344964935aa82200a499cdc9035220ac0c5893182a61c02497c8eb11f524b606380cf11ed24ae29e873891f3068c06788f8919307444644929a43222e2479c06d245e23ca2dfc8b90b7e089a45cc2271172087a493c227043e165499349259bba512445e4923841208e2490cdfb2892314a48fce7d1bc60edc627491d9daa0ad46f3491b8902082427f49198a4a034c95b9206916717b44598270922f237c26b48e5922e038c4724917991e039c6234915802e0024857841e922308c420745018a02)))) (q (q (ReplayFast.packedGroup 6 0xdbc1ba82010696001c496892b02d606a429192010cbe1a84036873912560d2c2a684d907e60ff440688a7088e1fd41e18629118105ae2088a0b07920d2c11d81a7034a06f4350803f008213640e5826f0362097a003c01f076e01f406480070156481447d81a70c3a1ddc34782b5199a03946024007803e001c221816b079f1ecc401416b803e001c221854d1022211440691a10fea0edc10080c906ea0ff41f983e909b206a40c093f706de0d2c29e88a711de0f3c47e83c30de61cb4218867d0c0a4c6c0b5950b100905ae0b5889d09190f0e1e184d6879f4d74ac182dd2b210f0e23684f303260484a3387090e0a45ea003d3f7076e03241b783750402007c1a5853f034e06949ae83c3000e00fc020826f087208cc20783ce8ceb14f47204527820a43b21dbc0c906ea007c0d1820127ee24b41db8dc90a4e33d468081c7198d149e1b7853f034a069c1ba81a30e26149c269820a8a4f1a541e7c4d90a4a4c8a1e1d205270e4d72100c3c308d2032439b820101fa069c1af853f1c1e42bc00f80db069648cc41184430a9a203429380830eee02ac1e7833504120c3403993e50dba33642a88a41198d15466a8939516dd149e68a8ccb038e34821e1c01f0192080407e88e9012614fc9198717034e383c85780290e720bec09c83c30a4e4b4a1e1ce0f019203f4857813b08f214fc1af817b06960f0c9ab851f10ea154433a85c327c90f0e70790af027604e407e817b2572542caa0834112220f0a38bc01f040203f40649233034e383c04988e90e6e1534406877d101647ec2f884e31146123c37486ef0e5a1c5c4608893073a19f405d8d1c8e2f1c5c33e912d0176345466587df1a25208e9cf95a327c91c5e6a78b6b0f0e34a2100c01f0126032410084690e6e1194313836f11d2007c1a5892d09c609d41398231104606a4a4287169047107c0eb884e9007333466b85a51809080606488e9034624b44018737003e110c10081a90f6623ac4738c048403032447481a3125a007c271847910061cdc9fb867706de00a41a5823b0a7e069c6e481a502ae0284480820109a2127c04180bb2b3e4214847869124b24252401c8030e71028629f80a10a0e001c022842f2ada103a401c0c9100623a400f85f1034600a49fb892d076e49842a684d309c6202c10591fb0d2a4c8c24f80bb1a2a344c68e87df1995200e47480c909a224ba38bc44311dd0ede0d181a911d611ac67f8cc7076e3022037c1cf2add007e00f806f01f90f6e41184ff113101be9fb801f00de019c064836f059e0d2c0cf871707b61f2c04490af01f60824491809d0e96077437a83ca8eef15343bb810a8e2f007c06482cf06961c5c1ed45198dea0c4a24ac1cf007609bc19a84950e710f6e00f819f0a7e4fdc037806701920dbc167834b0f96022485780fb0412248c04e826f238213fc12d92211006135a037c01f01fa01bc26c801f033e03240d3806f07b60b3c1a585190c4e3c0c857892300e2243c10f86a9039a223228cc01f033e03240d3806f07b618f49fb836f059e0d2c28c90af1c1e4ae444445198192069c00f806f07b6067c29f863d0e6e0b3c49a92b908ca42bc38093e50a3223d4446c13905f51c060398ffb245e089a1edc0fd032313640cf853f059e029444f848f0e7102962df819127c901be00f80c900de029207bc0f712524b2493b8567238248ea037c2cf06964fdc15d8627065a3c0c1ed806f111a069c45585e7121e51bc49180950e01223644681a891570d2c16782bb0c4e0cb49fb83db00de3c0c31e90af124601c44878e27124e0c4c34f857287b70aec16784e30bce54a41ed8226857703f415d87b9859e0d2c38bd0af09871ce40ac853f1c821bcc24a8313066a01c438b8238857703f416784e310464fdc40187390a7e0dbc167834b29fa247410f85df0bca07344608916814b138c00f80c906de0b3c1a593f7014a18f42f3890f04c6089c00082bb00de07e449c874b0682077417182388577032427180a50bce0b3ca37801f0e6e03f40d3889a814b138c00f80c9057603f49fb836f059e0d2c29f81a702b2119c70792b9062a02942ef85e5127209d43dc88aa814b0b3c487893b01f6130c05285250a0d22ae72087388577007c15d80fc9133488426b42bb8192138c45b801f1046069c23382ba91171ce43d281cd11be135c91088ac91131b5c4878227041207e411c874b03b91b5e34e85dd0b7b24e413a406f80de067c93b95a901321a7411342bba15e23620f4c09505f50646a1f82270b7a22e200fc19109b20324167801f0576189c781873703d20dbc1a5892d011a557413a800f00d201ac19a841f061a23e215dc01f03d20644064836f06961b5c6e482bb035247f444f891e8daf007c0f48191019217ce014851f08f20b3c1a593f7125a11a4495850710ea102c25388fb11ee4d6c0e788bb1f620e7c2578629036217cc36b85671081129e495802908f248049ad84a71112111c03687390c52226200fc1e9032203241b782cf0696007c6e488bd0d7a021c04485e727ee06a44998521032606e409688ab0462103434686250e96547c0c7820d10fb0ee443e46bd9b9211e41b782cf06960aec0d4852123fa02340fb90e5061a1d3418983350746222c35e861f095e062c13a48bd8322136400f8dc903d20644064834b057606a48fe808d03ee) (q (ReplayFast.packedGroup 6 0x52ca21bc0c90a7e0fd41af819f014a069c0c88467122a2362052c0a501121f2a052c2cf116e02921fac0c907ea14fc6e4843706be06940ab82cf06961ce4a7e8439039a087c994822088730d7c0bd8713068214fc0d281511b920c1417483eb041510de167834b00de10da1fac0c906be0b3c1a583f4886f22dc49243f58a7e06940a88157041208c46e48739000a0fd221ac3970c5207442f285a287c314ac88e43cfa4ee4b241374233846654321dbc35b0e95011e1ff84d9008d0ea6843810121690bae86e908b020242e2173d14f22921da48a5409783fa025c175418d845e3ec411787f103e60ccc1738872814314f439684d6800f032400382c5045e02840c680c10bda235ca4783a9066f03341ae822f06964fdc49681a9066e0d021d4c18d0192001c05080c10bda0334162822f291e0d2c138835d125a06a40218739076e0a841d492af26ae241c3e443b7831a032400382c5045e0284060948f06ba0d2c13885ed019a24b40d480f5033e235c14b817d05ce1ce40428697037e1fc49b982fa831b032400382c527ee08bc1a5835d031a1d2c050804304ee059c92f83b7054207c4669890a876f0324003818d058a4fdc117834b06ba1d2c0b383b7014209dc0d480850d1a1a5c2f6818b256a50e40ad82fa82cf0d74162834b084a220c0b381fd12650f0e162888303fa10d213bc1a71b9205641c781bd03ba1ce20dec1ff0a3106360648007058a4fdc050835d045e0d2c02181bd035209dc212808519a6036c92f879b00e217b4137890b2456000410781f5041a0edc35183c3031a0e8626c893a831b0e840c682fa8787518c91480bb0a9a202c8cf8c5f103a3aea1dbc0a10e7109de0de800701920b1402193f7014208bc1a58277076e497c92882e90abe474c34686910bda09c495a890f03c10ede064800701420b149fb8277037a06a4117834b1106473439c868d0d2e17b4138818b076d0ee611781f30e3620ac17381de876f0ea417d41bd81920d2c00382c527ee08bc1ae804309fe028429f81a7037a109404280f501e6067c194838f0e72189430f869d04db0edc95c941104da00241318896876f03d41ae822f0696214c1db829712160b9ca27818e876f00240e78896871f0b14117834b11650ca61ae822f06960d0439c871511ae1894aa685f509ad06f606481a70696001c162822f014206f439c868d116509de0f486630e7106f606481a70a7e0d2c00382c527ee08bc1ae804309fe028444181a50b8e05440f4833905d2157c8e9868d0bda09c4022891909b2032400388830b8e0b141a5822f0d1a09c42e485ed008a02ac3488697071e0e8c0de41e986ba08bc1a58b69068219ac34688d681430324003853d014207a472086f30cd2097e1ae82c5045e0d2c9fb82030e9606a4449948e83d3028406487370e26001c1ae82c5045e0d2c9fb8043094a13fc0f481a904ee148c90080cf0c42007c0be938f0cda09bc2058829041613640dc945f094e07cc49341e981920d2c9fb8007045e0d74162804309fe028429e81a72aaa097c0cf81e904160c36a6a87f1118107a629e872d09ae123c43083e107d207a212fc35d058a08bc1a58425125a06940ab888719250286064853d000e0d74162822f06964fdc25280a104af3904379874b05c60ccc2cd8203035220ac0fe873a840737240ac82a106250286064834b000e0b149fb84a50e6e14f4389835d045e010c27f80a10352080492882e92442157c2b6820b0c56120c2f64201858a10942418260814303241a58007058a4fdc117835d008613fc2528737034e028410080f309b2149400f840f0ada17ec1748f4d0bd9080611782c5034e0d2c1ae804309fe10941308695003e136429240a18192001c162834b27ee0d7402184a50e6e119c29e80a110c2067c9f29221271e002445840a18192069c003822f058a55541a593f706ba010c27f873708ce14f43898425110609840d29313015602842f581510a4a127c15c88a90bd206f627a854c8183189c39c409785ca07fc194407b83fa220a00fc7130911001e064836f06ea001c100834b00f603f48578e0f246614fc0d3801f012e1a8c23192b904ea0cd4104807100e60c3426c813b110a226a04bc01f0e710096288865a803f080426c800701921cdc233807b01fa069c06d8201003e10dc2a6880d102246843ba8845037a0ad4086810f00fe02ac01280fd034e06f42e990af1c1e04ec39b853f24660dbc1ba83c9069612c40b583f70ec20ed43ea876b012e01c406088bf19b10306442833505c209d42cd88930c0a230490185ce812f104470790af01fa08ec07d8209012e09d42cd826f018218140f0940b275a0d9467f41bd96b2335483c8cce82d70d2c03983b9041201b42cd81318d3e002c105407b800e080400f80c900f61cdc231816a80f703241b78375000e080400f8467125a06f40d4873907f213641f092010696110c4778131025621cc12b807b0c5e080a12bc8d5198e512460441bda7ee03241a5853f1b9224540d28157037a095c350937304de06c466c4257898e095c0eb8cd8800f001c07e80c9034e48cc00f87d31c1e42bc10082fb09b204ea0e5c58f1941001e0648007003e1cdc1ba820102d6189c496844707e6068a0b5c16b08860f3a0b5c1a71b9233cc67f8d010a122d72036d35f0cf1001e00f83b70192) (ReplayFast.packedGroup 6 0x208c18986dd14822af203cc4d900df37240ac853f02f600a43e589151c1e01bc989807127ca0824181406f8c7a0c4c14f8227124e1bd41bb81dd0dae1a7c2f5892280c72a3c3288a98808301040038a908083005c26c80070192001400b8737034e2ba4007955105a601040cf88711ff61c0403980668083032400282d3002e0d7c29f81a70696001caa8873715d2003ca2281ef005224542968549101a05ec2428677047606940ab84d100c648642b385dd05d20d041048023126a073c15c804104e61a8c06c82e703860b02031c2d300ce089c49a86a910e621fc0314067857202340e7890d0d3a09ca031c74d005216bc169834b0cee08ec11389350d3a0e8c09c8209068209d494682e90156229403186b30b0a17dc3a388310f761864160959f077501665378b4109462cb201fc65115b900ee01f803c802f0164003803b002e03240038059034e541202cc06701920014169834b03520164037869d2aba062c462406f839a06a4a37822100d60f3c037945d10820b7449982f5238208c41c0406f839a51bc01e822100d6158406188f480b300145fb8007019200144488067007655fc2a4880b23322ba403786372542016436e81a927ee0dbc40691a105a60d2c271952901fa029456a81f7126601e41e583f9015101e60fb81f906de0b4c1a5863d04c600040e7807907421a8c46e85bc80f33fec03c85cd09a20f9418882e5031d0296064836f05a6001c11383e907f2173c35881dd0c0a0a7c9458af880df07bc9d3835714e9019e06480050076001c1af891517ee069c169834b09c6019c0e6946f118e00f4a2e813b26422102033c89115d218d444a80952542441c38380599482017c568403d807a06c48ee403b800a1cdc0644017951e2a64551803514e100160648375000a001c1a58a8f15322a84221918b0f22203453891a1034e29545488011a2661f02007c357157d0016064800f000a1ee407e40058022003c00280c901fa005c9fb808900ce0dbc167834b0a7e10e485780fb12460274060826f238205ac1ed825a802f005c07e4011801e0014064801101fa0b3c1a5801700ce1254046401783220aea008c0110f96003a008c029001e0324167834b06de16fc492848900e250fc49483090b8203dca37853f033e246c26b400f800a0324007801106b6005c044889f1285005e002801100b20322008c00f002200140648089010e21cc240801706de23dc48a92010256485409687390a7a18d421a88c107d2135a008c005001e0324008873906de3fec167834b0a7a52f440f891d03f61794107823302610046002800f01920b3c10f822703a2177c39c82cf06960042007c0050192003c01d8dc903ee016404681a9007a480202cc739059e0d6c4a0403b801e001406482cf007601ac99c92c3011a082c0608f0280771ce4064836f001e3fec00282cf0a7a52f440f891d03f60162007c00501920b3c1a5800f00de087c11381d1039e475c46a8312801f001406482cf091a00ec007821b018224b4139400f8192001424682cf044224340e6808d001e23dc90085f3027d00ee1b782cf0a7a00eca6586ef121a082c2e2806d811a01a49f2403b859e00ec11080598bd224b40e5403b859e0d2c0e880119182082c496806c800b029407e80c9059e0d2c002835b014a00441558089010e4fdc0d4893307ca00ec106826f066a0cf446e889f062100ee167834b06b6021c499829f0f6e07440e68059007619c443e818e87cb5504171840c80770d2c379803b03da15944eb42ab80220324167834b000a0f940fc820d05550f9600880c9000a0b3c1a5806f913e07b4189806f25050a7e3768f6280230324167834b000a029400881f9053e0aae11986750e7108ce119866e853f07dc0fc834b06b600040e881cf27ee237449c83b70682063c171840d0351011e24f826280230324167834b000a029410f822703a2073c00885df0e7200ee29e8e410de601b42358312802303241a5835b23ae0c3c0f6831305c611ac0ad81a904ea10343154005814a03f405280c9059e001c02380052672083410a92c31082082c2ad801109b22c4414f803b07262bda14fcacf14ea2b1ca348ad280772cfc5918a8b0a722c62008c06b01920d2c046803b0f4900160038467008e001406482cf09b20ff411081cd0c6a4a841fa40058e72029402382ab01920b3c0d493f706de0a7c1a5853d27ca0014046800f0022138c2628521003e103caa085fb2886488214fc0c9059e23ca023c3e509861ce49fb80c906de3fec23382cf069614f440f94bd001e00440fd829f03a2083c4458259008d0a7e064853d0e2602940d4800710de0b3c1a582290eda17442f2829f09b210dc980888489870324167821f039a129e0038ad4886f03241a5836f0a02001c29e94bf0a96203c3aa843704161b7437491a925421c2a21bc48300d90f96233848d0e7203249fb83e506de3fec167834b0a7a207c9f2800f03f61ba4253911f086e1db2253c01106de0b3c1a5826328de0744910954125610f961b782cf07c9127e7fb80ba891b0324244c2cf044e087c0e891d7124e082c39c4437853e0bea1facabf22aa43b413f9140814b0324167834b06be0fd40528915098502961fa80c906be14fc0bd82cf0696069c0cf80a5257210dc21c827504de166c8e0825b0c5615b43a9443980ce))) (q (ReplayFast.packedGroup 6 0x14107850d0a5a152c405919f049a1e2c71581b3034e3112126c005034e0932107c50d0a5a152c406877d041e0c3440493d917350c365b885091acd011e0238ad085cb1534406877d05c90c26554878b15f10bc66be82e98efa1e1c5b942e796ea14246c842e58c461e2c53642c195522be420b8a5c850b2be49a68aa884f32d049a68aba80b3010c02c81a7000a1cdc2a6880d2342202c8cc919f04f2449c84d828399564d34618427984f221bc07842798a1a51246128233a7623232078caaf0f162c8202cc0430e6e15340d4853f000a010c14184d900b20a146ff80f080b320443ba880d0fc21df440591990a56426c02c80fb170a09e46e340f190221dd4406877d046603c408682b11b761e1c5bc4285901a1ea43be8ec9046603c41958b79090e2f82141c54d01ae1194142837505050a162a688110eea20343be880b23320d7c06d9233050a426c05e821b2152195c07d851b17090a162a6880d0efa08cc078877702da42a2141c80d0efa202c8cc8283213602f410d80e721390a0e286823301e242dc84e828505060ac40f78dbc857714ac2968c8e8573329c9a68c2c8557392c9a68d6885273d449a68db885030d1c5a3420d841a09fe2ce90db0502435a13bc5c72a39076e369813703b509b63078613185d097e30786131b21096e5c38def0df237b212bc4310c46363a126c471103a3072119ca630c462aba10dca6f0dc62aea078c0b701722de205ec0f114de02f455d402b8dbe02e415b8613049600ac210420f9722188c6ae420da2a644fc13f90ea801f2394007420186a61f8a0fec34f0fd907ee15b824c83d3134445141cb85e221da0e1c52b2bb1064619a8596831b0d6c349416b800a006a0b3c22f095105461b18292827714bc2b74131867a0cea095c3690c1103de0028aac81933ae49a68d808087010c0d64047954a2b140238ad280cf1e2c9a6861709da1f72023c52d0f15010e0218ef11e0a153440691a1269a03246cb4043a8fe14ac0218e071df6152c405880d2332468484d8efd0192011c6ca83851de5010e295947f01ee152c4059199000a019c02188da80e714ac3c58d6c808f011c03940f7a8fe14ac2a3880b23f603dc03940fb81720ac4a5d40f78a7e39046e48637017d030605194ad01f502a630980a8817f036c1f040a985661a12052cf3b02ca3cf2039c07315d5025e58f8ac70c822c8a039c00500e5018e6ab80b91c0d010e0218063038e019a031cf0500c63822039cd811d723ab49d88df280df0ac46c0406780ce3842036d5631c25019e7048d570bb2381a031cef12762365a021cf1f1c2636849d88efc801308849c48226800f08bc04b400581920024002800704fa111431388d7066e032400282c50086129a003c0c900121cdc00282c5000e4fdc031806700de010c036406fa7ee0d741a5822f0e9609da036c35d058a2ba492f8a77252e35240fe92b51215019e1ae834b045e1d2c0b340638192001416280430192001c002800900c6036c9fb873706ba08bc1a584ff00ce14fc07980f5034e0e3c346869d0c4a187c042879b04da0ca2033d4bf15d254cc53b4063858a4fdc39b835d0696109444186610cc61a340f485ed008608bc138804500c60ee491e8c9280c752fc574852d0a96203401ecaf917f22972004c0c9000a0b14021873900120324002853d1c821bcc334825f001214f472080c9000e001401e806310de11e4a5f854b1016467c53b871306ba0b140d4877f23fa120c48540638e72011e0ac86f3091d002639c8047001200f406480050a3e11e41ae82c5045e0d2c9fb81a9094a007c8fe9201019e102c05f890b0372159c26c943903e622e2023c0c9000a002401e87390a7a1c4c23c834b27ee06a425285210402007c92885ff2442082a004c03d0192001400487390a3e05ec23c835d058a08bc1a59555003e102c023848f0d36055c7d8879b1925011e117872d0619002639c80c9000a001c233803d0a9a203454884d902f60d2c252822f008e109410594ef0f364e3c910800910c5011e26c822f058a555438981a702f60d741a5872d091e055c0a8879b09a222a413085e901560ae402383bb161900f60648005058a010c003806710de0324002835d058a08bc1a587390a7a018c0bc84a504ae1ce4064834b000a001c162806710de018c0bc84a5254214f4389835d045e13fc01e80db084a220c39691cd09ae47d40c6820080cf001c0648005058a0d2c56e852b034e018e44880418a92203452d8bf915cd00f6448854d101a468453b82510632005e38e8af8801f2b4c54580ed1645001600b84d9001e03f402080c9000a1cdc00b8007069600a401e835b05ba4fdc0d48341294252142cb86bd099900f655f8afb14f200d4578400f802e13640648005008214fc0d3835f05a60d2c007836502b237240378822801f03241a58007000a0b4c00b87370082069c0529551001e07bc01e819f1c1e21c4039922f011a51bc031403d800e032429f81a72aa20d2c00282d30e6e0104052800f288a1b740f7835f034a018c0ab853f039a134403392190bba51bc01e806c80cf019c10f40a5aaa22d045378b230a5615244068011a3420042020c007000a032439b804115d229dc55e8079806a2b72020c01709b203241a5800505a6005c1af853f034e010403c8dc902b2001c39b8ae92aa2) (q (ReplayFast.packedGroup 6 0x1439b80bf04da037405c82b700ce0f2c30e88490f5a306403e8689049617440e0826281bb0014001802b01521cdc05f854d101620348fd87e1184219d431b8c2504da27141f0810327c102fe61680b900ce329a054c02b000a153440691a1284d00ae0d6852f0a1a00ac2a58811108a20343f08003000a02fc05480b90c260adc3c593e10d0a18dc33a8ece81530014001802b017e14bc286854b10162044422880d234247ec054825f1b2204ec0728d8681531cdc28686f30cea18dc31880a9090636ec34080270e061c6205fc7370a1a14bc2a5880b23f6095c33a8637015236e43c58f50815303941f0402b800606b4297850d0a96202c8cf804300561e2c1b58af915420206164877e80571cdc391800501164fdc12640038a9a02a4002850d101a1f84001802b035a02046188ca90172184c23840818056000c40888450eea20343f087a90a1a010c06e80810172184c15b934b04961a2408881c10ba201f46318c0f03e20892040c0dd008600140548003101647ec6108c0305923094040863f017d037600280a9101a000c8d082b8810307c43af82a7046e07b437a866a8057000c4088845101646640548005150e29cc5458a7f0c26472431f89f8800706b407880a9000a010c015852f101a1f84286827b0006020476883e508061072040c811108a1dd440687e1010202e430982b7269604343428d3701b618dc10b408186ba202c8fd919f1b7a039488e81990c6e050c66182c903e2544ca2b40038a5e20443ba880d0fc2202c8fd919f0a1a3d4c5258dd908065294072911d08b602e41908199021616c421187670292051404086551072000a015c80b2332001402193a7288209e42d7880b233e207406e883b028a052440682570c721f843d4850d00560f92241cdbb0c1e36e2078c0a901e10c3e0f893c5061e050c35f832e84f30dd414840f18a5e20348d0880b2332001413c8059252203c2222d577160d02a62a681ad0352010c054880d2342202c8cc844488e34d2c6474445800a0a0c29684370a5a0b341ae840f05ba0a140a381f102a210ec0a9815b0dba008446782351d69103e2968c1f0f16316a142cc190f16300a054c0a9035906ce1b192a881530a14021852f000a06cc21c840f088a02a2235d30b0d05111616e880b233e03940cc814328ae35444048cc2815302a43c58dbc88733bac3c58d92881f20348d0840e8367010c405919f03660b34297800505223b3c3c58d86850b010c166880d2342202c0028285052209e221bcc210f1631b221acf43269a36ca210c001000d103e2078ea887cb0f946c9440fa69a35fa206c6231af9095e406877d04ad0fd63c18c2e87cb51a46c343db882e0f6c61683fb0df10f6e1a384170a5e17bcaf2880d1af605346c743d98c860acc00c43cf97be17645c043cb8a1a1f943e29384877730045f185d917090ee629686530e490e8e3099064841f069c5ec4047a862188c6ed4043841e238c0238005041e356c0218e1d0a9a20348d081651c3d010e023820f00860e8c39b8e208747011c10783b9158a0e8c02143b9808e00141078d5b158a2e3c9ed8e168747069c61c85a51c2d083e1078043297e53740d384e50b02527a1d0c1a719010d96296879518c231ec627833d826a1c32194c6dd050f05641e2423d963229842968aef0a9212ec56d420f8086011c0028287041e119c194823d034e001419b8b17067a18cc5eb433d800a36ba19bcb0f1b4e20fc5e6423d8086011c0028287041e119c19481a7000a12c419b80f7067a08f43198bd4867b039c295854b102221143ba880d2342202c8fd8dad12ae2ddc15a86430ad61a1c2e984c9221613ec22f85d527f6181c36487d70df903de07b81c316290cde7928b0f1b4e51f45e6432981fa31fc63c8a7d18460adc073837521b5083e0218047050e0ca419b81a7041d0cee1a28794841f010c023832906760014107833d0c661cdc5ec433d8e6e36c219dc73716310cde39b8c8286530a1c0238043065231e40e38a7c86530d5c296800503de19445878da727b2069c5e64287808e0d54128944901da2c3a119c7371e79083e39b8f2881531cdc7aa4047808e02a410782330172019c72386130a9a20343f093e11c55019e28680668467083c054832915a1083e0548047000a2a946b28d6717f6183c5b8854d101a46849458d530d8e1b3c6af84790a4204d426c94f28153010c0238337067602a405c82b10a1a51249e880e7034e08ca054c043008e0cdc19d820f000a18c406b80b905624ec428694490a9a4f44406881101b61df442293cd18022d4c5fe853d06c249846e480a90c2652f414390b28677143419b9449000a0cec6178dd7056a153440688110efa1dd43ed884507b2368c0d38b83016e0cac26c8dc486770cec0d3854d101647ec2869449185a1f7c612433b8a9a2034408877d234221143c38b81056a183c49b4337841e001404593f7049a0ca459e8b410566271431b867515f10ca61fd934c849b00142868ab9156e2aec2a6880d0fc2468494586f90d9e295c5538ab108f21484a50884d003d083e002850d0a5a0e4c2a5880d23420164a2482b9041e4ec49ec81a717f9083e6eb8509034e2e0202ccb3d269a2ada023c0470086001402c820f0e6e392c6b488091c59083e5688aa50f1614ac5634047800a016439180470086) (ReplayFast.packedGroup 6 0x46841a582dd0aa223440e6912b0c0a0bd436381210e32146c60040dd97661e1c754403d800629bc1bc944d101a1df48d08623157600f459f86f91681030e248831f0829010e54580610a662b4a01eca6f289a203457482d3069629bc0088b40800f00f40d387390a1a000c00d82330a5a15244059199000e10dc1a68043059a103c16e82850876051c0f881510dba1c9431b82a7074a4b1c96b94a1279d010e2868042800f069c39c800305a6006c286852d0a92202c8cc823301ba0d74117800718da0584ae5880118ca312431b94a123fa11f41de4007845e0d74169880b23320d340bc83b7100218dc04281ff03ba17b446b80c3000d0376286801b008708cc29685491016466413c804306ae1b846228c331876017c00a82dd0d8e4b2c61e403d85ce143429685491016466440691fb007a035c0a68139049a0374318810d0f162e041478b78821b04345c140dd83520b9c01e820f059a14b42868549101646641af80dd06920b044008b6d0c6e051c48193ca85830b74084850d0a5a152440591990f161b84ae5880100be2dec31b86c72312244c097829727c6008206ec52d0a1a152440680dd0f162ec2107c52d029a083c286852d0a92202c8cc909b17c24ec45bc420f8a5a0c343c58b9a829b14342a4880d06120b945538a57029a2ae209cc52d0a1a0b042a2403d8e720b9c296850d0a8a202c8cc880d05a60d2c0d4835f000604e4107803d05822f04178c22f22b6200418c8637040e0aa4302838e841f14b4286854510164664178880b2332083c160c80b23320b0440642f1ab362afa09cc34b035205ec00182f1045e0edc09c862503ba06fc0ff8084827314cc11782d306960d7c0bd85ed11ae0e3c13885eb1eb20d042128167008a496c3c481390d2e0bea178c2e70a1a0bc4296854510164664370959b170e2e6c188c2dd00be1b1c8958b5884e709d413983350462073c19f831085e30b4c296850d0a8a2034405919905e20b063be82c128790bc61a582f1066e0044acd8a58866f566c56842f1ab362af2173c00300350b0618c915a84af143412b8282855738140308c6e851f1c44201863f239245a422c84b306461efa13cd59b1869097e782934d1b2d095e03082aa849b2f043c58b7484670d64423420f9712566c5dd40b98dc22902030c355108d010e0f7915b190e194461f4003800a010c001806101723ab46ca854d101a468477d80f7868a41f472f809f1de502e602181ac80c306bc021c233034e010c0018061046602e4126800529ba03dc1078337040614ac6c293d903862f5a126c0051e4a14ac12640b9808608cc03080030172069c29682570a221534405919904f1095e12b8005066e14b42a5880b233200148e486dd04be4f6413ccbb502b2051c5b0425f9b0a0a1c6b840b98466069c00187232aa202e212bc52d000a09360d3824c84972c549e68dac846700140308003046631fc611854d101a46840b28c808467000c0308005049606a412b852f04663614aec8ec48467000c030824b035203dc021800504ae14bc2a6880b1022467c3ba82332bb20adc7938f1901ca05b40cc42338a9a20348d08db10de636bc1198151196903de58780f7162d095e0bc852f1e763ce46d687130a7a0d143ca8f2b1d8611e429086751cf6141c34a94a0849b2f5458a93d91b59092e0028061000614b41258c7f18465764640424b86b2000c0308043049609342a6880b233245a43738ebc849b000c03083590496010ca348ebd1a92348a125cb1527aa3c9211ed1e902c908ce0b28d70841f00140018db11632537441f8bd880c301840028737000608f46d88b190466143c2a6880d0efa4f34107423d80c2069ca6e852d00c200140218737000602e411e8d8527b22ed211ec52d29ba152c4059199101a05641b9814701524f645b040a99b5e2ddc0588d7080c3001439b800300c236c458c82331906143c1a2852f1d8e15343ca93d9101a3cbc5ec91a10479018600180430a9a202c030850f293e093476240618352000c296854d000a19dc021827b00c231841258aee80c320348d0880b0006001402182cd01520184126c2cd0521092e76289b301de361211ed5b51cfe1b1c19e406199020184ada821b8d8e0d9205cc23d162d02a640582911845000e05480b90956000a054c043000602a41018005017202fa10bc6f90f0e2ada05fc2c1017e085c1a183451781085e6c88d8f17f62dd2101c6f3040619d205fc217017e14ac3c58ee710322f0210bcd911b0e363c29595e4817302a402184610e6e085c11d821b0172019c75c421b87f6111210bc4610e6e00146c0414982f637240ac813b831a0a64372410d81720e8c5fe82b7051d02a60868003015200140a4813b034e3c7c58480b900cd04ee002813a829304ec0d38da082771434296854b101a46840d380c881530434002813b0a5614b4054413b8a1a152c406877d02761e2c3118bc0827704ecab9821a82770b9c554410d8006260c08641118a5614b4783410d800606bc0218159000a143408680a9017a462c1dd880d0efa011a086c50d0a5a152c405880d23321df4086878b0c46051c5b6410d800a043452b82f105ba515c5ab410d800a03741a482dd28ae03c69ca8cc081bb0bc455340bf9d9e105c5db40a99b7a2f8c20b8f5480570b2c33184ea800706b4054802b0006))))) (q (q (q (ReplayFast.packedGroup 6 0x528c11f854106da1c4c35786a92b96398c29091fd19b6026c93081310609026e857890f1245019e02c81a7000e016403380410a1a05ac2948547101a1df404d80dd0a662e7a06ec7870a66396204dc50d02d614a42a3880d0efa14cc8528b5b0f0e33aa045c34b042d019e02c81a70082019c233800700b214340b585290a8e20348d0808b0806037418f831d265611bc04d81fb1732096c5cd860f0e322e2436380c283f714340b585290a8e202c8fd836d02f61c4c3ef87a1175e2fa431b94a308621bc437582dd01861b4c2a1409b82d6037418f85290806143418e932b08ea11cc18d834b0a8e20343be851b0f0e04840fd809b1c06085e0eb9320813714342948547101a1f8405b927327c216143be851b024e1e1c20188110eea202c8fd88170fbe1e840738a450c92193c3de809b0ab201fc3a441fb8a1a14a42a3880d2342202c8fd8ea50fbe096a06ec50d02d614a42a3880d23421df440591fb287a0a3c3ef8bfd175e1c74363843101870d2c0eb927e81170d2c286816b0a52151c40691a102f61c4c0458be1174e2f7c307871916c62edc36381cd29ea36aa045c16b0a5214342a3880d0efa20443ba80b70a361e1c0908e2b1d123d4415a8f350c3a34d476780db00fa0b3c04581a280b301040d6805900ce18c42868003003614a42a3880d23421f8423380dd0572030c136837509ba454415b8c1f184a5284055934a81bb14342948547101a46843d4880b233e211c76c832106320a4c0fd80dc80cf1cdc003405980b214cc033408b86960b742c6872e80cf0164001800703521cdc286816b0a52151c40591fb08ce019c0458c8d194e1f7c622408b8a1a05ac2948547101a468440591fb0e1e022c10b860f0fbe1c6436382531869085e20180fd0a5214343478c431f72447422d932b06ea12d4259827f21a643bc1858160811714340b585290a8e2044422880d234230ec645860f056a248438c40678a1a14a42a3880b233e524442391e31db20c6434795e51c5501660038067058a0164628850d02d614a42a3880b23f6301c1be8c4880b30b1400381a90e6e14340b585290a8e202c8cf871323c63b6406d8261078602ac13580591d9d019e39b816b0a1a14a42a3880b23f6467c0338c5118661f7c62c4067a922478c0728de480b314342948547101a1f84af2860f06324d2c4238c508083010400180590a1a0de4294828480b3010402c81a7000e019c29487370a1a152440691a10efa0b9452b82171571016602080670a1a14a42a4880d2342509c00387370a1a14a42a4880d2342202c8cf88470632022c02c82ab0e3e0954550808186c20202061c0c307b60fd2142c549101a468422241ab881a014ca0540c3968a4d345a94041818601040d58aea85070db42a094cb294648c40aa94c30ae60bf212bd56b043d06ae00181ab034e14341bc82570a662afa12bc06114f106ae00180070e6e14341bc85290a9220348d08a5d15f21be457b404195ae030c00381ab00ce01040d3873715ee29dc12ac5290a1a211c18c95e515f101060338529058a0d2c28680408357000c12b828506f1030e003871305060b74061853323621ab40bc81aa81870a0c00387130a1a000c061825506f22b040308a7b04022a5212ac0c3035d07668d0877d0e4d075e0e68713069e36ac118836705ba05ecaa081d903ae091419f94a304aa4982061c283000e019c39b80c304a61b1c0d3850d0a52152440691a105562a1c8848a8884a70d9c389834f05ba05e41a082312a8256441bf8561078a01d492440c38506019c003834f0e6e14342948549101a468416e871305560b046d580c3059e094c17b86c715424e54465871881870d3c003871305ba14342948549101a1cdc15582c11b5623fc8d080c314da29ac30787192a6e2952061c50d0a52152440687f50efa202c1a7801101862cac55081cd22561b4c3d242c1aa22294a155c5290a1a211c030831915a25794567428f973657945cc4283800e1434001828f05062b5c38983c306f2036c29485491016467c8f181a714ed095e003800304ae0de2147c00305060de456b82858a1a069c53b806115790a0e003800306f22b5c12bc50d0a52152440691a114b62b9c37c873715c9030e0b9846f28e20cac09480c2849b08d40d9420f85ba073417a8c892255053642d829702cd04e6200932a81bb57946dd40bd85b617e2033c00306f1018e16e843b067e515a023cd9f2b963662021c0631c22019c6ab403d9ada1e2c73540078e7a001c39c803d034e02f4001803d0036011c021850d0a52151c40691a110161fe48cf828304ae052c8f1856906ba0b3421c80db05ba037418793cb0dba46448db92cb086903766a8878b198502f601e80030036010c02381a70a1a14a42a3880d23420a0c0a585691d15011e0218abb0006006c294878b1681010e001803d0036010c39c850d05a6011c05e81a70a1a14cc15540bd8a52152440691a1069a14cc16e81a7017a073489582f50d8e04840c581350ea247042208f60817b335c0308c1a808f396c294854919da202c8cf81a718ba52448f180db02ce37c2021c50d000600f400d8ae9034e010a01ec003007a02f40238bf5170a14a43c58c00808f1064023403d8e72143401e816b0a52151c406877d01ba2f0c3c38eea81bb00f40b5850d0a52151c406877d01ba) (ReplayFast.packedGroup 6 0x2c6005857e815306d40db84de814b11bc43c405380a60efa039c2450e69014e1e085c526260a9a021c043000e3ab402981a70006006c0318043000e5374ae1880d23421df42948ec5176a2bbc9ec943113c2502c8858d850156048430286c728f233ca029c0030036010c00380531d8a3184577850f0eb6039475e4063800e010c727405382963182021c04300a6018c04f9409000601cc020801b2b8620348d080071df603dc6ca81fd1a09026e0bc84a505c60532031c06300e7014c0d3804280a706b4020805300860d440bc92fd0136001c1738073190231fca4f95c3101a1fd48d081651846029463d820f181902960c882cf039a1102039c09b000e0104021805305ce1534039880b233e512c1aa852902f20d4497e8003014a02040c884dc814b387c70e80131ab501ce12985330d8e202c406919f2342512c18c835511c61c7470f4053808601040038003014a014ca3f8003000e010402180a500e6014c62795c31016467c0038ef11db22bfa039cef500a7006c029949f0296143c294807280a7570c40691a11016467c2948713189e211c03091e30632036c0298e1f010234aa029c71f00a60f0c6f140a5800e397c04dc737008101cea5f85691e4d019e1d783b10ae1011e16e81d7069e0762021c1af29ba01041b38713000e000c00d95c3101a1fd48d081a902f6011c1a482dd1b56019c0218bd702ca2ddc061808b2a8208c4363812123722f3c09b86d3067e09141e240438cee0d2416e87f50efa4e54021834903ae030c04586c7024246e40c28f2d01561b4c1ba87a480cf0b74033873717a9019e1a493950e6e3ce2023c0410352537400180070036570c40691a10efa0d9c5d28e7d2862502c05586050e6e014c1a58cdf059e09cc13a93650dd61bc44644041800e011c77e8007008e3b1c0018007008e3ccc0208f3d0a1e570c406877d234202946d880671906069c5ec890513c21b1c090870d1cfd019e1a5850f2b8620348d0880b233e052ca2580610eb60c6471080db0e3e0b143028bf9065a0f0c5ec404780ce51fc033804729b9019e020873f00ce011e0d3804680cf000c0038041008e006cae1880b233220340338efb1d5a46840bd8ef9076605945e28e5f1c0e365416e91b1069e00040ec40678006001c020801b2b86202c8cc880d23421df40338bb51d8a3b0ca1887c728160ecc0558d850c0a17b46fb4067800e010400180470036570c406877d101646640338bd71e72010c1d98e7d0a66387a033c35f000e570c40691a11016466403383b302ca570c406807306920b740548533272a2e3a039d5c3101646646b88de3058a0bc2033c77d17aa092c1a580b11cf5011e00380410006011c287949f1e723cc40a5931f0c7e3c9a023c00700820b9c1198c7f18e208cc00395c3101646641d98c39190220348d08165184614cc6274041800e0104023850f1e79018e0038e5e8083001c023850f1df6011c28780070082139c1d08003000e3cc40a583590dc204f2023c007008e3bf479e80071cfe01040d38003000e3cccae1880d234214a46418ec7108e0b7418c87950e3a543c79740478082011c00380030036570c119880b101a46648d08063034e3bec75680f72b36365408f8e0680c731c4640915b0dc20c6410d805e808f000c003801b0466397c0d38c4e8083537402040439b5e4f3458b4041800e06a402080432b86202c40691990efa46840238efd178a3becacd94312816381c0558605052a3654a408afe808f570c405919902f60d7c1a4804717b22f5c370959b00be2ed45c786c70d9e0b743868bcf05ee0424489812f0396016611a8020808f570c40691a10efa202c8cc80471e7a278488581210d8e1c347634047a3421df48ad959b0632061c0c481210156011c70f8533060e2c5a023c20722161814363870d1bee0a546c2948115dd010eae1880b101a46643be91a1174a39fc73e959b068e397c0c48e7d1bc602aca0586050bda35c4a408ada8083001c0018f331dea000c0038bd10a5a152475f8e77101a0b741a493951e6100f67158ed915a100761d28380800f007402c8041000e000c033801b0136153440691a104be15344088775101a468403980430192153440691a10e2600f41a8809f1b56011c11a934d00c6343a01ec529007901ce07d80471b3e01cc04f80c8813706bc033c059034e001c39b8067003a02fa033c50d000e010402c801d05ce14a42a3880d02f61c4c0338737013606343008517016f505c33785c707c5019e020801d000e01642a082e701ae14342948547101a1df40bd87130e6e528c2d6863108ce1bc4033809b0692063416e83312a5a3db4090851b021a1e2c1e78b57059219f204dc63101ae46843be81ab021a1e2c17440678082001c39b8467003a18c406b850d05ce14a42a3880d0efa202c8fd837500ce02dc9ec8787231a375a033c10d0f160f3c5bc87df16e10076033804100b2001c0018743035e00747268eb906a608146f9850d02d614a42a388110eea202c8fd95cb1d5e1e84073863719de0b4475881cd06a65404a50828301563434a37401d835e05ac389801d013e080468795cb1a1100760d78e6b06a60814286816b0a52151c40591fb1cc2377c3d080e70c6e0074a51823f013639744578cda813705ac294850d0a8e202c8fd8e6106a608146ef87a10c6e)) (q (ReplayFast.packedGroup 6 0x1d640c6805b003614a42a6880b0ff2137428f850708da12fc0a180c124c101b603682b1056a363a036c06d030a006c0aa94c30a5218b42a6880b23f604446c78d8701ce09b432187cd08b909ce20090aa822314a49ec8110830b147c2a0871302f631f4204800b0da60e7426c91ff09a611a409b91130e4205b4844406d84ea0ad413f811104e6190c0c2806c84ff0ad413f406d84fe153440588110f5e47ec3ba811104e614ac073806c84ff1534406877d27ba0442086c71318fa1ba4005840b021a09de3698db701a109ce6dd95a51b6502d60d3871302f6528c39b8375022a02d400ccaf700320acc5544225856600620d5ca571562569455c4115816e18040c640b5a946045431b854106da53f405a801b035615344088845044a0ad434385d104ee09cc03e88d30c3a0024055839507f2111a13bc52902224f646574225a9fa15041b6822504ee0ac46c7427784e601f443d80e71d9909ce28f8227124e532c1ca866f07ee153a0d5c275056a061205ad4fd29460fac31b836d122a06ac13b8beb04ea0ad4139807d04fe0a0c05a80971b7502d605a861c85070ad40898851012e36ca13fc275056a044213bd4a30a820db4389817b18fa123c205840902ae008433781d32996088213ac27504ee3d443198bfc84ef09d41588111022618cc7a04273844e249c2f286d504e509d65c08dd72b4a370a139c3f72ac106ae2a0836d0e2605ec11282b5035631f4247840b033e107c09b84d908d2024c12dd0fd02de42220d5c54d101a1df412d8cc1035618cc5b6425b8a9a20348d080d516ae41e465c4225997e2dac3198d3280332be457b8aa900322bc20c2c52902224f6412d8d90823f202c40687f923424fbc5328b2915621f1c595406f804a1d0c0d7827f030a09d4037811f008501be294806f160e2aac1a287951602027c575406f896209dc2a688110eea0894a5080ab00de52ea112c225008506162948f05030a09ca13fc1af00361d64001816b04ea0534a928eaf0a56152440691a1044a2c1c55583851601089603780e72a4a14ac2a488110eea53f42918351012e09b42b5807d0156064c11282270bce3aaa112c36d02f61abc35286ab0892534c0e58224829b1b6c2a0871302f652840a68c7d018a1b4c204832484eb06bc13a84b119de09de04f84dc830b14a478280430a1e4804a4285490242061477f4275835e006c0b587591962341c57580e70a9a4f4440680ab234252849b54111978210c45db801916e9012e2968794804b0094025409781ce167c8c5406d88be15ac3f7404b812e012c0368111000a09dc583850f06ae07bc328827484ef00140e38f0504eb14b4139cd971d5e0d1404f87951dfd044600d80b90a1e142c75c809f1e1901b652f81c7178d012e04b8bc91e3e2c24021804b000a04440368f0680973c7c1398f1d16124f7c783804b023e01b66d0806d068a09b43ca80ab29423c3a139c50f0a9a03544068da10fea48040b5948502420294787426d81ce4f4204bc097034e09b4139801a84db09b45f0850f14820ca45db4273816609b6ae3909a81670d5c05995c30a1e2f82059cee5101502be5358a6d02ca295a04bc0430e72025c0578627034e29bc0738b6f2aba02ac3bb807d010623342f38bca815f14ac02181a7016602ba0c2d349014904e636787508167069c5378c01170a039c158850f092e0d1443d93d1101a020c05591a1179631a438f40af970a300419d8bec812f069c5f1405b8a061ec2012c05b0082009404b8b41161214ac1a385110a9220343be91a113c21c7409086c70e1a2bea04bc3570ca214440f740258e7214448c5880d0efa071c319852b012e189c39e80af02723c840c28f61016600920c2c6270a2231040558185024223146a84139838e039c0418777016702acaae8d50815f0b4c3139578812f14448c588110fb620348d0877d0a5605cc0bd8ddb12ce1c3c1a384a32862278438f871d1b8e02ac05980ad0242048c30286c70d9231043d380291b4a0e249d483ab075a006c3a4853f18fa05dc09c405b8082025c12f841106ae14b438886770a2205cc0f78a410a92191c326880d0efa4684136816b00b6223c5908aaf068e081c251943113c21c7430a80af02461ad42fc874708ee101c995405b8a5a14442a4880d23421df40c093d903560d1c38e86b500b509b628880b880b714b42888549101a46840f7871102e60d1c103871d064e016a12fcb231e0e3d5412f8261964605ac4218dbc84bf0d24294944d27b220346de82d30021025e12f83570a5a14440f7854904c214b428881ef27b2025a130c641101636e48cc959b02d5097e7a98f5516460d1ca3e8dbd02d614a4a2695bd2b9a203430286c70efa50c44f080ab024251e469b425b8946362212ac39f073a0c92125c0071cf908fe74384551d21086e74c95d51d21085e29684a2840b14b42958be2829f053c23e4201846249120fec8c3031d07ee9ed8de483db4d3c93041d9866a0d3c9ca81b1039a33520ebc16b154d06de2878511176106d63709444835736ec9ee8be0829b11e4a8094a109b200a421640198c86006209ecc011bb64f745a041318242480208fc6272ae904569af855b23b50436223924b073a1d1207dc55d261103de08a92a681bb063c1bb934681af0fac2d640c984560a2c0f640bf86ce49249dd82770e69) (q (ReplayFast.packedGroup 6 0x70c56340a380ce153440688110efa46843ed806d27ba044ca1889e12816442c6b28d5f0156048430286c709b21e9c4128d5880db2e6406a8b7080cf359c4218b9a809700540088ddf035e01b400d85290096153440687f500cd01b63a087591be5012e0038e06802b005439b80150022377c708850f1c1214ac021918b101a1fd4025801b035e019e708850f1be6027c7058795014a04c49c5404b9c222b040028d5727164f643ca8b8b029a382a00ac011002a012c55e896b1be201042968def0a1e069c5c383470946379c0368de92b86081c405880d102218148cc877d23421f6ca1889e122160304055802d015a048409186c70b061b2440084630f4e17dc6f28de10712019c9d4406d80222af400281fb1aa5012e020817b00da006c294804b15a2392c70181a717361444a2693d9036a20346b383190efa189c1698187065a04840ec818c8097143c036801b034e570c406804b0c4e0b4cabc8b9d0dc20c445c4404b8a1e570c40691a10efa14a402589e122160484363870d157e4f646aa404b8a1e570c40887db101a46841a4835f02f62dc452c8b9d00960d14ada82071712181416e805b04322e445c683ab0e120f5a036c35f02f614fc00281a700da2b447258b9b104e359a025cb71173a2e4c1a2804a80db00141a4810f00da13640148c7d29a6063455f8d5527b637e2036c06d014614ac9ed84a31abd043e1028b71173a0d143ca820717122e4c30282dd0a3e11e402d8507043200a2051cac9042e2b4a036cb9104be085c711401580222b046ef8e1300da006c00a8d571c220104709801b0dc2017c36794871c1500566f986e10a5a4f645c5809f1c160054704406d9c2614b456080051aae4f645c58e110a5a0d143ca8df3013e382a031c56b04861dda01fc4010a7e31f2008c011007e0464031806d2aa2296c0218ae702d614a4ae184a3101620344088adf0ff21df48d087db13c250c4885940b024202ac36386050f4e0e241ca8add15b20eac1e983d502d21c0c260406d8232004401f806300da05540b580a3102221143ba880d23421df440591fb0f5e07bc7528e89056a039c321810f051a1a1c0f68cea83df05ac0218529000a07bcad289e12862502c8858121024e048c05580ad0c0a160c36386c90ff63a0411f899701ce181c033864308bd07be5d38baf01ce190c15a8b5b021e0a3434381ed859e01f40f285d1044d0626055860504e5055601f873700d9028eae1944d0a1e2ec2036c119002200fc0d7806383da001400d85290a821c4c0bd8063034e4804067852302aa153440591fb1cd23984051864309d201b20aad2010242069c3138e611cd6125c287880d0fea336c05282d11cc639346e9885d025a0cd47138208814739a415a8e610c86028c4e284010c0a112422590ab0ac5046601f801102322a9c56b8ae70e6e2b9408fc1c315b9046608f8043002205541128189003614a405981ef0506128ca2693d9068e35d4405880d2b7a35cc28f80c123f61814321826d08d201b4055839502310626112818916e635f428895a51aea13646b98d6f0106025a0c4c25710862ec41ec8ba682ab00fc289811f802207b40d38011023e35b473480d51cd5035e07380d6823f018c0d38d6d25da39ac158850f023e006c29495c30f2a20344088e6323421dd438f86051cc2039c136856b0156310472e411f834e39ac2878e610a56025c3ca80831cc6136472e40b397622dccaec8bae807f004401f811f02d602cc5749551017102ce08f816b000a02cc0aa854d101a1df40208bb30a523aa410d95cd099227843fe943082ab0d5c419827f175d02ce08f816b000a010431380b317661444a268ea9101a2044ad283470efa46843ed8e950312061c88580c10156048436384630f4e3a2c0aa838905170eac9d440b3838e0d5c059827f8a2206d20f7cd7b27b22eba0f6c1a715ad00fe00881ed04fe2ba4aa88357007e07ba13fc27f050b35fc5d993db1d1509fe29681c704fd0a0e5d893d91af909fe5d393d91ae5086e5f5821b072609d67548bb302263a5210dcbaf04363a9212bce87175e18cc6bd4231ab6a442c5b94225856a0ac46bd41ed8022047e0d3811e830b088418092bc82ab2b6473781c71ce9047e56b8e61038e39b2088cd3520f234ba06bc6430a564dbc40588110f5e47ec422845f051a1a1c2eb83c68183147c3be91a113c250c4885940b024202ac3638605089202d627e80b480df0754a6f403b868a035483e8be8804b20343be93dd1b21006638586cf17710046012806f0e6e0dd400c81a7069215041b6871302f6010c00882dd0e5e035c04580c3022a550411894a3048a1bc436981fd12fa4cd4a8b4011800a15041b6817b29fa00440e68257043e088493088d30076532c85792bf04123704449401182d6110cae1880d16ba004467f40b58a3e1fdc25740a380da1f9c8c5406d81ce117200cc0430a82069c1a4836d0e2605ec05a86dd0e6e0dd403695510182147c088801b0a52570c40587f900320b740c6814f00b6141c23684bf0286498470794ad01460082088c5410e2605ec3ac86ef18fa061457b84090566002c5468645099e0432060c1a72aa21cdc1a485410e2605ec06082dd0eb2035c0c693b9003625f4ae1811f028607b2060c1ab044a2bda036c7370dba15040d3834906da1c4c0bd806d05ba) (ReplayFast.packedGroup 6 0x117c22e84ef080a040c249816f024a015483841039a7a34ec0e18cb8818303b408184510181040e1d48103020a41b2087caa11536044c52a40c1818203b60888b62818314ac06084590b6a16e42d5914481c3443c0b69084817303d4079836902f608a405c82268183038413d82a70c6e11641da87d50fb247dc1ef81eb0182040c082906a81830baca0f913481730a640e984a0812320343be8ec9176e02446c340b796ca2d742a6880d0efa02dc0948cf6816f2d740c38343195d028611a924480b7004400d8003035e0da43c286db052e0bbc20f4011801e004401e800700b60d549e9944a80b7010c050810f01820b7402180b701420d24258873700b60464ae180ed101a4e5405c8b5480b70b741ad834902f2528409a805b264200040c6825d01af086427040c1816e1cdc636850f0182570a05bc0a101ae143cae1813105ba0d244069395234204e405b82dd0a1e528496580ab0d8e56d46168a73056a09b46124131826204e608780428263143cae1880d234230840b28c6a81af028402180d7021f52140d440d7994e035c61782b3294202ac544826d1919028602180a32b86202c40691990fea028407685292b36043c64c8795014a0d140909201186103b605c8caa81431cdc05087388183202c8cc827918dd028602183490a52030428795c3101a1fd48d080ed02620b749ca80a102722d341078b4282730b741b08349096205e490080cf04a6550409087a30d8e517435c91b903fa2a0416788a681430b746138b45014a05e4291812101424bf2098c04302623194aea8b48826314a428795c3101a46840768c210fea48040908c650a1e0292076c165068a0532060c34918da028c64b95c3101a1fd4060820f1831030605195c3101a1fd43be8c9708de0b741b08043069212c4617809116a605e429192fd00b63064050812128ce386c363838905ee07543d182450bfa5252050c193277215b4984400f801e006a036cddb170a128c6e3404794da299419d8a56801f01b4008803d000e0284003803d0e6e166409c850f06aa14bc12885490182011c00740c186aa09440768af081431ce4002800303524fdc29e83610e260d542978349018211e463e94a1026a1024a69842d1b821b4c005818f0a9a082c2e2880b243e0282060c0050262143c1aa819d018209420cec50f28921e440098aae826300141aa852f026206748cf880b26de3d7c7a186a71b8905a6301818e822b29cc540886f067502de05b8b5081af2a24617884316a501b6008803d000e035c036410fab762d5206bc03d000e1cdc08a800501ae0d1428782bb0a92202c40891990eea1e5408784d902d229fc63a82b127b2020c5a5861b0c3905a684d8a8b001e31dc158856a81af29cc61281c7186101b60d48739000a01b4610853d06c21c4c0bc800500060d2406b8479294204d463e842d0812016c36986d10016063c176854d06ea082c2dd85c7101a08848d08c1702ab059460c40d781ae055406a8c8a82ab0d1429583d9029b1e5464a40d7994e2a246468c970566035a09ccb21006a2d02098c0ed01c62c8208cc50f0a222d4a08acc8d127e2a22087ca8110aa3262060c68f01da2c7a05bcb4502ca2d4a051c50f0a16325a033c50f0a163d0a01ec03d000e30cc03380a31bde143c39b8df11bca169455e40a3807a028c6f4803d000e30cc0a5852f1bca15a455e40a3807a37b40038c33096237bc009816b1aa5019e01e8dde8097168476c403d800e00f4008404786f6202a01ec1a9007a011c02585ef1016467c033816b0e6e127400791e280cf012c2f7880d2342202c297806706b60b743b187370a1e35a41a295b50f2a1b1c9658e3680cf012c2878abf0e6e2382025cad10e6e392c1ac93d51c55011e01e8043035231140238c1d02d652149008c3d024204e2023c50f06920d1439b8c470a5a15243ca8c35101a30f416e91a1026a10ca01ec043035200f40b59485240214a403381210a92202c40691990ff21fd48d080472b8a012c033814b108e0c6405186c70e0a094c9f78e36814746e438e8e348097380c0528dfa808f31140528c3c807b011c297803d0146012c1ad82dd0ec61d3a051cd691c925764725403d8e26011c2978179069200f4a5081350156028c00d814b00960634386932104561b1c0e080b70a1e2b442b48e2a816f14bc2a48847101a0c643d491a10e3a2b447238d67056e091a051c04700da012a01ec0470a5e019c2a4804b1016467c036801b28960c6401e8795014638ca01ec03d0035028e29780130f2a357a036c1790e26045433a40678a1e142c71a404b9c0635540098e00808f311462180d51839005637a81f907c500460d680078022011c00a80071bc500560088047002a37b40258def0a1e153406a880d1aa61df48d08005034e2e1c83c940b22160d1c0c394310ffa379a023c04b002a004439c80430146006c0d3806700da143cae1880d0efa1fd48d080b72baa011ca1889e12816442c05581210c0a1b1c3fd8dfa816f0d241af817b01822e4c05b8b8881830294090808b171101b61a4835f02f62e6c288944d101a1fd40368e03016f0b7406195410da602dc133406d9c6a0e9c36380c31c05019e00d8067159e2b445529551047a570a033c01b0a52019c287806d2b8657549ec880d0ffe357a051c005034e028c5678ad1154a)))) (q (q (ReplayFast.packedGroup 6 0x11f2037c3690e6e1bec23d806b033e11f414b813703b6074c0df81b1054a07d40dd816880d70d2401580b70376011c15182a90cc2077c36981d51855011e19a806f06610096011803b000612c40088369004a069ca5080190dfe031407a8191011100960d780230a3e121401d8011089a000c258836906921cdc37d954b08f6011c07a819f052e0e7c0ed806b09621384012869d015d009625884e1002206fc37d86b10c0a00943ce83ff26e60f2406c807722ba459c25c9118804b0d2429482a5066a53ac22186c70a9220348d08a930e3200945e0406b88c61382023c6fb08f60044023806b09c102de1a486911ff20a9c19a82370b8254b40c7406b8a3e0e5402d879d00d60ffc34e85e1015f176c398406b80d64dcc649930b0361016e15382a30d1a06fc11a82771881011e1a480110d2e011c7fc400988c6002200cc1a70032498439e4019834e1bfc17786db0a460d441b4817b03420cfc00c805b015e0a9c03a83810042064c08e8507085e196417a40af8cca1cf202dc2ef0db6148c1a88697054e01d41c0805b0041022636d849a80db0d0c288818680b7064c08e91ba809b177c2f2818e8077010c3a18375007602241a48315000612c4008836902f60134011847d052e04dc0e982ff03b606c417a86d10e720284199864b29450136008803b011205ec18a813b009a11f414b81a70692000c1b485330e7203040ed805b014201b4a2640a1866a0b8419982a4809b0044299804c8113067c01dc03b0112004416481a70a660d2400184b106d205ec04986d926ee006401180d116d201bc39c862d215613f405094a3054e20542e5923105f102869b686c50665024e164834905ba34e40f8875f054e08d48c88732812307d42ef8226811300ec008834902f6022439c92fd0a2e0dd4a7394a280db01b44064089800612c400885330692008caa5816300ea0dd429981a706920da41518335082601b602d9395004a2a8202dcb6d16d62d8c0e18b56804b1df4012403ba4c21ce2011d20b0005006619a882e8007006c01180030a7e016c0088019059a0da40bd806d09b200a463e84090076067c23e8297026e074c17f81b10da61b440df955f031d00ee011801100da1364049803b033e11f414b813705f500ee001801100da008c26c805b012605ec29f802918fa052428f80050692069c213842b033e11f414b813723fe013c176803a80db000c011851f00b6006400880050692069c29f82cd06d205ec6e484d9005231f42058409083e04dc1cf91ff0da61b440df818f1ff200ac023c33500771534406803b16ba4e54550403b8a9a20343be8b5d004b4f74078402389c6004402d8005034e0064001873700460244023803b004a14ac0cf80f501e614fc16685e70142022427c829725be12049d7812117d6152440691a10efa202c8cc800507e60fa422384d70c0a1b74036813d288a0c640c38bc080db2fac38f8319068a1ca403640a18692242405c404780b6006400887370006069c0028dc9004a008c04884e30a56179c1b491950a7e0b341a4817b09a2131c02383f30732098c20f8001268a0282023c5e717d61524406877d00563724002836902f60ffc044841f046a02849f182a31b8202ac330868d03be17242d186c7015e015402340af97d6152440691a10efa02bc5e095b516e902be9ee94311b21024623184e280ab50c4ad88ab8804b2fac04885490a5a098410240238022016c00c8003000a008c012803b009b069c05b403b86920b741438159029206f437693cf09ee140c0dd821108910096008805b000a069c00c800308c600a40a480b68047016c00281a71b9202da00cc2e7003605ac02d8011034e008c012801901e6136428f84790a7e05ec39c801f081200cc0f4803b033e123c23e86ef0dd2043414b843d05fd00ee04985f101762a5c68f8b5f1a3a51f4659403388f205ec28f801f0812095200cc011034e1ce43ac803b09c6067c164854d0e260d2401985d107e20ff42f282fb0242084422391db29461b7400c908902da444a019c0f501e60da40bd80b907e6022427c92df09422da42238299146e0882012c011004a136439c851f08f20da48ca817b003e102c20f8137073e47fc99786d30da20ccca51402580b6008c0b58349034e0dd4271801106d246546e48157004a1ce42a6880f0ef20da48ca841102f6134ca51803307e217943458333088e0b846e089bd046a107a019c369232a134ca5186690792050c6e4817b00aa01f41f9808902e2107c11a82a31b82172419980d90af200cc0e487990f9e495c8af870722cd0096649833512be26f4489922d088e03dc02682f48047016c0b5802308d2136439c8713002211a41a480ed0592040a00cc80d23421df45f58019015e55940d54019901e1d54012801917fa0adc5c14025901a1df44f0802482070fdc1fc80b881db069c01d40c18542554ca66403b8a9a20348d0877d021e03b4081803b27ba5164660403b96da00ec5ab402380b6104439c8375004501561b4817b0452089ca4181d3083e08d49f18dc10cce077a011c469079200441b4919502ae372402d8349034e05ec92783f707da0fe426984d9294618dc33486670046089ca41829b1b82077a011c54d101a46843fa880b23f62fac0b5801104f6324c9b3833512be008c4de89130d8e043c076852b0182) (q (ReplayFast.packedGroup 6 0x48c056857080df01fc06f887a80d7019c53b8ae500be004c0eb406795ce166462d40619d12162462d405f94ee2b9c287806080b701a40af4059858e4762018c03108a603ac07487c30e9212dc35b8176809f0d4c04d40478a2a029201dc03d1bd500ae0638200805314ec07740238cda025200fc3ab0b15007683e8c5a8033316462881c318b5005e5d18ad927ba35ba00ac63f077100361ee8192801705fc1264003800606b400585330021002e0218017009e0034287800b002200742978549101a468400c82dd002a1aec96594570d8e050c38e8319296d0056166850f0a5e152440582910e6e20348d0919f002a006c423831920fa2cb476c8f44802b0b34287852f0a92202c1488737101a468400a8dc715761e5418c93d51b79005639b8345002a41f469f4019801a143c00e852f0a9220348d0804f0016004400c801f294204d405580230036211c18c871f0e3a1814363802880471cdc26c8afb1da23aec07280830eed007e29787371dae0cec6c940198a1e0b341ae8019155216946c340198a1e14bc2a4880b2332510436f880d23421c3c1a295b5040e1b343058018803b013c36d817900160044166835d0692007416e8b69003e528409a92cb0d7603147b686d128ae037403588a124a9007e0058737001a000c00f800d0a1e14b42a4880d2342202c8cc801d05ba013c36d8179001600441668349007656d401186c7003600ac2be8801046a008431b83a48077000c0088c270d9e017c36e81511805008e40691a1003a002c008804f001a000c1a2801520fa304200ec00b0e6e00740018c6e803b0034287852d0a9220443ba880d2342013c005800314f2007409a8c21068a56d410386c70c0a008c014c0b501ad008ea5080ab026a148c0bc8011059a0d74001847909b247fc0148c5f268a020c265810b181211ec06d8022803b00340058003003a1cdc00fcc31068a326415d8794803b003428780030a5a152440691a118ca21646104019a332467c0ba8359182a20ec9d39441045605142d78327017a137a006c00b001a013c00c8011059a0b7436d835d003a528435d92cb018a0544a2b86d10dba050c45080230036036c3ad84e702810076005800d0e6e007400d801f0a1612747b0401f829608cc3ad8b4101ca3d5200ec00b001a013c00c80110a9a0b3439b880b0522376c00a8d5080331cdc7758af905aa3b3a006c00b0e6e002c001804f02f20044166835d069232ac63682dd16d20074006813525961aec7b686d128ae037492a8018801b000c64e86e10a5a1c440518c97001a06d4237880b06464cac8cc87f910024e342278c8c803b000c008804f18da0b7436d801d29421aec06288a128ad0076001800b0022013c6368c2f1832005616682dd0db605e41ae8349002a07c40a89457053e4f3c0a988a1266a06ec177811700b1005e00181ac801b4dbcae18c908017010c008800d000606b49fb81a9294204d418a834906ba0dd439c800b018a1b6c00b801f003a138200fc021256a11f426a8160803b07cc04382270122179405083ef0da24b2a00bc011001a000c0d693f70352528409a831506920dd439c800b00361b6c00e805a8017147c23c853d003e10b420486d30da2002c199820a801b000c920873900224fdc00181ad069206a436d806f002e0dac16e84d525fa07c40a890e5046a00349e7401789ba1ce429e806f000606a429181ad27ee00442718017007607cc150922b24c6131400f403b80761794a39403b86920dac38980a116d20d0400582650415005e39c853d00de000c0d486db035a0d24008836b0e260bbc00b81f3008e0e0427c93cf24c5005e00181a900220bbc271806f0db6148c39c81ad06920dac15382a30e5a08ac19a807700fa0ff404382210702158401081c103261b1c9d780ab0286024c01d886f1122005c044403b807614bc2a6877710162034072919f2342019c0cd83190e3a3b3a049c61d10de2244049808880ef004439c82a70cce138c1e4853d0962000c113821f0bca0fdc1f3804d08fe02c426b86c705e6050c03b852f04b6027c44880178a9252dc40683192342005a04fc52f0a9a202c8cf8199020a423c1e3908481272aa42a494b7101a0c649064077811200ec12d406f800606a436d81ad06924fdc39c801100ee007616e92fd17ba08d428b801c80b714a42218549101620348cf91a11526016c0a5806e80ef000c03b81a88113045454440778a9a20348d0826b195e059467f406f8a5e33d4072819880b7305c0aa8c0280b30d741a494ad00b206ca027c0030351011e14d81f3093500ee13582b7184100ae16e81b300020bda012c1d32b15008e0158351008e0a8c154866103be1b4c16b4019869200ac05b804705460aa40f9868d037e0754a4181db07360232001c043007600440118019059a000c04f81ae8007008c01d801100320b3439e85410d320b2c2268003096206bc1b483510db61aec0c8954b052e10a408d82ac8033008c00c809f05ba000c2588011035e0094a2b819f012500960118019029e027c16e803b0022113400184b106d205ec1a48b69021211ac2708025072a067c14b813b026e26f4000804e804b0b742708463004a2f74010840b27c61a34aca402585ba076c48986d1031e07fc02d4019804600ec00880030962009403781af0db6528400c82972766) (ReplayFast.packedGroup 6 0x20348d082310d8e0024020801716e60d1410386050962216400e8ba8802f003c0028009050a2ba2007c00d002e012c0178005001a005400381b702d6092c119862718b6003c72c402f802e0034004804b1d51005e002800d002a001c0db816b00122ecc02082330c4e2d1c5cf800f91ae003a00ac05f0a5a01840318067002a4f646bd401580ce017c030801500c61424296850f005e0014a3e854b099235c440688110c0a1df48d087db13c250c4885812101561b1c3d38389072a201c00b406780c20054025800c80c70184006801515ca012c043406180be14b400680150a1e0014003800901660104a238b47173e05ec033405f801a0054002800915d22ecc753947d009635fa00ac00700be144400680610a5a3a9457393d91afa511c62d8e591d12005436e8d3919d5017e0028bb0805f018c017850f00be14b40028549101a1df44f0806b009622549ec84a31ae901ae031802f00be14b42518e6280cf004c04286370772212c5ad402f80c6144402f852d0a92202c40691990efa3a4c7528e89005e51c2031c05f000a2ea42858baf000e2e845d384db002a2d1c36e8b9f1a722d6a02fc005001209d2018d199233e1c441ac881d10764e9ca2080a90061012e003816b058a0d2c0c1944c802708bc1a583b703fe224c46b81a9001f05ec1b1822f069617b41a080cd018e0b8c14b807b0041001600281a7001b002439e4005835a001c0048041000a09f40018013183e316c1a2850f18ba14b4007800d040e152440887750096006c26c8c4d00b2036c1778003001231742968549101646641a680410a46001c6248063032604cc02f40638196017e4508147180d012e00380090082001413e80030026307c62d8c5d0a5a143c2a4880d23420afc3638345040e181400784b1003b017c2704013801a001c0048041000a09f433b800304f6004c00e850f0b4a35cc4ca8028803b004c1ac800d00064f5474440138006001c0048041000a09f46bf8ea9068a143c297800f001a1524406881123421dd438f8013003613647458e7501ca0162009c00300123aa4287800d00963a2a007c00700120104002827d0006003c62e8c53183e14b49b78c5b101a0d148d0801c801f003400380090082001413e80030a5e003c009850f0b4a3a0419d8d7280270014007800d00063a4c28585a51d11003e29780070012010413e80031d2a35fc19d8ea8801b002400280032afe29dc0d6800300122ba41ac800700820d3457380670a1e006c0078adf23d6003456a400f8006001c004804104fa2a9c19d8ae6800b018c00180090082001c00780050a5a01ac287800300ed00160318003001201040038c5d1cda3a9c0098d7f000a00f472d4077846616940b58e87002635ca035cc591896576460f8005007a3122007c0630a1e000c0048ae914ee003c5724063800601ac03b806280d701ac00180090082001c56b8ae914ee0d3424e801b15aa00343a7406b8006018c03580779d4a316c07f8e8880d7018c0018a7715ca2b7c285800e80c7000c030c0091d51017e10c8c41103602d2006d199233e148c40e883b274e510406d81430c6e1b74177841b037224c400640598106018a021c931052d00f61b1835302f208bc3a59201019e0b142f6806b04de166c0ff800100920e1c0f0808502fa0dc441b93c480470b2414e4019845e0d8c3a581bf00230b1c11783630e9601640ff842103ba09c2007d46915b9001e003803d001e006401181c700223142011c00f0012004462e4019801e004453b400f807a006400780230aee467c40585ef0aee467c4058355008600d474440438bde00249ea8f54804701e40048ae88033000c02f85770f1e21b4ae28577233e202c00180090bde3aa2004c0030032018401180070a8239ac28780431cc214ac2a4880d2342199403b92ed0e3e1814a468e4d07a2336c2f182cb03e21ac4a6b800880ef0064003804300c209f40d7406787162b9a030c0190e8500ae015809d222d008e0d6801980ce00642998023034e019c00c8023000a006c294834b058a06dc2a5880d00c22fe45cf90a516b5018672c90a519d5008e0018019000a006c2a6880d2342202c8cf80430a52019c11782c506960d84389807f00c2143c03b9201019e523c0be826f0c0a008c38f945f0632516ca25806b189101fe002801b058a0d2c53b8ae715aa478c5fc80db0786296a03bc2c506962fe45a38b9f01022d6a00cc0190006019c39b80890086069c0db807700fe023c5b98d730a9a0d1c089852b101a56f46ba95cd0efa18143639431030e523405581210f4e42ac1cf839d08160c9405a408f838651f45d3408980061cdc5728087954e047c57340198112021c00180670e6e006460f852f0bde202c8cf8d6b010232b2044c737010e000c0338c590a5e17bc4058e57233e020467440878006019c62d854d0a5e202c8cf8ceb0102396200cc013003101fe0018e87175e4f6c6bd407780062ec46be93db1d1101be7ae81f1011d01ae117834b0bda4fdc3614067800e00f400880430e6e019c287806b2892316415a80d50a9a307c406881102d61fd442285290ba601bc03b92010242011c6298c07189247f409682cf000a00f400880fd18a221cc073809703ee436c03e86cb044d01de2a6880d0efa23c42878b4705021324ae681872862183430386c9024e))) (q (ReplayFast.packedGroup 6 0x117401f8066806700ec84d805e805f0024015805f002200eca4082b1045a1dec3d78771002900ae004802d00fe004401d92130e6e004e28e834700120244a3e8bfb00f201dcad2806b00261df48d0943113c21c7c88580ab02421814363802b0f4e42ac01980b480270024ad2806b0ee61fa40098067001202445fd8077056a14741a3801501ce190c2988e31070606248d140138012024426c8015013a039c05340118012484c0c0827b06ea00bc11d834b00222fe4434804700be004c0444047812245a400a4011805e484c004802d00fe1cdc02f80150a6e08bc1a5837502f606045fc88690e5618dc7fc80f300220102017c009242601e4a3e8091005e00e639b805e805f0024027800900f252043bd91992426060400a85370e561ca431b86dd09320102016c1810ec9007611a80ae801f0004006c009009d002e0048001800e00040d3807b00da025c006801b001e00740058095051200e2005c001001a006c007800b0039003e00081a700f601b404b82dd06a205e497e87370de619d429e875d0a2e02440168637017e056c0a9809500e610ec10483550102016442c82b3001d0036036800d0002069c03d849d003a01cc040871300da025c1ad82dd06a205e428a802f0fe6215c023812123124f3ca2e9249078a022c42c8058811746c4107951c805f1454387846f029614d40ba919f0ff21f0c8f184bd08a200ba039c06d012e00040bc835125fa08ac16e94a1026a4b2c0c880ab264200b43638737039a07040398059068a093a039c091005a01b400086110146521402c400b834e002c03d404386de0dcc1a04029814a010a009c3610eca01e41a5807f02f6150400980290162080c25287890349004e0bd809117f600ec03b80b10026220a020c00100430024044400b806a00ba000c1a9035e01b4039873701160d24020808f012e0b7499081090002002c01695a50102053c01081d30071023e04a801d017221a41a48041005a4e5416e80968117022c00e812106920d7c0bd8041005a02844f09437026e04bc3bd86c72332025c16e82f7039602e404a823502120082045c73700e701b404f81210176010439c806d005a027c09081290102022c1ba83490a820d7c2998059082e023c01c81d303aa02f4a4680c100e6025a060c72d08f60cca05ec17b146e1e042fe8b6905be04aa045c091017a022c04b40bd812a0d1c02c822d05661f1c308885f0f5609240e080bba536025a04fc02d00da010439c8091013e50dc30886c700b2030c04b40b9a13600ba05bc07f034e010a048c06300120242059c33510c902b61ba836303e202cc19a82e3054a06a4693872d052e02b418040b39206515a058c2030e6e0dd4389817b12060dcc05994a3016e4bac05840b785320c0a059c2a126da0c4a058c35d054a0edc24540af8b8602b4110830103c622842aa40ad8d221ce2054c5b32679029e15a856a814b04a4035407386ce01ca000c33900020bd2029c2b50562014a051c091005a183c047400f90ae1ebc0644007800e003a050c009001a02049738040813f002400682bd0081000e0019158813b000c21f409b8006029a04bc00315e902560018acc8127000c6b1409180062cda047c003162502260018e54810f000c760408580063b8a040c003164d01fe0018c5680f7000c5424079800635e203bc0031cf101b60018ae280d7000c747406780063a5a031c0031d3d01860018ea080bf000c751405980062ad202ac0031b19014e0018dd0809f000c673404b800632f2021c003175901060018a688073000c54f403180063b2a017c003163900b60018b388053000c5cb401f80063dba00ec003167500660018dd4802f0b0c00c801d1eba005c1a9834b035d0076161801906c64fdc1178f5d003a06fc3a5834b09e21cf200ec625222900660b3809d003a05e41a98029003e1c6c00c4029803a1ce41b18353045e05e43a582c31eba059c199804f256a074438d858f28c100760b3801d04d20b0c0f8927b043d00760b3809d058608bc00e801f04e20114069401f8c4a4fdc00c401d85863d740b381f1045e02742f58f592572504411c81cf0ede163c1114017845e437c8e1401580063a12007c0031ccd0036001857a8013000c01c4007800615d2002cf4f0007000c00b852d003a00349ec8029000a006c00e80170a5a128c0048041001a0d1c288800f000e35d42a68207101a5734302877d0d8e061ca188d73024202ac2d287a7183e35ac1cf801e800b007400b852d0052128c0048041001a0d1c288800f002a0014a2693d9040e20344088d750c0a1df48d087db1ae6061ca188231024202ac36387a718820e241458d6e801b007401483470a2205cc00b852d001e0014003827b00122a9c02084a315be003400d8549040e202c40686050efa468402a806d046202ac016812102461b1c3d3803115aa0e7c53b801f80863722006c01d002e14b401484a315be0024020800f154e0d1c2888015000e0034166800509625134103880d0c0a1df48d08add00aa01b449e8231015604843638c410f4e2b640298587003d00a600b852d001e00141418ae6803b005c296800f002a001c33b800504f6296c45a8b73036e2ec400e8bab0052152c5a3880d102246843ba83450e3e001442c8ba9173e13646e48ba301b6016200ec005002a2ec400781b72b86) (q (ReplayFast.packedGroup 6 0xccc006809902b60cbc9d9922b0b36003c0278025030a08842c394fb013640248bb400f86ea013c9be802f004a148c1cb8185089500363798009278a013a002c021001a02441ba80030026003c00b8d4900464f1406d80b30d8218dc3968005003d004e00981a702ba01a4046805b05c600341b7809100120dd4001834d02f20c5439c8043001e005c0f88b690a2e531c026818507f219f200bc01b0a6a002401984ad0075003e006801b0a6a02440048003001e00ec15a84ac8027003400d809100120dd400180130112003c00b882100760ad40719072802f052c0488009004e41ea009c00d00120dd400180170026022200bc01b02960024019907b104241cc071803a80270d340f88035044e087c9db80450039003e0168016800705b400781a7000600ac01b807d06ea002c009802925ae01d401a402980060d3400ec1930a421372009c021006e000c014807d069a069c0bc818b1f5600c4009816f11d9004e1fb8013003a089a018c00b02ba00a403e816f21fa3f2c1fb8263044e078c0f880fb013100ae1ba8021006e0034018802900fa00e400e8317005500e6010800d034e00dc004807d02de43dc0c58035214e07c408087d0806300a41ba8013006100de00782cf00061374014807d006e0fdc11482270052004c18a87390122002c0b7816d01120d3416781d1001614840d3806f03ee00ec15a803901fa04b48fe8873005d00e60bc819321ee096404c403782da0b3c00181a7006e05840184037859e000c03e816f006200dc4769201002e208201bc12d03160dc40d14031a22600ae03e8107110242a2001c00b0062003c015807d000618d41ba803909c60fdc009809104c600f40828101217a062c01b403da1c643c4083867f21424b9487940398a4e4552015c00f005600c626c8028805700241ba807d034e00ac01c8523069a069c9008193019600c495a402b801218d400181a7005600e616c813f01f100ae1ba81a7006e041c017802b219100de0b79100806b087c1138049276d00c603893c7121d00be018846680574ecc0c58bbd05f5009e15a803a8033009c00580190002017c00a80e521f618ec01a86dd0c6e00ec24c804e804f002c0444019832a1cdc0d64005800a4b8400c40258b26163c2f185e500a6009410982152626012c023802710ce00aa013c0530b2617940129313042a163c02382130096178c01380390e5a00ae015867b012100ae0209094804f014c2c885930bca009498982150e0a00fa012c59500a603642c9858f0b22178c2f2855b004a45848bf913d006e4ef43c98673005e20b4898909321d24d440159293004d00be029858f004a16448bf859501b2164c8b08037277a1e4c339913d0bc61794023916d043a01941c880630aae0182012c0530b2a164c2c885e30bca009401791d125f61cb413d803d00ba014402b821d00aa00e43c985b729f1015e382915680a3455410e803e807b178c01792fb04f6165402980d90b2617942ad8579105a48a49e1803d00a2038489481e6805f00942ca805301b2164c2c885e50ab615e4017882d22624f0c01e912900ae00ac875855321a5015e8a092ef00d900ae015909526a24bbc8c1402f8b2a03642c9858f0b221794017879f246a015410e8059229100be2c985e500c6087402b802f2109015e8ce908f22de015c2d9865c80c744dc8ce914a804b165402980d90b26163c2c885e30bca156c2bc82af0482087c41681c50f2619cc033806b055e09040e2879710621e4c41a8673004a0e448ae916f005619ec409883d21ce018c86084110dee54d2012d13b227e50d433d90d700c6009494f40678ab620b48e892fb0e5a09ec033914100db1c148a1406b84f61f2c1064067872245cc382917080c309ec97d917c8097012c8a4405da26e00bc10e908480b300dca1593bd22aa09048bf405581b200f49de803e808f011c8b0402fa27200bc89d40418082458a029c5e50bc611a2025d089005e452a023d16d005e424a020c02f22dd00fe8b89097005e459201ec0d92b7e00dc846403188ca004e005804f000e0004231837500621cdc34b800b002500c6231803d0002021401880871012015201ec46305a2001c01f801700821a5c01e403f800e1cdc2318001001600fa009c013007f00fc01d401383e2004a01fc01500ee115c02f403d834e0d741178cd30d4617b200ec091006607c400e4039a2ce45cc01790988067024402982b70125004600880b6805f0f3404e402d8a6600f2015c05d015100a6041809c803b0adc025401386c60a941538235071a02ca008c0090302484c00e802100260b4c008803b045e00a2008c0092426004c00883570071004e010801d0022484c004802b06ae0d5402f807f00260182015c181001200ec1178375005300a4027401d801200740444029815a1d7a00ec00900f20184a40877b233200a400a80112426060439b805f06b214dc1ab807f00760dd402781471a7207c405693cb003a1d7a014c00900f20244a3e8060802300240308009002200ec015805f005a00240488bfb00ee190415a8181002a45a4073850507061fac4348605015610043be90ab00522782016c009005e01e4015805f002200ec1a3802d00fe05ec909818105a6005429b80e70ca216a403b8627065a00cc434886b0efa1d5ca1889e1015600a4620809d0b4e) (ReplayFast.packedGroup 2 0x2001c001800900320042001c00b000600440034003832a06a40d680090112001439c80910012000c33a8637001a00ec15a80e3001e22fc0f2828d0f6a1e3c8938014801f0d540718091056a00240a181970f1a1dd478c8014801b1ce43798675062a00241ba834d034e05e428b8043076e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39738 : (runProg 6 (evenMask 217) (s39738,get4 s39738 0) p39738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h40 h60 h64 h72 h76 h80 h103 h108 h124 h126 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39738 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,Z6384,(R u1 Z3 1)⟩,⟨Z983,Z4588,Z983,Z983⟩,⟨Z1871,(R Z5192 u126 126),Z1871,Z1871⟩,⟨(R u113 Z2720 113),(R Z5528 u27 27),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z3998 u26 26) u72 72),(R Z6798 u40 40),(R u12 Z152 12)⟩,⟨Z1155,(R Z4777 u72 72),Z1155,Z1155⟩,⟨(R u109 Z2122 109),(R Z5283 u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z5625 u26 26) u103 103),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z354,(R Z4212 u32 32),Z7235,Z354⟩,⟨Z1400,(R (R Z4852 u32 32) u72 72),Z1400,Z1400⟩,⟨(R u109 Z2324 109),(R (R Z5362 u20 20) u27 27),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,(R (R Z5726 u32 32) u103 103),Z3051,Z3051⟩⟩,⟨⟨Z671,(R Z4403 u112 112),(R Z7810 u40 40),Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5098,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z5443 u27 27) u32 32),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3455,Z5984,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,Z6472,(R u65 Z34 65)⟩,⟨(R Z1037 u92 92),(R (R Z4643 u103 103) u126 126),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1947 u40 40),(R Z5210 u27 27),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2770,Z5558,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4043 u72 72) u126 126),Z6898,(R u65 Z227 65)⟩,⟨Z1193,(R (R (R Z4797 u20 20) u72 72) u126 126),Z1193,Z1193⟩,⟨(R u108 Z2174 108),(R Z5303 u112 112),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2879,(R (R (R Z5645 u26 26) u112 112) u126 126),Z2879,Z2879⟩⟩,⟨⟨Z459,Z4252,Z7503,Z459⟩,⟨(R u29 Z1474 29),(R (R (R Z4881 u72 72) u103 103) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2362 109),(R Z5381 u20 20),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3183,(R Z5788 u126 126),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4451 u26 26) u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1760,(R (R Z5116 u26 26) u32 32),Z1760,Z1760⟩,⟨(R u113 Z2558 113),(R Z5463 u32 32),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3501,(R Z6072 u40 40),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,Z6584,(R u65 Z65 65)⟩,⟨Z1108,(R Z4706 u112 112),Z1108,Z1108⟩,⟨Z1970,(R Z5230 u112 112),Z1970,Z1970⟩,⟨Z2796,(R Z5577 u112 112),Z2796,Z2796⟩⟩,⟨⟨Z272,(R Z4146 u32 32),(R Z7001 u40 40),Z272⟩,⟨(R (R Z1227 u20 20) u32 32),(R (R Z4815 u32 32) u72 72),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨(R Z2214 u44 44),(R (R Z5325 u20 20) u126 126),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2934 113),(R (R Z5675 u27 27) u112 112),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4308 u20 20) u126 126),(R Z7609 u40 40),(R Z511 u76 76)⟩,⟨(R u93 Z1499 93),(R (R Z4903 u72 72) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),(R (R Z5403 u20 20) u112 112),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 (R (R Z3315 u112 112) u124 124) 128),(R Z5819 u103 103),(R u128 (R (R Z3315 u112 112) u124 124) 128),(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩,⟨⟨Z883,(R (R Z4508 u27 27) u126 126),Z883,Z883⟩,⟨(R Z1813 u103 103),(R (R Z5136 u27 27) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),(R Z5489 u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3589,Z6154,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,Z6682,(R u1 Z102 1)⟩,⟨Z1133,(R Z4759 u72 72),Z1133,Z1133⟩,⟨Z2003,(R Z5249 u27 27),Z2003,Z2003⟩,⟨Z2817,(R (R (R Z5600 u26 26) u32 32) u103 103),Z2817,Z2817⟩⟩,⟨⟨Z307,(R Z4184 u126 126),Z7114,Z307⟩,⟨(R u93 Z1287 93),(R (R Z4832 u26 26) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R u108 (R Z2293 u76 76) 108) u112 112) u124 124),(R (R (R Z5344 u20 20) u26 26) u103 103),(R (R (R u108 (R Z2293 u76 76) 108) u112 112) u124 124),(R (R (R u108 (R Z2293 u76 76) 108) u112 112) u124 124)⟩,⟨(R u60 Z3005 60),(R (R Z5698 u27 27) u112 112),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z561 u76 76),Z4356,(R Z7743 u40 40),(R Z561 u76 76)⟩,⟨(R u93 Z1583 93),(R Z5079 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2509 113),Z5425,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3353,(R Z5852 u126 126),Z3353,Z3353⟩⟩,⟨⟨Z933,(R (R Z4536 u32 32) u112 112),Z933,Z933⟩,⟨(R u108 Z1849 108),(R (R Z5170 u103 103) u126 126),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2666,(R Z5511 u26 26),Z2666,Z2666⟩,⟨Z3672,Z6256,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z6404,(R u65 Z21 65)⟩,⟨Z988,(R Z4602 u112 112),Z988,Z988⟩,⟨(R u109 Z1905 109),(R (R Z5196 u20 20) u27 27),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2742,(R (R Z5534 u32 32) u103 103),Z2742,Z2742⟩⟩,⟨⟨Z183,(R (R Z4008 u32 32) u72 72),(R Z6821 u40 40),Z183⟩,⟨Z1169,(R (R Z4782 u72 72) u126 126),Z1169,Z1169⟩,⟨Z2145,(R (R Z5287 u103 103) u112 112),Z2145,Z2145⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R (R Z5630 u26 26) u103 103) u126 126),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z374 u16 16),Z4220,Z7285,(R Z374 u16 16)⟩,⟨Z1404,(R (R Z4858 u32 32) u72 72),Z1404,Z1404⟩,⟨Z2329,(R (R Z5366 u20 20) u32 32),Z2329,Z2329⟩,⟨(R u60 (R u28 Z3067 28) 60),(R Z5732 u32 32),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4420,Z7846,(R Z695 u16 16)⟩,⟨Z1712,(R Z5103 u27 27),Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R Z5447 u27 27),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3462,Z5996,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,Z6488,(R u1 Z38 1)⟩,⟨(R Z1041 u92 92),Z4660,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1953,Z5216,Z1953,Z1953⟩,⟨Z2779,(R Z5562 u103 103),Z2779,Z2779⟩⟩,⟨⟨Z244,(R Z4126 u20 20),(R Z6924 u40 40),Z244⟩,⟨Z1198,(R (R Z4801 u27 27) u72 72),Z1198,Z1198⟩,⟨(R u108 Z2178 108),Z5309,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u128 Z2883 128),(R (R Z5652 u26 26) u126 126),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4262 u20 20) u26 26),(R Z7540 u40 40),(R u12 Z472 12)⟩,⟨(R u93 Z1485 93),(R Z4885 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R Z5386 u20 20),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3234 u64 64),(R Z5795 u103 103),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R Z4466 u26 26),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨Z1765,(R Z5120 u26 26),Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z5475,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3528,Z6092,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R Z6608 u40 40),(R u65 Z69 65)⟩,⟨Z1117,(R Z4716 u126 126),Z1117,Z1117⟩,⟨Z1974,(R (R Z5235 u26 26) u27 27),Z1974,Z1974⟩,⟨Z2803,Z5583,Z2803,Z2803⟩⟩,⟨⟨Z290,Z4156,(R Z7013 u40 40),Z290⟩,⟨Z1232,(R Z4819 u72 72),Z1232,Z1232⟩,⟨(R u108 Z2220 108),(R (R Z5329 u20 20) u32 32),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u60 Z2947 60),(R (R Z5680 u27 27) u103 103),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u12 Z517 12),Z4316,(R Z7644 u40 40),(R u12 Z517 12)⟩,⟨(R u93 Z1527 93),(R Z5061 u27 27),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5408 u20 20) u112 112),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3321,(R (R Z5826 u103 103) u126 126),Z3321,Z3321⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z4515 u32 32),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1818,(R Z5147 u32 32),Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R Z5494 u112 112),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3632,Z6184,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,Z6704,(R u65 Z116 65)⟩,⟨Z1138,(R (R Z4763 u72 72) u112 112),Z1138,Z1138⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R Z5253 u27 27) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2831,(R (R Z5604 u26 26) u32 32),Z2831,Z2831⟩⟩,⟨⟨Z315,(R Z4191 u20 20),(R Z7147 u40 40),Z315⟩,⟨Z1304,(R (R Z4837 u26 26) u72 72),Z1304,Z1304⟩,⟨(R u45 Z2299 45),(R (R Z5348 u20 20) u26 26),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3037,(R Z5704 u27 27),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z567 12),Z4368,Z7761,(R u12 Z567 12)⟩,⟨(R u93 Z1593 93),(R (R Z5083 u20 20) u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),Z5430,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3370,(R Z5862 u126 126),Z3370,Z3370⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R Z4548 u32 32) u126 126),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R u108 Z1853 108),Z5174,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2675 u124 124),(R Z5515 u26 26),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3682,Z6276,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,Z6428,(R u65 Z25 65)⟩,⟨Z1021,(R Z4616 u126 126),Z1021,Z1021⟩,⟨Z1924,(R Z5201 u20 20),Z1924,Z1924⟩,⟨Z2749,(R (R Z5540 u32 32) u126 126),Z2749,Z2749⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4019 u72 72) u103 103),(R Z6857 u40 40),(R Z191 u76 76)⟩,⟨Z1173,(R (R (R Z4786 u20 20) u26 26) u72 72),Z1173,Z1173⟩,⟨(R Z2158 u44 44),Z5292,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u128 Z2871 128),(R Z5634 u26 26),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4235 u112 112),Z7334,(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1409 u92 92),(R Z4869 u72 72),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2333 45),(R (R Z5372 u20 20) u32 32),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z5738 u32 32) u112 112),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4434 u26 26),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1736,(R Z5107 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R (R Z5452 u27 27) u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3467,Z6016,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R Z6540 u40 40),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R Z4675 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1961,Z5221,Z1961,Z1961⟩,⟨(R Z2784 u126 126),(R Z5567 u112 112),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z256,Z4134,(R Z6963 u40 40),Z256⟩,⟨Z1204,(R Z4806 u72 72),Z1204,Z1204⟩,⟨Z2189,(R (R Z5316 u20 20) u32 32),Z2189,Z2189⟩,⟨Z2889,(R (R Z5656 u27 27) u32 32),Z2889,Z2889⟩⟩,⟨⟨Z502,(R Z4276 u20 20),(R Z7544 u40 40),Z502⟩,⟨(R u93 Z1490 93),(R Z4890 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2393 45),(R (R (R Z5392 u20 20) u103 103) u112 112),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3245 128),(R Z5805 u126 126),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4476 u27 27),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1783,(R (R Z5125 u26 26) u126 126),Z1783,Z1783⟩,⟨(R u49 Z2587 49),Z5480,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3538,Z6122,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z6624 u40 40),Z88⟩,⟨Z1121,(R Z4732 u126 126),Z1121,Z1121⟩,⟨Z1990,(R (R Z5239 u26 26) u103 103),Z1990,Z1990⟩,⟨Z2807,(R (R (R Z5590 u26 26) u27 27) u103 103),Z2807,Z2807⟩⟩,⟨⟨(R Z294 u72 72),Z4167,Z7056,(R Z294 u72 72)⟩,⟨Z1240,(R (R Z4824 u72 72) u126 126),Z1240,Z1240⟩,⟨(R u108 Z2224 108),(R Z5334 u20 20),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2982,(R (R Z5686 u27 27) u103 103),Z2982,Z2982⟩⟩,⟨⟨Z551,(R Z4326 u32 32),(R Z7662 u40 40),Z551⟩,⟨(R u93 Z1532 93),Z5069,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),(R (R Z5417 u20 20) u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3331,(R (R Z5833 u103 103) u126 126),Z3331,Z3331⟩⟩,⟨⟨Z922,(R (R Z4523 u32 32) u103 103),Z922,Z922⟩,⟨Z1834,Z5159,Z1834,Z1834⟩,⟨Z2628,(R Z5499 u112 112),Z2628,Z2628⟩,⟨Z3641,(R Z6204 u40 40),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3978 u72 72),Z6735,(R u65 Z126 65)⟩,⟨Z1143,(R (R Z4768 u20 20) u72 72),Z1143,Z1143⟩,⟨(R u45 Z2089 45),(R Z5259 u32 32),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2837 u103 103),(R (R Z5612 u26 26) u112 112),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z323,(R Z4201 u26 26),Z7160,Z323⟩,⟨Z1350,(R (R (R Z4841 u27 27) u72 72) u103 103),Z1350,Z1350⟩,⟨(R u45 Z2312 45),(R (R Z5353 u20 20) u27 27),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3043,(R (R Z5717 u32 32) u103 103),Z3043,Z3043⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4376 u27 27),(R Z7773 u40 40),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u80 Z1646 80),Z5088,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2517 113),(R Z5434 u26 26),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3392,(R Z5871 u126 126),Z3392,Z3392⟩⟩,⟨⟨Z967,Z4556,Z967,Z967⟩,⟨(R u108 Z1858 108),Z5179,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2679 u124 124),(R Z5520 u26 26),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3706,Z6356,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,Z6444,(R u65 Z29 65)⟩,⟨Z1028,(R Z4627 u103 103),Z1028,Z1028⟩,⟨Z1941,(R (R Z5206 u20 20) u126 126),Z1941,Z1941⟩,⟨Z2756,Z5553,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4031 u72 72) u112 112),(R Z6861 u40 40),(R u1 Z195 1)⟩,⟨Z1186,(R (R (R Z4791 u20 20) u72 72) u103 103),Z1186,Z1186⟩,⟨(R u108 Z2165 108),Z5297,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u128 Z2875 128),(R Z5639 u26 26),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4246 u126 126),(R Z7354 u40 40),(R u65 Z441 65)⟩,⟨(R u29 Z1468 29),(R Z4875 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),(R Z5376 u20 20),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),(R (R (R Z5745 u32 32) u112 112) u126 126),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4442 u26 26),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1751,Z5111,Z1751,Z1751⟩,⟨(R u113 Z2554 113),(R Z5457 u32 32),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3495,Z6048,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z61,Z3821,Z6560,Z61⟩,⟨Z1091,(R Z4696 u112 112),Z1091,Z1091⟩,⟨Z1965,Z5226,Z1965,Z1965⟩,⟨Z2789,(R Z5572 u112 112),Z2789,Z2789⟩⟩,⟨⟨Z263,(R Z4139 u26 26),Z6976,Z263⟩,⟨(R (R Z1222 u20 20) u32 32),(R (R Z4811 u72 72) u126 126),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2209,(R Z5320 u20 20),Z2209,Z2209⟩,⟨(R u113 Z2921 113),(R (R (R Z5661 u27 27) u32 32) u126 126),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4288 u20 20),(R Z7589 u40 40),(R Z506 u76 76)⟩,⟨(R u93 Z1495 93),(R (R (R Z4896 u72 72) u112 112) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2397 45),(R (R Z5398 u20 20) u112 112),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 (R (R (R Z3311 u112 112) u124 124) u126 126) 128),(R Z5812 u126 126),(R u128 (R (R (R Z3311 u112 112) u124 124) u126 126) 128),(R u128 (R (R (R Z3311 u112 112) u124 124) u126 126) 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4492 u27 27),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,(R Z5131 u27 27),Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R Z5484 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3546,(R Z6137 u40 40),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,Z6668,(R u1 Z92 1)⟩,⟨Z1127,(R Z4754 u72 72),Z1127,Z1127⟩,⟨(R Z1998 u40 40),(R Z5243 u26 26),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2811,(R (R (R Z5596 u26 26) u27 27) u126 126),Z2811,Z2811⟩⟩,⟨⟨(R Z299 u72 72),Z4174,Z7109,(R Z299 u72 72)⟩,⟨Z1254,(R (R Z4828 u26 26) u72 72),Z1254,Z1254⟩,⟨(R u108 Z2270 108),(R (R (R Z5340 u20 20) u26 26) u27 27),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z5693 u27 27) u112 112),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z557,Z4336,Z7679,Z557⟩,⟨(R u29 Z1569 29),(R Z5074 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2505 49),Z5421,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,(R Z5843 u112 112),Z3337,Z3337⟩⟩,⟨⟨Z927,(R Z4531 u32 32),Z927,Z927⟩,⟨(R (R Z1844 u40 40) u44 44),Z5164,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2651 u20 20),Z5505,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3651,Z6228,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3986 u20 20) u72 72),Z6766,(R u65 Z130 65)⟩,⟨Z1147,(R (R Z4772 u27 27) u72 72),Z1147,Z1147⟩,⟨(R u109 Z2110 109),(R Z5277 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,(R (R Z5620 u26 26) u112 112),Z2841,Z2841⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4207 u27 27),(R Z7180 u40 40),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1356 u92 92),(R (R (R Z4847 u27 27) u72 72) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z5357 u20 20) u27 27),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3047 u124 124),(R Z5721 u32 32),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4397,(R Z7804 u40 40),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5094 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R (R Z5438 u26 26) u112 112),Z2522,Z2522⟩,⟨Z3434,Z5964,Z3434,Z3434⟩⟩,⟨⟨Z971,(R Z4572 u112 112),Z971,Z971⟩,⟨(R u108 Z1862 108),(R (R Z5185 u112 112) u126 126),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2708 113),(R (R Z5524 u27 27) u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3716,(R Z6370 u40 40),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z6388,(R u1 Z18 1)⟩,⟨Z984,(R Z4592 u103 103),Z984,Z984⟩,⟨(R u45 Z1873 45),(R Z5193 u20 20),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,(R (R Z5530 u27 27) u126 126),Z2731,Z2731⟩⟩,⟨⟨(R u12 Z159 12),(R (R Z4000 u26 26) u72 72),Z6809,(R u12 Z159 12)⟩,⟨Z1156,(R Z4778 u72 72),Z1156,Z1156⟩,⟨Z2133,Z5284,Z2133,Z2133⟩,⟨(R Z2862 u64 64),(R (R Z5626 u26 26) u103 103),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z356,Z4215,(R Z7249 u40 40),Z356⟩,⟨Z1401,(R (R Z4853 u32 32) u72 72),Z1401,Z1401⟩,⟨(R u109 Z2325 109),(R (R Z5363 u20 20) u32 32),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3054 60),(R (R (R Z5727 u32 32) u103 103) u112 112),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4404 u112 112),(R Z7813 u40 40),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5100 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R Z5444 u27 27),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3456,Z5989,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3774,Z6476,Z35⟩,⟨Z1038,(R (R Z4644 u103 103) u126 126),Z1038,Z1038⟩,⟨(R Z1948 u40 40),Z5213,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2772,(R Z5559 u103 103),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4044 u72 72) u126 126),(R Z6909 u40 40),(R u65 Z232 65)⟩,⟨Z1195,(R (R Z4798 u20 20) u72 72),Z1195,Z1195⟩,⟨(R u108 Z2175 108),(R (R Z5305 u112 112) u126 126),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u128 Z2880 128),(R (R Z5646 u26 26) u112 112),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4254 u20 20),(R Z7504 u40 40),(R u12 Z460 12)⟩,⟨(R u29 Z1475 29),(R (R Z4882 u72 72) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2364 109),(R (R Z5382 u20 20) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3211,(R Z5790 u103 103),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4452 u26 26) u112 112),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1761,(R Z5117 u26 26),Z1761,Z1761⟩,⟨Z2574,(R Z5471 u126 126),Z2574,Z2574⟩,⟨Z3505,Z6080,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,Z6588,(R u65 Z66 65)⟩,⟨Z1111,(R Z4708 u112 112),Z1111,Z1111⟩,⟨Z1971,Z5231,Z1971,Z1971⟩,⟨Z2797,(R (R Z5579 u112 112) u126 126),Z2797,Z2797⟩⟩,⟨⟨Z281,(R Z4147 u32 32),(R Z7010 u40 40),Z281⟩,⟨Z1228,(R Z4816 u72 72),Z1228,Z1228⟩,⟨(R u108 Z2217 108),(R Z5326 u20 20),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2939 113),(R Z5676 u27 27),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z512,(R Z4309 u20 20),(R Z7610 u40 40),Z512⟩,⟨(R u29 Z1508 29),(R Z5057 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2433 u103 103) u112 112),(R Z5404 u20 20),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨(R u128 (R (R (R Z3316 u112 112) u124 124) u126 126) 128),(R (R Z5821 u103 103) u126 126),(R u128 (R (R (R Z3316 u112 112) u124 124) u126 126) 128),(R u128 (R (R (R Z3316 u112 112) u124 124) u126 126) 128)⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z4510 u27 27),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R Z1814 u103 103),(R Z5137 u27 27),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),Z5490,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3591,Z6156,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,Z6683,(R u1 Z103 1)⟩,⟨Z1134,(R (R Z4760 u72 72) u103 103),Z1134,Z1134⟩,⟨Z2068,(R (R Z5250 u27 27) u103 103),Z2068,Z2068⟩,⟨Z2820,(R (R Z5601 u26 26) u32 32),Z2820,Z2820⟩⟩,⟨⟨Z308,Z4187,Z7115,Z308⟩,⟨(R u93 Z1292 93),(R (R (R Z4833 u26 26) u72 72) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R u108 (R Z2294 u76 76) 108) u112 112) u124 124),(R (R Z5345 u20 20) u26 26),(R (R (R u108 (R Z2294 u76 76) 108) u112 112) u124 124),(R (R (R u108 (R Z2294 u76 76) 108) u112 112) u124 124)⟩,⟨(R u60 Z3007 60),(R (R (R Z5700 u27 27) u112 112) u126 126),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4362 u126 126),(R Z7744 u40 40),(R Z562 u76 76)⟩,⟨(R u93 Z1590 93),(R (R Z5080 u20 20) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),(R Z5426 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3357,(R Z5853 u112 112),Z3357,Z3357⟩⟩,⟨⟨Z934,(R Z4538 u32 32),Z934,Z934⟩,⟨Z1850,(R Z5171 u103 103),Z1850,Z1850⟩,⟨Z2667,(R Z5512 u26 26),Z2667,Z2667⟩,⟨Z3675,Z6260,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,Z6412,(R u65 Z22 65)⟩,⟨Z1016,(R Z4604 u112 112),Z1016,Z1016⟩,⟨(R u109 Z1906 109),(R Z5198 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2743,(R Z5535 u32 32),Z2743,Z2743⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4012 u72 72),Z6823,(R (R Z188 u72 72) u76 76)⟩,⟨Z1170,(R Z4783 u72 72),Z1170,Z1170⟩,⟨Z2154,(R Z5288 u103 103),Z2154,Z2154⟩,⟨Z2867,(R (R Z5631 u26 26) u103 103),Z2867,Z2867⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4224 u103 103),(R Z7312 u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1406,(R (R Z4863 u72 72) u112 112),Z1406,Z1406⟩,⟨(R u45 Z2330 45),(R (R Z5367 u20 20) u32 32),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z5733 u32 32) u112 112),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4426 u26 26) u32 32),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1733,(R Z5104 u32 32),Z1733,Z1733⟩,⟨(R u49 Z2531 49),(R Z5448 u27 27),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3463,(R Z6000 u40 40),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,Z6533,(R u1 Z39 1)⟩,⟨Z1042,(R Z4667 u126 126),Z1042,Z1042⟩,⟨Z1954,(R Z5217 u112 112),Z1954,Z1954⟩,⟨(R Z2781 u126 126),(R (R Z5564 u103 103) u126 126),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z247,(R Z4128 u20 20),Z6927,Z247⟩,⟨Z1199,(R (R Z4802 u32 32) u72 72),Z1199,Z1199⟩,⟨Z2180,(R Z5312 u126 126),Z2180,Z2180⟩,⟨(R u128 Z2884 128),(R (R Z5653 u27 27) u32 32),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z491,(R (R Z4270 u20 20) u32 32),(R Z7541 u40 40),Z491⟩,⟨(R u93 Z1486 93),(R (R Z4887 u72 72) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),(R (R Z5388 u20 20) u126 126),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3235 u64 64),Z5798,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R Z4470 u27 27) u32 32),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨Z1770,(R Z5121 u26 26),Z1770,Z1770⟩,⟨(R u49 Z2578 49),(R Z5476 u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3531,Z6108,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R Z6612 u40 40),(R u65 Z70 65)⟩,⟨Z1118,Z4717,Z1118,Z1118⟩,⟨Z1975,(R (R Z5236 u26 26) u32 32),Z1975,Z1975⟩,⟨Z2804,(R Z5586 u126 126),Z2804,Z2804⟩⟩,⟨⟨Z291,(R Z4159 u103 103),Z7025,Z291⟩,⟨Z1234,(R Z4820 u72 72),Z1234,Z1234⟩,⟨(R u108 Z2221 108),(R Z5330 u20 20),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2952,(R (R (R Z5682 u27 27) u103 103) u112 112),Z2952,Z2952⟩⟩,⟨⟨(R u12 Z519 12),(R Z4318 u26 26),(R Z7652 u40 40),(R u12 Z519 12)⟩,⟨(R u93 Z1528 93),(R Z5065 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z5410 u20 20) u112 112) u126 126),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3325,(R Z5827 u103 103),Z3325,Z3325⟩⟩,⟨⟨(R Z908 u26 26),(R Z4519 u32 32),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1821,Z5156,Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z5495,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3633,Z6188,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,Z6718,(R u65 Z117 65)⟩,⟨Z1139,(R Z4764 u72 72),Z1139,Z1139⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5254 u27 27),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R Z2834 u103 103),(R (R (R Z5606 u26 26) u32 32) u126 126),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z318,Z4195,(R Z7148 u40 40),Z318⟩,⟨Z1341,(R (R (R Z4838 u27 27) u32 32) u72 72),Z1341,Z1341⟩,⟨(R u45 Z2302 45),(R (R (R Z5350 u20 20) u26 26) u126 126),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3038,(R (R Z5707 u27 27) u126 126),Z3038,Z3038⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z4369 u26 26),(R Z7770 u40 40),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1594 93),(R Z5084 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),(R (R Z5431 u26 26) u27 27),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3373,(R (R Z5864 u112 112) u126 126),Z3373,Z3373⟩⟩,⟨⟨(R Z959 u20 20),(R Z4550 u32 32),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1854,(R Z5176 u126 126),Z1854,Z1854⟩,⟨(R Z2676 u124 124),(R (R Z5516 u26 26) u112 112),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3684,Z6280,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,Z6432,(R u65 Z26 65)⟩,⟨Z1022,Z4620,Z1022,Z1022⟩,⟨Z1930,(R Z5202 u20 20),Z1930,Z1930⟩,⟨Z2750,(R Z5541 u32 32),Z2750,Z2750⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4020 u72 72) u103 103),(R Z6858 u40 40),(R (R Z192 u72 72) u76 76)⟩,⟨Z1174,(R (R (R Z4787 u20 20) u27 27) u72 72),Z1174,Z1174⟩,⟨(R Z2159 u44 44),(R Z5293 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2872,(R (R Z5636 u26 26) u126 126),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z415 1),(R Z4236 u112 112),(R Z7335 u40 40),(R u1 Z415 1)⟩,⟨(R Z1410 u92 92),(R (R Z4871 u72 72) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2334 45),(R Z5373 u20 20),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5739 u32 32),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z722,(R Z4436 u26 26),Z722,Z722⟩,⟨Z1737,Z5108,Z1737,Z1737⟩,⟨(R u113 Z2551 113),(R Z5453 u27 27),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3488,Z6020,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,Z6548,(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R Z4687 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1962,(R Z5222 u26 26),Z1962,Z1962⟩,⟨(R Z2785 u126 126),Z5568,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z258,Z4136,Z6966,Z258⟩,⟨Z1205,(R Z4807 u72 72),Z1205,Z1205⟩,⟨Z2203,(R Z5317 u20 20),Z2203,Z2203⟩,⟨Z2893,(R (R Z5657 u27 27) u32 32),Z2893,Z2893⟩⟩,⟨⟨Z503,(R Z4277 u20 20),Z7559,Z503⟩,⟨(R u93 Z1492 93),(R (R Z4892 u72 72) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),(R (R Z5393 u20 20) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3254,Z5806,Z3254,Z3254⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4477 u27 27),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1788,(R Z5126 u26 26),Z1788,Z1788⟩,⟨(R u49 Z2588 49),(R Z5481 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3540,Z6124,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,Z6656,(R u1 Z89 1)⟩,⟨Z1122,(R Z4751 u72 72),Z1122,Z1122⟩,⟨Z1993,(R Z5240 u26 26),Z1993,Z1993⟩,⟨Z2808,(R (R Z5592 u26 26) u27 27),Z2808,Z2808⟩⟩,⟨⟨(R Z295 u72 72),(R Z4170 u112 112),(R Z7060 u40 40),(R Z295 u72 72)⟩,⟨Z1242,(R Z4825 u72 72),Z1242,Z1242⟩,⟨(R u108 Z2225 108),(R (R Z5335 u20 20) u112 112),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2992,(R (R Z5688 u27 27) u112 112),Z2992,Z2992⟩⟩,⟨⟨Z554,(R Z4328 u32 32),(R Z7663 u40 40),Z554⟩,⟨(R u93 Z1534 93),(R Z5071 u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2493 49),(R Z5418 u26 26),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3332,(R Z5834 u103 103),Z3332,Z3332⟩⟩,⟨⟨Z923,(R (R Z4524 u32 32) u103 103),Z923,Z923⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5160 u112 112),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u60 Z2633 60),(R (R Z5501 u112 112) u126 126),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3642,Z6212,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3980 u72 72),Z6736,(R u65 Z127 65)⟩,⟨Z1144,(R Z4769 u72 72),Z1144,Z1144⟩,⟨(R u45 Z2095 45),(R (R Z5263 u32 32) u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2838 u103 103),(R (R Z5615 u26 26) u126 126),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z340,(R Z4202 u26 26),Z7164,Z340⟩,⟨Z1353,(R (R Z4843 u27 27) u72 72),Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R (R Z5354 u20 20) u27 27),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3044,(R Z5718 u32 32),Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4378 u32 32),(R Z7774 u40 40),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5089 u26 26),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2518 113),(R (R Z5435 u26 26) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3393,Z5902,Z3393,Z3393⟩⟩,⟨⟨Z968,(R Z4559 u103 103),Z968,Z968⟩,⟨(R u108 Z1859 108),(R Z5181 u126 126),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2680 u124 124),(R (R Z5521 u27 27) u32 32),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3707,Z6364,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,Z6456,(R u65 Z30 65)⟩,⟨Z1031,(R (R Z4631 u103 103) u112 112),Z1031,Z1031⟩,⟨Z1943,(R Z5207 u20 20),Z1943,Z1943⟩,⟨Z2757,(R Z5554 u112 112),Z2757,Z2757⟩⟩,⟨⟨Z218,(R (R Z4032 u72 72) u112 112),Z6876,Z218⟩,⟨Z1187,(R (R Z4792 u20 20) u72 72),Z1187,Z1187⟩,⟨(R u108 Z2166 108),Z5299,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2876,(R (R Z5641 u26 26) u126 126),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z446 65),(R Z4247 u126 126),(R Z7372 u40 40),(R u65 Z446 65)⟩,⟨(R u29 Z1470 29),(R (R Z4877 u72 72) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),(R (R Z5377 u20 20) u112 112),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3180 u64 64),(R (R Z5746 u32 32) u112 112),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4444 u26 26),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1752,(R Z5113 u126 126),Z1752,Z1752⟩,⟨(R u113 Z2555 113),(R Z5458 u32 32),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3496,Z6052,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,Z6564,(R u65 Z62 65)⟩,⟨Z1095,(R (R Z4702 u112 112) u126 126),Z1095,Z1095⟩,⟨Z1966,(R Z5227 u103 103),Z1966,Z1966⟩,⟨Z2792,Z5573,Z2792,Z2792⟩⟩,⟨⟨Z265,(R Z4140 u26 26),Z6977,Z265⟩,⟨(R (R Z1223 u20 20) u32 32),(R Z4812 u72 72),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨(R Z2210 u44 44),(R Z5321 u20 20),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2927 113),(R Z5671 u27 27),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4294 u20 20) u112 112),(R Z7597 u40 40),(R Z507 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z4897 u72 72) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2398 45),(R Z5399 u20 20),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 (R (R Z3312 u124 124) u126 126) 128),Z5813,(R u128 (R (R Z3312 u124 124) u126 126) 128),(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4494 u27 27) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,(R Z5132 u27 27),Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R (R Z5486 u103 103) u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3547,(R Z6140 u40 40),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,Z6676,(R u1 Z99 1)⟩,⟨Z1128,(R (R Z4755 u26 26) u72 72),Z1128,Z1128⟩,⟨(R Z1999 u40 40),(R (R Z5245 u26 26) u126 126),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2812,(R (R Z5597 u26 26) u27 27),Z2812,Z2812⟩⟩,⟨⟨Z300,Z4176,(R Z7110 u40 40),Z300⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z4829 u26 26) u72 72),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R (R Z5341 u20 20) u26 26) u32 32),(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z5694 u27 27),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z558,(R Z4340 u103 103),Z7680,Z558⟩,⟨(R u93 Z1580 93),(R (R Z5075 u20 20) u26 26),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z5422,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3341,(R (R Z5845 u112 112) u126 126),Z3341,Z3341⟩⟩,⟨⟨Z929,(R Z4532 u32 32),Z929,Z929⟩,⟨Z1845,(R Z5166 u103 103),Z1845,Z1845⟩,⟨Z2660,(R Z5508 u126 126),Z2660,Z2660⟩,⟨Z3656,Z6244,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z139,(R Z3992 u72 72),Z6767,Z139⟩,⟨Z1148,(R (R Z4773 u32 32) u72 72),Z1148,Z1148⟩,⟨(R u109 Z2115 109),Z5278,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2844,(R Z5621 u26 26),Z2844,Z2844⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4208 u27 27),(R Z7207 u40 40),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1357 u92 92),(R (R Z4848 u27 27) u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2320 109),(R (R (R Z5358 u20 20) u27 27) u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3048 u124 124),(R (R Z5723 u32 32) u126 126),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4400,(R Z7806 u40 40),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5095,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),(R Z5439 u26 26),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3451,Z5968,Z3451,Z3451⟩⟩,⟨⟨Z972,Z4576,Z972,Z972⟩,⟨Z1863,(R Z5186 u112 112),Z1863,Z1863⟩,⟨(R u113 Z2713 113),(R Z5525 u27 27),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3718,(R Z6371 u40 40),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3737,Z6392,(R u65 Z19 65)⟩,⟨Z985,Z4596,Z985,Z985⟩,⟨(R u45 Z1886 45),(R Z5194 u20 20),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2734,(R Z5531 u27 27),Z2734,Z2734⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z4006 u32 32) u72 72),(R Z6810 u40 40),(R Z164 u20 20)⟩,⟨Z1158,(R (R Z4779 u72 72) u112 112),Z1158,Z1158⟩,⟨Z2136,(R Z5285 u103 103),Z2136,Z2136⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R (R Z5627 u26 26) u103 103) u112 112),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z359,Z4216,(R Z7267 u40 40),Z359⟩,⟨Z1402,(R (R (R Z4854 u32 32) u72 72) u112 112),Z1402,Z1402⟩,⟨(R u109 Z2326 109),(R (R Z5364 u20 20) u32 32),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 (R u28 Z3056 28) 60),(R (R (R Z5730 u32 32) u103 103) u126 126),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4414 u126 126),Z7835,(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5101,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R Z5445 u27 27),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3458,Z5992,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,Z6480,(R u1 Z36 1)⟩,⟨(R Z1039 u92 92),(R Z4648 u103 103),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1950 u40 40),(R Z5214 u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2773,(R Z5560 u103 103),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z233 65),(R Z4048 u72 72),Z6912,(R u65 Z233 65)⟩,⟨Z1196,(R Z4799 u72 72),Z1196,Z1196⟩,⟨(R u108 Z2176 108),(R Z5306 u112 112),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u128 Z2881 128),(R (R Z5648 u26 26) u126 126),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4256 u20 20),(R Z7523 u40 40),(R u12 Z463 12)⟩,⟨(R u29 Z1476 29),(R Z4883 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2381 u112 112) u126 126),(R Z5383 u20 20),(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩,⟨(R Z3232 u64 64),(R Z5792 u103 103),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z776,(R (R Z4462 u26 26) u126 126),Z776,Z776⟩,⟨Z1762,(R Z5118 u26 26),Z1762,Z1762⟩,⟨Z2575,Z5472,Z2575,Z2575⟩,⟨Z3506,Z6084,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,Z6592,(R u65 Z67 65)⟩,⟨Z1114,(R Z4713 u126 126),Z1114,Z1114⟩,⟨Z1972,(R Z5233 u126 126),Z1972,Z1972⟩,⟨Z2801,(R Z5580 u112 112),Z2801,Z2801⟩⟩,⟨⟨Z282,(R Z4148 u32 32),(R Z7011 u40 40),Z282⟩,⟨Z1229,(R Z4817 u72 72),Z1229,Z1229⟩,⟨(R u108 Z2218 108),(R (R Z5327 u20 20) u26 26),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2942,(R (R Z5678 u27 27) u126 126),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z513 12),(R Z4310 u20 20),Z7621,(R u12 Z513 12)⟩,⟨(R u29 Z1509 29),Z5058,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z5406 u20 20) u126 126),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3317,(R Z5822 u103 103),Z3317,Z3317⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z4512 u27 27),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1815,(R Z5139 u32 32),Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R Z5492 u126 126),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3613,Z6172,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,Z6684,(R u1 Z104 1)⟩,⟨Z1135,(R Z4761 u72 72),Z1135,Z1135⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z5251 u27 27),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2822,(R (R Z5602 u26 26) u32 32),Z2822,Z2822⟩⟩,⟨⟨Z309,Z4188,Z7116,Z309⟩,⟨(R u93 Z1293 93),(R (R Z4834 u26 26) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2297 45),(R (R Z5346 u20 20) u26 26),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3011,(R (R Z5701 u27 27) u112 112),Z3011,Z3011⟩⟩,⟨⟨(R Z563 u76 76),(R Z4364 u126 126),(R Z7745 u40 40),(R Z563 u76 76)⟩,⟨(R u93 Z1591 93),(R Z5081 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z5427,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,(R Z5858 u126 126),Z3359,Z3359⟩⟩,⟨⟨Z936,(R (R Z4546 u32 32) u126 126),Z936,Z936⟩,⟨Z1851,Z5172,Z1851,Z1851⟩,⟨Z2670,(R (R Z5513 u26 26) u103 103),Z2670,Z2670⟩,⟨Z3677,(R Z6264 u40 40),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,Z6416,(R u65 Z23 65)⟩,⟨Z1018,Z4608,Z1018,Z1018⟩,⟨(R u109 Z1917 109),(R Z5199 u20 20),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2745,(R Z5536 u32 32),Z2745,Z2745⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4016 u72 72),(R Z6840 u40 40),(R (R Z189 u72 72) u76 76)⟩,⟨Z1171,(R (R Z4784 u20 20) u72 72),Z1171,Z1171⟩,⟨Z2156,(R (R Z5290 u103 103) u126 126),Z2156,Z2156⟩,⟨(R u128 Z2868 128),(R Z5632 u26 26),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4227,Z7323,(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1407 u92 92),(R (R Z4866 u72 72) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2331 45),(R (R (R Z5368 u20 20) u32 32) u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,(R (R Z5736 u32 32) u126 126),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4427 u26 26) u32 32),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1734,Z5105,Z1734,Z1734⟩,⟨(R u49 Z2532 49),(R (R Z5449 u27 27) u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3464,Z6008,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,Z6536,(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),(R Z4668 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1957,Z5218,Z1957,Z1957⟩,⟨(R Z2782 u126 126),(R Z5565 u103 103),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z249,Z4130,(R Z6951 u40 40),Z249⟩,⟨Z1200,(R Z4804 u72 72),Z1200,Z1200⟩,⟨Z2182,(R (R Z5314 u20 20) u26 26),Z2182,Z2182⟩,⟨Z2885,(R (R Z5654 u27 27) u32 32),Z2885,Z2885⟩⟩,⟨⟨Z492,(R (R Z4272 u20 20) u32 32),(R Z7542 u40 40),Z492⟩,⟨(R u93 Z1488 93),(R Z4888 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),(R Z5389 u20 20),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3242 128),(R Z5800 u126 126),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R Z4471 u27 27) u32 32),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨Z1772,(R (R Z5122 u26 26) u112 112),Z1772,Z1772⟩,⟨(R u49 Z2579 49),Z5477,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3533,Z6116,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3856,(R Z6616 u40 40),(R u65 Z71 65)⟩,⟨Z1119,(R Z4730 u126 126),Z1119,Z1119⟩,⟨Z1976,(R Z5237 u26 26),Z1976,Z1976⟩,⟨Z2805,(R (R (R Z5587 u26 26) u27 27) u32 32),Z2805,Z2805⟩⟩,⟨⟨Z292,(R Z4160 u103 103),Z7029,Z292⟩,⟨Z1236,(R (R Z4821 u72 72) u112 112),Z1236,Z1236⟩,⟨(R u108 Z2222 108),(R (R Z5332 u20 20) u103 103),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u60 Z2957 60),(R (R Z5683 u27 27) u103 103),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4320 u26 26),Z7655,(R u12 Z521 12)⟩,⟨(R u93 Z1529 93),Z5066,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z5411 u20 20) u112 112),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3327,(R (R (R Z5830 u103 103) u112 112) u126 126),Z3327,Z3327⟩⟩,⟨⟨Z920,(R Z4520 u32 32),Z920,Z920⟩,⟨Z1822,(R Z5157 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R Z5497 u126 126),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3635,Z6196,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,Z6722,(R u65 Z118 65)⟩,⟨Z1140,(R (R Z4766 u72 72) u126 126),Z1140,Z1140⟩,⟨Z2083,(R (R Z5256 u27 27) u126 126),Z2083,Z2083⟩,⟨Z2835,(R (R Z5607 u26 26) u32 32),Z2835,Z2835⟩⟩,⟨⟨Z320,Z4196,(R Z7149 u40 40),Z320⟩,⟨Z1342,(R (R Z4839 u27 27) u72 72),Z1342,Z1342⟩,⟨(R u45 Z2303 45),(R (R Z5351 u20 20) u26 26),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3041,(R Z5711 u32 32),Z3041,Z3041⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z4370 u26 26),(R Z7771 u40 40),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1595 93),(R (R Z5086 u20 20) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2515 113),(R (R Z5432 u26 26) u32 32),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3382,(R Z5865 u112 112),Z3382,Z3382⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z4551 u32 32),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R u108 Z1855 108),Z5177,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2677,(R Z5517 u26 26),Z2677,Z2677⟩,⟨Z3697,Z6284,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,Z6436,(R u65 Z27 65)⟩,⟨Z1025,(R Z4623 u103 103),Z1025,Z1025⟩,⟨Z1931,(R (R Z5203 u20 20) u112 112),Z1931,Z1931⟩,⟨Z2752,(R Z5543 u103 103),Z2752,Z2752⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4024 u72 72),(R Z6859 u40 40),(R (R Z193 u72 72) u76 76)⟩,⟨Z1180,(R (R (R Z4788 u20 20) u32 32) u72 72),Z1180,Z1180⟩,⟨(R Z2162 u44 44),Z5294,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2873,(R Z5637 u26 26),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z434 65),Z4239,Z7338,(R u65 Z434 65)⟩,⟨(R Z1411 u92 92),(R Z4872 u72 72),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2335 45),(R (R Z5374 u20 20) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z5741 u32 32) u126 126),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z724,(R (R Z4437 u26 26) u103 103),Z724,Z724⟩,⟨Z1749,Z5109,Z1749,Z1749⟩,⟨(R u113 Z2552 113),(R Z5455 u32 32),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,Z6024,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,Z6552,(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),(R Z4688 u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1963,(R Z5223 u27 27),Z1963,Z1963⟩,⟨(R Z2786 u126 126),(R Z5570 u126 126),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z261,(R Z4137 u26 26),Z6973,Z261⟩,⟨Z1211,(R (R Z4808 u72 72) u112 112),Z1211,Z1211⟩,⟨Z2204,(R Z5318 u20 20),Z2204,Z2204⟩,⟨(R u49 Z2895 49),(R (R (R Z5658 u27 27) u32 32) u112 112),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z504,(R Z4280 u20 20),Z7568,Z504⟩,⟨(R u93 Z1493 93),(R Z4893 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z5395 u20 20) u103 103) u126 126),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3263,(R Z5807 u112 112),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4478 u27 27),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,(R Z5129 u27 27),Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R Z5482 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3542,Z6132,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,Z6660,(R u1 Z90 1)⟩,⟨Z1124,(R (R Z4752 u20 20) u72 72),Z1124,Z1124⟩,⟨Z1994,(R Z5241 u26 26),Z1994,Z1994⟩,⟨Z2809,(R (R (R Z5593 u26 26) u27 27) u112 112),Z2809,Z2809⟩⟩,⟨⟨(R Z296 u72 72),(R Z4171 u112 112),(R Z7087 u40 40),(R Z296 u72 72)⟩,⟨Z1245,(R (R (R Z4826 u26 26) u27 27) u72 72),Z1245,Z1245⟩,⟨Z2235,(R (R Z5338 u20 20) u126 126),Z2235,Z2235⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z5689 u27 27),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z555,Z4332,(R Z7664 u40 40),Z555⟩,⟨(R u29 Z1567 29),Z5072,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),(R Z5419 u27 27),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3333,(R (R Z5837 u103 103) u126 126),Z3333,Z3333⟩⟩,⟨⟨Z924,(R Z4527 u32 32),Z924,Z924⟩,⟨(R (R Z1840 u40 40) u44 44),Z5161,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u60 Z2639 60),(R Z5502 u112 112),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3644,Z6216,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3983 u72 72),(R Z6740 u40 40),(R u65 Z128 65)⟩,⟨Z1145,(R Z4770 u72 72),Z1145,Z1145⟩,⟨(R u45 Z2096 45),(R Z5269 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2839 u103 103),(R Z5616 u26 26),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z343,(R Z4203 u26 26),Z7165,Z343⟩,⟨(R Z1354 u92 92),(R (R (R Z4844 u27 27) u72 72) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2315 109),(R (R (R Z5355 u20 20) u27 27) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3045,(R Z5719 u32 32),Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4384,Z7789,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5090 u27 27),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2519 113),(R Z5436 u26 26),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3395,Z5942,Z3395,Z3395⟩⟩,⟨⟨Z969,(R Z4560 u103 103),Z969,Z969⟩,⟨Z1860,Z5182,Z1860,Z1860⟩,⟨Z2681,(R Z5522 u27 27),Z2681,Z2681⟩,⟨Z3708,Z6368,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3769,Z6460,(R u65 Z31 65)⟩,⟨Z1034,(R Z4636 u103 103),Z1034,Z1034⟩,⟨(R Z1945 u40 40),Z5208,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2763,Z5555,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z221 65),(R Z4036 u72 72),(R Z6893 u40 40),(R u65 Z221 65)⟩,⟨Z1190,(R (R Z4793 u20 20) u72 72),Z1190,Z1190⟩,⟨Z2171,(R Z5301 u126 126),Z2171,Z2171⟩,⟨(R u128 Z2877 128),(R Z5642 u26 26),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4248 u126 126),Z7390,(R u65 Z447 65)⟩,⟨(R u29 Z1471 29),(R (R (R Z4878 u72 72) u103 103) u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2339 45),(R Z5378 u20 20),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3181 u64 64),(R Z5749 u32 32),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4446 u26 26),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,Z5114,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R (R Z5459 u32 32) u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3498,Z6056,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R Z6572 u40 40),(R u65 Z63 65)⟩,⟨Z1099,(R (R Z4703 u112 112) u126 126),Z1099,Z1099⟩,⟨Z1968,Z5228,Z1968,Z1968⟩,⟨Z2794,(R Z5575 u126 126),Z2794,Z2794⟩⟩,⟨⟨Z267,(R Z4143 u27 27),Z6979,Z267⟩,⟨(R Z1224 u20 20),(R (R Z4813 u26 26) u72 72),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2211 u44 44),(R (R Z5322 u20 20) u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2928 113),(R (R Z5672 u27 27) u103 103),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4296 u20 20) u112 112),(R Z7607 u40 40),(R Z508 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z4899 u72 72) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),(R (R Z5401 u20 20) u126 126),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 (R (R (R Z3313 u112 112) u124 124) u126 126) 128),(R Z5816 u126 126),(R u128 (R (R (R Z3313 u112 112) u124 124) u126 126) 128),(R u128 (R (R (R Z3313 u112 112) u124 124) u126 126) 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4496 u27 27) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1811,(R (R Z5133 u27 27) u112 112),Z1811,Z1811⟩,⟨(R u113 Z2603 113),(R Z5487 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3550,Z6148,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,Z6680,(R u1 Z100 1)⟩,⟨Z1131,(R (R Z4756 u27 27) u72 72),Z1131,Z1131⟩,⟨(R Z2001 u40 40),(R Z5246 u26 26),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2813,(R (R Z5598 u26 26) u32 32),Z2813,Z2813⟩⟩,⟨⟨Z302,(R Z4182 u126 126),Z7112,Z302⟩,⟨(R u93 Z1281 93),(R (R (R Z4830 u26 26) u72 72) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124),(R (R Z5342 u20 20) u26 26),(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124),(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124)⟩,⟨Z2999,(R (R Z5696 u27 27) u126 126),Z2999,Z2999⟩⟩,⟨⟨(R Z559 u76 76),Z4344,(R Z7733 u40 40),(R Z559 u76 76)⟩,⟨(R u93 Z1581 93),(R (R Z5076 u20 20) u27 27),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),(R Z5423 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3351,(R Z5846 u112 112),Z3351,Z3351⟩⟩,⟨⟨Z930,(R (R Z4534 u32 32) u112 112),Z930,Z930⟩,⟨(R u108 Z1846 108),(R (R Z5167 u103 103) u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2661,(R (R Z5509 u26 26) u27 27),Z2661,Z2661⟩,⟨Z3661,Z6248,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,(R Z3996 u72 72),Z6770,Z141⟩,⟨Z1153,(R Z4775 u72 72),Z1153,Z1153⟩,⟨(R u109 Z2116 109),(R Z5280 u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2847,(R (R Z5623 u26 26) u126 126),Z2847,Z2847⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4210 u32 32),(R Z7230 u40 40),(R (R Z350 u72 72) u103 103)⟩,⟨Z1358,(R (R Z4849 u32 32) u72 72),Z1358,Z1358⟩,⟨(R u109 Z2322 109),(R (R Z5359 u20 20) u27 27),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3049 u124 124),(R Z5724 u32 32),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4401 u112 112),(R Z7808 u40 40),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5096,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z5441 u26 26) u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z5976,Z3452,Z3452⟩⟩,⟨⟨Z979,(R Z4583 u126 126),Z979,Z979⟩,⟨(R u108 Z1864 108),(R Z5188 u126 126),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2714 113),(R Z5526 u27 27),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3719,(R Z6372 u40 40),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3738,Z6396,(R u65 Z20 65)⟩,⟨Z986,Z4600,Z986,Z986⟩,⟨Z1894,(R (R Z5195 u20 20) u26 26),Z1894,Z1894⟩,⟨Z2736,(R Z5533 u32 32),Z2736,Z2736⟩⟩,⟨⟨Z177,(R (R Z4007 u32 32) u72 72),Z6820,Z177⟩,⟨Z1167,(R Z4780 u72 72),Z1167,Z1167⟩,⟨Z2144,(R Z5286 u103 103),Z2144,Z2144⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z5628 u26 26) u103 103),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z365,Z4219,Z7280,Z365⟩,⟨Z1403,(R (R (R Z4857 u32 32) u72 72) u126 126),Z1403,Z1403⟩,⟨(R u109 Z2328 109),(R (R (R Z5365 u20 20) u32 32) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 (R u28 Z3061 28) 60),(R (R Z5731 u32 32) u103 103),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4416 u126 126),Z7844,(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5102 u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z5446 u27 27) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3460,Z5993,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,Z6484,(R u1 Z37 1)⟩,⟨(R Z1040 u92 92),(R Z4656 u112 112),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1951,Z5215,Z1951,Z1951⟩,⟨Z2776,(R (R Z5561 u103 103) u112 112),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z239 65),Z4123,Z6920,(R u65 Z239 65)⟩,⟨Z1197,(R (R Z4800 u26 26) u72 72),Z1197,Z1197⟩,⟨(R u108 Z2177 108),(R Z5308 u126 126),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2882,(R Z5649 u26 26),Z2882,Z2882⟩⟩,⟨⟨(R u12 Z470 12),(R Z4258 u20 20),(R Z7531 u40 40),(R u12 Z470 12)⟩,⟨(R u29 Z1483 29),(R (R Z4884 u72 72) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,(R (R Z5385 u20 20) u112 112),Z2382,Z2382⟩,⟨(R Z3233 u64 64),(R (R Z5794 u103 103) u126 126),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4464 u26 26) u126 126),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1763,(R (R Z5119 u26 26) u103 103),Z1763,Z1763⟩,⟨(R u49 Z2576 49),(R Z5473 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3527,Z6088,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z6596,(R u65 Z68 65)⟩,⟨Z1116,(R Z4714 u126 126),Z1116,Z1116⟩,⟨Z1973,Z5234,Z1973,Z1973⟩,⟨Z2802,(R Z5582 u126 126),Z2802,Z2802⟩⟩,⟨⟨Z283,Z4152,(R Z7012 u40 40),Z283⟩,⟨Z1231,(R (R Z4818 u72 72) u103 103),Z1231,Z1231⟩,⟨(R u108 Z2219 108),(R (R Z5328 u20 20) u27 27),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2946,(R Z5679 u27 27),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z516 12),(R Z4312 u20 20),Z7625,(R u12 Z516 12)⟩,⟨(R u29 Z1510 29),(R Z5060 u26 26),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z5407 u20 20),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3318,(R Z5824 u103 103),Z3318,Z3318⟩⟩,⟨⟨(R Z906 u20 20),(R Z4514 u32 32),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1817 u103 103),(R (R Z5140 u32 32) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z5493,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3620,Z6180,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,Z6696,(R u65 Z115 65)⟩,⟨Z1137,(R Z4762 u72 72),Z1137,Z1137⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z5252 u27 27),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2828,(R (R (R Z5603 u26 26) u32 32) u112 112),Z2828,Z2828⟩⟩,⟨⟨Z310,(R Z4190 u20 20),(R Z7137 u40 40),Z310⟩,⟨(R u93 Z1299 93),(R (R (R Z4836 u26 26) u72 72) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2298 45),(R (R (R Z5347 u20 20) u26 26) u112 112),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3025 u27 27),(R (R Z5703 u27 27) u126 126),(R Z3025 u27 27),(R Z3025 u27 27)⟩⟩,⟨⟨Z564,Z4365,(R Z7746 u40 40),Z564⟩,⟨(R u93 Z1592 93),(R Z5082 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),(R Z5429 u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3363,Z5859,Z3363,Z3363⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R Z4547 u32 32) u126 126),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R u108 Z1852 108),(R Z5173 u112 112),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2673,(R Z5514 u26 26),Z2673,Z2673⟩,⟨Z3680,Z6272,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R Z6420 u40 40),(R u65 Z24 65)⟩,⟨Z1019,(R Z4615 u126 126),Z1019,Z1019⟩,⟨(R Z1920 u103 103),(R (R Z5200 u20 20) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2748,(R (R Z5537 u32 32) u112 112),Z2748,Z2748⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4017 u72 72) u103 103),(R Z6848 u40 40),(R Z190 u72 72)⟩,⟨Z1172,(R (R Z4785 u20 20) u72 72),Z1172,Z1172⟩,⟨(R Z2157 u44 44),(R Z5291 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2869,(R (R Z5633 u26 26) u112 112),Z2869,Z2869⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4231,(R Z7324 u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1408 u92 92),(R (R Z4868 u72 72) u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2332 45),(R (R (R Z5371 u20 20) u32 32) u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z5737 u32 32),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4428 u26 26) u32 32),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1735,Z5106,Z1735,Z1735⟩,⟨(R u113 Z2549 113),(R Z5450 u27 27),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3465,Z6012,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,(R Z6538 u40 40),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z4672,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,(R Z5220 u126 126),Z1960,Z1960⟩,⟨Z2783,Z5566,Z2783,Z2783⟩⟩,⟨⟨Z255,Z4132,Z6957,Z255⟩,⟨Z1201,(R (R Z4805 u72 72) u103 103),Z1201,Z1201⟩,⟨Z2187,(R (R Z5315 u20 20) u27 27),Z2187,Z2187⟩,⟨(R u128 Z2886 128),(R (R (R Z5655 u27 27) u32 32) u103 103),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z495,(R Z4273 u20 20),(R Z7543 u40 40),Z495⟩,⟨(R u93 Z1489 93),(R (R Z4889 u72 72) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),(R (R Z5390 u20 20) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3243 128),Z5801,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R Z4472 u27 27) u32 32),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨Z1782,(R Z5123 u26 26),Z1782,Z1782⟩,⟨(R u49 Z2586 49),(R Z5479 u126 126),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3536,Z6120,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z87,Z3860,(R Z6620 u40 40),Z87⟩,⟨Z1120,(R Z4731 u126 126),Z1120,Z1120⟩,⟨Z1989,(R Z5238 u26 26),Z1989,Z1989⟩,⟨Z2806,(R (R Z5589 u26 26) u27 27),Z2806,Z2806⟩⟩,⟨⟨Z293,Z4164,(R Z7045 u40 40),Z293⟩,⟨Z1238,(R Z4822 u72 72),Z1238,Z1238⟩,⟨(R u108 Z2223 108),(R Z5333 u20 20),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u60 Z2958 60),(R (R (R Z5685 u27 27) u103 103) u126 126),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z550,(R Z4324 u27 27),(R Z7661 u40 40),Z550⟩,⟨(R u93 Z1531 93),(R Z5068 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R Z5413 u20 20) u126 126),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3328,(R (R Z5831 u103 103) u112 112),Z3328,Z3328⟩⟩,⟨⟨Z921,(R (R Z4522 u32 32) u103 103),Z921,Z921⟩,⟨Z1828,Z5158,Z1828,Z1828⟩,⟨Z2626,Z5498,Z2626,Z2626⟩,⟨Z3639,Z6200,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3938,(R Z6723 u40 40),(R u65 Z125 65)⟩,⟨Z1142,(R Z4767 u72 72),Z1142,Z1142⟩,⟨(R u45 Z2084 45),(R Z5257 u27 27),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2836 u103 103),(R (R Z5609 u26 26) u103 103),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z321,Z4200,(R Z7150 u40 40),Z321⟩,⟨Z1343,(R (R Z4840 u27 27) u72 72),Z1343,Z1343⟩,⟨(R u45 Z2306 45),(R (R (R Z5352 u20 20) u27 27) u32 32),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3042,(R (R Z5712 u32 32) u112 112),Z3042,Z3042⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z4374 u27 27),(R Z7772 u40 40),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5087 u20 20),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2516 113),(R Z5433 u26 26),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3385,(R (R Z5868 u112 112) u126 126),Z3385,Z3385⟩⟩,⟨⟨(R Z962 u27 27),(R Z4552 u32 32),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1856,(R Z5178 u112 112),Z1856,Z1856⟩,⟨(R Z2678 u124 124),(R (R Z5519 u26 26) u126 126),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3703,Z6288,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,Z6440,(R u65 Z28 65)⟩,⟨Z1027,(R Z4624 u103 103),Z1027,Z1027⟩,⟨Z1934,(R Z5204 u20 20),Z1934,Z1934⟩,⟨Z2754,(R Z5551 u103 103),Z2754,Z2754⟩⟩,⟨⟨Z194,(R Z4028 u72 72),(R Z6860 u40 40),Z194⟩,⟨Z1181,(R (R Z4789 u20 20) u72 72),Z1181,Z1181⟩,⟨(R u108 Z2164 108),(R Z5296 u126 126),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u128 Z2874 128),(R (R Z5638 u26 26) u112 112),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4240,Z7340,(R u65 Z440 65)⟩,⟨Z1412,(R (R Z4874 u72 72) u126 126),Z1412,Z1412⟩,⟨(R u45 Z2336 45),(R Z5375 u20 20),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z5742 u32 32),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4441 u26 26),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1750,(R Z5110 u112 112),Z1750,Z1750⟩,⟨(R u113 Z2553 113),(R (R Z5456 u32 32) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,Z6032,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3820,Z6556,(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),(R Z4694 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1964,Z5225,Z1964,Z1964⟩,⟨Z2787,Z5571,Z2787,Z2787⟩⟩,⟨⟨Z262,(R Z4138 u26 26),(R Z6974 u40 40),Z262⟩,⟨Z1217,(R Z4809 u72 72),Z1217,Z1217⟩,⟨Z2205,(R (R Z5319 u20 20) u103 103),Z2205,Z2205⟩,⟨(R u49 Z2907 49),(R (R Z5659 u27 27) u32 32),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z505,(R (R Z4281 u20 20) u103 103),(R Z7570 u40 40),Z505⟩,⟨(R u93 Z1494 93),(R (R Z4894 u72 72) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2396 45),(R (R Z5396 u20 20) u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3299 128),(R (R Z5809 u112 112) u126 126),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4480 u27 27),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1791,(R (R Z5130 u27 27) u103 103),Z1791,Z1791⟩,⟨(R u49 Z2590 49),(R (R Z5483 u103 103) u112 112),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3545,Z6136,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,Z6664,(R u1 Z91 1)⟩,⟨Z1125,(R Z4753 u72 72),Z1125,Z1125⟩,⟨Z1996,(R (R Z5242 u26 26) u112 112),Z1996,Z1996⟩,⟨Z2810,(R (R Z5594 u26 26) u27 27),Z2810,Z2810⟩⟩,⟨⟨(R Z297 u72 72),(R Z4172 u112 112),(R Z7099 u40 40),(R Z297 u72 72)⟩,⟨(R Z1251 u72 72),(R (R (R Z4827 u26 26) u32 32) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2241,(R Z5339 u20 20),Z2241,Z2241⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z5692 u27 27),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z556,Z4333,(R Z7665 u40 40),Z556⟩,⟨(R u29 Z1568 29),(R Z5073 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2495 49),(R Z5420 u32 32),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3335,Z5842,Z3335,Z3335⟩⟩,⟨⟨Z926,(R Z4528 u32 32),Z926,Z926⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5163 u126 126),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u60 Z2645 60),(R Z5504 u126 126),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3649,Z6224,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3984 u72 72),(R Z6756 u40 40),(R u65 Z129 65)⟩,⟨Z1146,(R (R Z4771 u26 26) u72 72),Z1146,Z1146⟩,⟨Z2107,Z5276,Z2107,Z2107⟩,⟨Z2840,(R Z5619 u26 26),Z2840,Z2840⟩⟩,⟨⟨(R Z347 u72 72),(R Z4204 u26 26),Z7176,(R Z347 u72 72)⟩,⟨(R Z1355 u92 92),(R (R Z4845 u27 27) u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z5356 u20 20) u27 27),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3046 u124 124),(R (R Z5720 u32 32) u112 112),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4392 u103 103),(R Z7803 u40 40),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1659,Z5093,Z1659,Z1659⟩,⟨(R u113 Z2521 113),(R Z5437 u26 26),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3399,Z5960,Z3399,Z3399⟩⟩,⟨⟨Z970,Z4564,Z970,Z970⟩,⟨(R u108 Z1861 108),(R Z5183 u112 112),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2682 49),(R Z5523 u27 27),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3710,(R Z6369 u40 40),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3771,(R Z6464 u40 40),(R u65 Z32 65)⟩,⟨(R Z1036 u92 92),(R (R Z4642 u103 103) u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1946 u40 40),(R Z5209 u26 26),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2764,(R Z5557 u126 126),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4042 u72 72) u126 126),Z6895,(R u65 Z226 65)⟩,⟨Z1191,(R (R (R Z4794 u20 20) u72 72) u112 112),Z1191,Z1191⟩,⟨(R u108 Z2173 108),Z5302,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2878,(R (R Z5643 u26 26) u112 112),Z2878,Z2878⟩⟩,⟨⟨Z455,Z4251,(R Z7493 u40 40),Z455⟩,⟨(R u29 Z1472 29),(R (R Z4879 u72 72) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2360 109),(R (R Z5380 u20 20) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3182 u64 64),(R (R Z5752 u32 32) u126 126),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4450 u26 26) u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1756,(R (R Z5115 u26 26) u27 27),Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R (R Z5462 u32 32) u126 126),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3500,Z6068,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,Z6580,(R u65 Z64 65)⟩,⟨Z1107,(R (R Z4704 u112 112) u126 126),Z1107,Z1107⟩,⟨Z1969,Z5229,Z1969,Z1969⟩,⟨Z2795,Z5576,Z2795,Z2795⟩⟩,⟨⟨Z269,(R Z4144 u27 27),(R Z6993 u40 40),Z269⟩,⟨(R (R Z1226 u20 20) u32 32),(R (R Z4814 u27 27) u72 72),(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨(R Z2212 u44 44),(R Z5323 u20 20),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2933 113),(R Z5674 u27 27),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4306 u20 20) u126 126),(R Z7608 u40 40),(R Z509 u76 76)⟩,⟨(R u93 Z1498 93),(R Z4900 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),(R Z5402 u20 20),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 (R (R Z3314 u112 112) u126 126) 128),(R Z5817 u103 103),(R u128 (R (R Z3314 u112 112) u126 126) 128),(R u128 (R (R Z3314 u112 112) u126 126) 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4507 u27 27) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1812 u103 103),(R Z5134 u27 27),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),Z5488,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3559,Z6152,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,Z6681,(R u1 Z101 1)⟩,⟨Z1132,(R (R Z4757 u32 32) u72 72),Z1132,Z1132⟩,⟨(R Z2002 u40 40),(R Z5248 u27 27),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2815,(R (R Z5599 u26 26) u32 32),Z2815,Z2815⟩⟩,⟨⟨Z306,(R Z4183 u126 126),Z7113,Z306⟩,⟨(R u93 Z1286 93),(R (R Z4831 u26 26) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R Z5343 u20 20) u26 26),(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨(R u60 Z3000 60),(R Z5697 u27 27),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4352 u112 112),(R Z7742 u40 40),(R Z560 u76 76)⟩,⟨(R u93 Z1582 93),(R Z5078 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z5424,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3352,(R Z5848 u126 126),Z3352,Z3352⟩⟩,⟨⟨Z932,(R (R Z4535 u32 32) u112 112),Z932,Z932⟩,⟨Z1847,(R Z5168 u103 103),Z1847,Z1847⟩,⟨Z2664,(R (R Z5510 u26 26) u32 32),Z2664,Z2664⟩,⟨Z3665,Z6255,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z3997 u26 26) u72 72),(R Z6771 u40 40),(R u12 Z146 12)⟩,⟨Z1154,(R (R Z4776 u72 72) u103 103),Z1154,Z1154⟩,⟨(R u109 Z2121 109),Z5281,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2853,(R Z5624 u26 26),Z2853,Z2853⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4211 u32 32),Z7233,(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1359 u92 92),(R (R Z4850 u32 32) u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2323 109),(R (R (R Z5361 u20 20) u27 27) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3050 u124 124),(R (R Z5725 u32 32) u103 103),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4402 u112 112),(R Z7809 u40 40),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5097 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z5442 u26 26),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3454,Z5980,Z3454,Z3454⟩⟩,⟨⟨Z980,(R Z4584 u126 126),Z980,Z980⟩,⟨Z1867,Z5189,Z1867,Z1867⟩,⟨(R u113 Z2719 113),(R (R Z5527 u27 27) u112 112),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3724,Z6380,Z3724,Z3724⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39738 ok39738)
