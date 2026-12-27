import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s25235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 1297089473536000016) (lf 1130494775330652172) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 141300197728433) (lf 91268860657676) (lf 141300197728433) (lf 141300197728433)) (lf 15638241445)) (node (node (lf 13490004103) (lf 95667175669776) (lf 13490004103) (lf 13490004103)) (node (lf 59926672416805) (lf 792718756635082774) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 96767089967126) (lf 13758980235) (lf 13758980235)) (lf 1957999)) (node (node (lf 44531361898505) (lf 109962840309806) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089971177462849682) (lf 1130531061630828592) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16309215443) (lf 8781587024572645507120) (lf 16309215443) (lf 16309215443)) (lf 2056315)) (node (node (lf 100615582834835) (lf 138550008840236) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526425) (lf 1130534363923857512) (lf 12953526425) (lf 12953526425)) (lf 8389369941) (lf 3227913))) (node (node (node (lf 2483101701) (lf 3473755) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1098963530625744908) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 140746884644876) (lf 125908377215173) (lf 125908377215173)) (lf 7986798631)) (node (node (lf 11476770955) (lf 7527046280379342618640) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 747687708499165220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 96768029491236) (lf 121510062301381) (lf 121510062301381)) (lf 16577880243)) (node (node (lf 114908697059465) (lf 1490998) (lf 114908697059465) (lf 114908697059465)) (node (lf 103915996881045) (lf 936856485035114564) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098995421161226388) (lf 130854232637496) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141304224719085)) (node (node (lf 7896026202252887867526) (lf 139650191573046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466523) (lf 8781280757807751200776) (lf 1466523) (lf 1466523)) (lf 6376054815) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 936833944174329870) (lf 12416589991) (lf 12416589991)) (node (lf 1035945575462789254) (lf 108861181181966) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1621353597059760200)) (node (node (lf 112711552868493) (lf 109960827043856) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384971407) (lf 1098968479434702884) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449698375) (lf 140748495257636) (lf 7449698375) (lf 7449698375)) (lf 9298262528114529304756)) (node (node (lf 12013723795) (lf 138552156323916) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1130531063107223622) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 135253084520516) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445881521099733975230)) (node (node (lf 101715094446217) (lf 138004682096667) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 8707610875103090622472) (lf 12685058221) (lf 12685058221)) (lf 1153045214564942032) (lf 3522863))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 828759099600830600) (lf 792718756500865044) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128107132035271) (lf 108861583835156) (lf 128107132035271) (lf 128107132035271)) (lf 1941613)) (node (node (lf 96216999387271) (lf 117658348077086) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702701) (lf 1130534359494672422) (lf 11879702701) (lf 11879702701)) (node (lf 44535388905489) (lf 127554489745446) (lf 44535388905489) (lf 44535388905489)) (lf 17249001717)) (node (node (lf 954846693886673028) (lf 95668115193886) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1405158271937314840) (lf 1107999867945271376) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1810587) (lf 135253889826896) (lf 1810587) (lf 1810587)) (lf 17249050817)) (node (node (lf 855771350710796430) (lf 1130517864806744072) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 130851011411976) (lf 12953575583) (lf 12953575583)) (lf 1990891) (lf 3391803)))) (node (node (node (node (lf 155659) (lf 3359055) (lf 155659) (lf 155659)) (node (lf 1315106069726666756) (lf 882790748511567884) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1153027620231151800) (lf 101164465455116) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16443547845)) (node (node (lf 10268778629) (lf 109960827043856) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238059478307651596) (lf 1130511268676403222) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921925) (lf 108861718052886) (lf 44535388921925) (lf 44535388921925)) (lf 139654017663206)) (node (node (lf 26939175837705) (lf 138550143057966) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638464533) (lf 882806692436803640) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 130853695766576) (lf 64327135043605) (lf 64327135043605)) (lf 1007723)) (node (node (lf 118208171548823) (lf 9371765740242601426990) (lf 118208171548823) (lf 118208171548823)) (node (lf 516123) (lf 1130538761970434152) (lf 516123) (lf 516123)) (lf 16980386013) (lf 3490059))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 1324114369164140550) (lf 698139315632504846) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 954875284611965060) (lf 82472901722126) (lf 954875284611965060) (lf 954875284611965060)) (lf 15638257863)) (node (node (lf 13624500363) (lf 7527055287578597376016) (lf 13624500363) (lf 13624500363)) (node (lf 34637904994343) (lf 1130504672546062372) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629957) (lf 9076626836764408348708) (lf 130306960629957) (lf 130306960629957)) (lf 68727329169461)) (node (node (lf 114910844559501) (lf 112163071557696) (lf 114910844559501) (lf 114910844559501)) (node (lf 9002857885867424759956) (lf 1130531062973005892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 108864805060676) (lf 65426781003799) (lf 65426781003799)) (lf 9445872513900345000124)) (node (node (lf 1677910037) (lf 138551351017536) (lf 1677910037) (lf 1677910037)) (node (lf 2056347) (lf 8781289765007005958152) (lf 2056347) (lf 2056347)) (lf 15101321431) (lf 3326245))) (node (node (node (lf 1543577607) (lf 3195253) (lf 1543577607) (lf 1543577607)) (node (lf 15637880999) (lf 1044920335231418382) (lf 15637880999) (lf 15637880999)) (node (lf 57729259987013) (lf 129751902421006) (lf 57729259987013) (lf 57729259987013)) (lf 1908967)) (node (node (lf 7527046280383705464964) (lf 139647641436176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 792724804284579878) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322848423588385046542) (lf 9445525690541763067942) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 13798700558169410289718)) (node (node (lf 1220629) (lf 1753174) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1098987171132375110) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 127556637229126) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70927023841377)) (node (node (lf 101165338640520) (lf 698136016694919176) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564735) (lf 9445525674049088651272) (lf 1564735) (lf 1564735)) (lf 140752589668560) (lf 3260721))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 1044936280432230536) (lf 936833944576983060) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 114912455598217) (lf 130851816718356) (lf 114912455598217) (lf 114912455598217)) (lf 139104127639725)) (node (node (lf 6420178585566483398790) (lf 98967589650476) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702673) (lf 1130538757541249062) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556881) (lf 140748629475366) (lf 123709085556881) (lf 123709085556881)) (lf 17249001657)) (node (node (lf 954862087250813060) (lf 9371810767442782191646) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953526455) (lf 16846258284) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 130857453863016) (lf 1826971) (lf 1826971)) (lf 3162371)) (node (node (lf 8191210140077751713934) (lf 1130531058946473992) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 9003074032256896827400) (lf 17114325175) (lf 17114325175)) (lf 7852597349) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 10403020812) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 9445624755439914237964) (lf 1613893) (lf 1613893)) (lf 1892455)) (node (node (lf 110511187435657) (lf 1179664) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812916909) (lf 10403102742) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551661581) (lf 130851950936086) (lf 59928551661581) (lf 59928551661581)) (lf 139654017630382)) (node (node (lf 3288473609) (lf 112162266251316) (lf 3288473609) (lf 3288473609)) (node (lf 93091568025198314593337364) (lf 936849887965347896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 107764488110136) (lf 117112149942421) (lf 117112149942421)) (lf 2056427)) (node (node (lf 100615985488019) (lf 116559910174766) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 1130537662861443182) (lf 1548459) (lf 1548459)) (lf 1135030266232471756) (lf 3162383))) (node (node (node (lf 10000343173) (lf 3195235) (lf 10000343173) (lf 10000343173)) (node (lf 15503515783) (lf 747682759824424974) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 91268994875406) (lf 1630279) (lf 1630279)) (lf 16040911015)) (node (node (lf 9887652990688889487364) (lf 7822230214356251344912) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 25841409253391) (lf 11007123492) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707800064226900869260) (lf 108862657576996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443662517)) (node (node (lf 7674638247921714299016) (lf 1572928) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1499191) (lf 1130537660042870852) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 114362363281476) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 115457138711704186634747998)) (node (node (lf 3825410071) (lf 139651667968076) (lf 3825410071) (lf 3825410071)) (node (lf 4362575917) (lf 6789077433839769534472) (lf 4362575917) (lf 4362575917)) (lf 14967038111) (lf 3260711))) (node (node (node (lf 2617368583) (lf 3309943) (lf 2617368583) (lf 2617368583)) (node (lf 15637815461) (lf 1130534357884059662) (lf 15637815461) (lf 15637815461)) (node (lf 57729259986953) (lf 6789077440436839301140) (lf 57729259986953) (lf 57729259986953)) (lf 1925227)) (node (node (lf 1171471) (lf 1245208) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1130512369261789222) (lf 1450033) (lf 1450033)) (node (lf 12322920488879004368910) (lf 7305793449980110340134) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 17114783975)) (node (node (lf 10182981059645284720644) (lf 2064508) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076653869361651826838) (lf 13959913552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 135253218738246) (lf 778267) (lf 778267)) (lf 1729453183866765376)) (node (node (lf 1302683) (lf 1130493675550572552) (lf 1302683) (lf 1302683)) (node (lf 8523358271) (lf 107761266884616) (lf 8523358271) (lf 8523358271)) (lf 942183) (lf 3424567))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611234443) (lf 1071941933398343700) (lf 11611234443) (lf 11611234443)) (node (lf 936859236700815496) (lf 6789140491931134230550) (lf 936859236700815496) (lf 936859236700815496)) (lf 130307497500845)) (node (node (lf 783713206245908614) (lf 112161729380396) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751766673) (lf 1130511270421233712) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159329734800) (lf 101166881374256) (lf 123159329734800) (lf 123159329734800)) (lf 16443580601)) (node (node (lf 47832447000599) (lf 139648580960286) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515703) (lf 16375832692) (lf 1515703) (lf 1515703)) (node (lf 2056395) (lf 135255768875116) (lf 2056395) (lf 2056395)) (lf 3293443)) (node (node (lf 4362330129) (lf 1130538755527983112) (lf 4362330129) (lf 4362330129)) (node (lf 9371810785588483047582) (lf 8707502790911056789516) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7315693637) (lf 3522881)))) (node (node (node (node (lf 80273610948740) (lf 3539287) (lf 80273610948740) (lf 80273610948740)) (node (lf 99517413499013) (lf 1062934733606715404) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910847266820) (lf 129751768203276) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7047274535)) (node (node (lf 1138699) (lf 7379409277394614468624) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 1130533258909286422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082885) (lf 7305658340891777351716) (lf 114912724082885) (lf 114912724082885)) (lf 16577896691)) (node (node (lf 79724190736521) (lf 105565330604086) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916265447589) (lf 1130534360702631992) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 114361557975096) (lf 134704470204565) (lf 134704470204565)) (lf 114852675792889672658419772)) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 6493884492663606050824) (lf 1564843) (lf 1564843)) (lf 8523620447) (lf 3490079))) (node (node (node (lf 11074117765) (lf 3228009) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 1130504671069667342) (lf 11879637157) (lf 11879637157)) (node (lf 118210990497927) (lf 101164599672846) (lf 118210990497927) (lf 118210990497927)) (lf 9076870068535266164902)) (node (node (lf 112709673787531) (lf 7822284257551779889168) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122169870) (lf 1062939682415673380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6376005703) (lf 127554355527716) (lf 6376005703) (lf 6376005703)) (lf 16980549813)) (node (node (lf 1543675923) (lf 1638472) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 1130517868967493702) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 127556503011396) (lf 135804116164759) (lf 135804116164759)) (lf 141304358953199)) (node (node (lf 31337759285257) (lf 85221681618958) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107757) (lf 8707601867903835865096) (lf 8389107757) (lf 8389107757)) (lf 8657838161) (lf 3391789))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 12416589961) (lf 738675560972320788) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874249) (lf 96766955749396) (lf 57729796874249) (lf 57729796874249)) (lf 15906726059)) (node (node (lf 81604190059559036492267526) (lf 98966650126366) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416605713) (lf 16845684774) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436448785) (lf 108862791794726) (lf 5436448785) (lf 5436448785)) (lf 16577781943)) (node (node (lf 99516071190661) (lf 7084324430306089467934) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 1130533262801600592) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 127557308317776) (lf 1827037) (lf 1827037)) (lf 17249067233)) (node (node (lf 2080563215) (lf 1130511267736879112) (lf 2080563215) (lf 2080563215)) (node (lf 8523341871) (lf 114358336749576) (lf 8523341871) (lf 8523341871)) (lf 1925349) (lf 3178809))) (node (node (node (lf 9740205143287027277828) (lf 6420151563962208682000) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15771984011) (lf 1130538756333289492) (lf 15771984011) (lf 15771984011)) (node (lf 1044949476249731208) (lf 9076536757075279380502) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1067481769849749676)) (node (node (lf 1140973581) (lf 138550008840236) (lf 1140973581) (lf 1140973581)) (node (lf 12282405043) (lf 1130517867491098672) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 7674737344151785357360) (lf 5839167571) (lf 5839167571)) (lf 140753999134904)) (node (node (lf 84023517546408279848181778) (lf 98967589650476) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 12953526453) (lf 17181139072) (lf 12953526453) (lf 12953526453)) (lf 6510321749) (lf 3547567)) (node (node (lf 6509764625) (lf 698140415009931276) (lf 6509764625) (lf 6509764625)) (node (lf 70922862534705) (lf 7305649320498383061004) (lf 70922862534705) (lf 70922862534705)) (lf 6778560549) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 792718755963994124) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 7674638245168773726220) (lf 141300197695665) (lf 141300197695665)) (lf 16443613413)) (node (node (lf 84122371432581) (lf 98965710602256) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416781) (lf 1130500273559961622) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 7231952421693516349462) (lf 15772246155) (lf 15772246155)) (lf 8523735087)) (node (node (lf 3288473615) (lf 112161863598126) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 1071953478740197424) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 9076734929752535203888) (lf 14430134419) (lf 14430134419)) (lf 1024123)) (node (node (lf 118207768879251) (lf 7084369475098456277038) (lf 118207768879251) (lf 118207768879251)) (node (lf 1581241) (lf 1099005862830047336) (lf 1581241) (lf 1581241)) (lf 8389369933) (lf 3260681))) (node (node (node (lf 4630585349) (lf 3539291) (lf 4630585349) (lf 4630585349)) (node (lf 1324087980348203014) (lf 1130537656284774412) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 125908377247941) (lf 9445795892225754628108) (lf 125908377247941) (lf 125908377247941)) (lf 6912794663)) (node (node (lf 13624254603) (lf 94567664025616) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 1130494776941264932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 7231952429390097743908) (lf 130306155323589) (lf 130306155323589)) (lf 16309182643)) (node (node (lf 114910844559503) (lf 138550679928886) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702322458773) (lf 13154607172) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653250196) (lf 135252279214136) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 139104664527069)) (node (node (lf 7896026205551489900678) (lf 9371846814931498893376) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056371) (lf 9445363544462503018504) (lf 2056371) (lf 2056371)) (lf 1040479) (lf 3227941))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637129) (lf 1130517865209397262) (lf 11879637129) (lf 11879637129)) (node (lf 126458200121478) (lf 114358739402766) (lf 126458200121478) (lf 126458200121478)) (lf 197919140266056)) (node (node (lf 112711552835717) (lf 112159850332176) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384938639) (lf 1130537657895387172) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449862215) (lf 8781695104366632828964) (lf 7449862215) (lf 7449862215)) (lf 2023543)) (node (node (lf 14161207443) (lf 139651667968076) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 1130533262130511942) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917328870719638) (lf 140750642741316) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445881521099197104318)) (node (node (lf 828746454143238280) (lf 130852286586990) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091061) (lf 9445480638052814864392) (lf 16980091061) (lf 16980091061)) (lf 123709958095056) (lf 3178801))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 1044936280432230564) (lf 1130504671472320532) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 114912455614601) (lf 8707800032884510294036) (lf 114912455614601) (lf 114912455614601)) (lf 68726792233005)) (node (node (lf 96217938927759) (lf 123155906297886) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751783085) (lf 1098969578946330662) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395921) (lf 129753513033766) (lf 53331750395921) (lf 53331750395921)) (lf 16577896681)) (node (node (lf 954862087250813074) (lf 98966650126366) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115288719541) (lf 15570526312) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 140751448047696) (lf 1827027) (lf 1827027)) (lf 141304224555201)) (node (node (lf 999886538786652302) (lf 10402988040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341567) (lf 134149546344456) (lf 17114341567) (lf 17114341567)) (lf 133056612319460) (lf 3473723)))) (node (node (node (node (lf 1161938600137375748) (lf 3457359) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1315106070263537668) (lf 891797947766325260) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1153027620231151792) (lf 7674728317161321299980) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16443547813)) (node (node (lf 110511187370117) (lf 112159850332176) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125925) (lf 891797948437413910) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 9445624760937472376854) (lf 59928820162629) (lf 59928820162629)) (lf 1144045712696983726)) (node (node (lf 3288473613) (lf 139649654702126) (lf 3288473613) (lf 3288473613)) (node (lf 64325255864357) (lf 1130511270958104632) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509879364) (lf 135251742343216) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2072827)) (node (node (lf 100615582834823) (lf 105564793733166) (lf 100615582834823) (lf 100615582834823)) (node (lf 94905178124558540946620442) (lf 1130534364192292972) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 14832804045) (lf 3522827))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 698140415144149006) (lf 12282355879) (lf 12282355879)) (node (lf 1026932878649892996) (lf 90169483231246) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638257831)) (node (node (lf 7453250302387237781643) (lf 7895990169053459496976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 882795697320525860) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 7305793448880598712356) (lf 130305886822541) (lf 130305886822541)) (lf 13724904574675183108148)) (node (node (lf 114910844559497) (lf 116561118134336) (lf 114910844559497) (lf 114910844559497)) (node (lf 9002839869819446395028) (lf 1130533261996294212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 9002902928456405270596) (lf 65426780905495) (lf 65426780905495)) (lf 9445872513899808129212)) (node (node (lf 13745439023113) (lf 139650862661696) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150015983770) (lf 6789068426640514777096) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 17114603743) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3277173) (lf 2617319431) (lf 2617319431)) (node (lf 15637733513) (lf 1130531059349127182) (lf 15637733513) (lf 15637733513)) (node (lf 40136939708425) (lf 130851414065166) (lf 40136939708425) (lf 40136939708425)) (lf 15638241481)) (node (node (lf 918828891648401546) (lf 86871619387416) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8781505959783715651726) (lf 882796796832153638) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182422974478) (lf 7231952430489609371686) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 17114783987)) (node (node (lf 46732801155093) (lf 138552827412566) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 1107994370387132486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 129755660517446) (lf 761931) (lf 761931)) (lf 70927023841345)) (node (node (lf 101165338624136) (lf 1130481580922486792) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362592311) (lf 7674674271766769500168) (lf 4362592311) (lf 4362592311)) (lf 140752589652176) (lf 3309873))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432214152) (lf 10403086356) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128106595131529) (lf 140747421515796) (lf 128106595131529) (lf 128106595131529)) (lf 130307900154029)) (node (node (lf 711647915559436422) (lf 100067101294636) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751783057) (lf 1153012774474874918) (lf 106114751783057) (lf 106114751783057)) (node (lf 123709085524113) (lf 9445795906519405789222) (lf 123709085524113) (lf 123709085524113)) (lf 16577798329)) (node (node (lf 1237015) (lf 112160789856286) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 15972810779) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728715) (lf 135255500439656) (lf 1728715) (lf 1728715)) (lf 3187075)) (node (node (lf 2080579601) (lf 1130533257969762312) (lf 2080579601) (lf 2080579601)) (node (lf 12819226783) (lf 9445795890026731372552) (lf 12819226783) (lf 12819226783)) (lf 7047258181) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 12148056197) (lf 16845471756) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 114358605185036) (lf 46734412161093) (lf 46734412161093)) (lf 7449944167)) (node (node (lf 13490069641) (lf 138548129792016) (lf 13490069641) (lf 13490069641)) (node (lf 130304007577741) (lf 16845553686) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 135249997512726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1144045712696983726)) (node (node (lf 5435957257) (lf 117659824472116) (lf 5435957257) (lf 5435957257)) (node (lf 101716973740197) (lf 12349300792) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319253) (lf 8707746009480191049784) (lf 134704470319253) (lf 134704470319253)) (lf 2072701)) (node (node (lf 118208171532435) (lf 117659421818926) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 1108016360619688046) (lf 1548443) (lf 1548443)) (lf 1826911) (lf 3277077))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360903) (lf 1130494775464869902) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839069255) (lf 7674638246268285353998) (lf 5839069255) (lf 5839069255)) (lf 16577781959)) (node (node (lf 81000834017446539126980612) (lf 7527091316375616405520) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 16845668388) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 8560181053094384680996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576181)) (node (node (lf 936845489248256140) (lf 138551351017536) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339772698647) (lf 1107993270875504708) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 8560226106682844512324) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 115457138711704186634616894)) (node (node (lf 31337759301641) (lf 139652204838996) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389140541) (lf 7305586267904576503816) (lf 8389140541) (lf 8389140541)) (lf 17114587295) (lf 3309863))) (node (node (node (lf 2617434119) (lf 3342711) (lf 2617434119) (lf 2617434119)) (node (lf 12416491657) (lf 1098963530759962638) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874309) (lf 82473304375316) (lf 57729796874309) (lf 57729796874309)) (lf 7449976939)) (node (node (lf 2080514063) (lf 86871619387416) (lf 2080514063) (lf 2080514063)) (node (lf 35737416622125) (lf 936839992360697894) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 7674728331454972461094) (lf 1712209) (lf 1712209)) (lf 17114783959)) (node (node (lf 99516071190675) (lf 2080894) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 16846028880) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 140750776959046) (lf 680011) (lf 680011)) (lf 17249067261)) (node (node (lf 1269907) (lf 1130494775062216712) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 8707745983091911983112) (lf 4228309039) (lf 4228309039)) (lf 942187) (lf 3473719))) (node (node (node (lf 9740205138888510980100) (lf 3277185) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 1130534358286712852) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 7231862349700968775702) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104127393965)) (node (node (lf 783713206178758790) (lf 116559775957036) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953460881) (lf 891809493645049904) (lf 12953460881) (lf 12953460881)) (node (lf 123159329702032) (lf 7674728336952530599984) (lf 123159329702032) (lf 123159329702032)) (lf 17248886969)) (node (node (lf 30238650327059) (lf 7084333445201925619756) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416639129) (lf 16846323828) (lf 12416639129) (lf 12416639129)) (node (lf 1663131) (lf 140753327095916) (lf 1663131) (lf 1663131)) (lf 3350935)) (node (node (lf 6509813777) (lf 698136016963354636) (lf 6509813777) (lf 6509813777)) (node (lf 1581121) (lf 8781289767206029213708) (lf 1581121) (lf 1581121)) (lf 7315693605) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 1130533258238197772) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565911115702276) (lf 130851279847436) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7449927751)) (node (node (lf 1006739467) (lf 7526983229984559317008) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 1071941933532561430) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323595) (lf 8781397866791225835556) (lf 130306155323595) (lf 130306155323595)) (lf 16443662547)) (node (node (lf 97316511015053) (lf 109963377180726) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716973625493) (lf 1130537659237564472) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364932) (lf 8707800052675719594040) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 114852675792889672658288700)) (node (node (lf 6715326495144419672198) (lf 9298059833138968330294) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564827) (lf 7674476113383164837896) (lf 1564827) (lf 1564827)) (lf 6510338079) (lf 3244321))) (node (node (node (lf 13221601413) (lf 3260777) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 882790748645785614) (lf 12416508069) (lf 12416508069)) (node (lf 126458200129735) (lf 7674728318260832927758) (lf 126458200129735) (lf 126458200129735)) (lf 1908841)) (node (node (lf 112711552835723) (lf 8265006115321614434320) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510351) (lf 1130533259848810532) (lf 97318524510351) (lf 97318524510351)) (node (lf 7449747527) (lf 129753378816036) (lf 7449747527) (lf 7449747527)) (lf 16443547861)) (node (node (lf 10134659219) (lf 116561923440716) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 13288824902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 129755526299716) (lf 135804653068487) (lf 135804653068487)) (lf 140204310388959)) (node (node (lf 3825410057) (lf 137998641618964) (lf 3825410057) (lf 3825410057)) (node (lf 12953559221) (lf 9445471630853560107016) (lf 12953559221) (lf 12953559221)) (lf 12987084341976450695248) (lf 3408175))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 15637881009) (lf 1130493676355878932) (lf 15637881009) (lf 15637881009)) (node (lf 114912455614661) (lf 101165002326036) (lf 114912455614661) (lf 114912455614661)) (lf 16040943819)) (node (node (lf 87420906365067) (lf 105563719991326) (lf 87420906365067) (lf 87420906365067)) (node (lf 11215908654132681342992) (lf 1044926383417786406) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510223433) (lf 9445624769733565399078) (lf 6510223433) (lf 6510223433)) (lf 16577650871)) (node (node (lf 117108257235077) (lf 7527046288075924013086) (lf 117108257235077) (lf 117108257235077)) (node (lf 1405158271937331252) (lf 1071971070926241872) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810643) (lf 129756331606096) (lf 1810643) (lf 1810643)) (lf 17249067201)) (node (node (lf 86441664369572064459407374) (lf 891797947497889800) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 9445669789237164769288) (lf 8523341855) (lf 8523341855)) (lf 1990885) (lf 3211577))) (node (node (node (lf 84122371432583) (lf 7379382255796850196496) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053937981860438154) (lf 738675561106538518) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 630859) (lf 7305658333195195957270) (lf 630859) (lf 630859)) (lf 1135037413930401964)) (node (node (lf 26939175854093) (lf 139649520484396) (lf 26939175854093) (lf 26939175854093)) (node (lf 12148170899) (lf 11812429872) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 108863462883376) (lf 14430150867) (lf 14430150867)) (lf 135256306679992)) (node (node (lf 84023517546404981246148614) (lf 105564659515436) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 17181925504) (lf 12416622745) (lf 12416622745)) (lf 6510321741) (lf 3383707)) (node (node (lf 6510092313) (lf 738675560435449868) (lf 6510092313) (lf 6510092313)) (node (lf 8657575993) (lf 90169349013516) (lf 8657575993) (lf 8657575993)) (lf 15906709733) (lf 3293509))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 90119) (lf 90119)) (node (lf 1315079681447600132) (lf 828747552983023628) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 869299194305118384) (lf 96766418878476) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906676933)) (node (node (lf 9731907717) (lf 100065222246416) (lf 9731907717) (lf 9731907717)) (node (lf 59926403915789) (lf 1130504671606538262) (lf 59926403915789) (lf 59926403915789)) (node (lf 128656552321162) (lf 101165136543766) (lf 128656552321162) (lf 128656552321162)) (lf 140203773485231)) (node (node (lf 44533509398543) (lf 117659421818926) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987412517) (lf 1098975076504469552) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089988771796639890) (lf 127555160834096) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1040507)) (node (node (lf 87421443301511) (lf 7379517380278345973806) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526425) (lf 1130537662458789992) (lf 12953526425) (lf 12953526425)) (lf 15101305045) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 1324114369164197927) (lf 1107970729880502284) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 117111747289221) (lf 9445831921022773657612) (lf 117111747289221) (lf 117111747289221)) (lf 16040927463)) (node (node (lf 11476787339) (lf 6715398548333900709904) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 792723704772952100) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 7305739405685070168100) (lf 114912724033677) (lf 114912724033677)) (lf 9224480056519836713138)) (node (node (lf 97316510998665) (lf 139650191573046) (lf 97316510998665) (lf 97316510998665)) (node (lf 6936804533563976614036) (lf 16845930564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 140749837434936) (lf 1761367) (lf 1761367)) (lf 9445872513900345131228)) (node (node (lf 7896026205551422750854) (lf 116561118134336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1400987) (lf 78074452492296) (lf 1400987) (lf 1400987)) (lf 778271) (lf 3260709))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 15637815463) (lf 10403037198) (lf 15637815463) (lf 15637815463)) (node (lf 1646665) (lf 8781587005880947834894) (lf 1646665) (lf 1646665)) (lf 197919140249672)) (node (node (lf 774698310208405636) (lf 117657408552976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010555477762724118670) (lf 1107975678689460260) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7449665551) (lf 7674638259462424887334) (lf 7449665551) (lf 7449665551)) (lf 69826975260759)) (node (node (lf 14161436819) (lf 1736788) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418967) (lf 1071965573368102982) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951382) (lf 9445831951809099235396) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9408965512754617893054)) (node (node (lf 84122707067016) (lf 138005084799003) (lf 84122707067016) (lf 84122707067016)) (node (lf 16980091053) (lf 7674638242969750470664) (lf 16980091053) (lf 16980091053)) (lf 140752589668572) (lf 3211569))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 1044931881714614408) (lf 882790749048438804) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128106595147913) (lf 9445669795834234535956) (lf 128106595147913) (lf 128106595147913)) (lf 13429720636300764741676)) (node (node (lf 96217938911371) (lf 1294366) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524526737) (lf 1130537658029604902) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085556937) (lf 130853024677926) (lf 123709085556937) (lf 123709085556937)) (lf 16577896633)) (node (node (lf 7822230218758660702340) (lf 100066161770526) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 16846225512) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 9445795929609149972560) (lf 1827019) (lf 1827019)) (lf 17248821441)) (node (node (lf 999903581552459926) (lf 16845438984) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 135249057988616) (lf 12819292335) (lf 12819292335)) (lf 1876069) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 1130512367516958732) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620231119024) (lf 107761535320076) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15369543845)) (node (node (lf 13490004101) (lf 116557896908816) (lf 13490004101) (lf 13490004101)) (node (lf 97318390243469) (lf 1130512368188047382) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 114359276273686) (lf 44535388872717) (lf 44535388872717)) (lf 131407344877742)) (node (node (lf 5435957261) (lf 100067638165556) (lf 5435957261) (lf 5435957261)) (node (lf 64325255864341) (lf 891813891691561016) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879316) (lf 140749300564016) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2089211)) (node (node (lf 118207768879239) (lf 9371810776238875213870) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564861) (lf 1130537662727225452) (lf 1564861) (lf 1564861)) (lf 16980353237) (lf 3195149))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 738675560569667598) (lf 11745419399) (lf 11745419399)) (node (lf 1026937276696404100) (lf 8560027918612425900046) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16577847527)) (node (node (lf 1155085) (lf 95667175669776) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 891802896575283236) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132676) (lf 107763145932836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16980549875)) (node (node (lf 792713258540826760) (lf 117660629778496) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9002857884217955877012) (lf 1071964473856475204) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672326) (lf 9076689904751377694788) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 9335178535360133824700)) (node (node (lf 31337759301653) (lf 138551887888456) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548349) (lf 81372987424776) (lf 1548349) (lf 1548349)) (lf 15101321375) (lf 3211559))) (node (node (node (lf 4764803079) (lf 3162487) (lf 4764803079) (lf 4764803079)) (node (lf 12416589989) (lf 1130533258372415502) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874311) (lf 140747018862606) (lf 57729796874311) (lf 57729796874311)) (lf 1908965)) (node (node (lf 918828891447050372) (lf 105563317338136) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 1130511269750145062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879407054862) (lf 101166210285606) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16577880279)) (node (node (lf 10182836929063844724740) (lf 139652339056726) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651925142) (lf 1130538759688732742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 130855172161606) (lf 761883) (lf 761883)) (lf 70927023611969)) (node (node (lf 1269787) (lf 1130485978969063432) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 101164197019656) (lf 4362592303) (lf 4362592303)) (lf 843877) (lf 3424565))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 16845537300) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035209) (lf 8707908119275567382548) (lf 128107132035209) (lf 128107132035209)) (lf 139104127590605)) (node (node (lf 783705509597364358) (lf 105564659515436) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12953460909) (lf 1130504673351368752) (lf 12953460909) (lf 12953460909)) (node (lf 123159329734856) (lf 9445831935316424818726) (lf 123159329734856) (lf 123159329734856)) (lf 17248985321)) (node (node (lf 47830433718291) (lf 116558836432926) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953526455) (lf 15973179502) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 140753058660456) (lf 2056403) (lf 2056403)) (lf 3195139)) (node (node (lf 4362330137) (lf 1071941932593037320) (lf 4362330137) (lf 4362330137)) (node (lf 17114325167) (lf 9445831918823750402056) (lf 17114325167) (lf 17114325167)) (lf 7047258149) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 1044920335097200652) (lf 15369412773) (lf 15369412773)) (node (lf 46734143692805) (lf 9445669791436188024844) (lf 46734143692805) (lf 46734143692805)) (lf 7986815079)) (node (node (lf 13490135177) (lf 139647641436176) (lf 13490135177) (lf 13490135177)) (node (lf 130304812884133) (lf 1044920335768289302) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344237589254090412032012) (lf 140747555733526) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7986913395)) (node (node (lf 44533509398537) (lf 1474612) (lf 44533509398537) (lf 44533509398537)) (node (lf 99517816152213) (lf 16845832248) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206597) (lf 9076680890955053170744) (lf 134705007206597) (lf 134705007206597)) (lf 70926889558125)) (node (node (lf 100615985488007) (lf 105565330604086) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 1130538762373087342) (lf 2056381) (lf 2056381)) (lf 6510338135) (lf 3277079))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 792718756098211854) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504451858438) (lf 96766553096206) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16577781927)) (node (node (lf 9887797121270128132100) (lf 7822239221555506102288) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026049777679) (lf 1044925283906158628) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 8781541981979301953572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16980549861)) (node (node (lf 936845489248256136) (lf 139650862661696) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 65424767508519) (lf 1130538759554515012) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 8707800059272789360708) (lf 135804116164807) (lf 135804116164807)) (lf 115457138711704186097745982)) (node (node (lf 1677893641) (lf 139652339056726) (lf 1677893641) (lf 1677893641)) (node (lf 4094074925) (lf 82472499068936) (lf 4094074925) (lf 4094074925)) (lf 1843297) (lf 3326247))) (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (node (lf 15637880997) (lf 1107970730014720014) (lf 15637880997) (lf 15637880997)) (node (lf 44535120437257) (lf 7305649324896429572116) (lf 44535120437257) (lf 44535120437257)) (lf 16040960235)) (node (node (lf 3154255887) (lf 7379562404179991855128) (lf 3154255887) (lf 3154255887)) (node (lf 26941189365777) (lf 1130517866820010022) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436448841) (lf 107763280150566) (lf 5436448841) (lf 5436448841)) (lf 17114783927)) (node (node (lf 117108257235091) (lf 139654889193596) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558581) (lf 1044949473161969744) (lf 35737953558581) (lf 35737953558581)) (node (lf 614427) (lf 8781713137456840015942) (lf 614427) (lf 614427)) (lf 141304359002337)) (node (node (lf 1269899) (lf 792718755695558664) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 9445615746041636225032) (lf 8523341879) (lf 8523341879)) (lf 1594336947366314084) (lf 3506487))) (node (node (node (lf 9740205143286557491204) (lf 83572547584016) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452171) (lf 1130537656821645332) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 7305649325995941199894) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1135037413930598604)) (node (node (lf 1187857) (lf 117659287601196) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 1130512369932877872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229187940496) (lf 107763951239216) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 140753999134952)) (node (node (lf 47832446984211) (lf 7527055302971760164908) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526453) (lf 16510050422) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 140753461313646) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3449251)) (node (node (lf 6510092319) (lf 1130484879725854732) (lf 6510092319) (lf 6510092319)) (node (lf 4362575921) (lf 81373255860236) (lf 4362575921) (lf 4362575921)) (lf 7852564549) (lf 3178821)))) (node (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 1071941932861472780) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 134149814779916) (lf 117111747322053) (lf 117111747322053)) (lf 7449927719)) (node (node (lf 80396297311661228071944203) (lf 6420241635954756255760) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8707655931444491223180) (lf 1130534358420930582) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 9445480653445977653284) (lf 114912724082829) (lf 114912724082829)) (lf 16443662515)) (node (node (lf 114908697059469) (lf 112162400469046) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025317) (lf 1130538758749208632) (lf 134702591025317) (lf 134702591025317)) (node (lf 990909030104334484) (lf 9445669815625443835960) (lf 990909030104334484) (lf 990909030104334484)) (lf 114852675792889672121417788)) (node (node (lf 7895918115861830975622) (lf 9371846809433940754486) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056383) (lf 76974940848136) (lf 2056383) (lf 2056383)) (lf 778327) (lf 3277089))) (node (node (node (lf 11074183301) (lf 3309929) (lf 11074183301) (lf 11074183301)) (node (lf 11208532105) (lf 891797947900542990) (lf 11208532105) (lf 11208532105)) (node (lf 117661167575174) (lf 107761669537806) (lf 117661167575174) (lf 117661167575174)) (lf 197919140266084)) (node (node (lf 95117487743109) (lf 105562780467216) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524477583) (lf 1071946881670430756) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436399631) (lf 130852890460196) (lf 5436399631) (lf 5436399631)) (lf 16443547829)) (node (node (lf 12013707411) (lf 117661435084876) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 16845946950) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068439) (lf 130855037943876) (lf 135804653068439) (lf 135804653068439)) (lf 9445881521099734106334)) (node (node (lf 84122774184073) (lf 96767426125872) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 7305658325498614562824) (lf 12953559213) (lf 12953559213)) (lf 141302345490641) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 15637815433) (lf 747682760227078164) (lf 15637815433) (lf 15637815433)) (node (lf 128106595147973) (lf 9445561709443177447444) (lf 128106595147973) (lf 128106595147973)) (lf 16040943787)) (node (node (lf 96216999387275) (lf 112160789856286) (lf 96216999387275) (lf 96216999387275)) (node (lf 1369121227842879504) (lf 1130531060959739942) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5436416017) (lf 114360350015526) (lf 5436416017) (lf 5436416017)) (lf 140204310421719)) (node (node (lf 117110136316053) (lf 94568603549726) (lf 117110136316053) (lf 117110136316053)) (node (lf 1405154423445291032) (lf 1130534362313244752) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810635) (lf 130855843250256) (lf 1810635) (lf 1810635)) (lf 141304358772929)) (node (node (lf 105014031999119) (lf 1130512367248523272) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575607) (lf 127552476479496) (lf 12953575607) (lf 12953575607)) (lf 1925351) (lf 3277113))) (node (node (node (lf 9731907719) (lf 86871082516496) (lf 9731907719) (lf 9731907719)) (node (lf 1417261) (lf 747682760361295894) (lf 1417261) (lf 1417261)) (node (lf 614411) (lf 91269531746326) (lf 614411) (lf 614411)) (lf 9298226494919463764140)) (node (node (lf 1140973577) (lf 100067235512366) (lf 1140973577) (lf 1140973577)) (node (lf 16308936883) (lf 16845766704) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 9445624775231123537968) (lf 16309199059) (lf 16309199059)) (lf 140753999036600)) (node (node (lf 84023517546408279848181766) (lf 109962706092076) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1515701) (lf 1130533264412213352) (lf 1515701) (lf 1515701)) (lf 8389402717) (lf 3178761)) (node (node (lf 6510092305) (lf 1130493675819008012) (lf 6510092305) (lf 6510092305)) (node (lf 8657575985) (lf 9445471633052583362572) (lf 8657575985) (lf 8657575985)) (lf 16443580645) (lf 3342661))))) (node (node (node (node (node (lf 155655) (lf 3490125) (lf 155655) (lf 155655)) (node (lf 1315106070263595045) (lf 1130504670935449612) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 9445602264933595545776) (lf 9445525676248111906828) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15906676901)) (node (node (lf 110510650499205) (lf 105562780467216) (lf 110510650499205) (lf 110510650499205)) (node (lf 90673421238059478307651620) (lf 882790749182656534) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 107762206408726) (lf 1679437) (lf 1679437)) (lf 140203773452463)) (node (node (lf 1140957193) (lf 1425454) (lf 1140957193) (lf 1140957193)) (node (lf 33538930286613) (lf 1107982275759226928) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 129754184122416) (lf 1744981) (lf 1744981)) (lf 1007731)) (node (node (lf 100615985504407) (lf 100067235512366) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515673) (lf 1108013062084804712) (lf 1515673) (lf 1515673)) (lf 15101305037) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 1324114368627269638) (lf 1130538755796418572) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1026937276964864197) (lf 81373390077966) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16577798375)) (node (node (lf 13624270987) (lf 7379481334988652527632) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 828752501791981604) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323533) (lf 101166076067876) (lf 130306155323533) (lf 130306155323533)) (lf 2007157)) (node (node (lf 114908697043081) (lf 109964048269376) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759972) (lf 1044942876092203076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 8707908139066776682552) (lf 47834326425623) (lf 47834326425623)) (lf 9445872513900345131196)) (node (node (lf 1253401) (lf 117660629778496) (lf 1253401) (lf 1253401)) (node (lf 2056363) (lf 8707502788712033533960) (lf 2056363) (lf 2056363)) (lf 8523603999) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 12416508041) (lf 16845488142) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453701) (lf 127552879132686) (lf 44535120453701) (lf 44535120453701)) (lf 15638257865)) (node (node (lf 918813498284261508) (lf 138548129792016) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 1130538757407031332) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879407054918) (lf 96768163708966) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 69826975031351)) (node (node (lf 7748434236364146507923) (lf 138552693194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1130534361642156102) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 114362497499206) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2105473)) (node (node (lf 101165338640532) (lf 698134917183275016) (lf 101165338640532) (lf 101165338640532)) (node (lf 1135012671898681516) (lf 96766150443016) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1153045214564942032) (lf 3244337))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279761125512) (lf 891797948303196180) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107132035269) (lf 127553281785876) (lf 128107132035269) (lf 128107132035269)) (lf 139104127639757)) (node (node (lf 96217938911367) (lf 95669054717996) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953460911) (lf 1107976778201088038) (lf 12953460911) (lf 12953460911)) (node (lf 114912724066449) (lf 135251071254566) (lf 114912724066449) (lf 114912724066449)) (lf 17249001705)) (node (node (lf 954862087049461892) (lf 105563719991326) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107974297) (lf 15838961772) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 129757942218856) (lf 2056415) (lf 2056415)) (lf 1157564759124213952)) (node (node (lf 999903581552459918) (lf 1044920334828765192) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 140746616209416) (lf 12819292319) (lf 12819292319)) (lf 7315726437) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 936833944040112140) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620096901296) (lf 108861046964236) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 9003074085041038983332)) (node (node (lf 10268844169) (lf 123154966773776) (lf 10268844169) (lf 10268844169)) (node (lf 130304007577765) (lf 936833944711200790) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 127553416003606) (lf 59928820162573) (lf 59928820162573)) (lf 139654017663150)) (node (node (lf 44533509398541) (lf 105565196386356) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987297813) (lf 1130512370469748792) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 7305793459875714990136) (lf 134704470319301) (lf 134704470319301)) (lf 2056435)) (node (node (lf 118209782161559) (lf 109962840309806) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548467) (lf 1099009161364930670) (lf 1548467) (lf 1548467)) (lf 16980353229) (lf 3244301))) (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 1130493675953225742) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276964839556) (lf 7674593210272011567118) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16040911047)) (node (node (lf 42334217707533) (lf 6715425569931664982032) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060943) (lf 1130512369127571492) (lf 61026184060943) (lf 61026184060943)) (node (lf 8117504253868195217548) (lf 9445615761434799013924) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662549)) (node (node (lf 936828446616682632) (lf 123158187999296) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424645268) (lf 1098986071620747332) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12617996332616565440534) (lf 9445624786226239815748) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2089087)) (node (node (lf 1677910025) (lf 138552156323916) (lf 1677910025) (lf 1677910025)) (node (lf 4362575925) (lf 6124994647185017716744) (lf 4362575925) (lf 4362575925)) (lf 17114587351) (lf 3227943))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (node (lf 11879620745) (lf 1071941932995690510) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 8781695092272004923406) (lf 44535120453641) (lf 44535120453641)) (lf 1908937)) (node (node (lf 918828891648401540) (lf 123155503644696) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 891803996086911014) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879407022094) (lf 8781478932684030279718) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16577880247)) (node (node (lf 10182981059645284720658) (lf 1835104) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 9076626847213796245654) (lf 1153059506604736582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 134153707094086) (lf 778315) (lf 778315)) (lf 70926889394241)) (node (node (lf 253979) (lf 738675560167014408) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 8707691939896383438856) (lf 4362592287) (lf 4362592287)) (lf 942181) (lf 3359031))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 1130531059751780372) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747652) (lf 6125057705276382412822) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139104127590573)) (node (node (lf 783713206245908618) (lf 109962706092076) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11879686289) (lf 882802294390292528) (lf 11879686289) (lf 11879686289)) (node (lf 114912656949392) (lf 7674674293757002055728) (lf 114912656949392) (lf 114912656949392)) (lf 17248985273)) (node (node (lf 47830836387863) (lf 138549069316126) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 16846274670) (lf 12416639129) (lf 12416639129)) (node (lf 1728667) (lf 130857722298476) (lf 1728667) (lf 1728667)) (lf 3219847)) (node (node (lf 6509813785) (lf 1130534357481406472) (lf 6509813785) (lf 6509813785)) (node (lf 17114325151) (lf 78074720927756) (lf 17114325151) (lf 17114325151)) (lf 7852630117) (lf 3506497)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 15369281669) (lf 1130531059214909452) (lf 15369281669) (lf 15369281669)) (node (lf 11953940561512800755716) (lf 127552744914956) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7047274567)) (node (node (lf 7379382255801213173892) (lf 6420178585559972954128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739076749) (lf 1130531059885998102) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 8707908120375079010326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986896947)) (node (node (lf 5436219409) (lf 138550545711156) (lf 5436219409) (lf 5436219409)) (node (lf 134702322573461) (lf 1071957876786708536) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 108863999754296) (lf 121510330671253) (lf 121510330671253)) (lf 114852675792889672658419804)) (node (node (lf 118208171532423) (lf 9371810780636921724982) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 1130538762775740532) (lf 1564851) (lf 1564851)) (lf 794719) (lf 3359007))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652230) (lf 828747553117241358) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023060679) (lf 7674674275065304383502) (lf 127008023060679) (lf 127008023060679)) (lf 15503777959)) (node (node (lf 95117487743115) (lf 7527136352371890192400) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169894) (lf 1130531060825522212) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 114360215797796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16980549845)) (node (node (lf 936845489248239752) (lf 112163608428616) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 30239992635415) (lf 936857584546742342) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 8781587035567761784900) (lf 118211661586583) (lf 118211661586583)) (lf 115457101795695841518534718)) (node (node (lf 3825410069) (lf 139654889193596) (lf 3825410069) (lf 3825410069)) (node (lf 8389107765) (lf 90169080578056) (lf 8389107765) (lf 8389107765)) (lf 6510321745) (lf 3375405))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 15637717129) (lf 1130538755930636302) (lf 15637717129) (lf 15637717129)) (node (lf 57729259970569) (lf 7674638249566820237332) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091)) (node (node (lf 3154370575) (lf 94568603549726) (lf 3154370575) (lf 3154370575)) (node (lf 35737416622097) (lf 11141341222) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510223437) (lf 9445615762534310641702) (lf 6510223437) (lf 6510223437)) (lf 16577781975)) (node (node (lf 117110136283283) (lf 6420241643651337650206) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813337) (lf 1130531063778312272) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608356753915930) (lf 9445804931310846591046) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304359002305)) (node (node (lf 1302559) (lf 882790748243132424) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 108860778528776) (lf 4228243487) (lf 4228243487)) (lf 1892581) (lf 3522871))) (node (node (node (lf 9740205143287027277830) (lf 5829855753602429288464) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15772016811) (lf 1107970730417373204) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747592) (lf 8560027923010472411158) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1135037413930598572)) (node (node (lf 9346855575561) (lf 1409068) (lf 9346855575561) (lf 9346855575561)) (node (lf 3691421747) (lf 936845489918836784) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 9445615768031868780592) (lf 1728595) (lf 1728595)) (lf 1153056760913526968)) (node (node (lf 47832447049751) (lf 95669054717996) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288703129) (lf 16846340214) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810525) (lf 140753863966836) (lf 1810525) (lf 1810525)) (lf 3482023)) (node (node (lf 4362280977) (lf 675616911731638284) (lf 4362280977) (lf 4362280977)) (node (lf 4362543153) (lf 82472767504396) (lf 4362543153) (lf 4362543153)) (lf 7852564517) (lf 3195205)))) (node (node (node (node (lf 1409359877) (lf 3440987) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049348) (lf 1130534357749841932) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 112713432342661) (lf 135249326424076) (lf 112713432342661) (lf 112713432342661)) (lf 7986798663)) (node (node (lf 9597722763) (lf 7084324422609508073488) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 1130538756467507222) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 7305703376888051138596) (lf 130305886871693) (lf 130305886871693)) (lf 16577880275)) (node (node (lf 97316511015049) (lf 117659958689846) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702591025301) (lf 891820488761327684) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653364884) (lf 127555697705016) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 114852565098911132447113276)) (node (node (lf 7896026205551489900690) (lf 117659958689846) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466539) (lf 8707493781512778776584) (lf 1466539) (lf 1466539)) (lf 8523604055) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3342697) (lf 13221666949) (lf 13221666949)) (node (lf 15637733541) (lf 1130512367651176462) (lf 15637733541) (lf 15637733541)) (node (lf 126457260597382) (lf 9445615749340171108366) (lf 126457260597382) (lf 126457260597382)) (lf 1621353597059760200)) (node (node (lf 112709673787525) (lf 7896107262643771342864) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403519221903) (lf 1130534359360454692) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449747471) (lf 135250937036836) (lf 7449747471) (lf 7449747471)) (lf 16443416757)) (node (node (lf 14161191059) (lf 1671244) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 1044943975603830854) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 134153572876356) (lf 135804116066455) (lf 135804116066455)) (lf 9445881521099734106302)) (node (node (lf 101715094462601) (lf 107762542403652) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980123837) (lf 91268592222216) (lf 16980123837) (lf 16980123837)) (lf 141302345474257) (lf 3506479))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 15637880969) (lf 1130494775867523092) (lf 15637880969) (lf 15637880969)) (node (lf 110514274869385) (lf 107762072190996) (lf 110514274869385) (lf 110514274869385)) (lf 9224444023324234301610)) (node (node (lf 87420906365063) (lf 116558836432926) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369129474381430800) (lf 1071947981182058534) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6510223377) (lf 8781587019075087368230) (lf 6510223377) (lf 6510223377)) (lf 9372058511608756486326)) (node (node (lf 810731505810817156) (lf 7084333437505344225310) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1405158271937331224) (lf 1098992668690514000) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2056413) (lf 134154378182736) (lf 2056413) (lf 2056413)) (lf 17249050849)) (node (node (lf 122606218043535) (lf 936833943771676680) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 129751499767816) (lf 12953575599) (lf 12953575599)) (lf 1990887) (lf 3359035))) (node (node (node (lf 10268778631) (lf 94567664025616) (lf 10268778631) (lf 10268778631)) (node (lf 26941055082509) (lf 1130494776001740822) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 7674638250666331865110) (lf 15772262603) (lf 15772262603)) (lf 1135037413527748780)) (node (node (lf 26939175854089) (lf 105564793733166) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282388627) (lf 1044931880975925296) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 114361021104176) (lf 14295916691) (lf 14295916691)) (lf 140753864818872)) (node (node (lf 87421443301523) (lf 112161729380396) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622745) (lf 1071984265065775208) (lf 12416622745) (lf 12416622745)) (lf 6241820749) (lf 3211529)) (node (node (lf 10625756967207314849808) (lf 747682759690207244) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 96718788228421268288241712) (lf 7231871351402665394188) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 15638241477) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p25235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bce3148465087d3bc673086951d9f1b2476787b48a471b6c1a745218a42156c2914eef8db6151a776c5d90d193bae2b585650a813ba61cf82c48f871f0c3d54ee787220b12772c5cd1db70ccc114485180763b6a400c80110a21b22771c6530cc93b8619f83aa9dbf0a940764ebd86723ac47638ebd10013b762fd803b08ba3b6e255842a8a6b14d42ba4ed9837601da76bc18f03913b5632a8ed38d123b4636585e29d9f1fa4429483190b220c42ea4851904a2142426c85710993b360258e618c42398203cc6550cf101de03b800100f13b2e01184189c9f1954346427784ee0eaa3fbce4f0fed3b26310833904513b1e31182289caf06cc1998e5700ed3b1615582269d870a940794ec1806e389a75fc3ef0b66079241fc83f0f693af641287b29d7715942564eb98bce190275bce371069152615682268a8f151c2b185489bbb01ac6ee4eb589f61512759c6990c12178a0bdc04902f6000c03a4ea186723a8241fc7e9107e18f2758c61f0a5610d2757ce97009a3ab641e8eab80ea3aa6412878486a318cc02f8440869f0d3c1cb83509d4f0044006819a9d4b00340ce4ea3844e395403a4ea18c32014c1144139827206b4199822902f61ec43cac8450f293a7e032843e865f1b4c36a819e86570cbc1c7832a9d3b161474dc5a90b85068e0c485b10a89067e0d18015033d3a6609d815e8cff16142e1467b8cfe176433d4e978c2e190274ac6e10a3d3a4e13682b89d23183410f4e8f8a2215d2746c09f0189079e1c9838d0b5a079a745c3e707d608da744c3e506913a1e09d819c9d0b1c340784d8b85721c146c54e838fd220fa740c025050a082273fc13b02c939f604f80e89cf7027c0644e798ace0eaa6cfc1d11b3e15d273bc635046d39d63b285c89c3b0f7c70e4e73926207dc4684e6f81da09c404f82a08e570e0c20645cb8e5639ba2e4c5cb0ab217223f3c87107161fcc3f34e718676215643587d190aa1f42737c8cf03d6238a736c1f7126139ae2d685c29cd30754063484990b22122733c09f01d5399639c86889cc709c400c4e61866a08a272fc0570869212e422884a9cbb0be41d54e5b87260e9414c4e598c62178a72bc2291cab1a3c3be4e5384a60a62728c0730f431e84727c8590efd393641c87c7909e1f1a725c63f044e392634788348f87215c3e14e47802a005c0754e4588b211344ee4e4384de0b1253acb1b061229d2285c50b1c832184407c855101d38fe35183aa9c7b178c387869f0ae938ee70b88909c730f341ff471987661c6271bc8570ffd38d62b08573095d300e00280b28e331c0c38c4113820e044c0888c0298a306d40d781bb18a138ce162868c8e2f1c0c38b4e31845a1a32716c70f1c5938be2f58453082d38b634d85749c570c242f68029041538a61ae87ab10ae1f62713c13b02c138960f283ef07d603c2067c5b307de1d0a065c0cb001e033a6c7c3e71b1d388e2c5841d095d38861f1870d0d961d6c3a04e1f8772198c38e41e583a2079270ec26f05c60b2a70dc70b0b1a1adc3964e1987c61d0a70bc8d103d62392395c1f903e6232a207c58f0e5505a638587290e561a6430185e282c7058c0088168881b103c1c6840c8edf00fc214476d80161dbc3b64e158cb61212707c0691c1d384e38686cb0e82158c3524e1190ca209a6d5c2e31b55383e29f8dd29c1b17fc21345158bda0822287c50f0a2a15d2705c6130c85382635f86fa9c0f1184702c6290881380e17c834a9c0337a43ed4dff90ae20d26fec27d05e91d1638687448fbb21143ee4dfb808200626fcc4fb0ae937de22e87a889531814254842e9beb128c2774df39bda19026f8c26f053137be5288a4f0ae937b66f488369bd71834020842a8ff720943fd4de990b21e826f3c4610f5318a421f47738ee61ea2055c1d50155379605788f69bc718dc1634de19b7628d26c6c3910595202e6c6880a9bbf19543444ddd8c6e10fa6edc13b0335376627285c29baf05540ad80189bab162c28e4dd38c66110a6e8c6370885373e31b82368ff31fe43c7c84f0f1d202643388088f2721143c94843909e210a6e6c70b0e55372e42c87f69b9300042f88665082e210c42787f89b8f209c408c86710211dde3bb880a8f73217c3dc481790ba20a2409c82d102d1dd63ba88129b8b0b9c2034dc38ff620943d34dc1831207226dfc3830c9e1bf239fc70d0e7d36f63fb8859106d36ee0e881d501d536e66d78db78caa19da6dac2e71b511f363e6885510c136ce13782c69b63177c2f086889b5f175c2ec86889b5b219442d4dab877a10126d4c381080935f61bb8d7c9b4f09bc14f47f58f56215c3fa4da5890215d26d1c70b078a19cc3964d95879636526d0c20d07820a626cfc14303c9367627c850c9b3713e42984d998c5e01a421f4d9790ba1fb26cac2f70675364e1b781c89b2305740e54d8f83a2061c0f2482f8c1210b2348c79f0d1f215c3d540f18d1e177434840ef81de004c07847f190e20ffc3bcc7790fe11f063bc87c08ed71dac41785d49b17362c39a4d8d908e21b26c5c86d0f7b211c3de4d89827600626c3c1d103cd361627d851e90bb217c42e4d8380b203aa3cbc8670f2d36064378799905a1e62432c86710c935fe1c7834a8ef72194436877b0eee216c405871d0a9613321bac3751afb0eec2024d7b87820a6a6bcc0950395) (q (ReplayFast.packedGroup 6 0x3d227adc03f1eb53d2601d8f48900b106420b857f09f2125c3f2c8050fc9152630e85489bef01ac6fb4f858c3a20aa7bec30b1ef93e0e03487a89f03121c7bfc5f9082d3dae3148f6a9eeb187400e80f71ee93df62fb820a9e9f17e47a74f7b88fe197a7bcc2f906993806700835c9eef187402581011eeb0ad47b7c0731caa089a7b5c4611d3d3d8e22e842a9ebb113431f4f2f804a09fc1044f2780560c241054edb80a63b6a40dc80f10353bce01684491de6082a726c2dd1c9a190a792c5590a893c760c181469de737a441b8e969dbf158c2e148bf861238ac7008360913337cc28a487b917e21ec0b788989ba70ef42028cc387320a7a65ace2b194b37a441b863c993f017c77944b786663c92258c4b10aba12da64dc68f19363b1c00b8f6e9937188c02b868f1dbe089a63ac2c30c6208da637c13b1e823a1a615c8371b961364717404f809e30aa62ac36b08092fe61ee8406809f3dac02748398a3210ba1afc5dd0ce9013e7b18c9b1986327c6378cb7009e091c082805d088a329432183f7106e20e441d8dcb0f8e1f7477882df17f20a94157802f196a18c411b809506620d7c1ad81b1036e0c0c63a8e9918a9374632e80a104f531be65b804f00ba31ba661ccb108ca32e2244c4890fc5327e027805d0486374464f4cb38c4a393a3fcc5f10136009c14180b30ff2105a656c5630a3932a628d81649947122c7174c9b9962117c6564c999b621b7a19fc33f034131c60298f1c98df12fc221862f1979211e3178442809f3d8c3278f63196e013c4234c2d8b0a1472027c04f1ec632dc2228c2d1856326432284bd193d30b604084451856326c65086458c8a3c5a027cf63196e013c423cc2d097a32cc61680811985013e61588471ec632dc0278c990102326a027cc71009e096465185eb010211147978ca9097a374c652404f809e11146374c7184b2111422f8f27009e31be3228f1c908f30ac7b18cb7108e31c412c8081088a117c6e98c6e994f0fbc2d98d86908f3d7412c8f630102111422f8ca7196e211c6614cbf8b0e12b2423c847193712fc221862f1935211e0288cad0bd6211c7078cbe9ee719547594f71907a190a322c68f0c89330e25f84430c5e330a7b7c33103413db62f486409de3009c7784f6b897a32da2fac5f508313da62f5884e9ecf00d47b2c5ff0855326625e8c989ec730ac7ac8f5d9eba32da63cc58b18ef14742b584ae98e715942e14c71897a31d2637cc7718e231cc63c8c6f0bd601444234f61885610a4304851e8c8b20d4321c6450b9a190a7afc5ad03c53d7625e8cb09eb714644174f5980be10f27abc05f1c093d562d981e89ea712040554f51955a2abc2ba4f4f891a105a7a6cef70bd600ac41b8dcb08313c9e25e8ca49e2f014478b4f038c32089a77bc5eb0c7d35fe6bf84069de312347174ee58dfe1a6437e4ebd8c0a10aa757c3e71d4716b46c34e4b8eca103270fc6251bbd36563ac85c890e7158c28f48678bd63a5a42fc5e70c791dee381877a90b3012c751485788a23aba427c6191c95211e30c8f26908b012c7814833808e3c5a416c3351de120ae0258ec4904b014c772482380ae3af2410c0571ded207e3818e1e8e3f1c0c38f47f386aa36520edc1cf03b51cde38287368e671c1439947318e0a1cc238dc7030e351c76381871c8e6b1c1439a409d8fe602723ebc7f30fad1da64168768900f20b441547e9905a201a3c3c7e90f0d1dc64128770900b211c40247e190be1f823c4c85f0f111f8e43387e28f9f219c3e7481d908a21ca3cec8450f391e6e427879a8f1b21643c6400b90ae002a2eac8330ba9155e41185569037207c2ab47e59042155a3f1c81b0aad1f8640e855687171f941c5478b8fc60e2a3c4c7e1071502763c5809c8ed31e2404e400b8ed2002a3b8c77100153d2e317843a9d8f015c7634e818be63a02207c70b081d36ae1ef8daa9c331c3470c414783a6051a352c70f0d491cf6386873c8e831c343a047438e1a1d0a32fc7110cbd1ca638587288e4f1c2c39347258e161c920f1c1d103c507a60e881e883c307440f0472d8e161cb2220c6330881033e38680ce9b9f01ac6e74da38b1e368a7a4c4a508553d1e1cf839906953d1627d85409e8705fc00c4f4181b6006279fc6990dbd3c962f582a38c323c94114429d853a0e441514f3d8bd63cee30c863e9e73017c2214f378c6610fa79ac52508793cce02f8f318c5e10fa797c6151e4a3a826ffc6550ce91eae30b87ab1bfe3a5a428c60510a13cb631886888f6b1fa43da47ff8ab615023d5c7ab0ffe08a421a83310a4a0682725c2ad1c953cae1f983609e5318b432a85e29e4f3984792ce490c813c8e716857502861412790c06b1ba13a3e09f85748a2f145c7474f1f856a089a78ec6191db53c6e07b80729e33019c1a38e769e2f18647624f1580ca110a789c5eb0c2618fa788c5e91d2d399632a8e649e1f195c2ba4e838f0e3a0c31f4f0d9caa01c229ac53b0a691e163c282dd104a1f2a785c629088a10fa220c0690a7e110209cc05302713c262c5851e9e0f18a4782c05f087d3bc602586211de1210642c88409e070cd47148e608f23215c3c84ee3850617c42488ee28f871f0c16e4f0181e60a9416e47df90ce1f7c1c54eff8c9a178a77ec11100ed3bee2fd80789df317843464ef786663b1a77ac031012d) (ReplayFast.packedGroup 6 0x11147c78a0aa1070a0c16e87c510823b8c58f8f8f8c6e3a7a4e4c01b0ae615a42b0856f143227ec55e810913920b743e287cb10823aa47718aab007e296453d8fbb00e211140268f8e94f7074c0e881a7037206ac5538a7b0682066a4bad08312ea2ac27c7ce9f1ea1272630886370c562ab455a804d0bce11447c74975942225d41c983a5053e4214841909b143207540e88e810f461f1c84f90a501e62722852ca11210625d40848a1903aa07440798393074a0a7c096887ea1474254096497587260e9414f90852106426c50c897513f617cc01a8653003608243d188430cca423484389f321430abc473508783aa074484349758ac215cc8428035096a0e4c1d2829f2106426c3298a1903aa07444ba85f31d021e8c42187c71dc61994846909f210e28ea84fc2af01f60b724bac03503aa0744555849112ea0abc04280e91459426e50c8abd143a006c74087a71d52426c01a803f13da29c42b985690ac215bc0ea81d1036a362484ec0f31bdd426e50e85730ac212d455c8b2ca10715842b981d503a637ec25a8393074a0a7c508908303aa074c6fd8b22a1070a0c55cc49111e1286655c908314312ae613f82831571426684c82af05562b7a84cc5730ad215842b78a31212f0ab46f7509583aa0744079509395960aac51d5091874a0e6c7194f6f83aa07440798dbb054a03d47b7508f9caa01ca846d08d091e122c504508d941e1244590508b824236ea844c6ed0e81421e09080e8a10b074c0ea8018a1070a044fd508181ea36ea6cec1fd1b3941fe30286030a3541f6388865b0ae941ee1919066a0e309b406a907083330f9c2d8819903c941e623c84710c52110a83bc3e7030e078283ac5b10312078a40ac777102941ce2d8818903c941c616a83d90d06362a837c3e7032a0782836c56b0aca1512720c8871b3b07cc46d471f8b021aa438f8e411b3941ae32b8484a0d30ba409a428987620b4c14450678c16087a832c3ed059b1b4c2d7874085930b341cc82c8903f15ec7fd881e851309b4144506389f21f8a830c601043d417e2d5875907da1d0a82ec75f0b91412e2c4904aa0b70e1482cc761081136d61ef8db4a0af0e143b28408a0ab0b448154d818b4e0f6c3638d80a0a31d74828486187760ddc204480f901e2182829c3db0b4e1cd2828c5ab0b89413e1f18757081141361ef82eb08091f0615c87c1099940fe1ef903ea0971d8c6e65049827e1a7e34f85049b0305dc39b8d8103b5411e1bc84089fa30e0c7e847bf8f321efa822c5851fb1410e11582c6a0830b9c205503f85d635f281ec5ab0eb2171281dc583103d40e63748546a06f182c37d449788f6125a81ac08f20670dec0e550318ebe3f92407c80f0a1940be1198e88a05b020c09b4c5587ba3152815c3851c9540a6437880709ae16ea813c3b70d521c6a812c20d05f60c92811c0690391408627485870b85407605e901ca03f0834192501d816e006280dc605085940661ff8d970e39405e1e2875f202b1624394485590aa1cca809c0c1026d124e23d8492a023057428f47558b561d542e24311876e0c4438d4ff989fe051a2d2c5a51ff1403e1f1875b077a40361c28408a01708341934fe1877a0b8c7f0500989f6150a803c5891fb1401663984b2a0070574194500180c600627e0c5db1f813ffe1c2840c9ffb1d9427785c89ff7218c40385ba9ff3035c0ed4ddb80d2376a64cc62d19313fde1ee836d08093fd62d68d8e8fcf1c1436382f70fcd3fce1ee836d08113f5e1f58fd69fe318cc21d44c79016131a7f7c5a308f63fba3e6c6830e690c463e683109fdf1cd440584cc9fdb0e7c14d4feb89f6146a7f4c39905353f9e33189509fcb1ae43944fe38d6e1ca23f3c7e70e6d3f861ef840a9fbf1b1c3994fdd8eca3f527edc5851faa158c28d4fd98b5217127ebc0e31d453f562c285c49fa70e047e8c2f308193f3e17987650e55203607182ca8f831f044064fcd902621ba7e5c6331e091fa63f488629f930a647e3c2730ce93f1628f851b1f8700fc75e4fc18bc219d263dc22b05892ef6034843c97670f741b58408975f31ec5d9805700aa2eba5d9cc7b177a014c5d94c7b8092012c0268c7a9eaf17e47974e87837a3a1a232c4651ead38067be830b1c01362602380ff00e131d60dc8f270f4201da3b4c55b0a263c8a2dbc11100e5155e0308d8888fb188c11343f59e5e0424728438b827a0c020ffc06318e9027623e809d0ed220342ab838b099a16dc1fa81fe9f7f00840848e511f493ef62d881e49f77041c03b478b85721ef43c54fb980e63aa441e8e969f6f16ac3a04fb580ca3cc22fac5090be93be601188569c5320841998e288fbf149421d42b382e61db2158c5ed00421864023877f0efa37a43478515041620cc781822905ee0ed415882b30fbe1edc14445df8bbe3be2102c30904093e463068f909f6717dc18780710f42082a7d8c5b11b0d1a7634e83009f5f00dc28c81669f5b00dc0b34fab807610a27d4c0731d5220f477b4fa7825a13ca7d2c5ed1e5d3e8e3068041085d3e861ee8d7c9f3f3dc403b4f9d80e63dc67548f709f37185c22880211f3317b47c7465d8cba09ea7cbc02300e93e5609f85049be717b43098df31e5d3e4e7418f1b803a011c78d4f91808210b27c7ce8300e53e3615a8f029f17116c7a44f898bd620127c3c5ff08ce))) (q (ReplayFast.packedGroup 6 0x425415280eb088a03d427590c90f021f1c16f50c980e6013459d4aa7940a2c345848aa7009a17e41fa50c7825a15a4196867b0e4215842e284f09f4f0cb433d87211572278c2b48561218a17147d350c59ed6420449c4ab98bf615842b784a308ce3f0c55c8426a17f139c6dd50af8de61bc43944ed3865a195476990bf215d430e010801d13f542fe2fd86770c4a0e4c2b4839b0ac21a243a987290dc61d02857c6dd16c541ee01e907a9da71b745b18625065a19542b4839b1da642bc2b7862507260e9414c832d0c0e19541d086ed0d4a178a769c32d0caa0e4c1d282990c0e189476950bd841e0062840cb2308962cea36ec32d074a074c1c981d50dba420485e90bf1bf60a6485450bf888a3cc485f90c188ae2c8a85fc9db0892275a85ec9e3216a1b7285dd0bb08ae116459050bb93be114c4eb50b588b22d42840c6dd088a2bec85a90bb08a2284485c8b6d1bc62ac4522827f1f4a420484f50b98ae615a42b0856f1ea242e45a250bba16a2bec4e389ed139e42e630985ed194a3e9285ac6dd13c607540e98dfb088a2bec22b8451163e42d46f1c3a5073607540e880f31bc63a7a85acb2d074a0e6c1658a3b055e241a6f9c4c514750b7e0e882df11ca07d44a746dd8dba278c6f98a1103aa074c6fd8019007a29ac85a90ad96da3c4c5914f9d808e2912741c68f10651b7619689e31be628447ce86dd03aa074c6fd8b230bd618ec59d862f1e62006473290ad007a2dd45898a6b0c2a06e47418fba8dbb1954303856907362cec31785e308861a2436e87409f3b278c57d8a11021200740268f9ca15318148544df395f6278c5088df315613efe58f8f9b155537ce7df8df30096011c5b68ad71432291285bc1150212283a7cdc04d1f3542d641e8ea9036a3eea859c0ff021227ca858c057109d42be3a08688a15b0cb43038655074215bc23a862f0bc6399437786a4a15700fc74c50a9894601e25c9cb930c6218b45734b93972618d456f50a7809a10d284dc6551cb142363028f92a113177433c50838bd617b4577804115493ee630a86409f27128c2154f8f8d9642243524f71898a28d233ec5dd0cf93b8e57984bb15ed2ae633d86b70a3d27263d08070865b0cb457d48a1821e1234450432d865a2d9a0d5c049035601c2196d08507260e9414f832d0ac200d42b984b514220a0c55c803516450cb619689e29303026c07d80b292eb112474b47f9888a190a196c32d14211c5602681d503a203cc16189ff07f3188c7b7432d92ea421400d8393074a0a7c084832d07f21c5402687f91302292484a82a505862b6c31182271ede1eb42258de9164e3a040208ab4930301342f384511f711fe608482830036026c4c087f9164e010455a8e810f461e3c05847f98212112c3fc49818bce114430b8f928e2b006c38a810905062cfc4c0877f0f5a1f1416e82a5139200fc5339095147a3c5c6c48acf035606e4318823715160d0458649c98ae6158425a8ab9163d26062f3857303a615a42b0856f03aa372c6f48e811ea237ec58f849108ae105a38ac2830ae615840ea81d10c5e10fc222845b096a26044e480f305862ae45938715159527261418ab91475260608487f9164e25e67b88f1a87f30cb4084828300de42141c983a5053e0fe4247908d16aa010465b8fa50f461f1c16e82a5212a04c443f43f98ae615842598109050601bc1c983a5053e0fe238ac04b0c323dba1fcc13711410cb61418975210a006c1c983a5053e0e844bc82030be60fe438a8981009a0fd4225844f16422d7c01f832d14d20c3c474498182120a0c037801b07260e9414f8981088a21fc0988fb5167526062f98f2f0f4e3aa43d1878f02120a0c1fa8f1b000a02cc247908d14822cdc22e8fb48e2b25e42f98f2f0f4e3aa44ba9085003607540e88de70e2a0fd478d804d009628f44e48ace8e2b15841c983f90e5a17cc79787a71d520424141801b074a0a7c59d804d089601c45918b71007e1c545358b7903721bcc58947158e2a26021fcc28307260e9414f839b0dda1bc42038b1307f22de26e4cb3b089e2d421fcc3f912f525e60848283210a006c1c983a5053e15cc0e9856103aa37245588dfb007a084c12a84b512f223c42488b09159629940dc804b00e21df43478e610dc62cca4bcc5610ae612d4478849116122cbc532830d12f11fde3fb80729b9308fc5584a1983aa07444e4c2c301e51fe624887f892eb0e941cd897505960a948428393053e07540e889c91f1e006c6e48ee3138e00d40198a09143227ec2f882dd041242066f487c49dc70a0c16e87c5108237a47718e812102010401a89cea103275c0198aaa9b9315cc2b08a1d13da0a0c01a84b5165a124404288a093930e941cd8975058e0b2c15290850036372450c89c90be608243d187c705ba0e941cd9081059537261d2839b12ea0b1c165908503aa07446e48f8f81ea03aa6e4c03d03aa074c6fd82a5003607446e48f8f2106426c14182dd0f8a1f2c4208ea91dc601c453281a7035606e45438b09214b0d04753509b9412112c84d5083a10601ca7c7c2a5143a2cb4141823f16fe115c7264dc983aa074c6fd8f8f1b9201dc841c7810f8e0b741418a109b9307540e98dfb210608ec6e481b914d537263298a0516120a0c2488dc8a10729c40dc823b162d3e3e02684452136420c7c78b44a137) (q (ReplayFast.packedGroup 6 0x43c125823d05320064042808d11122284229878510fd22865938ab504fe22824e7c00501622724504824b142a114c4e7908493bf3c0458f49d7941e09fc65b47858f0a282238fc14b0e3d02c605882df1b751c562b985690ac215bc505827f1ea102c61d287150162001457d832d07360b144ef89d7213232cc4f389ed1f4a1e9c3fd89c91de2424a4f6ca4905562b6a4f3caa1055628b24ebc0b115f6277c087839b074a0b144eb800493bf0e6c1d282c50162001457d89ff13e6041415589d693b71d4c39449d783a6075400c85730ac200d425780851152135404688a69393074c0ea89c8939f023449c49c9806a006249bc3a507362a9a3c2c27f15551c5600281d303aa0fe236ec4bd14750fe601980188163283c57d810b01620b7e00281d303aa0b760428018840b112449c40b19b762b4c507800515f60e940e98393073607541628a41055600640198299196e09fc44e4005874a0e6c0ea81d105be43340028b371da62d6c05882c701e6131452040b185be00144ef90cd166e01344ed8afb216e283c36e893703a607540588cb704fe092458882050032013416e803f08962c82102cb1114d2431c4e4820485bb09fc03983f50efe17e46f48b21040a4322058cafb05be1b74866823f126d00164eb89db139e2bec36e82df219a24dc19684d5000a02c42468a0b0e2a279a058cb1f009a12ec25e8b2d14761954312868d05860fe45654005939e275c4ed84d515f60b7c85b84870dba433449b832d0ae60e940e983930ad215842b781d51bf60a6477d89e70f0a3d445a2827f05ba1f143e5878d1d5201cc00280b08f0b15cc2b485610ade07540e8804d097612f455e8def04fe03cc03982a50f09279e5aa8a0a93b7074c0ea90c31bf613d24ebc9cf090e2bec36e82df219a24dc19683a503a60e4c0ea89c713b612344eb8dfb05323bec4f649cf865a2bec36e82df219a24dc2b981d30ac207544f389fb139e37ec2578ec315723bea4fdc9e713f53b0e4f689da93f743344ed89fb13db12ec4f649fb87260e94101829915f60cb436e82df219a24dc2fd86550cee42cc1c98561215e09824f3c2df219a37244f342dd83aa074484f82dd1d8628f24f3cafb05be1b74866893713ce27ec5054b55897628724fdc1d303aa2d544fd8dfb09ea12ec50e8715897a1c544f94b55809a0cb42fd83a50726080c01082990976287432a8677216627fc25e86231ede27ca4f3cafb0dba0b7c8668937065a15cc1d283930ac200745aa82031e9e0a644f384af163e3bec78049e793ce2d541c983a504060a6447881d303aa00641c983a504060a6420f88ee96ab2bec16f86dd219a24dc1968573074a0e4c2b485610ade42f414c8f51003a17ec25d8abd0caa19dc8598b54a17b279c00e8afb05be42dc19686dd219a24dc2b981d30ac207546fd84af21a208fc567804b00e61dfc3be878d0d1e26042a490bca1a301342b982df0ac207540e98dfb095e279c00e8afb216e1b748668937065a01cc25d877f0f1a260485ec23f03a6075484e90bd1df542762b983a50ad20e6c2b0856f03aa0744163909c9e0312ec5964b55809a434a4f3c9e70efa1a3c3bf8afb04fe09f400e82df065a1b7486689370bf62d5478084bb21a22af432a86772166434e55084bd0c463dbc51650b3872615841d0856f21663962868c4bb1b9609f400e857303a615a42b0856f03aa37ec2578efb165a105c2e684bd1bde3dbc11f8ade9e0309fc13e857303a615840ea8aad1bf612bc77d8b450a9208fc5674b5595f60b7c36e90cd16aa24da4f3cafb04fe0b7c36e90cd126e279c5aac04d00962b3c11f8aac93cf2bec00e82df216e01ca49bc57303a615840ea8a1513ce2d5459f90b7089e3c04868827f126d434650a89e716aa2cfc85b8f01089e15cc0e9856103aa434449bcab51bf612bc2398936a1a33c04026844f003a07540e884bb00e60fd45bf877f0b9a1e344c08a491ede03cc1618ada9e030134227801d03a607540e8848d164e37ec55a827f00e61e043e384bd1e022922866c6dd219a2d8a7a7c4551e9d433e591845516a1433632787a8a19701cc72a8548a19300fc53450c794d206e458850c595a611545654f0d80963c342a450bf96b6115459650b38d5a1a943738728a14700748518ad315962a847a7cf571b863d3a851c01d009601cc3bf877d1bd21a3c2a48abd1eae2cb216fc6dd05be2d8a7d3cab905312e3e2628a3085bf0e940ea81d307260b7c85e82989573074c0ea90bc954f0b1c84a44f5803a008c50442df95f6278c0888ed3065a2ae44f182df154e0e941cd84f5218a0b2a27aced315f62e3c851909507260e6c27a4b8fa12a2bec09688bc954f2bec1d2839b09ce42fc16590b3154e22f645688bd16930b4c4514aa795f642cc1d2839b05960e4c27ac8ad2132092420242df865a0e4c2b0867b05be1ca4379832d05be07540e9801900362ae44f18ed315f60e941cd84f5047e00f41638aa7218a42644834aa7888a118484a90b321921dfc6e58b49154e2cb46f98b1e96932d245c784c514a52a9e2fa8a6a89eb0cb416f81d503a6006400d8ab913c62bec27a84451562044455344f587260b7c1968ab90cf6158439489e30ebe431409684f4954f118455390c90efe37a47be8b2f1eae288216fc1d503a6006400d89e315f607447d38461218e) (ReplayFast.packedGroup 6 0x15842b781d51ea2219c58f49d583aa2cb44338abc9177075451d8867145921de00d887687f304746dd43f580da0e941cd82c707ea2bcc58184c507f228d243bc02300422bbc55288678956208e14b80cc87f30744771811d01dd0fd61fa804b00da02b40e683f91386208c006801b007201cc55e82b12139208e1fc89c3009602b45b381cd03aa208c2538ed3019a047414b8a4f157a0084158807290470fe45a2806f16ce07547cd8abd052e0334372c939095611ca1fcc04b16ce07542a4884f05ba1ecc2f5827d1d5201cc00d80cd094e12ac4ef8b2087eb01b45b381d5159e2b7c7cd8aa1052e00e406684a709762b4a036c00500da018c56b800500da018c4118b6707f2219c43b8061008a023430c88bb003a280c50589f907ea28748588e570bd228143728a2091770014022808d00e61df43478f0316da0ab457d4877800a01140468aff142a2b6c5bf801d2195208e1fc8b671046219e4ea887710ce2cfa411c06d16ce1954002806100c60fe4022808d104622ec5058acf15160074039877d0d1e3c0c75082a51caa2d2a45dc08d000a01141fc806d00c601845b38655104622ec1fa8e5501c2224245dc01d00e61df43478e3715222d9c32a8eb115ae3c0c1528e5516e9208e59f8a1515b62a5400e8623104601cc5c3877d1ca239521faca1513f227fc5128451104501b61fc83f500da22ec59f4a0f92f22b240b449798ad20e6c1d0856f0d4a1c843a048bb947a2bcc5058b6710ce3c6c3be868f1e2e2b3c0028a811175219e22c8867166d22ee5058a3d16ce22ec59b897910cf111422b8fa9163d01b61fa8005008a023403684511492284400e80730efa3aa471b883d148a00140338b67097a13144338a811535219e022822116ce181c1c985611d622e4c4338ab516da2c8c5ba86550946283a55ac22117262d9c5908b5b16c219547598f1116bd2926524801d142129265228451000a011404680730efa1a3c57d8f1715ad20ae2f5841680db0014022808d15fe2854524801d10ee01cc3be868f00da2a540338adb0c4620aa036ca49000a0fe4037816b156a01b2564c6550e721a2a55acb67098a2dfc540c6310caa38c2507c32d0ce90fd61fc8005008a02345b383a50736430c4ea80730efe37a450783f5045a0b12507cb3f15e61c5428a8aac87eb00140378265046202341fa8a0f1f361e12507ce4f16cd0fd6002806f04ca08c4033808d008a430c5b383f913aa01cc3be8e370efe37a457f8ab5142a292454a8f5707ea13147588b270bee2dfc5c38f731705275672d89d510ee2cfc505845908ae2cdc58f90a9217121de2288b6287f30014037806b07f2099222dc45b21190fe61cd800500ca0e9403582c500d201140468b6707f202c4507887716062bbc5648a3515fe280c22b8f7490ef21dc5408a4f149228c47b48a3a95032c143be8ea90d1e20f452988331f0a2dfa529cadb15be3c4c5654a0f88b63ea243bcb67088a3ea421cd0c116c50fe6037800500d609a41cd8065074a0b14046813115020fe485a8b6287f30194034806b008a0fe450a8a9514922b6c4f68e4087f30114035806900ca002c0e883f92132225c4538439115621dc5188a2b149e27cc0b7801d1e1921de58284bf0efa3a0c56f400b94822a3c5078ad3160a007404d82ab00150fe65b386550c0e18bc2f1806500d201ac02283f9146228ac4f98619003a01cc3be8ea90d1e20f4750863f14aa17a434c8a5287f301a403585690ac20744582877d0d1e3c5c53e81d9035e21dc2e1838107f12c1603b8f1b1f252a06002806500d601a45b38ac9146a2bfc5018a8115ee186400e84591eee3c6c581877f0efa3aa432a862f1b961a3c41e8ef11d422bbc5838eb31eda2c127d4c4a31bd53e9e56982ab14813d3e14984a701952c5e7a78b169f2706bc4fc4f4f898a28da780c881117613145ad4ed3894e39a2761c3930ac219ec33c86030e513956316868c9ca30a9434782269c83007478d809b0017002c3be4de3855606cc1998d891caa088a659c12b09dd2d5601d84a51cd12c460e981d500d600623c8c5f9005a05ce728820881b306cc03b400b8f221a3c11180d902e6002a55cc4590c323e62553c2ab11512826032909493f7003407947c3a1763ea459043f983a21f0c1fc49d795ee2d6c2a48ad293ab2bfc2288af2939f22ec44049c7897e287245dc4bf114312f45a248818ae615a42b0856f148237bc25d8a3c90ff05bc54847c390fa07d444743f983a222ea196ce6502d10b7e156898685bb0ab43e18548816318bc727408d800a0234501810701f2275402c8a34811b04440858103138e01644f94005800a02c4046908481630e941c98fa7000a074c0ea83f9000a2bec058810b05ba2bec13f8ab085bb074c0ea82dd10fd02c6058800515f624e4196908713e60b7c0818880865b0cb400280b1021e0e941cd89cf05960b1c6f188a0939f0cb400280b1021e0e941cd908b1e620b14450c24b1141220600280b115f60e4c1cd908713e6220415589ff048e101445e48bb9c8222ea450ca09142a1124505488996462d8c2248b3a8f0b2af42628a2c821f181401a84691f2502c600280b1021e2bec1d281d307260754123823d0532275c00c8cb716220e4c1d0803114d20c9418488e8821f15cc2b08005016227242578afb074a074c1c981d5139e)))) (q (q (ReplayFast.packedGroup 6 0x2bdc3728ad2808f01e408083f500da2d9c023820387f22b4c025820287f30e941cd80b107f20b12101c61904051b9652080ff211e20ca101cb67074a0e6c0588f6f0589011e03c85eb082204040368afb0986426410180470c8a03fc03946458efa3aa4347883d1e06294a101ca31040618fe025884e898701bc0688dbb040603d408e861315a6012c3e1407982020fd4036806b162200dc03c80f50c7e03fc2618dbb145118fe07a806b1b7603f451a44c38c8a03d4588803900d617ac07f82030986184c41b883d1e9a37a4754863f00ea36ec7ce464580d62864322469981fe2902322ca4501fe2bea2dbca6101fe28a203cc06d07ea2c4401c80370c6e01ac2f5810116ce1a6403c8a5914d23c4c2538a710caa286451480471f721e4453b827d1cca3b0a03cc3f5162201b401b80390bd61a640808b670b6e1dfc6e58de9100a17d43228b6715622dc428a860304fa01e2322c411215916de5888037007217ac34c806b00e6011c7ce8a1909873c4c101c5730ad215842b78def07f22d6a080c06d0986080c006803b006e00e42db81010c8a28640d585eb0c861a660068837107a372c6f48ea9083201dc535863f8dca29ea0d5c1d1155629942f68b2d0c2618fc41b883d1bd23aa4715807703562c240d390a5150d1916006803b020200e401b8b670d322aac5328a3b0bda011c039877f1d5237a441e820b0c7e0c3c30a8613165e2ccc3228b2c8d3300340808039006e134c0378b670e0e38bc2438135019609f4384877f1d5237a441e85151e263bdc52c86150bea1a62384c07300ee011c0da8a288e0f07443fe8dcb0f0e20dc03980771dee011c02481a70c2a28ac52a83471d4d1b960a5820a8d332af45628ac10c8b195434c86031cb104060e880f5022a04047338a348b6f080c00685b701ea04540808de08b6f130c2db807300962b5a2dbc06d040600e401b803b09860fd4754883d0b6e19140258ab88c8b3aa441e877f1b962d9c5658a5314ba195431785f51dee2b8c30a860315ce1a642f145b795563cf4550420389860fd40368b6703a6075458885b7090e12ac32282030dca01cc3bf877d1b961a3c44c8e2f159620cc00c806511751b960e981d5008a0062101c3f5162201bc10182648c8b2d9c0ea80f5022a031443b8dc3113116de1fa8b1100da01bc5b381d5019a0a5c13244c387ea01b40378b6703aa006c0118021003e219c588811508e612ac066827d052e2a843228e4d11760a945044473955629943038297043e0c6c13443f580da01bc5b383f5098611cc00d8023004216dc26986e503aa033414b8707155516de5b381d51406033414b8ab088e72d9c0ea85b708e61c2407a80c71da60314402827d052e1ff43fd8cb68e1311cc2db8b670e120134039877f1b961dac402c4871056280a3b5c04d00e61dfc6f48b6703aa033413e82970a2a2ac2384cb6703aa2cdc2538ed3023a033451e827d052e011c55680730f421452239c47309a601bc5b3870788ee2142239c4d300de11cc49c45b796ce1954006803b00721c1c3848487017e16dc6e5882b163e280c55581151f351c1e01c803b001a02b42b985690ac215bc13e80bd0b6e372c6f485151ea22aac08887068b6f1dac3bf85b68ed707540e8804d0096011c5678a3d058603a2384c039006e00ec05681d1019603d4384877f00e601dc026804b0092069c58f8a67155a2b3c54585eb18ea4294586470996ce37a43848a65155617b41058679061e180c59747099b962cec383c5eb039a013430b80730efa3aa471b883d086a201438387090ed5130e5b381d515e60134261886700e61dfc7548dcb1bd220f443b8899019a420c74b4899890e129c2558af71c5e2bba43bcb6704fa0a5c28a8aa490cf075443b44c3809a2d9c0ea80f50986006c01180c709562bba261c0f516ce075426180c71da6031424384ab15ee09f414b8aef1c5e2a943fe87fb8ee61452261c0f50c2e26f405681cd007600e48418aef154a130c065827d0a2a1e7c3d38e370ff610d420b847b0b3a13647c444c380762bbc30b8b67094e2bdc6158ef687eb01b45b383f501ea219c5798b03009a226400d84c291332c0c7698ee28987185c4de80ad16ce073401d803915de2a9425d8af7094e032c13e85150f3e1e9c71b87fb086a130c2608f8890cf03d45b385730ad215842b780ff022a219c44c8def16b63b4c0068dba9133185c5b389b9140639a4065801b007600e413e8aab0bda22624dcc617009a02b40e681d100463c4c2f58837106a372c71b8417086a121c26184c11cd23e240068e671371219e5b38b45166e129c7698b550196006c01c8b1f04fa2ab47898ded0a290fd603681d303a20fd44ef89d5168a184c4338f130bd620dc41e8dcb1d52106403980770a0e011402481a71516066c1a08b0d03723b04533486796ce074c0ea8b1f0076006443380451f3127560568b67039a0754026861700e61dfc3be8ea91b9637a471b883d086a28744e18a21100a2cb44ea84ab0a2a09f406648058b3a185c2f58f5d100a105a510c9c30b3a185c05681cd007600e45968abd0bd63dfc7ae880588f6201250ecb67098a12ec7898f9b143a00ec01c8fbe943b280c0ea88bb018e033408e8a15852e32da501c4a709562c824efcb6703a6075400d80230042275443384c5200222ea433c5730ad2) (q (ReplayFast.packedGroup 6 0x2c0318b1108c23dac16280b12132263a005c00b00c701e459d400b80da07540e980190016011c5b38edd00da2c4457d83a507360754022806900ca18ac16281012132018c14b8255019a121c0ba802300e61dfc3be8dcb0d1e105c4eb85cd044e28c425f8ade82eb2a1c5658b2d1612187472b41018c52393a031c62b0202018c59089d70046423a080c1d5157a2cb4010879100e609f43bf80cd1b963e02031c1d500c609f40668487020215243d98ea900e612fc0118a3a82032a8456580210fee3dfa031c2dd15421e44565400b80f22bec0368b67008e17ec002808d001605d40318b1100ca3d8c0e68e5b1df6428c4e389f280c701b457d8079000a02340058175008a2d9c02385fb14160074039877d0d1e09240318acf0a922d1432a86250201092623989ce839b01b457d8079000a02340058175008a2d9c02385fb00de0e941cd8b1100d201947b182c5026213d4039877f04aa07344ff89f913e6378c50241cd87420e6c1a481d1039a2b2c53e8a31091a026c44d82b31165073615881cd150e092451542b1961228dc124c48d154d07361cd83a106a60ccc6f1834914761234459400b808a2cdc588806900ca002a0bac005011a2bec0368b67008e17ec03783a5073607340ba8629162201941628131114e426432a868b0492178a0bac005008a023403c8afb008e2d9c505832d003a01cc3be868f02e9073671a8079008e117459d4175808a2d142a48acf00c6273a03cc079003a284403c802102ea2ac2080c6890cea04042f1417596ce011c0368079013a10c403781d5052e03342558438813b008401181d5018613d455584a7104501e6026806d008e2d9c0ea845b056201e406184a71da6047406680f504fa0a5c3c287910b6d01e6158845b08622bec03680791e02018c8424079815a01341d281cd0736074416383f500f2034449b80ef00c203d4039877f0efa1e043478e370f36275c21a84bb0972270c56f8a9b08fa3b1c0d7852705520a9c19b817502ee02743b64079886222044e7807915a50ac622d8afb16ce011c2fd86550c4a0ac433a8677094e09f414b84c316ce12ac25386250caa013434682a50c360b0c31587910c7f1b74590462b822a1a6230dcb670956129c243804d0c3604545698a0308fa1fd47bf461b809a01cc3c8877d15961a3c23e44c3809a32dc08a80730efa1a3c25e868d145a0a94161847d15410ac6023862516ce195422d804d086201b42fd83a507360ac426180f500e61dfc3be87811bd21a3c3e3868d054a11f430d8e590589186e1528b6700da130c07a8afb00de0474161861b04fa0a5c16d8aa107fa082457585f70e422b8a30dc93903aa0334255847089870754063867301890ac631282b0820319541c985610201116e0028b67008e116c239806100c617ec31286550bc6013404680730efa38dc347868d0d120a9423e8a7d1d621b2c57344738c4a19541d2839b1c6617ec31286550bc60e842b784730d4a1ab411f8e5b0ced11ce2fd86251da9116e57d845b16da1314522445b809a0234039877d0d1e00140318b6d0a922b5a1fac61b0c462b7a196c5fb0caa18942f18689049315a41cd83a10ade3e3a101c4171b860822061c467211901b657d800d000a00e401b803b0036011c036832d01860fd422d824908e6013458b84c30b6e080c3c245b79be62cb2261c00d000a00dc53884c51451080e10181b91d561e9a239cb1f14ce2ab451e8b0d0bf203fc63a445b801a0014037803b00da0fd422d81d11ccd116e08e843988e224e21fcc1f511950fd6006800500764202061c047065a18ac006800516ce17ec32a80c31cb10cb61fa806d001a00145b380470bf60cb40068acf15be24dc5c743f580da0034002803b008e2d9c110804b21020fd449b909907f21df43478549044e188c5a243f9801a001401b801b00e601d40da85b687eb003400285fb065b195431285e30187030c158c655072615843448101865a25e203cc04b044203fc039877d0d1e152445089d680db0034002804700de01b411080790c5200ec591803b219e012c01c801b16ce04043bf877d1b961a3c2a48b51022a0ac420b8ab116da121c3c8827d1df50ac601c8b670b9a17e41138abd054a0ac2080c10100e50ac62fd83930ac219542f1868b141e030e33a80c30ced01b6023800d1bce01b4080c11516a101b6023800d000a00e40368ad7007604041248b2315622c4c2fc8c74840717e479341ab9106052c43a4101801a001401b8a6a80f30034002803903a615a42b781d11c0e09841c386eb06e2066c2a2406d801a3c2c023cb6700da011c2228851087101ae01c8018808f2d8c036806f16ce07541fa8101008e006c0118021003e2c445018473019a0ac450a404782020fd40368b67008e01ac03c8203162200ec591407980da0fd4080804700d601e4588803b006e00e457781ab01ea03fc6dd8a3a80f301b41fa8101008e01ac5b381d303aa01e46fd82b1196e2d6c57b8ad30bda18fa03ccacb0986012c5778a3b01fe01e403942b18c0a3e2a03ccaef21321912035cb67140602b40e681d5001a01140358065019a39a41fc829701ea116c5558073137e2b2c1588a3a808f04041fa806d16ce0e941cd81d5082201e4023800d008a019416283f9094e02c476980cd01ea09f414b80730f222a944f3864487f3) (ReplayFast.packedGroup 6 0x154620e84f285730ae43e087bb0aa21e22534c03702bd299e37e8f3f0dfd299628e851f0d7610aa530c0170022031a52ec017018d0c46354858102960c4239bc6810e6101e6327807882fb167c39b417982fa001c0bc43698ec20da252cc58d1fc5295601780c694a70f846d4417182e228d2527c2ff0699292612484078b1e101a522c0cf057e329a392c3df2081101e33686b50e490da61b4840694831adc3924a3d8c9e09a21f4c3e90daa28ee3ad874088bb0bfc22e4a3789fe13f4180465d87560b06160865c946b0f543638e7108b528c6173840c945b1aec357868494571aec37f4a298062057a512c17f0601288631386de943b0f7c171840694331aec2f14a158aca12ba508c3c31fc900e601c803706491a1e1e1837920b11a163428686941f00340b04a0b802600340644a09883a3752502c6030ced280e03382c893ff181c33b47378d8e1cda13bc71104ed27e62ee8676832b06540c8801893b70f0c35c89da93e7162c6fc49ed801a03b232ec0a50cb9279e281857484f709ec1d549df80620582444c1591111275e030819a93ab1d6c45345538b3a20244088531899a154c29849cf8b1612b24e3c56d0abe14724e1c26f05c20a6a4dfc18b205d26f60f280611b0d26e602d819a931f00bc04b49798a0a15d249bc1b317cd232e32782669177141483e48b380b6068210dc21b05611ff62d987fc915b0bb420648ab84d6098c02e8e76914f1b541d048a1832e078a44dc3b30e3522660c481c6912f1afc0ae832a911f3bec37f488984260caa440c399054121fe34086c30e8921ee2ad85428f9b168c3e6415180b201840e2414f8c9e1bfa001c1510006053a43cc55b0ad612d243bc15d05f620ca433c71104e60eaa427c3c104361af41934839830a3d0a419c17f1ff1208e26e843309911fa633086a705611f1e07387c6892f40ec3f484968f37361c04f879a900b16cc6c747fd8756361c052879a8f03162c3c044978b06198c24b47fb89021e6a3fbc5d71dd91fd61cf8391064d1f1e07280188f8707946cf81a08ed7162c20e876b0a3509ee23f848104f51e6e0f28d8700c203b23c8c03b085d1e1e00b81a08f0b11e479c846e8f031074256477d87423954067431386260eaa3a2c5b307de1d12343c6870bc5125e05784d9092d1db61398f7a8ed715ac256476982ba14823aac41d0a411b3e36786d90bc51c7e2b58768805300a47d947158096378a384c5f91de5102e1f0840a8e0f16546cd408d83d60232372c2d716911b761db871e8da30efc82d46ad8b4641c234cc3c120151a360258f8c867f050419f468b80a23b12230c5a708c1116e1ea845a865b0f0c196464582523d3a31fc02d1efd11f602b847c8c571604813461b877e413a2fac02b0be9173602d8e868b6f16243aa405580aa3ac218bc3e11d4504f618b813c826318240984573877e412a2b4c46b1ecd13d60208e9089870f8c70c8f290e8112e61f0907288e716b42e2446187b61cca22ec22b1d11116e2cf8fde887316ac1f48740882f1afc28f440f942628442ba440b85e2102a1fac3e518f50e862d983ef0e810e6e2ac85630d7e404219bc18707ce0d22196c6b90e4d0b761df83e120b50ace16382cb013e4002158c3c11fda402a151c673081d09263688ed084070fbc7aa41cd9d16079209ec13d0d3905d60258f02826300fc41c410188d63c1a058c05b027606f40d0406b83a60754035409d8c5e1a22046c1ef111d0206006843e80f3107423c406d894619ea027c3330545011e03081a48017002c4f1804700fa0922023c1cd210a020457d804f000a02341cd805d074a0164162806d008e017c2b4856f00b6150c5b381d113da01e404e807f10f5027653e82ab145501e6444810f0162113459d406d80be15a42b7805b0a860744455889700fe21fc43c4047809e001402f85690ade016c2a18b67065a011c12b806c808f017c023406d800a017c02c839b00ba0e94162808d2132027445388ab08661c52027c1cd16ce15a42b7806d02ea2144101908500be017402c805b0a86013c08088890c4a01e2080c1d5018a09f47348487020204c2101c1cd04064212080c5f90201080e0e68e6916ce0754062866b00da017c02e8059040509260e690848407424403c41cd801a00bc002417583aa0a5c06241318c7e2c7a080c02d040502c67d38af6813b02341d28393113a095c14c407980f215cc2b485610ade2d6c5a284bd1bdd01e61d2839b058e01e2036c1271da5018e01685f90411011e5798b0300b23dc2005cb6700da002c03180472102030c6e4407983a203bc4e78881098a2cda031cafb00da011c0378b67074a0e6c5888063000a023403282c5020201e40989099115901e60368b1115ae011c57d800b00da018c002806900ca2d9c04e8629088a291402285690ade01e43758545087501e65488de31625018e036800b088a2bec0238b6700f2018c02287a880f303d408a80ff1da629040328dba80c7002c2228b6710a2011c0318f6b219d018e5b3806d1622011c1d2839b058a0404036800b088a2d9c428804700f23e0c031407996ce008c04e8b21147612fc596406380da2c4457d800b088a2d9c4288063218a42fc786807908aa12fc51d4079835e2a3a031cb6700da2c4457d81d5094e033413e8ad705ba2db2005cafb00da2d9c02383a50736))) (q (q (ReplayFast.packedGroup 6 0x37ac283873b061a31ac21d86cd0a7617be2f785e28e770ccc1ae87d90e761a3c41244a1980a1b9c2228441192a0ccc326830b0bee0404250842d0a0e1cec49b835c8e771f6c3ec88490d1e2f122f7c47f0a2d128600d803f18ea3802061c6e716f500a632686270052026638787110bc500a63738b79088a00a404c8029088a189c0404099813219343718627085a10ac25084990a2e30c204cc53b1fe100a67c38445180a193437186e7013200d412b825d021e15a421684870a0e00a46128bfd180e308c18585f70502210c10340298c9a111404c8035085a141c2b48487021e095c12e86e70dc6301401480c319da332464e8ceb061617dc64d40c3813215a42438f87021e095c12e829d180a1bac3738d0d07ee042c2068d531ae633043118285004a1ebc44f8121189902ce1858f7d0f4a1f7460840998dce1b8c3268c0500523e1c6bb80c317d633a40258c21003a02643d687b31bd23aa4650409997d61b9c7c38c210dc6193460280c3005233a402580b301320cc436a8ec70452088c30e82a501e2355a059c01d19d2012c6bb84451f2233047be87a71d522e8a04ccbeb0dce3e1c610801d0dc6193460280c3005233a460184a30932121c0258d770c4e10942f7810700e21dfc3c1878d1bd21f747be8cc104a234346088303043e09f459f89810166026439d847d10422dec64a8c4d054a145c03081df01e51cee0258b4f15ae145c39d8db10dbe03c429e82a519160ccc11145ef8a0e1b9c3718d77180a17bc6354ca180e23df40848ca1198117be025801d1ae617bc5d1c10700e117be2f7830d003a1dfc6f488491efa1aac66085d3174632861288d0c98230fdc1b04c039aee11142158deb003633047be87a71d52006c025807101ea13ba5f5c6e717cd1ebe34589810f1e1eba5d1c28310821992061c6e717d63012014cf87088a092c11f8245198235dc014803f085a10ac0618507090e2e8c5f5c1bb17cd2e8e5d180211efa1e8c3d3878f1d522fac0268d0d184204240384beb804233f4608810904fe300c0384ba3861617dc5e48ba317d6326e740827f10871e8c3d2884310961aac2e98664805331d45f38d531a1a31ac610804d021200a256bccfd19b6304456b8d5698f72f9c6a9844f1ac531d65f381b918d530d661a8d528e2b008c6748d0d0e2a3252637cbe71a8611546b14c6597ce112c6a14c359a86111c6b14c319b0a10ea615c6231cbd301637586e71a492f1635585d11db52e6e0958125196e356c7408c12973337741624b938b0e3f625c7c5870b892e1e2b5855d0a352e0e2d4900896ff158c2e04b758b16146a507c015141d2dc622581b31aa6110464a4b6d87762c842044b618b0a3faa393c3bf0e4d2d7e2c28d848117003c006808b15952d6e83f86750e223c3a0b8c2f702e12d5617c836720052d461f585b3194e2d2e0f2817f0f8d29263a98a4114920e8253dc76114f52d26314843a901f18ac354880e968b0f6c0ed414f870e053a35ac3c50d6911761b7845c91130dec444483382aa20ca3e6c3d90f99102e1de840a967f0e94005866107260a7a3d5c0570f552cde0308c9a8fcf0f543f3498380c231ba2fec3d51305086e2fe821a96671b6c2a0498987a20f341e5898895c72f442298bdc95bf2b7c6188c4b055a30d256fcae315be331a597c18f1ddd2bde10c8af6912f0dfc44b4b2d8026003406642fb82a60bea593c609085d2c8e009800d01892c4e31b85e28f2312ac3c8427984f2197a3f6c7ed07fd2ae655c8bd116262f72590c397071a0c9a046c5b501192c7e27f81a4962f115c6984ab9957234e42258d48962711245eb4ab988a2115c69442fb8a060bea43acdeb084e1dbc304832a90ab17f43008326902f17fc216433d87aa215419e45cb902e1c6a08bcc851a460ce466641138af615e449d408d8b9602342da85cb10f902360468874821b2ae4089810d022e2e62588c37b02ba35e2586c6351e32073201cc03901992c2605f801885f70bec78e467d8bae19f2583c57d0af62502074c00f001a03a2582c74507de11040f24b038afa15e44a348db9a8e35642288bd887f30fe458188db07f307ec1fc4b0383de233257fc605084d1e46302879095ef05640214af387620ecc47c4319815e2372189c31906252bbe0de81e495d7367444381f510f92b9e02f813495c70abc1558ce495bf0ad46844adb980a0a146504ad782123c323c3c0130f0d2b4e00a800d02cd28663578a18959f023c8344a418b1a2902552c1d1154a07a2565cdd703952b266d6871c958b17ec6db43f586e208ac7a383f4958301840ce4abd89ea087c30384ac954b0d141d54047955a011a4ebcaad13ad0d161a28aa49573044c5cd810b17892ad61848c6493db003c4f64ab1837e0792075c00f001a03aa556c017002a03a235ac66f0d6a1c9a555c47509e52a9e10f803d039529263338a48954b0504350c6a106012a865228ffe95370e1c0e44a958c061b0222ec18108b91fc63f8845a9523365c71c4a8f8d7e400a545c17714692a1e0c6805903912a061f0900c82fb0f540be4a7d8b623ad21b4c3bf07ba0da253dc3bf14b129de1d9871c9417282c4c747fb8c6638f23dcc5650ff50c160788638850f1ee43c48305050d29c66d78dfe85470f1415145518b1612d42a884b294d71a743e0c017002a03b23ddc6d31d69) (ReplayFast.packedGroup 6 0x27620bdc43502f614fa21ac70f0e1a2a5c54f8a8d15121cec36f8525086a3adc111417b866606cc0bd882118e22d020bdc70f0e1a1ec43d987951d5205ec03a852500461b7c59a453f95ba29fc5688acd036614ee2f58ef8886f2b643088057175e0a9c12884370c5a2e244f88a9f169a114463881b30f661a3c75488351f7601d47b68a27003e2e5c146907b14f110de02b8baf054e0e8c1ce8349086e0ccc54944378c2208a434788350f621f742eb825100ae1c443858b3d0a7610dc15282e10cee14fc2d189e910be27aa29fc61100ae14fc4f48eb913d514fe2eb86110366216429f835c886f1844114868f106a094402b84368b47015c0d9845106ba189c18184f48a7f0c0c00d821e8a77273454b8a9d08a2382a21bc437130e111438689a10d06190c5c0443793320c1e5b2845113c90a9e02b82690c92015c1348601013104164f28b3d08962c9202bc23d049e094c08284450efe0a9c1838fcb00ad0b7e592845316a5015e1d1839d06920e9c38785670e1a15b439d854305521b7c31682c7162a015c57a8ad1151a2d1c19982de80af113456c87150a76015c4108a830a922a72183c77f020a094c11e8307054e041422285670ada15147ac43f98bd218f21b0c3f9119e238c0f6892e854f0d840828445054e11043bf8253049e08f412b87110e1e1bec30585e30c2218bc56c8afd162a2ddc5b78b25066a0ab42f5883f04490d861d1839d047a094c0828445054e11041a5824f074e1e3431782c715b22bf458a8b7716de0cd416f42a7849e08f412981050efe0a9c183c73b05522cf42268ad9162a2ddc38a80570a763982153c2a90f1a0a9c57e42a9967a112459242a78bae18b459e83a7073a0b1c22283950892113456c8b1516a62dbc59282ad021e3d2438a8405053e284c1fb828312e5041612b8b650f5e1a3c129824f0e221c3457e81050b46186454980531db63a84113854916322c7415287a0820b190c41b8dcb020a184430c82a8820b093c12987af15fa190c41d87dd0d1e1c3c38681050b463c5c1148331086e0a9c319853f0dbd0a9e71b868f0a9208a419885f5044e0a9c1528f170ae21c3c1ca8567073a157c386856d0b9e02c436f862d168e27046f78a731856167420283f7036e174c1b08095060e1f9c4d145cf8e221c3429284350b9d17d6387870d163218b436f85250a7e10d458744378662094c58a87af0d1e152471b8253049e0e541ce8e6114ae2e5421b8405169a0fdc6158525016229e40db85d3012a249a2e9ce371856149459b809311a90aa611e80330e221c3c2af856d0f1a178c566860b042a2b942fa87a714bd04160828e0f0552168a2e7c7a1168d168e11e8ad8820b08f40828ad90553015c59e4105847a094c08282a915b110de12982570e221c3c31790370bc50aa658a833516ed04161d1839d047a094c1a5824f0f5e2bf43478711074e1c3415482c5020a168c78b82ad086e29422d1c7110e1a28cc157843715c1041611289851466118c0498ad5020a2292154c23d0f5e1a3c154822515b10aa611e824f15fa1c4438682a505522ba41568b95086f18bc34942a9847a2b6411e824f04a61ebc57e82ad054a0e8c1ce834b00b62134154809501261c44387870d01da1e1c29284370d92178c34986950c162e42154c257047a093c12987af15fa0a9c15482ad07460e741a580d10862190c41b8841109a1c04385870d1f6a266c4ce89c10dfa1bec3a386a7177a168c3e6852510d221b4364885d0eee174c2e7869709a21e242a5847b0772199438b47af906a190c3bf47a7837a04ec65447a18c5a1a4a3c6c7110e1e18342f1477f84ae2d9239dc6170c322b4238acb69021e2d4a345cad915fa3c5c523462796822ca422589e88c4717ac2f48b308bdf188c345853d8d22018a29dc5e7107d12861408bfa839b0d040e643c382c221840b3438b918e198c46142238bd625d20efc315071504061e185892061030e1f18a3a816716b41f081e480531b9c0618029049633a2014c029088a301437380b31a862dc45f340b38dce00a408080c301660914674410198ca354a059c6e70dc6301401480c318ca31bc0808f6b03be12845f68bc9177600b405941df804631346bb8ce91a1a362411f877f198237a47be41019a8a335c5ea8d2f047e09147b58caf19ee30fc0108d890f423df2061c6e70dc6301401480c3044211146a18d771ac604046328be71aa6008c5b884411ed6325462683330e2a38041288cc08203095c12e8cc11a1a00b47be879f0d1e04042208d530c4611f434582a5189a048407784ef09e6077c5c741019efa1e7c3478c9510420ccc0298d5304463dac1558c4c818711142698c6f186a095c12e824b088233a46a18d771982343464a802d0666014c7be879f0d1e15241118d7505563ed462640298dce00a4061810119d1128612b823f178504061258df718f5030e373802902022de463d85690c9a111401a842d0b16097412b80c3180a1b8c6bb8d531982343418585f70a761e7c3d2868f0fba3b1c4108331192a128428f8d8509fe22cc0d38c1089431284058453b840e3cbc1408c2110a235ca250c6e70dc635dc12b8cc1180a0c2c283864d0c4e1b34250853d192a06c439d44a18bde15a2080c6e716f21b9c37180c31aee12842228441192a3014326862702022f9c66081b31f22)) (q (ReplayFast.packedGroup 6 0x209c43288110e661cc4296838900911e0e43287cc8eff0fac40647698b620852380c5ab0e79171e2af85670b8d1a5e3b08ffe8d2316cc33e436386c6380a33ec7571c3119963b0832c867f0cfc1d5465d87be3712313c01d1565188e00e8cb705022be22f5c3a70bd5182e6d6903a8c03160427c814b101d14ee1dd853a842b038c10a45f59592414a2f5c01d05350a36171828c8bcf1d847f945e581c6329a21ac435019d174e1f782cc8b9f0f9c0c38f788b471afc3b4453f8602197229dc36317f114361f7907289830e140e544bf8122072a25bc58d0a3912ae2cb84d7103d129e1f09046888b216c31544379c2216ea21ac6e70e89106620c8ba101fa2fca20cc10701f22ea2205c0f901fa2e7a1a3cba7020e2fc21a0c4eb1b290c762d48540860b1b0437f417982f233ea153c5a90a850a4e1f08fb0851b0f7c721421184223982126c2810bdd08fe1f5907284730cd47004231889233d2112c27f1831088e67a844b19f5032625382930191085e3ad840a842b0fac6c342118d223df20dcc2f90782407a0bdc3eb03c9000e0db800282f3342c2958c8082eb07bc46841738caa196416541398bae4222084c04d004205ca082c1bf116503fe016841881b3170c3b34073897e2932027c011001a0d040d0404989821f8a011c4511679007e72289e108a22ce200ec01d004611146ee801f1679008e0248109003a08fc00f8023168208ec587843500e62d1c07f8f128093008c00f801d04722bd40888434804710d400e82390046044457e4023803a015c10a82170c16041421a823b047208fc2af856d00462c0457680d90a3604e2011c01d00ae085410b82110c1604240828435047608fc0ba804f01b22a1402480230c850366321883d1d52036454941758abe15b428d8b6502732c547cf81a71cfe0a9a084c105086a007411d8239047e2c2c5948af10c8620f475481111db1041600f801d0c1a015c59e40ff907a3aa476c40578e221c3c589401f80ae007c4f24077897627bc31887110e1a12f434982c31395007e00f804e80e71c443868f2c803f11443218073003a007c3c68635046208bc11c8afd08a2185c41a8e37214e149441e8ea901fe044403b81a7034204ec15340ff952601545bb4073803a08ec58a401f88a2013400e823b0472007c09c8aed16162c6c0828213041a088c011c023106e20f46e58ea9105601cc24380f5021203fc5038e7b147104e600f84510c2e1c04592802302ea271429d81b9027105d62f58023020a0c8c42b802308a2185c38081b9137604e61118837106a372c71b81751056429c2bf84f90a1a11ec2ce881a820b182c387870b0d82141c1118dbd02e903de387870d0c6a0d1c36f401f88a2185c00e823b0472007c5788f6d107a3aa477e81bb1615007e00e823b08a2013411c80231e2220f4754817b00e606ec0888aec803b2b6421a80f7020a1a3c41a801d08a2190c07b401d820a1a3c41a87ad1b9603dc00e8139003e10445a9843708b2382a09cc139003f05e4311801e82f31c3c385831d0c161b042838b2502eb17ac22b8eca8273007c2f38643088a3ea45b44105803a093457e80f7009615245b78175054a3a1207bc01d04aa2d9200ec01d009f013c5b24075a0f61bea027c6010c92026200ec01d086901062f5801f8c3218f200ec01d164a115c2f5801f1d5220f479d8ad8803f2c5456c804b037605ea00ecb1500ae18ec13480f7086a0104027801f02762b6403a801d0bce17a40828b8c803b00742288f3b10ae20f40d38ea90f563c6c0308a468083007c28c804080eb2c5402b863b04d210d409c81bb00e904e63c6870b0bce17a45118b8d051a12ac33e4075962a015c31d826901ee10d456c8451009a1e343088f3b106a20f43478ea9044e01dc15280f500ea0a3450940759e7620ec3ee84f50606089200fc2a700ea007c536407588a2013409c404188a20134218878d0c221834020863b00ae1c3c385842f1f221b0423b8303041a0c8c25284e702f22b6403a82a7837229b203ac07510b21e0c15287dd044b3cac17a4179803a007c4fa41399d5a190a07bc78d0c22183402b863b04d22c5438885710752159c1ce855f0e1a0e8c07b89d313ba1fec317834b13e227bc19a8105134227ac42f88350d1e1a0c11240f781ee015c31d8269020a2da207bcb15167a1e342b3860d0abe1c442b883a90ff6179c3088b7715b220fc766404f962a0a9c12880570e221c3c02786c3086a12dc56e8a9700960cd43108ecd03661ec43d987951d5205e4594802300ea11143138845060604e4182821101ee178a182d067043e2e142eb87df105904e6006803d14de3cd409c417984a22b7476687b31d521ec43ca81b3066a1b0c3c680f709ea0c0c42240f784a22b74025870d051a0b841778a17003a3eec038844501ee292c18280ef00ca075c21e852502f112de153804f15b2041430a843500963b343d9868f1d5220d442f8a990366211418184b702f62caa25bc10509ea0a3450d801d17450416388870b02090276388870d013910de59e8b2516de18bc3c6443580ae2792082c28f13fd013e153825100ae04144f28ad9009e18cc5bb417b88ae3e5a027c7110e1e1e342f185e502f62d94025804f152505ee5b2845716490416153825107460e741a48057086e1e340828baf086a05ec4f489d3096e) (ReplayFast.packedGroup 6 0x16ac078427f8e5215641248740848f027c01b855684830eec82642358c5a373432a816884531b5421c420980ca10f20f4c4f90b2a14ba0ecc5a91e8906fe4398fd4823f06040c5852c80ab01542958800822b182439641098cae028c24240ff887e177424240d98b5e1b4c39e40738c2a0fe2025c4f90b02203a012c0350851008e1738766803f03fc06c80230096007c00e85710ace157c2b68ab3162a17b40848b3d1d2e20dc6f48e2b14da3d6c5b980731efa081c010802513ca103c121885115fa0a045b440ff81b2008c025801f164a377400e8ab30bda1c3c3858b3d0e123a5c1818073106e372c6f480ff0c7e018c28386c10c062da433189ac8213377401140d9803e012c01180d90d4e00742f48ab300e6377459e8617194a2cf4226863b060e00745598207046a042206ccb1516e603646ee82a88213090c57e40d9803a2acc2f687110e1e18247ad85e314da184465a4023809618ec00f801d0046099a04ec4a31f85008e025863b003e0074011826280ef3f2c2a140238096007c5bd80770c4e027400e83a3072a1c34385855f0ace008c1928b1515b229b471583090f3e1e9434787dd01b20cd43708b7681b32b6430c8b15073a0e8c7638229167a01442208a470696047c1ae835b03ee22ba04ec627003a1c442b88567073a157c38583a30ada0d2458a8ad915260ccc63887ad1b9637a47158a6d1eb62c94016806304fa28145b48e811946103c5cd81e51272259415481d900be399c523407780ee189a03ec83f18e1008e01881bd004501de025801f16f601dc31d85670abe1c2c386856d162a2b6403986190df6110459e8709164a00d401181bd0a3e29b480d8e2b16d237a441b885e80ef007c025807700be18ec79b86fa80ef007c58a807315b22cf454981b11c5101ce0398b1480972d943878711009501ce1858b7280df00740378aa915860c3452d406f94ea0c2c1878a628097192477f402380b6025c09582f301b1007e03b802300960b4400e87a7003e01bc132401f8046012c00f87a716f601f400e86ef0dd204543d881bf013a289c5748073158d027608a801d0c2a18f441b809d1bd207a4551409d8c2a017c08a809d106e20d46f4868f1e2e3a84120827f0212091c7d28209143e00042a44247803a2afc56186530d2a20c2120c3a705a20e5400e82990e221c2c3ec86771e5e175c74f8a2e837f017c1c387888213007454c8abb037e3e943c48a1a80fb012c01182d1003e2dec03e82410dde04544f282a90e76007401a8109155e2b4431e8837106a37a43478fa51e2e283451f8127094a39ea084c2a9006a1cec168801d0ae2159c2af856d15662b6431e8837106a37a43478fa508fa1a2c20782a500b2042211ac01d15660a0411a42418bd60aa211ac715055101f60258023003e1e9c5bd86ef0dd204545bb87b10ada159c2a0801d00fa20dc41a8de90d1e08d45578ad11f4a3c5c7508a0d147e2a34093802f00b206fc04b42359c6e1a3c168805515b21a2c5498121037e2cda0f4cfa51401008e12389e51bba008c49c406d846a1a22025cafd16f6007c31381e908061ba41208939009609644f2404b8c3200741ca804b08a2008422b8b77167a2c9404e8b6f00da1a341138ea1148e0a94549812300c20bd46fa8e6e80db1c2c3d6868f1bd220d4104885f04fa01b45b4424184822b620f4c6ef022901de3d38b64803f2dec00f807715f9045600e85ed0bd22b0a03ecf3b0c82185457440778ace157c385870d0806036200fc7110e160b4416f85eb0c0a007a039cfa50c32329200fc9390f4e0b7c00f862705a217ac1d38567073a01cc02e805f00b6016403b81e9058a01f408a82ab0586188c14084bd16850b0e44e80d312ad045608a8a4a80e72dec16f8073003d0456521844d147d01de56e8ad1089a2b52039c0730706157c2b385c3006a0e1c04b839d0ada1ba41b8854100ee02c40f2836080ef157c2b385c3006a15c41ce807709660d8408c8d8680ef157c2b68f6080e7091c56c8627048e00d416885eb074e0e7403b82c51e62045416189770f1a0a0403942c38ae2159c2af856d0556425a08ac2d10c462d748508a4280ef0b441d3839d1f6a0b1c03b81098ace0e7408c87ae80ef15c42af84b304fe25fc4bb82ad17162d742478a1e803f0b4416f85eb0f4e00743ef82c30fb6007c65b8ab70f56274200fc2d1003a042400f82650c8620dc6f485150042278403b89dc82132d5c5be89e9168204542f9844f02110b0e16885eb0e221c2c30282d1003a188c3fd811505862aec5be8f9b16850b0e168801d05022abc25d878d097a28bc13287110e1a18c416186928ff700744e8828113d51f7e3d387de8c47188c5ac47df803a0b443d0cddd04c909fe00e827f0f422aea13fc28104fe286a3edc2d10bd61c4438586058c0a19da2f5c01d074e0e5414c88510bd50b7e3d382df16c91f662b885670abe15b4207445388a624e23d8c2d1003a099216fc2df12711ebe04b8ab11cf91eae22c897c8f4f1bcc5bd47a1850627f23cac9930d0626d23c6c01d157e0a045c54789824e263a3c3c03100b606f404b4731873e0e44192452d81722c22035cc51175606a45d8400580d60012246c0111d49122e246852d1826122c606452d891e1244698448d9ab630642468d3a8713038c83b40498b3e1c1427c85790b76))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc731821d0bc5290e521854094e7241c3418952930f340466f82ab1889120e26f8482913f1d1c4c346e58b16227a10dc37d04350b6637280f505b1155e26f855694df137c50349a38ea6268a50ec3c12049203e1ee880e92fb0ebc50e456f877625f2189c56d0add0b8e6d5826f07be0b8c59f83bd062509fe3a9827e837f16140df4a6381a21f6a28ac3cb0a291fa6106837d05de1fa252fc27104e612123ddcdeb0f752976498897783f62342251c3b10945217e1d9885e916f407414f46e593160b544bd448389ae22da13cc48304f10b6637282d912ed296e731829894af0e04134431386260a6225bc4fb096d29460d98c8c949b156475d4147873e051c7314731841a1cc46d04a4b84e202aa523c03500621472521cf190a8528fe0e5813108e926be3a489ae947700d45934a399f061502519c3b712290d7e2eb835e8d431a7435086fa945f3f2414e4a2b841a289e3fa8da0860b3b941824a2398b233c40d68c80943f156c4f88ddb0a81181e14f8607053128761db8932942f23043a689b78e9e26da460c9ab0e9226a230fc4fb0a8201a475a42d785ae241a264c59708f6135c26440558c3e01520b4c8c102d115e62bc8944942715142a0818d1e61108e53e86d7084520f60c485b11079283601a8ebc93cf074c4f349e193c202ec00c41ab83562232503c4d7118528066ee8cdc93ff1d147da820293fb196c4fac0a70909063e5978ddd031d22d61aa88b493e3156c79249ef8ce219ac2f149e193c200622fec6f5063e1bf21ecc3d107b217f24f5ce630155192e323864b0bc527a62808544884713ec50c88cf08462dd24f0ce631ea527766ee8fb51b6527661aa8920939f06344e749d3873226f473149d18b620fac6c381e503261f1a343c3770d0e1ae43328697051e2c824e7c183003125964b8874912dd23261eb80d712c9231e4648749118d273614c829d0bf63f1a1abc3d912c90c461ab83109397019400c47738d063fba2eac7730ba9271644881fd126127060fc88d08e6f1b0c39b82c8937700540068164935b0f1452c49a38d6a09224cec7530d6a033c1d086cb0d0919be33786690bc5266e1f29042931f18d436f49878b0e16f42728814930b016c0d24981877a0bb4529478b8eca11ca20fc41f096115562aa878a8f0b1f344a6472587be0ef41378ee11b5515361dd872488df11bc3198784850f21743818a770e321534143497f90ce2a943e08300905720ac38d497d87c61d6c82348458b1221124bac3eb169614ba4b9c75b1ffd259634184d71fdd255e20f9078926f162c296842518ed238e31988e2925f1824213492785d63ffa471c4431c1e23560328202919f1b5c36685e29197215c6c348c18cae37322f9c1890be522be36180c2914b158c27f815b11471f1c6c3489f883a139c5c384ae913b0e1c6bc4151813e07140a8802f003121ce13687da90bf40ec1698a9090b31b0c3a983a090af037c7a0484d87d61f1c0f0484981be41ba21cc5b3087121163af8472908716243b185c48e77329c7da873a9083375c00c84250a39205600f85748a672054299483f887610f42eb800d0855142e354850a907b068c2a186d71d3d0a161428cb090631d64067482d812206240d186e9039120ae353871d0cc21daa3f2c7630b1211ca24ac7e50929148e2c38522904b161c6ec48238122071240dc33319b1203e1dd8e5c81a703540698960901b162c35b8b870a36273c27e86670bc520060328e048e5b162439647fb806e29740b0421b8c9208346bd821b056209cc35885e28fcf061c83b81c301b6037c6eb443987c60efc2c784388fbf1d6438046038c06195c2f1405380a63b223edc3d91b151f665908aef06551f0e2be8ffb0c551eee01e85208f63377413447af8c9a28aa3d5c0a3093a3852014c6f900521bfa0d0c011001a06823d3c2ef20251e360e9901d167d0b1e00e82c6894f0eec253417186ae05c2309c61310bd15be2b1856e831f0dcc0c74783877a28721b1c3dd06c5127e2d38b4484531d641144109893e04223b6c66b0ed91d762318f32850f0ed41434757937a1f0a3a0c59f0fcd1c7e2ce88228adf15bc38f473b8b662c1210dc5fb04350c4e00e83128e6b0dfc54744398eae10e433e47158ea62962166c3e30eb60b32384c4ff0a391b5635c8da28d271624735468d8eb20b32345c4e908151a262d6902086230bdc18842af856a0abc66246558b321cd2329c68301ae3602321c4eb0cfd19063208bcd036e2eb2320c1bb036a316a31fc63f035e06d4629463f975a06a45da406b98a201ac0d88bb48c7706ec0d78c848c6313ac73a440b8b0e40121a3c40b068d0c1e1c383068c470d6c71c46178b0a40f230ac7590ba518461b8864f0df5148e27285c0831f063c29146058ebe401a22fc45f0a8117ce2d787ba8bdb13942e445eb812a232a2f4c6e306950d261c683488aaf136c460438b8716228a063c013001a031a2a4c5a31bd6225a220c013001a1102297c3eb1d4513762ce84dd0866133a28ac3d1079a26842f28986897710dc3e644b387d6038c0f044a385a638e2247c5a908fb1d7c2e244418b5a20e406f81e2887308d43a0440f8b561d741f1874087f3147c855851a86b71e0c3f5430d8b5a3a8c2ab81e4860f023c0e542df89d61722163c28b052a0eaa161cf7d0d2a1e7c42686c88553) (q (ReplayFast.packedGroup 6 0x21564d789b0906704d4099807b0a5905d60ba87db828e23923c2c08315391dd612381c88ecf166426d84ba8e7b373c52146f789ae24fa35ac93f1192254a351c1470cdf24c4334c1f511c9189642a86fa84ff1ae43a989db04fe0cb435a8559072e19a433782490dee189439e4437886e116a0a3c147120d164675f817f0b660fbc4de8ca70e1a07443ad8e21070a0b7470c8acb13fa16444bc43378b66074419b435786ae41d21f4c75b150109ce3518300828f051c48a40c3877a16cc1f48e210eb6030c2d983ef0e1a07443be827312fd173e26f88908b1f238c423874486eb1a94819414786ea051c2b7893086eb051c1ba81470b9e163a36ac4db0b75173e498895307c21b444308747097225246be837711221b5426f87cd1c22173a36ac897049e36422e7c595160616ea2c7c14707620dd61ba8930883f3a4c47b43b1951a23421bac3e106e909ee2b8827a866f1d4c2c78336828f051c48a42fd81be036c4198dd7126e215a0a3c147120d0ade0428136828f213c0a385b307de25dc6538ebf137a036c3528839010640ca0e1c2d311ed054e27380df10ae14b420f4147909e051c15b895303860bf40a986d505f629dc39342fd8daa07a20e1c97703860ade3a689528387254c0e188f705f628841e683b105a609b43e6868310d621b44908949128a1dd43de86c7056e1a620f4c28d11a1051e1f98a1703d2213c4bb895307e616d43b3895107820bec2e782fd028e1c9e49f892112922a4c4a241478b9e0bec06082ef0782051c49089490cc2116c6d687268d6723f43c2427184e23d4a0abc4ff02ae3c220f4c84f07e607a43a688c083d3254c0f488f6856f1c1c19982b68c171e14305893c83d325dc4918af305f609b4169857d0b320f3451087cd0d0621ac436886f10e21acc3ed87750f7a201c3bc82b71c7225244a285bb097a07a41998920924723e413682d3076216641e682fb1442252c4a38b030f9a1a0c435886d10de21c435987db0eea1ef4403877912460adc2dd8e39066612f40f44a2186fe023c6c842fb85f6056417d818901060712508c02f1d19219e363845b1f9a1c1a427c1fd1121173e1e0837f03a20f9c17c85cf109e219c36742fd86fe1afc39a8b550dfe1be417e8a208947163c508435b86b6128a553c037006204b252bc38114ae09843268aa68b4b0f5c2d248418b162102558ce4f0bae36da527c181149d2abe20e8e2308fe12c450286e49553004400681a4954b06ec5ef461194321842545c123194d297e5718bd893f700fc21547f78bbe1fdc360429f801e27ea10cc1a11d31078652f8574828f0a7414f8219073209c441c81e503c2158c06f86a5028d1a5e178869694c70bc462a42fba0ea0bec42b41c3a0ee061c424836703850d261c7834885ff0bfc0aa8ff89177023c6c9483d86e63b5a1fcc4fb07f11cfe273876a8e47163c54746cb830a05fc2968722866f0e8406786cb1caa0cdc45d47158122139c09746678392101e70786fa866f1d4c20387150d6e29041c7838d1c26199c12485e30e7e189437a415390920be41b38153045e0cda3f8c83d20e91fb623d8a988387036c04786a503851f9e047836f0fcd0a1e1d98355050e1fb2359cd8f20ee164c53140b7816e40744e7807b03911a661e887f0843b0bdc1aa8a8a82a70dbc17783c5041a0be434c83250d66054c10e4aa38966038c0bf8185203a1c8a54fc6a503952a7603d801894ef15241bf80911b21268e04781c8916f193c2764723811e0ba409646a582a6056400c466f8ab619a4337872313461a92293c52709a1169e3a38fd8832f09b416985a714ed064e75181e71ebe0e640cb8193116d2a662ce9062950703340974a7f8b4e09b453bc68314fd29d62d68fdc94d7161428f48bd917a10ea4e1c2e51b4d267621f8e9f15cd22f610488bc898f10cc26348bd8c5e377416447df88f218a423847498eb2419239bc6d30fbd1c9e2be8a76851b0a3449f472592d60a360fd828d12611a4606783a10c5a16cc1df870b07c20744453827f13462674727827310ce1c9c5358aa4851b0a340fc87471fa222422a9c3bb1fe50e7e4a9874912a10b6635f86fe851b07ec146429385b222f2146c1f914ea24c4149828d0b2a3afc0b58ca701a216cc2bd84d70b76209c3ad80c3019e1b0c340855285270a4c14688c5067f1d6c7e842c18b660fbc4de8ebf194e074438683bf0d22186c160833e84ff0f043a986b9065a1ad4334827e851b07ec1464329873e0e4419445e7877e179a146c28d15190da6174822b0e6e0fd2146c953051a29d449883690b2a15ec490902908b50da62ca81d1152e241c17582150966159c3928a8306d22542146c293129108ee07183bd1b5638741468db11b5e426c11d89c2952f15ec26b84ba9527135c548c6c7009123f622d87cd11f92a3e3b08a10951b07e4448429391a207e444889b70b62085414949b794ea2342460c9b7118125764ae866312dd2a2606e80e10031124e209849291d723ac81d8922950b40ec47b429394ba0b341494a83895623da149c293127d29fe06b87da8527241c52e829311a10d5e068835694fb1d847e8429383f229d414980d11122254c1ab8a798e8e3f4253ac1ef11c9261e5838a7b0225235e05788d692e31a0c4b842af930e0abc61982ad185d0dd61798374843b4074337829f053a) (ReplayFast.packedGroup 6 0xf84368895081c7254c48382fd05ee116c43587d10d8e0f54024859507d612cc071808f02d6061419d833d06a60884565827505d20b1217ec0dd1229044e024811312920f3427382fc85a71d9c4774113886e254c0248337028e1f9c16983b70a4a15f4089886910ba1c7438d86610d4e1cfc241c767127110de02483370fce0b4c0a383b7086e254a1e8c59507a110de2ca85250afa044c434886f10ba201c38e871b0cc21a9c39f83d18daa24020e1c3af038612aa0b4c63302d10bf68399075072e0bf21a6c9330972252a169c95100920cdc0a38a7b069a0b4c1e687951326267c4d383d3075e0d544da865510e21de40e18e38879b13ec3f842d380920cdc07881470b2a0f3416983d10a96249448d87cd0d06136c26343d193421d9c4cc42d385a625ec13683b513561a0c5b5874085a723dc1d782d30956254a1e6c049066e241a1a6c6b701221cfc20e84e70fbe19b44064337842a12cc49b8563030a05fc42042bd8eb62a82116c34d1269044e35988fd120901561e683d11215012615e804911e608b449d888d101e125c37c404980923afc0b5850d0b660af4116811300aa252437b833680ab14342cb89490a7e3afc0b588590dee1c1c6e385ba8093251415e822d09ae01540a38049086e12e4462893d129a138c2cc8726886f0eec443834d91da1ab447f40af91261ab44844055847e2524024c597057a135c116811301ba137c024805505ba1bdc3e1895080ab0374474834d103e0b7448b404981ba137c27c80cb0776221c47684830e0a02bc23d80490b7610dc36386c5104e41dc0c388090fc6034438f84c900aa27da26fc9111252222c26f87c305ba250226bc84f057b251415e8ebf194e036c41c80830bca143411681131292165c75f816b194e034440284d7099a16d42c8892889af3afc0b58ca701a213b4266c4d708f616ec41388091022133443f870689db051c1f988f10b9e13b43f744c185a612ae1aa8698857b08b408980dd057a130437b8597095616ec413876190ca0be2276c8070dee16ea255c94311f612ac27644c1811e12cc07182eb02fe04b47d684c08e4f12e43e182dd129513b616e8954857b0af43de82bd09d90d5e478835711e9173e1da89031252247416983551c710af6116823f07121c9c4a9422d8af2251415e822d1d7e05ac28688050b661d844a4853f0b9e0cde2ca83368a7f14344a4859501ba1f3c29f85cf0f851d8675f816b01ba10e43e789490ec2216438388190fae1fcc49842bd857a251237cc2dd128d0d3626f8882857b1fac25c89490fd60f8411685950df241dc1b581870b9e16ec413886512a60124361834f069a0e3c62a87cd057a241a37cc7eb097208b437c47eb845a27123e7c88303fa243a29fc93303fa224a20fc75b1fa50ffe0c388ba866f16ec4138811115e1c1a116c22d066e051c1f083ff083e16cc6538ebf05ba26f406d817f107214b404189450b2e25443158863100e16ec26982f3026d107e19b82dd128a254c3e6886910ba051c315895087ff241c19bc08f0966038c175818502fe14b4096422d926208b419b9077100a107a19bc337045a03741e3814712fa0744276870d194e3afc1f7816b02fe241c1e681c312420bdc1aa83ff0fd61f3c19d86c30e8a177c29f4337845a20cc75f850d02fe0cda419c22d10661ef683b841f81a224c44a983d105f221b43de890703861a0c20f4833845a13b649881471312254c17c88710ef213b4365c1c3120d13b61d789d907fd0be63e68906845b12cc07186ca83af02fc2738087025d037606e824114b9037618182f903ae051c04784b3030a0dfc06e8937153d03762da82f903ae0c0c06e814681cf3f9c49f40dd9442038c56784ed06fe023c0e481cb05d228f4327822d04d61a9419180dd080e039a1b3c4ed159d0be61bf824106062bac0a3883305f20d9c6538b5102b20cac01980e490671afc4448876901f07f449542f984820c0c575814707d641cc17c86f8886f165421b8761923207f444243bb912a07f449a424186060eec0ba8241151a23441ddc3bb0606075c6da81468df325244a989451122248426f8a9083af23940fa89310ade075a33ec93710660384296902d0031075e0fa89310776075c18183790cfa05d4826808c8cfb230451089450606230481f890706ee19e47d082d112a629fc47b46799242254c0bbc17710cd199653e88908cb30ddc2928a8f0ac2156439187610cca1ae438586f90dfe193477d867d027219e42f08659101e1b7a358c57d11f10c6646b831912b5172e35385ca8d0b018450143678d621a12073c47508ee3e8c25286a281cb03940738a9e85f30be40c38367137e41dc07286a5038d21566c382751cf1008e13582670046215243bc3eb10ee0e6c45148eb91d6247249bc27501ba120405c80aa9247139c71147db9c8e2b02120c379048101e626980790aad1a1635e8684865b1d4c19646858fb61a1406748c3889e3522430cbe5176a14ac5eb4855931e1bf23edc6bd0d621b84342874482e705cc50246b580d2163a351c2751ea5176e2ed85d70dbd0dde4a486a3120e051c1bb848711ca0b343ed839f0d691f6e53e83e3918223921bbc6a3120e1f6c0ba81f306ee1d1c43083e31246230c53e885492471c8c1cf4377859a23041bb89530f9a21bc3cc85a502d6268a460c1f31121))) (q (q (ReplayFast.packedGroup 6 0x1e5c432849f0f9a034448383df05d636340c0402989ce1074557847100d214b2011c0290045037603c817714f62542014c0dd00f209dc48a83b505060e14166875b12a224e44a484db00510a0e0bb8079011e0e042da827701ba0bcc52b80e300ce2b2c183815502b60a0c4a88953120e15f42414283951224dc1b3427780f229ec0bbc8f702ee008e01183e2844b089456d82830941089665d82251a0d08b666a8d3918e2321a0ebc775039505de03c8177059a01e40bb81d70b6a03741c282f3011e038c183818302ce00dc01e8137116e09aa0ebc07902ee0b4c58181d70b360bcc04780e302d6060c0c6852d026e04b426980d10b76209c4a98797093d075e17e83b502ee0b4c581807900460bcc04780e3030606342968597026e134c2dd882910ba08b20c0c385209905de06e817705a6008c48a88e5128a166c0e7857b12a2207c0c084f91291060681d885b0e06122413b417785a601e406e830105fa05dc20f8951128a0e14315885b0f2e0c2c25f809102920724025816b030224f44a6849f02ce03440eb430b8b3608bc49c417780f2107c4908953128a05dc4a443018046239217fc13b03490b4e53e807884f7023c0e242778a1640ea117c4db0f8508b606e896f0e3625b4354896284070f6c1eb898c838707240b9c13b02cd03f6174845d0cf9038e0478a9a8117060417f4079804619ba024c16703a63a3a011c0230116329c07180fd13da051c75f807900920b7425c880501ba16d42788a6f0cf6032c1c2875b1aca30543d78d1d0716041c10f8bdb196e02c455a40fd80460af40454079804603f402480e30b6a074438685b307de26f475f817f00f213f42b583850eb60af43d784c30f36154207ec049004617cc01180e30092070c0b980fd09a6155c20e846f086a1b8c562876a81fb05cc0e1804901c6008c07e874509a60fbc2ab8ab10f721e0207ec74507de28b407e8556830f21e46ea4173830e008c0b980dd03860f1c0718ebf07de1c340e883450ff9061e011817311c6070c06e83c701c6008c1f785b30e1a01242da8ebf0b1607440c2817f068a01e413b83ab0ad609d46eb8839084a14843718a050aa212b40178aaa82e7070c07180231292012406e85b5045a1d141e383ef0e1a074455882f50526177c13d8187040605cc3e089ed06023a341b9834f0aa208bc23f8610830f061c512427b875609ec6e88550845b008c3a28049145a044c5a841c380462924024417393fe13cc67c8d030a5631fa03cc58b0aea12044204023804601e425c894880f305cc01180e3129207f411f807882e705cc0718a0702e6012401180e3129216c40c48eb50d8613ec2a184310386166483a80d120e608fc1e4873310da1ddc2678683099222a20e1c023038612e44a641c381c60eea0b9c049004625242c581d10b62062427d85431d6a108c388847f0a6905a617b8355146900a62be85950052172c2dd40af8cc626a2011c08b07c21b4401180e3112224fc47b849712a1022e07189c4804705a41c283e10da2012401180e301ba16d404581c31242061c6c79077039205cc2b28e8d0aa219844a98095045a15f405786b0845b08b416988e6845b0ed4057871d10b6218c43288070f9a0f420e1c147121a061c0b941698046012407185b5112207f448c822d030e0dcc0458172827b28dc09e8dd481fb10742c58755114a146a011c0e30046241c44889530d5a23da03cc22d110d008e02480e305fa0cc429280dd0b6a0fac03c86d1070a022c0b9802302d2419c07e88f682e721340aa81c681fb05a41f585b502fe02c43e38d8702e6158c50484f30aae32dc17380fd0612346c1408cee81fb318c1408c56804716d402480e300f20e1404583eb0da20bf4198858b0a4a03740e481cb02fe20e43e386a30902361c2b180fd0d5e419c7d78173095a13cc327802282e70b9c0b940fd82d60bdc06e8b7509ea10742528557196e357c1858c37146a2f2c07e88948117003c006815b084a022c56584f3005e31e203cc0490662037403c86b7078e070c19b884d02aa0e1c0e3433787d607440bf88390f8e1a7442a41c381ba012435b83c70d760fac2c580e303a216d40078011001a056c21288410d3a15ac13b8677095a2274279407980920cc4292811300f205a60b4884d02aa13fc784416987d605fc05887c71e12158c6c340798092044c03c884d02aa071203cc04902260fac07182fd05ee03740b5817f10721f1c3518d8700f2158c5ba84f5094a32dc0b48a35077505a61858d5e8227056c212852081c7038c75f8ca701b620e404183ef0b6626f402483871595038e07183370092070c1ff891e81c7038c0b4833702261c4c1ff892511d6216c43288fc82d305a419bc0490386044c0718337067623d4305890486770cec19bc95308b621a4071811310ba2a1449f41c3a0ea037c06d8dd70312208c1e640e381c60ffc490416987122482071c11301c6070c19b804911ea1da41ab8168866f038c0248337069a29ec496907309f60f34416838d14b10cde07181c3066e01241aa833b06b605a60e8890502d2242219dc76912910cde06e81470ed2244a0e1c04901c607444a6895502d316c4839818909f6150c0d183cd105a1c2c2c6838d02d215d2071c04901c60a940a38953066e23e453d81c311d90cde07182a5028e254c1da84c11262) (ReplayFast.packedGroup 6 0x20920a3c5fb1bfd044e2c4875f0b8103f61f68fb681830e34661404b8046253c0078759207a16142e484eb0186161c2db8949122a254449f8939128a104c21986a91a5224bc6a7400f801e012c2c4875f108a17242e284d309d213ac2b185930182030c4a987051292239449f8939128a073c23d8413086613e42bf8d29092a06546f582848097003c4a9894901fa23941ff804a81fb24544a8874b032e08744838921022613a407e411392a21d2c10e8921032e241c0e7859f0e0a24fc23d85832076216c3cb88650fc61184294849f01a20da2061cbbd087a3d6456981c481831adc7e28a40801f003c4a483ff108a012e4a9891512a224843a5816902d6038a007c94911ca073c00785890ebe172426984e909d6254c47b893f12721c141e289ad1b9a2514330857f0329003e007891512a20ebc27485c90e8e254c47b821d0182248434583730cc219c433586cf0096241c17283e5149e19f2025c5a101ae1a0c3e685f510da152c2c08777128a13440898043886624e2007c915028e254449f800f0e96254a007c583039e254c47b821d12420dcc061808b0086003c00680831595010e172826f1512010c80e804b0031030e3818945018611120a3c93f12a2241c4a9874b12a6160c38185a1039e11ec3e6886910da21bc3f087770f32167c2d2868301ae149a055ca5f0156356422a8d388157116458b408d9e1214842b184a50b8501b62d6897480970f9405582c50596196c036404387ca08cc77489be8053253c011c02303f6234401181fd0051008e0fa80231262012c1d8808d122a010c0f48180811b0ec40258147136e1da44a480430c0207cc0b88921011a010c0c08713030e25120a3c3b1008608ea025c04311a207bc1d8804b028e08ba025c90711a20ec44db81f300960edc0aa81750afa010c3e6886910ba18ac38d86a712920a0c4a2858b07f1008e49881f9008626040114029808600a444841f9808600a41f141f592a207d40fc8931058223420fac9510cca24c2025c043009507ce4a9808d811a29740218029109e023449840c3928a1fb449f408d8eb63f4404680c30eb62914395408d8186010c3ad8fe100460232067c3830c35030e19f8a8d019e07cc10b80cf03e6051c18180c283e726dc80780cf8086008c468404383e609c40f9874703ea0af4251832d0d722974021837f0546223c06741f584fe07ce3a382bd03ea07cc3918273094e0852139c1f5057a1a1c15e87470a9a07d415e837904e619620f9c1f3057107d615e8747058e07d4253896483eb07d416381f3118d0b1e2b782bd922a09ce1398271057207e415e88d08297052c4a242bd85720af4160c1f305ba239215ec39f04e70ae40fe827312610a366f2893e84e707d43a382cd05460a343488272851b0a344e082b8851b07d43a382a3019e229c2dc868107d20af41d683bd11222544490890711ee1c0c17b83d305190ae60fa8890854707d41f1428d81aa09b416a855505710a0e1f08fbc83eb29e4138874703ea24c42e9866883eb25243a38fd103ea09c64a9874d126107d60fa82710bca26da138c1f50e8e1794493866e83eb29e452e85950e8e16e4498874d03ea23944a981470742033c6538ebf100a1b0c34080d102d6248413887f282e72aa40b9427f92621d3c4a84277829624aa138c7d30faa1ddc409853084833d6421e806580ca04b210ac72511a5065623d8a991006124a025c23b028e14940c0802900961c342d983ef042a254430089450b1607ec0ca8930842b012c11d8181087207ec498404b8476051c48385950302254c3e6821510d215f430083b710ba12ec241804b1289085611d814703f6254c4a8893102e2179c490419593aa1d5c23f875b0ef9061e0c382eb042a15942ac84b3126e21247fb8191032a0e4429684250efe36e425a423b80522342117c181005216d41b088d902ea07a612080c105c5061e2f2823a830300a40f4413d92e22582089c0c10122139c20e86e5124612c43ef86af0c0503761ec898d07a6265a03cc01700f1036e341898a81b31b4c50980d880f30dec3528a1c805301e44a88023005209c41de82f1070a294c4b9904d080a23944a98907072e166c06d8a33011e03741de904d120e0bc406087a71ba604b426987cd0cc20344341877a81bb232449f40db83021cd433c894480f3008c34b80288097134c415404386fe09fa014c9310cd200a40218ca71d7e143406880df01b605ac2cb893f129215ec26689451bae0c1a021c02900462a8c2cb8953120e2a5c49f4029926219a4243802300f203040e8802901ba0c0c6538ebf0a1a0fbc40280db1072020c0218023005225244a2804b045e052444e89388087056c21281130086061c09e82c6845f165c117427385ba0b02101c3cf040509c61de8a6282eb0c0c0ba418186060dda0a2c14504e505de05d827082ab069c14641538ab2287a06ec931004600a455180c100f215f448389530f9a21a442e862b1136251435386e5090501e649f895100f207d4498407991ca01e401183c50ce6386c2bc4079804619cc06083c513860a8c6d187530dde01e448389390ece254a03cc091097e1c540e4813b02a500a65518146804723dc18081f3112201e420f895301ba0ee403c8177004629ec0488385039212fc0aa8029130e05ac180893f1fce40ec2fa885b0d02)) (q (ReplayFast.packedGroup 6 0x170c2bb8aa503dd10e632782fc886f321468b852b1a45108e2d485850b8a13ec5af851d0c121bbc37083e908be108a21ac61f087d10ce2d59020884710ac7ad8a4707d1107e5de8d4c883b156c4f88fcb054d10662d485c90b8a118c43d44159256237c0f8888c8827353c6af83971a7d101e2c28a6480ef16a41718077054506fe2ae81be85bb0b74142440583e224c21eac2ef07a90ffe22b893887f3105449c43ef89c224e21edc4d512710f5e22a893887a7114449c43cb889e24e21e2c44d12710eee2258938872f111c49c407d8c3201f20f0c3a703c10a16274828481cb0dec072412984ee2332064c129019107ce04181f282d302f40b4436d870e17aa1b3c11914210cde028833680f3005403c40dd931203720fac39503e9065e2ff819686b70bbc3c64101820200a205bc0bd016d0a1e1e58286868300344ab419385de064a192cf59169202aa117c5ff13f5088e49c82231c1a08ba038c0290e921cdc3ac80710da641147ec8d95037227c40348de70dea18143fb430b899e153c265407180e200a2180c6bd0c49054e1e98d1881b33ad427d8a3880e316bc36987590452185403885fd0c9e0c042e0836701b2054a180c6d30eb201c42fe864f06022e4c27740718da61d643468397071a0df4038832504ae0fa2180c7370eb21b4c7ec81b9068236644f842fd89d602440e484bf05e20bae23c8131080d0b6636689e885af1724014427f85ae24c2139c05902e213943c4421984fe036a0cdc13b0eca193c0cd81bd070628a416c89de833708640cd847505e21394098419b8eca04ec70780690dfa0e141b68379033629d40b142198eca1bfc1c2836d06f20862118c19f112108660b182190b0a0fe20dcc5a905f9067e539841882eb137449c41418b0e00a208ace1706b6221a03dc029077613ac08a807b0c0a3d6203dc029078a09cc08a808f005201ec080816280f700a43028115011e00a41dd811506760f8c2e285ad078a1ca46e685b7024229f417788d1028201ec12586f10386387c164407b80520eec27488d1022a0f8c1e2807b09d60f6c53e893905de04040ba414180520eec27488d1022a0cec1f185c50b5a0f14394807b09d60f6c0908a7d12720bbc1e7819f028206e4175839902ea097c12585e882eb08c4180827707fa05d2175c3bb022a0f1401484e909d60f6c177812712720a641eb82570615070e07882ea80f700a41dd81150b6e0f1427484eb07b604840938a7d06760bbc0e185210a3a1c2425b85bd0e4215ac03d8da701820a7446883cf01e2079412982ea87b700d416143cf80b622cc757819c838737342e2810f195904561e2802904e6045401483c507b616b41f483cf0202070c17943e98396190446841158052045480b413f827e050c1ec411580520f141398114879f0bbc01e83cf154d045619d8029077613ac1e284e9022a0f6c2d4893902021bc455c843d177a030c1f2ca0f06c90f8e3af802887b700a419d847c87b307141b2410982121214053812c835f32440d78be087af0bbc0938e5287ab407452d43d394a22f621e8c13d02de1e52079c017002a03ca1e7c2ef017a37c414f43c983ae04da055c0ab08f224e21ddd05d00510b0e75e82c308550ee62b58503149600621dbc01d1bd63e4424c89f285e311dc1788938876b01a442343b1957224e21d7c41312710eb605389ca86c71b6c29d86fd048a0d8a1d0c58708e50e7e5308a68871f3ff401443899f9e00a21bbc4fb16b50dce30b802886d309445b643678ab62dfa18cc31910f90d9631f88d0837f15942e2409d8ebe1adc52081bf1fb602742e443619d3600a21adc1ed10f90436086889086af0b8c01443558b8600a21a6c5a900510d2e6ca8028868b3f5c014421589d6085219fc24b059102a605483aa81bf16c406f88a085e70bdc46842f191b60bc41798bd6867b3f540b142f782c6190210ac2f70122085409a433b8b1200a219bc61d1e3d0cb60d48c5c84ef09dc4874115884e2bfc08a42319a0a08c467d40018c420002185c301036e344468f84491a2d0c066308c670892317a17ec7ff0b8906ce6448d1703662f5a0dcc36503710bde04884eb026d0bce2268bdc85e3116446142cb8596237206dc0db13550bae172813d03da24c2172cd2103623242171c55b1dbd0b7680d868a8303060449842d58d2a1752169ccd919ce14ac63e42cd871a2202165c1ed125106060c088d0858f1ea47c18015001a07240e2837f02cd0b0e304872c85831624080848f00950af64c58967134e26ac32989948573215c7af42038b4a241a0edc20303b507861d281e0856f157463942a393e23a6a142c587142a408203dc07b0106049c09089eb0f090a0e3b2802884ff07dc448414b82962452139c75f14b10396036852f01120392138c38f048a0d2a11dc6bf16bd08ce0908ca680e30df437e404d809a01c2111c223178d08be5e38cfb08a2341210ec5ad0c85085e3b284a6842b04640eb4145828a0eaa100c5d713f107f6173890683f731b464b81ad1a4d07e64ae896a81cf039c47b41f58746007419241f3817a2bda0f7c3b3203107a60958786839f11b4659419788d600d42164001866a1a5416186c90002214c3da8e608047008c3a84195804608020c3c931030307b447241759ada350c2248d5282e3027c08c8a5482d30bbc15b41558b52) (ReplayFast.packedGroup 6 0x157c385856d073e058c5ad82a107162da20a4c0290ace157c2e287650ae20ea42b680dd09d60e74234814914da28a40188017061a04520a4c149138e06aa17fc029003e1d1c2e342fd9bce3baa17dc47507610af631d82bc80cb18bc02fc43f001e017c03242ef80b604b216ac5f705aa3df2174c00f02690b8e5e383cb19f50b7e40b81b3801e00d40d942dd8312402215ec2bd176909a61308269007a4182168c1eb0279076e0ed8890858b2ecc206824306910b06202889084df0a4c230414f8c9e053a0d9c03b026d045608a88d082a709bc4ee82c480ab06cc02a815307960af60d88bcc85130814238428780863522136c04319f5096e67a883f19f509462898f9484533924309419d893200fc28b8816818f031c530819c83e30224036412583e2092c12b875d024e04840078d07044a0492101c22900510806274802883e31d7422281ec83df003c09b41ed9a76359c1028d4a83b70fbc49f40af83e202ba0b9ccd31a6e0cdc61d412f871a3fa2092cd3b1976352c62485ef19c5048e053809f0969047e5e68d110776345a08dc3bb1aa5044e69f8d4f07762f8a080c45f0cb9014e310805281e734c45ec83bb1a8d03862358cfa81bb1d1c2df8814817f24b40f688e08173181401440ada08a00a204ec0db17c102461d9874b0c45020e245893e80ab322464683cb1769003e007805508f1003e468800f013a00a42749021015a293404880b9017e288404180f305e2193c40b40ad805213a421985c91442020c0488791015617ec17786ed04a2198408d80ad02260dfc08081c916421fd46db8245023e0b3c0e4816b01ba1e5c10140dd871203740e4816b0f6e241c06b85a50f7e0e2417782d111ee3a4c14480da812300a42748a210106161c74d805505de0382041c02909d20adc2c381250122020c257901b08150386205812f01c20a7c16e864f020211dc1008f1481c300a4274812f126e03841ba411380aa2392079d03506f6408c352409d8052003c2c384e905de0adc04e80911d360d0455e864f05e23c841b6409d805213a421985871d3601541c4804b013a023c174825b039205ac079811f057903ce1c480290866036c27485c90e8e40842c9805505de0b4409780d101e6076c3cc886f20a626aa079c95f12b221cc4b4409d811e00a42c384e91d360bc45de80e281270ec475e809280c303cc0b3400f80c2003c01488d106de10e445d9035011e20f41748bbd02020272007c02900c208a446880610152023c014883d001d02a61c489308127359c6a583d317bd01d637980aa80c3113401488d100aa0bbc0478075012613ac6bc81c902762aa40d2801300c22a0a049c07511a2023c049805503920fa403482fe8127234404783e900ea0ba4049809d85de19ec1c480a901e2048c04e8a210096036c6b740a985de19ec014861701ce027203ac07511a102763b7812a80eb00a4177860501ce0bbc01486050cf62d9c08984eb00aa0ba41c4807107e2023c0e48183031a16a403a858514422b2c82284fb078e1cf404e82670d420074054857480eb0fa43b78075025704ac5ef4075858e373c707807504cd04ae69d83bb1a95044e17780290c0a19ec04783e90b5214941748e9d0b920b8c39e84390ede044c12886e70dda048c6b88d5b025605cc5e08bb900022fa20b9c3d71a7504ae5e783d71a25048e17780e682270fa43b780aa813b379c3738540812700a402a875f0202172416f812b013a07240b983e880ab0bbc47b80290b5a40841a2847b120e09b44a98389126224fc01482d100aa066430289211fce25443a5885f050e0d6448a82fb11a101561c4847b00aa24c449f834505de00a44a4809311a2110416080f114e610f433d8fe700863552049c47b00aa25244a9838912620d14483893f005216b417781130cfe1a4c4a28093075e00940788a731a79044e23d8055129200a41a2812301e229cc7af8043083d024e49f8945075e19ec7f389510dba1d2c42f891506a606ec43a8bd280ab00a4275847b0b5a0d141c482ef05a2024c32785c90d12044c3a3867b01ce24fc483893112a2015442f81ef06a60bf4468447b80522a2c6ca44798712061a057c97b015e24fa238cc87036234420bec6db13e105d635a88d50b1d035634180d502fa202c0ba446f8d1200a2236c4990a2d11ae5e383bb19e911866828cf5040a33ea22fc38d1dcd053e04a814f070e1bf40e48e0f147d008e3fc8023103a20ea22ec38704d5116e2d48b32840f2f8c5db85f7040e1e946f4884b106e1aac2e886950c7a2f943758bdc88b330f46208205188d115e021894888ab30f41ff83bb188e1ea46204451982e113e6068205181d0eb60e38b5f163e29aa13fc0a3089d09d607a8414818b09d413780c483af35ac1028d4082a316b40e89073031241d44f687c1071a0e641ce81d706f609fc0b381c502a2394a13fc58509f640241d6857483af41cc1ce839920ea06242d68a871132072400c844b012a029c6d0841d079a0122088c1d7022209fa0ebd05500510446014806d011214bc0858111070e075c5ce4405880a2392227c49d090911361c388d08897027c73389d101d905560aa80288893209401444478bae3c12222c4eb00510ce607780ed00c202ca029c05306723b3a0f9cf59041204d203cc2ef078208341bd8079042a21d40f983d483df)))) (q (q (ReplayFast.packedGroup 6 0x464f8d2a800302640d1825d0cc2002c125825f04ae01d404a807f069a149437382fd0052014c64f800080a714946878ccb1a2a14dc34a80531905026632686490496097c12b8075012a01fc04481a30132327c68741a380ea025404780a1864e0504277409981320d3429281ab0dce0bf44f3801903aa00a428085e304f21d74000ccab19a20004696407580ea0b8405082b7087a24fa0c1c2830df905f640d8c8880fb17c403e4117822e0ccc19a8c9282e7318462f820518cd04be68884531a3d028623a8095090e0094047807507de05cc12e825702fa0ebc0c1812f053a41cc52a80a105360ef420a4183812a01d40478487004a032c245417d890e05f4605829d1bc905f66798171020630ea0b9c095090e009403f81731e620f120b9c095090e009403a817302e2122a0b9c09507de121c012808f02fa32dc0b981831bba0f120c1c4871aba122c66e8c4301960cdc13e853c82e734dc69a8d33078a3774114817282fb02541f78487004a08f412782c9055e26441d78c3b19e604440694159828207546d24137927e1364448410d869a09dc1bb407585c201d41b0846b021a02ac16b81bd05461b8409b847302a306f40e0834d011e00c44e881e30fb21f040b3413786c20b8403a846b021a02ac1a681bd02fa0b64047833b028219ec2b0855f049e0a5414581df075604dc1f58150826f0d8403a82e108d60434150840508ea02aa086c3610676050416b867b00ea1b9c15181bd02b20a3c14b81370219056616b86e70546060c03a81bd06ae068c15082e102b23eb40f782c082b30b5c37382a3030601d41ab834d0a8201a41b0833b0282068c33d82a102b20f041ea82c088ef101423ac08f112101d603a8387113211ce047847280eb07140c4807505c20d8425481b308e70a8416044718de60b5a03ac1cb00ea0b5a235c03f095111a6047845d070e003c3d840c38186059c1a6813f0a891176047800f05f637ac22e44639a2e34641cb8d10878b118c6988d29078a34e2231c4631a8e08146ac4463872e114c6a44407996e0e5c65840dd88be13ec0de84068053037401441f183e200a220cc4190051108e2118028883b1074014445f970600a2153c2a70051101e203802888b730b4014444d88b600a2220d05100510e861d0802882a30544014407980f200a219cc33900510eb61d680288337066c01443cf879e00a2161c2c3005108ee11d802880ef01dc014443d997e00a221cd015005106fe0df80288867148c01441b9837200a219ec33d0051085610a802888431f9401442a3854600a220fca750051085e10b802885730ae40144285850a00a2207c83100510ade15b8028843b0874014440b8b4e00a2072c0e50051023604680288807408401440fd81fa00a2036c06d00510fc682f80288327064c01443c78f1600a21d8c70100510ea64218028874f18c401443a388e600a21cfc40f005107660ec802885530aa4014438b8bda00a21bdc52f00510dd65b08028816702cc014436f9fba00a21b6cfdb00510c5e18b80288693415c01443478ae600a21a0cea300510c9e7ec8028863f3f54014431d9fea00a218cd02b00510c367af80288603392c01442e19d3a00a20f3c1e700510b467358028856719fc01442a19cea00a213bc585005109ce2d5802883ef16b401441f58ec600a20f5c7590051070e2e28028835716fc01441498b7a00a209ec3db127d045667a83ff178d042609c807b06bd03de32b810881d718a46ee8e9f0591031e404830a815f0c7401440738b6e00a2037c1b320f1015e81e802880430b44448401d80420e1c01480210ace0ea42b8856d0abe171406e889f00ae1c3c388864b003a157c2b6809506da0724037851b0df6108446780f680df28fc31b8a1880af00a40108567075215c42b6855f0b8a0374275889f003a1c4438783a30eca192c03781c9039604ec03980691c1e1bec057830100ae0db2057c70f003a0e9c1ce870b02ce2a5436080370542175c221907301d622443858347015e07e2039c1cb039204ec17d8a3f007e0c9c0b3406f8052159c1d485710ada157c2e280dd012a00860148567075215c42b6855f0b8a0374275839d00de008403981f50062031c71381e50eca0452063c01d07461afc193407386fa01ba010c9e50052159c2af85c511a201bc0638a6d0606189c0dd8021162a0c7c5b985f70de62d941058de9106e1ba40398b7680df00a42b883a90ada159c2af85c5113e234406e84eb003a0e9c385806f018e29b41cf816316b60a84385830c818f06d44f2406f805205242b883a90ada159c2af85c5113e234406e84eb003a0e9c387870b08d206ac4e38319018e2a5409e82990052159c2af85c503ee070c0378765121d070e01485670abe1714201827714d904f6014870b0e1a15c41d4856d0ace157c2e2889f01ba29c446884eb074e0e745308273005e19141598ea303d604f45b740c78052159c1d485710ada157c2e280dd08c6227c46884eb003a0e9c1ce870d05420a6c530827304b20b8475182ed038626e422d80c686331c2c33d830d81ce2da20d5c02911a2159c2af801d074e0ea41ce870b0ada0e7c0b18a2900622d6c00b82a1061a07ac18c81f9143505260148571075215b42b3855f0b8a227c46880dd09d605241a086410dde29b428f81aa868300741d383a90ace) (q (ReplayFast.packedGroup 6 0xfa414183e30dce04fc08e815f01e236c4152834507ea061c46880e300ce02dc07340678402061c4688127001e03d428281a514ee019c134804b04fa0b6c3e4879d0329057e6a6818f1a79056e7458340812700ec002801f024e047422282fb01262ef418680cd87120602049c445003e049c17d8ddd027e234400784fb0a6e0f6401b8165057a0f6418d826480770804222846880170804222804d03850016222800f0052002c33084450052007c0938201001e070c01d82fb01262cb40024093850607441ad806901c6060201dc1c3088a00a40e981d5003e049c100800f0de61bb41f4851b006e3eb4066820d0561001600287a105f500a601481c2803f3e1c22282011f56003c0af814311a23d242ec827f04ee05a40c681c30e8e00ec00f83d3036a2cec28b8c60807711147a4860904023eac7c3800f02be050c46881270076024c2eb85d904fe056c0c685071bd62f8c4f289e3176e0a0428b8641175a0c3c103418d871207dc0c34169824e11141008f87001e057c7d58f490bb209fc0a188d1023a2f745b18c471a922d940da8c670a2e13141398daf1ad1057e7a485d904fe175c4288deb1f5610fc41f834d015a13ec0148393074a0a6c596415b9a0a10445e3827707a62bec57e825b19f60d3429a843482870804222845c8237350c08d8be6827b010c05f40b18b9a02c4018811587ce0644465410d9bca224207bc3af19aa0ab469e40f39a0a2f1c1e98cfa81870a4c17a846080eb01d468b40bd822a3412042cc89190e081464740798cf6095c12e89cc809b021403c83e306be3c14026807906ae28341e286e7015e03ca03cc3e306be01e41f48fc3010a02ac06386e708763e0c1514085809a13ba03cc04d0de613bc17880ab03462bfa026c3e30cc21d1c00f813d0356030c0b48085009a01e4379845d012602761b881a080f30f8c7e0813d0cc2003c0058149010a03dc0148169028601342828747003e06ac06181eb14e219ec14183e90a220c4c03c87bb041a02740af407987d2003c1308067203a04b4515807913060276025893080f3003c070815b091a23441a2811f03760fdc04e404d827a1984007800b010a05a40a18747003e0f8c0d580c30cf603d413e810d15fe088c17d86f30dda0fa408980bd034e37040c680b700f204b40b3829f0036083c152811f07ee0b6c3e287cb1bd23aa47be8cb1009a2eda05ec3e9001e058417980bd0426289a042c661001e002c09e816902860f8c33d8127011e048402d83cf038202141dc41c1827a04840b4808f0cc2003c0058143079e049c3a3801f07c606ac06181490cf600a422681e10cae26e433a81e70c0d050e0a48017028641ac0144169827a05240b4812103c606be04788d10506061a0b4c747003e0f8c09e81ab018607ac53881490cc2003c0058fc101ee00a409f81690a0a07040d785110bf60bea0d7c1c113f60bec37381ae838309ec1b241af850607ac17d86f3039223440d7863b10c21e541a280be82d31d1c00f83e3027a06ac0618661001e002c086854715fe1b9c17d40c38cc2003c005835f1e0a10ec21f80f7021a0034034853507ca07240e2837f018504f61f1800f06be26740b4813d078905a60d98ebc827b0f8c33d85fb0dce1bcc376867502d2194421580c708c6095c125813d196e34c401681c083b7356467f8c431e2e33720e0cd611abe337431082d481e725240ed80f28103383421380250852175c04082f081e7010c6a340c781e6031c5e8839717ad06e60078465100204d20d1c2e1107e0c920c7c3bb17c1035e06b8c4a82fb0e8c16041519eb6072a06ec141084d031e07983cb07ae34a205cc00108620d340a08449038601243a384fb148e117c0ec801f018d012605c8283009101d606e8d1e809305f40008431017240e40e3803100ea151c37386e1054e15ac20e8747003e0d340478049058208fc839907502a20e64543844b049e3684137417d811e062416040dd840a344205cc08f01420b5a03ac387006a00947c8882f02820d8424c834d03861d1c00f80b900ea031c0e38141069a01241a6808f0fb20b02063c34d139e14e40ac4075806a01d205cc02500ff05041a680778506070a029ccbd1a4222fc6344001869a00040a081c30506014a000c001012a02242158429088e037203ac197105e1bea029c08f058201fc00089c9012a02241a681890fe201dc27d83b7105e05441c388988003025403f8089069a023c03a800102fa12e44e8818920ea0b6420e80ed09de048c05c86d71f9627bc029826e817305f483a808f0112274403f80ed012a062420e807509de048c33084b900e202e420583cd070e000426986fb0d4e03444a980c712a21c643b0885a818f269406d80c71352160438b40c7818e216a0bec00108ee034e1c3809500fe0d34047836f05060c6417681fd064e1bf412181410dae034c74f8f3101962514448893f1bca0ebc5f78c1b056a2ffa069c095069a0ea4176867b01ce07b204cc0d31121014e1a681410386093c12c889905ba06240a886e10a8d000664f80530002097418c824b04be095c04a818f011e02641ba81a3037a0624195817d04ea22c445a88b882fb0fe40be8d4e8347151c15386e70ab60c9a0bec1a70a1232c46308e01037a05f204cc6e30dda06e2029c25f193e345a000c0010dc61bb464f81b88003) (ReplayFast.packedGroup 6 0xb5c23781ae80530034005856908de007c01485cd001a023c468800b0ad211bc00f800505ae0a0c37386f3017e0034125834f003e1194007843702f20b4c1fb8117132900a6005800d032e15a401485631e12001437682d68053002c00684030ad1007e006800b069a007c2018024803f0014170400d800a003c0068134802b0b8c67f400d801600140d981ef001a00541788f6505be0d5c16b800f0de61bb41e48f0911a2091c02a400d84ee05047d5400b800a003c00682d706ae002c063813503de06e41a686e70de6151412383e88017001416b800b0232007a005c005001a002c64f8028801b0014055800b001a00cc621400d800a02ac005800d0067046416b801f850a007a006cc4708a630f2005c00505ae0014068800f00160034099401f809a020a006c04b000a013c1e2808f0066094c02088d1002a003413b814102c2058c18a8017041a0c8401c400b8076013c00283c50442003c00a8277028207cc131804d0082013c00f804b011e2344068828306fa061c005834503261b2a027c04b193e013a028c00505ad013e020804f097a34a2027c0050096095c020803b00a20e5c203802d05ae1bb437386f308263544108846280830104002800f19fe34c4025808f11a200ec12b8cb7009e351c1268d5b05ae0d5c373804d050602bc237813c809f010464f804a808300ec0028d31000a0884068800f03b61a3c41a80411ab1012e068804e8077001401d8a010076012c229805f1bba338202fc0d10076327c027c00505d1012e01d8ddd19a900ee00283c5018e00ec1258cd4807700ec00280c7078a0e5c1258cd88077001406383c504963372014cc3d18820e5c621401f801e34142298cf48017058c094800a802b00140078355069a07ca006c12f036e002e633845318bd0016005800d040211140028035004a10ac1b98dae800b0054006844504020014007812d001637ac132826b06e207fa00ac00b040211142b485ff045e0c1c049400b802a00a41a2804f003e0014007800b04ae0a74033400b802a00a41a2804f001602a2014c01501520034222800f01e200a411981eb007500a600680f1002a013c0148445001a00540f5801f0152080400780730076039c092403b82360ff40704029801a0aa407881eb00e2007c0548005001e0a7410d825704aa012c19e83e8802b0054006401f801a0804222800f009a04247278ddf068a0fb407e801f1df619ec19d82350722013c7da8b98803f1114100800d0212393c6ef83ed068a003c03d8147009e37740a94015800a1114032400d8402111402f8deb0052007c007803b001a01841a28015071224c41a2801f005208042228deb000a003c0908035021e08cc0f3815b053a0b0c13186cb120e254c4a883530121018600f80290076013a00ac1f704ca09ac0e68236801b050c4688389000a061c0068015001e0ae442b82ee80bf00a401d8029003e0e240028445001e0bec230812108b2013c1a2893104660c340f3834107ee016c1cc809d120e29cc0ad82990556094c667403b800a111402f4029805211146ee801f0076013e222820108ba033201dc4450052377400f82010c6a04242eb8389000a003c1a28745126200ec21382fb047a0a7404e403b888a3774100845d03b200ec17d89fb08560f6402783e8807709dc0fb8201088a04840f180b1079e004421587088053003c030802902422b7a014c01f0076234401481d108f100a610085dd000a003c09689f5003e00ec2eb844500f218e417d842713f610ac01483d907d20d0c0d0407984021774002800f025a27d4068801f00c200ec46885d7071224fc22284d3048200a421380bd08f203dc39d8931033214544d983fd0ee500a61a6827709f600a2030c201003e111423488d1120e0d1423c401f800a0804007801f04e607ac20783b107e21d0c37586e30c9a09241c6839908720dcc0df865f0cf601e46d08a2f025a0fa401e806080cf089447b401f803e019c090808f04ae23441c48005001e11e40f3834112620e6414c809d94e61b2c6844067803e11141c480050402003c0968f6b00ce23441838387045e057c07a80e080cf0e2449881a70c9a080422280670127109c4fd842b07b20fa4211809c80cf003c2228005025a3dac07083fd07ee046c379811e803f003c22280a9003e03ac1a2800b871206041008445060e0e1c005822f023d007e0078121067d002e1008445001e023c183822f07ee0382002c005088a049c00f834d00ce2d2400780e10292002c08d4067800a05241a681f704e6007c093811d088a003c05e82fb01260ff47a588bd0712259c4c580db01ad001600281ab04ee007c093844500ce02dc06f811a816f0e24002806704ee049c22280b701bf1ea47c182c707c902de00f8127088a003c07083fd1261019e0d5801f024e1114033809397ce35b41ff8d4280cf111400f8127001e02f4005c3fd01510016002800f024e007c22281bf00160bec07083890de6038c498400b837e09fc2ee82010146111407f843b00d241b406f86e708f211a44684005824e111404981c30de600147c181c9057a2342002c127000a002c04981c30de60a0c1f18057027e007c222800f01c204ac0338681016e03d606d80e387ee047a05bc1270402003c1a2818711a20724342901d01cd019e2228127003e003c07082010de6))) (q (q (ReplayFast.packedGroup 6 0x116404f84508023000c1c3807507ee0f14002800f110d002600382fb00060f1400288d1001e0e1c000807507ee00244c28017110e003617d80050206360c22c400980060f14002800711a20e1c03a83f7001e04444434007800e0bec1e28005034e013c03a81730352021402d809700220414027837100e9001e17d8003078a00140208ef500b21164081889080070f1423082fb1292096403a8003049e0bec02080051dea01740f4825900ea001c006800918e208b41028cd8801b32241028c868013001417d825900ea07a400380411dea004c0188009089e03240f6804305f601040028ef500ba34a403e8cd880131ecc17d80411dea016422c80450136010c69480270ee205b4468400785f6010477a805908b201740228cb91a9234e46478ce10bf200b441087ad0f66372c6f48063041609f418189bb0a0e106c24388d1141605b4228809b0ee1000e4a4828700a600e423083c500a2115c6948077196238ac184879f0f461e946f4868f0f1e1e4c3ee883700f2336430c80610006354c227864503da0f140d5814916760d743098331066a3534006862d0dc21ce43d586df0c1e178471e400380560014001814d075e001c0048227016a0a946fe407988c2090c17d407785f6093c230406187f622fa029c2fb08c20964027807480a3317c1028c6080730bec230800f11a2096403a8039009f06dc0b9403988c20f1417d800f04b201d446881e9016606c46478289007101360fb804e8097050403b404981660262023c37906c500ee01a804709a600ec1688141026d00ee01a803a808f025402380b91eb209b44a4404799fe00d42774041837a000201ac38700f1000604780010075006624c857508da4122000c08f03ee05ec007804105ea0a4c00080b912921124186805903ca0e7475f831d006a3d644f687c101da05e40ac86e70dd222ac2ed869f0032087a020c001017207dc2248141061a01640f28399071a05ec7ac80ed01760104060829904ae0d54087846102222242020c1f702f60964121825d000202e44a484490282079475f81d1006a01041aa8e251eb237d424d8075008e1bec31c8e2d13dd011e12c824f063a07dc37087d9112224544ec800f1316265406a89aa8083003c0234001861a05c404a8035001e07dc0bd81e5009a00044a48041008f0bd412782cc808300d40268387038e0c3402c81f702f6079418e800f01820a4c0208dcf161a05e2000c0010091010600782930a4a0104373846502f101061c3800f04c637ac83d80c306a21bea01dc00f058100d6028800f02fa011c16b400f801e0a82014c13702820d52007c00f084200a404781f507020efc20483df01de0c6403f83470c8a043c01d825d012a3d64030400f8052025403d8141078e020c007807f00523d640478319011a00d4020809908b1010604183810c120a0c37f403585ce0c62007c0830702022c00786d90305003e045807f0052020c03d8f590282023c01d8319001e0f1c046806108b200bc12180910c5a02641ef80c5059d003e00e8319005200d421684990082006402581d1001d012e18c808300960b9c014808f063202341c083f3034e03c414180990dfe146404e8a7300a502760788a73189d003e0a081f7062e0f841d08575001e10040a2408b810601ec0a08029011e01fc025831907020f1c046828314ce070c2a9809d0ac60c1404582c500b606f4420845b1e923d4a04ec39907220d22048c3810305023617380ee81070c6412e802880f700a404784ee80c3116407c8450809700a40478441008f050404a84ee807711d4014c385050600ec014807f00c101063068f9100320bb410f403b870a01ea007c00f014a0aec19c4029863200a401d836b07ba09c41a4402980760e7c1c2802906320bb41738083070a07240e5813b00fe00a414183a101e206940238b23046100ee18c82a1000a00ec02083dd063a0dac0e581c90276062c14186e303360db41e182e701d2026422a8ba4808300ec03f82a1000a0a0c1c286e306da072c0e4813b011a0b9c56981670096069201dc2a1000a3e1c2ff846705060e1401d82e700820e840778273055208c203fc07f00160a0c05082a0811b0a0c1b4407f82aa01fc1d38385010501fe03f80b90702000414186ff1476034a000c00108620d3413b84fb015a3d1422f81bd1d2901fe1c2807f0392072c03c82a1033613ba041c319054213bc0e7807b8396066c0e440199622057413b85490b46109403d808303d60a0c1bf839b112e1afc20b823b1c1236440e38355049e0834194808d02ae13dc4a486c302d6016c26980191ea6034404880e5075a266c340809380861674299830a8123002c078829314e63422041c2770736070a03dc37f1b22095c44b4079801e0854005407381663afc0bd821880e319ec0738c1880cf0f746bf401d872a0072014c029000a003c238821480cb03c415f837a80c31bf437f8ff102a20bea02fc0c7015607240348e0480ab0e1c04a864f113a0bc417581c8804b002c16b828300aa009413b82d1058101560a082d105ae002c14182c0809f0f9c08a81e4809727b418b4041863e03740e1403b845e0fa2019c19d045d007e00284ee801b075c6a8400b800a002c019808104ee0b44006808f11a2007c7ac8389027a0b2c1ed8d46807306dc0d88c610b9a3222019c005001a) (ReplayFast.packedGroup 5 0x72c000817f00420744004801b00da20e417a815902ee274c3b6800f03ba1bec01986490c9a00542f182911c7d006e0d3801b007e00f417d82450dda044c01a8bcd177e2edc11c8be4806b00440838c09183a30045fd8239183d005e0158016800f004c0038023802200247364007806a002400380050581001e015801103a201a4707803911a2008401183b502ea110c04a85dd0c8e072c33386fd02620c4c003801d035615d44fa827f06f6067a01cc02b08922ef40c488d0806b00044688005000238ec01580051c4a01cc17240318056234400f80210566020402f4029800a00ac2698028804700ac011402d8056016c0a089c90aea12641aa402384122ef40f140218312000200ac1410245003e34d8250801b007417f4009870600ac141831f050628c4002800901a20c5c04c40098056001401c818300120a0c0108433002a003c00683e1084210343cd82ed00610036002832f13ae03c45398c4a8013003414180210012010c20c806a801b00140158283004210cc00688ad01950036002800900860a0c059800d0f060bb40778a230e6200d402080fb112100360158009050602cc01c8021086600540068a67005a04e41a3400d80560084004804300d600e414184330dfe28ec00683f30e5e033c49f867b004634e460b849103f5010e0158005050600e40c186ff004210cc00a800f0336058c50787fb01660c8c2a68e771156099c17689df155a00ac0cd828308660114021893e808b00140244043800a04345f740419852309c0d68c388073193c010c005071e00ac0254015801e23440158283002a1b6c0c18dbf01b2008414180150db6060c12e824b00cd00860078283002a011c17b4015800a002400a802104060c0417380f101de026462583d1185100d60a58bf4805b252433d802d183207e40b78bf6805b00140164015800a0f74141800f062e005420f8421042e102417983bd06ce00c6038802d851a2242010c0050506003c3ed8203005a001400787db0012001407880990042312a016c2e704560402015c1f70056003c70b8010805700140fb82c0800300040e440278716053a012c2f1004a000a00bc517085d005614183a080270e0c1c380051ce62242008c0051121002e0fb81d101c203cc0198014800b00d4468847908de0014008857706760d2c16b8747002600d4468800b074e005c1a2821d127e24c44a982f912a22514490886907660c441ac885d122a217c38e889b0fd223da00bc345120d004e0058005109201340cc808700dd004600282d0801b32540d8832c8013003c4684007808202aa001c0070012234400183c5063a0044081810b001a)) (q (ReplayFast.packedGroup 3 0x2ec00f4003802200ac04a800d022200ec010800103a2001c007825d004a000c37e86fb003e06ac24c850f1e45003e008800500561b0c0048095001a044401d8021129200040bf816b000e00a40f8808904ba0bd441c80250006274c00f802d1ea6050427b80d100ae29cc049400b80560044009802100020c740e880070396002c224802700aa193c0f5801d147e0bec37d803f0bb632640368839002e028c053819e801700440158005039600040bf8185004204440d381d100120034018800b0282015c0e1835500ca00540078037048e01b44f082f4802b00ac0a086e70032000a007c005005605041aa81c3001a) (ReplayFast.packedGroup 1 0xa0024160800100462342000c011000a004c003800902220004010800b00760254001802f03e2097441c82f5004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25235 : (runProg 6 (evenMask 217) (s25235,get4 s25235 0) p25235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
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
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h39 h44 h56 h78 h80 h84 h103 h108 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4173 u14 14) u56 56) u78 78) u120 120)
  have u81 := (R (R (R (R Z4174 u14 14) u56 56) u78 78) u120 120)
  have u33 := (R (R (R (R Z4175 u14 14) u56 56) u78 78) u120 120)
  have u97 := (R (R (R (R Z4176 u14 14) u56 56) u78 78) u120 120)
  have good : Claims4 f s25235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 (R Z803 u14 14) 16),Z6052,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1647,(R (R Z6964 u44 44) u108 108),Z1647,Z1647⟩,(R u113 Z2552 113)⟩,⟨⟨(R u84 Z177 84),(R (R Z4754 u14 14) u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1108,Z6246,Z1108,Z1108⟩,⟨(R u109 Z1906 109),(R (R Z7336 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2787⟩,⟨⟨Z360,(R (R Z5105 u14 14) u78 78),Z360,Z360⟩,⟨(R Z1304 u81 81),Z6472,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2121 109),Z7663,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3105⟩,⟨⟨Z541,(R (R Z5504 u56 56) u120 120),Z541,Z541⟩,⟨(R u84 Z1456 84),Z6660,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u45 Z2335 45),Z3353⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z6090,Z936,Z936⟩,⟨Z1752,(R (R Z7021 u44 44) u108 108),Z1752,Z1752⟩,(R u49 Z2590 49)⟩,⟨⟨(R u65 Z226 65),Z4804,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1146,Z6350,Z1146,Z1146⟩,⟨Z1961,(R (R Z7505 u44 44) u108 108),Z1961,Z1961⟩,(R u113 Z2934 113)⟩,⟨⟨Z386,(R (R (R (R Z5134 u14 14) u56 56) u78 78) u120 120),Z386,Z386⟩,⟨Z1350,Z6538,Z1350,Z1350⟩,⟨(R Z2186 u108 108),(R (R Z7714 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3195⟩,⟨⟨Z562,(R (R Z5704 u56 56) u120 120),Z562,Z562⟩,⟨(R u93 Z1494 93),Z6727,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2395 45),Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1020 84),Z6138,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1815 u97 97),(R (R Z7138 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z289,(R (R Z4864 u56 56) u120 120),Z289,Z289⟩,⟨Z1190,Z6390,Z1190,Z1190⟩,⟨(R u39 Z1989 39),(R (R Z7551 u44 44) u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2997⟩,⟨⟨(R u65 Z446 65),(R (R Z5163 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z6580,Z1394,Z1394⟩,⟨(R Z2236 u108 108),(R (R Z7752 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3260⟩,⟨⟨Z605,Z5938,Z605,Z605⟩,⟨(R u93 Z1531 93),Z6813,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2482 u108 108),Z3543⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1036 84),Z6186,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1850,(R (R Z7258 u44 44) u108 108),Z1850,Z1850⟩,Z2734⟩,⟨⟨Z332,(R (R Z5067 u14 14) u78 78),Z332,Z332⟩,⟨(R u84 Z1228 84),Z6436,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2043,(R (R Z7612 u44 44) u108 108),Z2043,Z2043⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z507 u78 78),(R (R Z5231 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1439 u20 20) u60 60),Z6622,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2317 109),(R (R Z7801 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3303 124)⟩,⟨⟨(R Z771 u80 80),Z6000,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z6865 u44 44) u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2515 113),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z6062,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1655 u80 80),(R (R Z6985 u44 44) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u84 Z181 84),(R (R Z4758 u14 14) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1119,Z6256,Z1119,Z1119⟩,⟨Z1925,(R (R Z7363 u44 44) u108 108),Z1925,Z1925⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z365,(R (R Z5113 u14 14) u78 78),Z365,Z365⟩,⟨Z1321,Z6494,Z1321,Z1321⟩,⟨Z2156,(R (R Z7669 u44 44) u108 108),Z2156,Z2156⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z545,Z5531,Z545,Z545⟩,⟨(R u29 Z1475 29),Z6668,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2358 109),Z3368⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z6102,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1760 u97 97),(R (R Z7061 u44 44) u108 108),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z239 65),Z4817,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1153,Z6360,Z1153,Z1153⟩,⟨Z1967,Z7520,Z1967,Z1967⟩,Z2965⟩,⟨⟨Z395,(R (R Z5139 u14 14) u78 78),Z395,Z395⟩,⟨Z1356,Z6548,Z1356,Z1356⟩,⟨Z2205,(R (R Z7734 u44 44) u108 108),Z2205,Z2205⟩,Z3207⟩,⟨⟨(R u16 Z566 16),(R (R Z5748 u56 56) u120 120),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1498 93),Z6744,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2409 109),Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3843,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1024 84),Z6146,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1821,(R (R Z7153 u44 44) u108 108),Z1821,Z1821⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨Z296,(R (R Z4900 u56 56) u120 120),Z296,Z296⟩,⟨Z1197,Z6402,Z1197,Z1197⟩,⟨(R u39 Z1999 39),Z7577,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R Z3023 u60 60)⟩,⟨⟨Z459,(R (R (R (R Z5179 u14 14) u56 56) u78 78) u120 120),Z459,Z459⟩,⟨Z1407,Z6590,Z1407,Z1407⟩,⟨(R Z2240 u108 108),(R (R Z7776 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3267⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5958,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1553,Z6828,Z1553,Z1553⟩,(R (R Z2486 u80 80) u108 108),Z3548⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1040 84),Z6202,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1857,(R (R Z7274 u44 44) u108 108),Z1857,Z1857⟩,Z2769⟩,⟨⟨Z347,(R (R Z5089 u14 14) u78 78),Z347,Z347⟩,⟨(R u84 Z1233 84),Z6444,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2071,(R (R Z7617 u44 44) u108 108),Z2071,Z2071⟩,(R u124 Z3085 124)⟩,⟨⟨(R Z511 u78 78),Z5267,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u84 Z1444 84),(R (R Z6636 u44 44) u108 108),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2321 109),(R (R Z7819 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3317⟩,⟨⟨Z776,Z6008,Z776,Z776⟩,⟨(R u93 Z1592 93),Z6875,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2524 49),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z922 84),(R (R Z6074 u44 44) u108 108),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1712,Z7008,Z1712,Z1712⟩,Z2575⟩,⟨⟨Z185,(R (R (R (R Z4764 u14 14) u56 56) u78 78) u120 120),Z185,Z185⟩,⟨Z1136,(R (R Z6266 u44 44) u108 108),Z1136,Z1136⟩,⟨Z1943,(R (R Z7379 u44 44) u108 108),Z1943,Z1943⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨(R u16 Z370 16),(R (R Z5118 u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1330,Z6502,Z1330,Z1330⟩,⟨Z2171,(R (R Z7690 u44 44) u108 108),Z2171,Z2171⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z550,(R (R Z5568 u56 56) u120 120),Z550,Z550⟩,⟨(R u93 Z1486 93),Z6692,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R Z2381 u78 78),Z3382⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z972 84),Z6118,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1765,(R (R Z7100 u44 44) u108 108),Z1765,Z1765⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z268 u14 14),Z4831,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1160,(R (R Z6374 u44 44) u108 108),Z1160,Z1160⟩,⟨Z1973,(R (R Z7532 u44 44) u108 108),Z1973,Z1973⟩,(R u124 Z2976 124)⟩,⟨⟨Z402,(R (R (R (R Z5144 u14 14) u56 56) u78 78) u120 120),Z402,Z402⟩,⟨Z1360,Z6560,Z1360,Z1360⟩,⟨(R Z2212 u44 44),(R (R Z7741 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3232⟩,⟨⟨(R u16 Z571 16),(R (R Z5813 u56 56) u120 120),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1502 29),Z6768,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2421 109),Z3503⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3856,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1028 84),Z6156,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1828,Z7177,Z1828,Z1828⟩,Z2681⟩,⟨⟨Z300,(R (R (R (R Z4917 u14 14) u56 56) u78 78) u120 120),Z300,Z300⟩,⟨Z1201,Z6416,Z1201,Z1201⟩,⟨(R u39 Z2003 39),Z7588,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z485 u14 14),(R (R (R (R Z5188 u14 14) u56 56) u78 78) u120 120),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1411,(R (R Z6602 u44 44) u108 108),Z1411,Z1411⟩,⟨(R u45 Z2305 45),(R (R Z7780 u44 44) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R (R Z3289 u56 56) u60 60)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5976,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1557 29),(R (R Z6841 u44 44) u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2496 49),Z3575⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3886,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1076 93),Z6218,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u108 108),Z7309,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2779⟩,⟨⟨(R Z351 u103 103),(R (R Z5093 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1241,Z6456,Z1241,Z1241⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7636 u44 44) u108 108),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u124 Z3093 124)⟩,⟨⟨Z522,(R (R Z5309 u56 56) u120 120),Z522,Z522⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z6642 u44 44) u108 108),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2325 109),(R (R Z7825 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3325⟩,⟨⟨(R u16 Z785 16),Z6024,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1604,Z6896,Z1604,Z1604⟩,(R u49 Z2528 49),Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3724,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z926,Z6082,Z926,Z926⟩,⟨(R Z1736 u33 33),(R (R Z7017 u44 44) u108 108),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u49 Z2579 49)⟩,⟨⟨Z194,Z4774,Z194,Z194⟩,⟨Z1142,Z6276,Z1142,Z1142⟩,⟨Z1951,Z7492,Z1951,Z1951⟩,(R u113 Z2921 113)⟩,⟨⟨Z380,(R (R Z5127 u14 14) u78 78),Z380,Z380⟩,⟨Z1344,Z6520,Z1344,Z1344⟩,⟨Z2182,(R (R Z7705 u44 44) u108 108),Z2182,Z2182⟩,Z3180⟩,⟨⟨Z557,(R (R Z5668 u56 56) u120 120),Z557,Z557⟩,⟨(R u93 Z1490 93),Z6719,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2385 45),Z3465⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1016 84),Z6128,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1800,(R (R Z7121 u44 44) u108 108),Z1800,Z1800⟩,Z2626⟩,⟨⟨Z277,Z4852,Z277,Z277⟩,⟨Z1172,Z6382,Z1172,Z1172⟩,⟨(R u39 Z1982 39),(R (R Z7546 u44 44) u108 108),(R u39 Z1982 39),(R u39 Z1982 39)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5153 u14 14) u56 56) u78 78) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,Z6572,Z1380,Z1380⟩,⟨Z2231,(R (R Z7748 u44 44) u108 108),Z2231,Z2231⟩,Z3242⟩,⟨⟨Z579,Z5883,Z579,Z579⟩,⟨(R u29 Z1509 29),Z6801,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u16 Z2455 16),Z3528⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1032 84),Z6178,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1837,(R (R Z7231 u44 44) u108 108),Z1837,Z1837⟩,(R u113 Z2714 113)⟩,⟨⟨Z321,(R (R Z5060 u14 14) u78 78),Z321,Z321⟩,⟨Z1215,(R (R Z6424 u44 44) u108 108),Z1215,Z1215⟩,⟨(R u39 Z2034 39),(R (R Z7598 u44 44) u108 108),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z3034 124)⟩,⟨⟨Z499,Z5211,Z499,Z499⟩,⟨Z1419,Z6612,Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R (R Z7797 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u16 Z729 16),Z5992,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1568 29),(R (R Z6856 u44 44) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2507 113),Z3581⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4737,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1088 93),Z6228,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1870 u108 108),Z7318,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2783 u120 120)⟩,⟨⟨(R u16 Z355 16),(R (R Z5100 u14 14) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1281 93),Z6464,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z7652,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z535,(R (R Z5439 u56 56) u120 120),Z535,Z535⟩,⟨(R u124 Z1452 124),(R (R Z6650 u44 44) u108 108),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u45 Z2330 45),Z3339⟩,⟨⟨(R u16 Z795 16),Z6038,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1624,Z6950,Z1624,Z1624⟩,(R u49 Z2532 49),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,Z6054,Z883,Z883⟩,⟨Z1650,Z6974,Z1650,Z1650⟩,(R u113 Z2553 113)⟩,⟨⟨Z178,(R (R Z4755 u14 14) u78 78),Z178,Z178⟩,⟨Z1111,Z6248,Z1111,Z1111⟩,⟨(R u109 Z1917 109),Z7343,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u39 Z2807 39)⟩,⟨⟨(R u16 Z361 16),(R (R Z5106 u14 14) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1307,Z6478,Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z7665,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z542,Z5521,Z542,Z542⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6662,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u45 Z2337 45),Z3355⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z6092,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1755,Z7030,Z1755,Z1755⟩,(R u49 Z2591 49)⟩,⟨⟨(R u65 Z227 65),(R (R Z4809 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1147,Z6352,Z1147,Z1147⟩,⟨Z1962,Z7512,Z1962,Z1962⟩,(R u113 Z2939 113)⟩,⟨⟨Z389,(R (R Z5136 u14 14) u78 78),Z389,Z389⟩,⟨Z1353,(R (R Z6542 u44 44) u108 108),Z1353,Z1353⟩,⟨(R Z2188 u108 108),(R (R Z7716 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3201⟩,⟨⟨Z563,Z5716,Z563,Z563⟩,⟨(R u93 Z1495 93),Z6730,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3491⟩⟩,⟨⟨⟨Z87,Z3813,Z87,Z87⟩,⟨(R u84 Z1021 84),Z6140,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7145 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨⟨Z292,(R (R Z4872 u56 56) u120 120),Z292,Z292⟩,⟨Z1193,Z6392,Z1193,Z1193⟩,⟨(R u39 Z1994 39),Z7553,(R u39 Z1994 39),(R u39 Z1994 39)⟩,Z2999⟩,⟨⟨(R u65 Z447 65),(R (R Z5164 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z6584,Z1396,Z1396⟩,⟨(R Z2237 u108 108),(R (R Z7753 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3261⟩,⟨⟨(R Z612 u80 80),Z5939,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1533 93),Z6817,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R (R Z2483 u80 80) u108 108),Z3545⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1037 84),Z6192,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1851,Z7267,Z1851,Z1851⟩,Z2754⟩,⟨⟨Z334,(R (R Z5068 u14 14) u78 78),Z334,Z334⟩,⟨Z1229,Z6438,Z1229,Z1229⟩,⟨Z2045,(R (R Z7613 u44 44) u108 108),Z2045,Z2045⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z508 u78 78),(R (R Z5243 u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1440,(R (R Z6630 u44 44) u108 108),Z1440,Z1440⟩,⟨(R u109 Z2318 109),(R (R Z7802 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3306⟩,⟨⟨(R Z772 u80 80),(R (R Z6002 u44 44) u108 108),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z6866 u44 44) u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3594⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3684,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z907 u17 17) u20 20),Z6066,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1656 u80 80),Z6993,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2557 113)⟩,⟨⟨Z182,(R (R Z4759 u14 14) u78 78),Z182,Z182⟩,⟨Z1128,Z6258,Z1128,Z1128⟩,⟨Z1936,Z7369,Z1936,Z1936⟩,(R Z2835 u120 120)⟩,⟨⟨(R u16 Z367 16),(R (R Z5114 u14 14) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1322,Z6496,Z1322,Z1322⟩,⟨(R Z2157 u44 44),(R (R Z7671 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z546,(R (R Z5538 u56 56) u120 120),Z546,Z546⟩,⟨(R u29 Z1483 29),Z6676,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2360 109),Z3370⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z967 84),Z6106,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1761 u97 97),(R (R Z7088 u44 44) u108 108),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2605 113)⟩,⟨⟨Z244,Z4820,Z244,Z244⟩,⟨Z1154,Z6362,Z1154,Z1154⟩,⟨Z1969,Z7522,Z1969,Z1969⟩,(R Z2970 u60 60)⟩,⟨⟨Z398,(R (R Z5141 u14 14) u78 78),Z398,Z398⟩,⟨Z1357,Z6552,Z1357,Z1357⟩,⟨Z2209,Z7738,Z2209,Z2209⟩,Z3208⟩,⟨⟨Z567,(R (R Z5749 u56 56) u120 120),Z567,Z567⟩,⟨(R u93 Z1499 93),Z6753,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2411 109),Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1025 84),Z6148,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1822,(R (R Z7154 u44 44) u108 108),Z1822,Z1822⟩,(R u124 Z2668 124)⟩,⟨⟨(R Z297 u78 78),(R (R Z4904 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1198,Z6410,Z1198,Z1198⟩,⟨(R u39 Z2000 39),Z7578,(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u124 Z3026 124)⟩,⟨⟨Z475,(R (R Z5181 u14 14) u78 78),Z475,Z475⟩,⟨Z1408,Z6594,Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R (R Z7777 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3268⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5960,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1554 29),Z6831,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2487 u80 80) u108 108),Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1041 84),(R (R Z6206 u44 44) u108 108),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1860,(R (R Z7277 u44 44) u108 108),Z1860,Z1860⟩,Z2770⟩,⟨⟨(R Z348 u103 103),(R (R Z5090 u14 14) u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1235,Z6446,Z1235,Z1235⟩,⟨Z2074,Z7626,Z2074,Z2074⟩,(R u124 Z3087 124)⟩,⟨⟨Z512,(R (R Z5281 u56 56) u120 120),Z512,Z512⟩,⟨Z1445,(R (R Z6637 u44 44) u108 108),Z1445,Z1445⟩,⟨(R u109 Z2322 109),(R (R Z7821 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3318⟩,⟨⟨(R u16 Z782 16),Z6012,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1593 93),Z6877,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2525 49),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z923 84),(R (R Z6076 u44 44) u108 108),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1723,(R (R Z7009 u44 44) u108 108),Z1723,Z1723⟩,(R u49 Z2576 49)⟩,⟨⟨(R u84 Z186 84),(R (R Z4766 u14 14) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1137,(R (R Z6268 u44 44) u108 108),Z1137,Z1137⟩,⟨Z1945,(R (R Z7381 u44 44) u108 108),Z1945,Z1945⟩,(R Z2839 u103 103)⟩,⟨⟨(R u16 Z371 16),(R (R Z5121 u14 14) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1335,(R (R Z6506 u44 44) u108 108),Z1335,Z1335⟩,⟨Z2172,Z7692,Z2172,Z2172⟩,Z3158⟩,⟨⟨Z551,(R (R Z5573 u56 56) u120 120),Z551,Z551⟩,⟨(R u93 Z1487 93),Z6694,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2382,Z3417⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z979,Z6120,Z979,Z979⟩,⟨(R u39 Z1770 39),Z7110,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2615 113)⟩,⟨⟨Z270,Z4840,Z270,Z270⟩,⟨Z1165,(R (R Z6376 u44 44) u108 108),Z1165,Z1165⟩,⟨Z1974,Z7533,Z1974,Z1974⟩,Z2979⟩,⟨⟨(R Z403 u80 80),(R (R Z5146 u14 14) u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1368,Z6562,Z1368,Z1368⟩,⟨Z2215,Z7742,Z2215,Z2215⟩,Z3234⟩,⟨⟨Z573,(R (R Z5849 u56 56) u120 120),Z573,Z573⟩,⟨(R u29 Z1504 29),Z6770,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u109 Z2424 109),Z3505⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3857,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1029 84),Z6158,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1830,(R (R Z7181 u44 44) u108 108),Z1830,Z1830⟩,(R u49 Z2682 49)⟩,⟨⟨(R u39 Z309 39),(R (R Z4933 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1203,Z6418,Z1203,Z1203⟩,⟨Z2030,Z7589,Z2030,Z2030⟩,(R u124 Z3031 124)⟩,⟨⟨Z488,(R (R (R (R Z5189 u14 14) u56 56) u78 78) u120 120),Z488,Z488⟩,⟨Z1413,(R (R Z6604 u44 44) u108 108),Z1413,Z1413⟩,⟨(R u45 Z2306 45),(R (R Z7781 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5980,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z6843,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2499 49),Z3577⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3890,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1077 93),Z6220,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,Z7310,Z1867,Z1867⟩,Z2780⟩,⟨⟨(R Z352 u103 103),(R (R Z5095 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u84 Z1244 84),Z6458,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R (R Z2081 u103 103) u120 120),Z7644,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u124 Z3096 124)⟩,⟨⟨Z524,Z5420,Z524,Z524⟩,⟨(R u124 Z1449 124),(R (R Z6644 u44 44) u108 108),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2326 109),(R (R Z7826 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3328⟩,⟨⟨(R u16 Z786 16),Z6030,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1606,Z6897,Z1606,Z1606⟩,(R u49 Z2529 49),Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨Z927,Z6084,Z927,Z927⟩,⟨(R Z1737 u33 33),(R (R Z7018 u44 44) u108 108),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u49 Z2587 49)⟩,⟨⟨(R u1 Z195 1),Z4775,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1143,Z6278,Z1143,Z1143⟩,⟨Z1953,Z7497,Z1953,Z1953⟩,(R u113 Z2927 113)⟩,⟨⟨Z382,(R (R Z5128 u14 14) u78 78),Z382,Z382⟩,⟨Z1347,Z6524,Z1347,Z1347⟩,⟨(R Z2183 u108 108),Z7707,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3181⟩,⟨⟨Z559,Z5670,Z559,Z559⟩,⟨(R u93 Z1491 93),Z6723,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2386 45),Z3471⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3797,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),Z6130,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7129,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2628⟩,⟨⟨Z283,Z4854,Z283,Z283⟩,⟨Z1177,Z6384,Z1177,Z1177⟩,⟨(R u39 Z1983 39),(R (R Z7547 u44 44) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z5158 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,(R (R Z6574 u44 44) u108 108),Z1383,Z1383⟩,⟨Z2232,(R (R Z7749 u44 44) u108 108),Z2232,Z2232⟩,Z3254⟩,⟨⟨(R u16 Z582 16),Z5886,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1527 93),Z6805,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2456 u44 44),Z3538⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1033 84),Z6180,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1845,(R (R Z7241 u44 44) u108 108),Z1845,Z1845⟩,(R u113 Z2719 113)⟩,⟨⟨Z328,(R (R Z5062 u14 14) u78 78),Z328,Z328⟩,⟨(R Z1222 u20 20),Z6426,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u39 Z2035 39),Z7604,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z3035 124)⟩,⟨⟨Z500,Z5213,Z500,Z500⟩,⟨(R (R Z1435 u20 20) u60 60),Z6614,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),(R (R Z7798 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3297 124)⟩,⟨⟨Z750,Z5994,Z750,Z750⟩,⟨(R u29 Z1569 29),Z6862,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2508 113),Z3582⟩⟩,⟨⟨⟨Z172,Z4741,Z172,Z172⟩,⟨(R Z1091 u81 81),Z6238,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7323,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z2784 u120 120)⟩,⟨⟨Z356,(R (R Z5101 u14 14) u78 78),Z356,Z356⟩,⟨(R u93 Z1286 93),(R (R Z6466 u44 44) u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R (R Z7653 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z536,(R (R Z5460 u56 56) u120 120),Z536,Z536⟩,⟨(R u84 Z1453 84),(R (R Z6652 u44 44) u108 108),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u45 Z2331 45),Z3341⟩,⟨⟨(R u16 Z796 16),Z6046,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1625 16),(R (R Z6952 u44 44) u108 108),(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u113 Z2549 113),Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z904 u17 17) u20 20),Z6058,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1653 u80 80),(R (R Z6975 u44 44) u108 108),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u84 Z179 84),(R (R Z4756 u14 14) u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1114,Z6252,Z1114,Z1114⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7346 u44 44) u108 108),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2828⟩,⟨⟨Z363,(R (R Z5109 u14 14) u78 78),Z363,Z363⟩,⟨Z1316,Z6482,Z1316,Z1316⟩,⟨(R Z2133 u97 97),(R (R Z7667 u44 44) u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z543,Z5522,Z543,Z543⟩,⟨(R u124 Z1458 124),Z6664,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u109 Z2356 109),Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z958 u17 17) u20 20),Z6094,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1756,Z7035,Z1756,Z1756⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z232 65),Z4814,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z6354,Z1148,Z1148⟩,⟨Z1963,Z7513,Z1963,Z1963⟩,Z2942⟩,⟨⟨Z391,(R (R Z5137 u14 14) u78 78),Z391,Z391⟩,⟨Z1354,(R (R Z6544 u44 44) u108 108),Z1354,Z1354⟩,⟨Z2189,(R (R Z7717 u44 44) u108 108),Z2189,Z2189⟩,Z3205⟩,⟨⟨Z564,(R (R Z5734 u56 56) u120 120),Z564,Z564⟩,⟨(R u93 Z1496 93),(R (R Z6741 u44 44) u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3493⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R u84 Z1022 84),(R (R Z6142 u44 44) u108 108),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1818,Z7148,Z1818,Z1818⟩,(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨⟨(R Z294 u78 78),(R (R Z4890 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1195,Z6394,Z1195,Z1195⟩,⟨(R u39 Z1996 39),Z7570,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3011⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z5174 u14 14) u56 56) u78 78) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,Z6586,Z1402,Z1402⟩,⟨(R Z2238 u108 108),Z7767,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3263⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5942,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1535 93),Z6821,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R (R Z2484 u80 80) u108 108),Z3546⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1038 84),Z6194,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1854,Z7271,Z1854,Z1854⟩,(R Z2757 u56 56)⟩,⟨⟨Z340,(R (R (R (R Z5069 u14 14) u56 56) u78 78) u120 120),Z340,Z340⟩,⟨Z1230,Z6440,Z1230,Z1230⟩,⟨Z2067,(R (R Z7614 u44 44) u108 108),Z2067,Z2067⟩,(R u124 Z3082 124)⟩,⟨⟨Z509,(R (R Z5254 u56 56) u120 120),Z509,Z509⟩,⟨(R u84 Z1441 84),(R (R Z6632 u44 44) u108 108),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2319 109),Z7811,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z773 u80 80),(R (R Z6004 u44 44) u108 108),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z6867 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2522,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z920 84),Z6068,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1657 u80 80),(R (R Z6994 u44 44) u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u84 Z183 84),(R (R Z4761 u14 14) u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1133,Z6260,Z1133,Z1133⟩,⟨Z1937,(R (R Z7370 u44 44) u108 108),Z1937,Z1937⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u16 Z368 16),(R (R Z5115 u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1323,Z6498,Z1323,Z1323⟩,⟨(R Z2159 u44 44),(R (R Z7672 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z547,Z5541,Z547,Z547⟩,⟨(R u93 Z1484 93),Z6680,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2361 109),Z3373⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z968 84),Z6114,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1762 u97 97),Z7089,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2612 113)⟩,⟨⟨Z247,(R (R Z4822 u56 56) u120 120),Z247,Z247⟩,⟨Z1155,Z6366,Z1155,Z1155⟩,⟨Z1971,(R (R Z7524 u44 44) u108 108),Z1971,Z1971⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z400 u80 80),(R (R Z5142 u14 14) u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1358,Z6554,Z1358,Z1358⟩,⟨(R Z2210 u44 44),Z7739,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3209⟩,⟨⟨Z568,(R (R Z5784 u56 56) u120 120),Z568,Z568⟩,⟨Z1500,(R (R Z6757 u44 44) u108 108),Z1500,Z1500⟩,(R u109 Z2412 109),Z3500⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3850,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1026 84),Z6152,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1824,(R (R Z7157 u44 44) u108 108),Z1824,Z1824⟩,(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨(R Z298 u78 78),(R (R Z4910 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1199,Z6412,Z1199,Z1199⟩,⟨(R u39 Z2001 39),(R (R Z7581 u44 44) u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z480 u14 14),(R (R Z5182 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1409,Z6596,Z1409,Z1409⟩,⟨(R u45 Z2301 45),(R (R Z7778 u44 44) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3274⟩,⟨⟨Z618,Z5968,Z618,Z618⟩,⟨(R u29 Z1555 29),(R (R Z6832 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2490 49),Z3566⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨(R u29 Z1044 29),(R (R Z6208 u44 44) u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1863,Z7278,Z1863,Z1863⟩,Z2777⟩,⟨⟨(R Z349 u103 103),(R (R Z5091 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u84 Z1238 84),Z6452,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2077 u103 103) u120 120),Z7631,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 Z3089 124)⟩,⟨⟨Z516,(R (R Z5294 u56 56) u120 120),Z516,Z516⟩,⟨(R u124 Z1446 124),(R (R Z6638 u44 44) u108 108),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2323 109),(R (R Z7822 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3319⟩,⟨⟨(R u16 Z783 16),Z6014,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1594 93),Z6882,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2526 49),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z924 84),Z6078,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1727,Z7015,Z1727,Z1727⟩,(R u49 Z2577 49)⟩,⟨⟨(R u84 Z187 84),(R (R Z4767 u14 14) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1139,Z6270,Z1139,Z1139⟩,⟨Z1946,(R (R Z7382 u44 44) u108 108),Z1946,Z1946⟩,(R u49 Z2895 49)⟩,⟨⟨Z372,(R (R (R (R Z5123 u14 14) u56 56) u78 78) u120 120),Z372,Z372⟩,⟨Z1341,(R (R Z6508 u44 44) u108 108),Z1341,Z1341⟩,⟨Z2179,Z7695,Z2179,Z2179⟩,Z3169⟩,⟨⟨Z555,(R (R Z5659 u56 56) u120 120),Z555,Z555⟩,⟨(R u93 Z1488 93),Z6696,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2383 45),Z3427⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,Z6122,Z980,Z980⟩,⟨(R Z1789 u33 33),(R (R Z7111 u44 44) u108 108),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z272 u14 14),Z4842,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1167,Z6378,Z1167,Z1167⟩,⟨Z1975,Z7535,Z1975,Z1975⟩,(R u124 Z2983 124)⟩,⟨⟨(R Z404 u80 80),(R (R Z5147 u14 14) u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1369,Z6564,Z1369,Z1369⟩,⟨Z2229,Z7743,Z2229,Z2229⟩,Z3235⟩,⟨⟨(R u16 Z576 16),(R (R Z5859 u56 56) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1505 29),(R (R Z6772 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2435,Z3506⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1030 84),Z6162,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1831,Z7206,Z1831,Z1831⟩,(R u113 Z2708 113)⟩,⟨⟨(R u39 Z310 39),Z5002,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1204,Z6420,Z1204,Z1204⟩,⟨(R u39 Z2031 39),(R (R Z7590 u44 44) u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z3032 124)⟩,⟨⟨Z489,(R (R Z5192 u14 14) u78 78),Z489,Z489⟩,⟨Z1414,Z6606,Z1414,Z1414⟩,⟨(R u45 Z2310 45),Z7787,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3293⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5982,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),Z6847,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3578⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4733 u14 14) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1082 93),Z6224,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1868 u108 108),Z7311,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z2781 u120 120)⟩,⟨⟨Z353,(R (R Z5096 u14 14) u78 78),Z353,Z353⟩,⟨(R Z1251 u120 120),Z6460,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2082 u120 120),(R (R Z7645 u44 44) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z528,Z5422,Z528,Z528⟩,⟨(R u84 Z1450 84),(R (R Z6646 u44 44) u108 108),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2328 109),(R (R Z7829 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3333⟩,⟨⟨(R u16 Z787 16),Z6036,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1620 16),(R (R Z6910 u44 44) u108 108),(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R u49 Z2530 49),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z928,Z6086,Z928,Z928⟩,⟨Z1749,(R (R Z7019 u44 44) u108 108),Z1749,Z1749⟩,(R u49 Z2588 49)⟩,⟨⟨Z218,Z4799,Z218,Z218⟩,⟨Z1144,Z6280,Z1144,Z1144⟩,⟨Z1954,Z7500,Z1954,Z1954⟩,(R u113 Z2928 113)⟩,⟨⟨Z383,(R (R Z5129 u14 14) u78 78),Z383,Z383⟩,⟨Z1348,Z6528,Z1348,Z1348⟩,⟨(R Z2184 u108 108),Z7711,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3182⟩,⟨⟨Z560,Z5671,Z560,Z560⟩,⟨(R u93 Z1492 93),(R (R Z6724 u44 44) u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3472⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1018 84),Z6134,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7130 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨⟨Z285,(R (R Z4855 u56 56) u120 120),Z285,Z285⟩,⟨Z1180,Z6386,Z1180,Z1180⟩,⟨(R u39 Z1984 39),(R (R Z7548 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z5159 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1386,(R (R Z6576 u44 44) u108 108),Z1386,Z1386⟩,⟨Z2234,(R (R Z7750 u44 44) u108 108),Z2234,Z2234⟩,Z3258⟩,⟨⟨Z593,Z5907,Z593,Z593⟩,⟨(R u93 Z1528 93),Z6809,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2469,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1034 84),Z6182,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1847,Z7247,Z1847,Z1847⟩,(R u113 Z2720 113)⟩,⟨⟨Z329,(R (R Z5064 u14 14) u78 78),Z329,Z329⟩,⟨(R (R Z1224 u20 20) u56 56),Z6428,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u39 Z2037 39),(R (R Z7605 u44 44) u108 108),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3037⟩,⟨⟨Z501,(R (R Z5218 u56 56) u120 120),Z501,Z501⟩,⟨(R (R Z1437 u20 20) u60 60),Z6616,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),(R (R Z7799 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3300⟩,⟨⟨Z767,Z5996,Z767,Z767⟩,⟨(R u93 Z1580 93),(R (R Z6863 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2511 113),Z3585⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4751 u14 14) u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1095,Z6242,Z1095,Z1095⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z7325 u44 44) u108 108),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,Z2785⟩,⟨⟨(R u16 Z358 16),(R (R Z5103 u14 14) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1287 93),(R (R Z6468 u44 44) u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z7659,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z537,(R (R Z5469 u56 56) u120 120),Z537,Z537⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6656,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u45 Z2332 45),Z3351⟩,⟨⟨(R u16 Z797 16),Z6048,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u16 Z1626 16),Z6958,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u113 Z2550 113),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z905 u17 17) u20 20),Z6060,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1654,Z6981,Z1654,Z1654⟩,(R u113 Z2555 113)⟩,⟨⟨Z180,(R (R Z4757 u14 14) u78 78),Z180,Z180⟩,⟨Z1117,Z6254,Z1117,Z1117⟩,⟨Z1924,(R (R Z7355 u44 44) u108 108),Z1924,Z1924⟩,Z2831⟩,⟨⟨(R u16 Z364 16),(R (R (R (R Z5111 u14 14) u56 56) u78 78) u120 120),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1319,Z6486,Z1319,Z1319⟩,⟨Z2136,(R (R Z7668 u44 44) u108 108),Z2136,Z2136⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z544,(R (R Z5528 u56 56) u120 120),Z544,Z544⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6666,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u109 Z2357 109),Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z6096,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1759 u97 97),(R (R Z7046 u44 44) u108 108),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z233 65),Z4816,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1149,Z6358,Z1149,Z1149⟩,⟨Z1966,(R (R Z7515 u44 44) u108 108),Z1966,Z1966⟩,Z2946⟩,⟨⟨Z392,(R (R Z5138 u14 14) u78 78),Z392,Z392⟩,⟨Z1355,Z6546,Z1355,Z1355⟩,⟨Z2204,Z7718,Z2204,Z2204⟩,Z3206⟩,⟨⟨Z565,(R (R Z5739 u56 56) u120 120),Z565,Z565⟩,⟨(R u93 Z1497 93),Z6743,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2398 45),Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1023 84),(R (R Z6144 u44 44) u108 108),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1819,(R (R Z7152 u44 44) u108 108),Z1819,Z1819⟩,(R u124 Z2662 124)⟩,⟨⟨(R Z295 u78 78),(R (R Z4899 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1196,Z6396,Z1196,Z1196⟩,⟨(R u39 Z1998 39),(R (R Z7571 u44 44) u108 108),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z3018⟩,⟨⟨Z455,(R (R Z5176 u14 14) u78 78),Z455,Z455⟩,⟨Z1406,Z6588,Z1406,Z1406⟩,⟨(R Z2239 u108 108),(R (R Z7769 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3264⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5954,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1552 u78 78),(R (R Z6822 u44 44) u108 108),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R Z2485 u80 80),Z3547⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1039 84),Z6198,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1856,(R (R Z7272 u44 44) u108 108),Z1856,Z1856⟩,Z2768⟩,⟨⟨Z343,(R (R Z5088 u14 14) u78 78),Z343,Z343⟩,⟨(R u84 Z1232 84),Z6442,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2069,(R (R Z7616 u44 44) u108 108),Z2069,Z2069⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z510 u78 78),(R (R Z5264 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1442,(R (R Z6634 u44 44) u108 108),Z1442,Z1442⟩,⟨(R u109 Z2320 109),(R (R Z7818 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z774 u80 80),Z6006,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z6868 u44 44) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2523 49),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z921 84),Z6070,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1658 u80 80),(R (R Z7002 u44 44) u108 108),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2574⟩,⟨⟨(R u84 Z184 84),(R (R Z4763 u14 14) u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1134,Z6262,Z1134,Z1134⟩,⟨Z1940,(R (R Z7377 u44 44) u108 108),Z1940,Z1940⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z369,(R (R Z5116 u14 14) u78 78),Z369,Z369⟩,⟨Z1327,Z6500,Z1327,Z1327⟩,⟨Z2170,Z7688,Z2170,Z2170⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z548,(R (R Z5547 u56 56) u120 120),Z548,Z548⟩,⟨(R u93 Z1485 93),Z6690,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2363 109),Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z971 84),Z6116,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1763 u97 97),Z7099,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2613 113)⟩,⟨⟨Z263,Z4826,Z263,Z263⟩,⟨Z1158,Z6368,Z1158,Z1158⟩,⟨Z1972,Z7530,Z1972,Z1972⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z401 u80 80),(R (R Z5143 u14 14) u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1359,Z6558,Z1359,Z1359⟩,⟨(R Z2211 u44 44),Z7740,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3211⟩,⟨⟨(R u16 Z570 16),(R (R Z5812 u56 56) u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1501 29),Z6766,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2420 109),Z3501⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1027 84),Z6154,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1825,Z7159,Z1825,Z1825⟩,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨(R Z299 u78 78),(R (R Z4916 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1200,Z6414,Z1200,Z1200⟩,⟨(R u39 Z2002 39),Z7584,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z482 u14 14),(R (R (R (R Z5183 u14 14) u56 56) u78 78) u120 120),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1410,Z6600,Z1410,Z1410⟩,⟨(R u45 Z2303 45),(R (R Z7779 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3280⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5974,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z6834,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2492 49),Z3572⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R u93 Z1070 93),Z6212,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u108 108),Z7307,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2778⟩,⟨⟨(R Z350 u103 103),(R (R Z5092 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u84 Z1239 84),Z6454,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R (R Z2079 u103 103) u120 120),Z7635,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u124 Z3091 124)⟩,⟨⟨Z519,(R (R Z5308 u56 56) u120 120),Z519,Z519⟩,⟨(R u84 Z1447 84),(R (R Z6640 u44 44) u108 108),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2324 109),(R (R Z7823 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3320⟩,⟨⟨(R u16 Z784 16),Z6016,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1595 93),(R (R Z6894 u44 44) u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2527 49),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z925 84),Z6080,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1735 u33 33),(R (R Z7016 u44 44) u108 108),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 Z2578 49)⟩,⟨⟨Z189,Z4770,Z189,Z189⟩,⟨Z1140,Z6272,Z1140,Z1140⟩,⟨Z1948,Z7383,Z1948,Z1948⟩,(R u49 Z2908 49)⟩,⟨⟨(R u16 Z373 16),(R (R Z5125 u14 14) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1343,Z6518,Z1343,Z1343⟩,⟨Z2180,(R (R Z7698 u44 44) u108 108),Z2180,Z2180⟩,Z3179⟩,⟨⟨Z556,Z5662,Z556,Z556⟩,⟨(R u93 Z1489 93),Z6704,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3460⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z988 u81 81),Z6126,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1799,Z7120,Z1799,Z1799⟩,(R u113 Z2617 113)⟩,⟨⟨Z276,Z4850,Z276,Z276⟩,⟨Z1170,Z6380,Z1170,Z1170⟩,⟨Z1976,(R (R Z7539 u44 44) u108 108),Z1976,Z1976⟩,(R u124 Z2984 124)⟩,⟨⟨(R Z405 u80 80),(R (R Z5148 u14 14) u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1374,Z6570,Z1374,Z1374⟩,⟨Z2230,Z7744,Z2230,Z2230⟩,Z3237⟩,⟨⟨(R u16 Z577 16),(R (R Z5871 u56 56) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1507 29),(R (R Z6799 u44 44) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u16 Z2450 16),Z3527⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1031 84),Z6164,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1834,Z7230,Z1834,Z1834⟩,(R u113 Z2713 113)⟩,⟨⟨(R u39 Z320 39),(R (R Z5058 u14 14) u78 78),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1209,(R (R Z6422 u44 44) u108 108),Z1209,Z1209⟩,⟨(R u39 Z2032 39),Z7596,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3033 124)⟩,⟨⟨Z495,Z5208,Z495,Z495⟩,⟨Z1416,Z6608,Z1416,Z1416⟩,⟨(R u45 Z2312 45),Z7793,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3294⟩,⟨⟨Z724,Z5990,Z724,Z724⟩,⟨(R u29 Z1567 29),(R (R Z6849 u44 44) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2506 113),Z3579⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4734,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1083 93),Z6226,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1869 u108 108),Z7314,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z2782 u120 120)⟩,⟨⟨Z354,(R (R (R (R Z5098 u14 14) u56 56) u78 78) u120 120),Z354,Z354⟩,⟨(R u29 Z1255 29),Z6462,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z7651,Z2083,Z2083⟩,(R u124 Z3100 124)⟩,⟨⟨Z531,(R (R Z5427 u56 56) u120 120),Z531,Z531⟩,⟨Z1451,(R (R Z6648 u44 44) u108 108),Z1451,Z1451⟩,⟨Z2329,(R (R Z7831 u44 44) u108 108),Z2329,Z2329⟩,Z3335⟩,⟨⟨(R u16 Z794 16),Z6037,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u16 Z1623 16),(R (R Z6925 u44 44) u108 108),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u49 Z2531 49),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3737,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z934 u81 81),Z6088,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1751,(R (R Z7020 u44 44) u108 108),Z1751,Z1751⟩,(R u49 Z2589 49)⟩,⟨⟨(R u65 Z221 65),Z4802,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1145,Z6288,Z1145,Z1145⟩,⟨Z1960,Z7503,Z1960,Z1960⟩,(R u113 Z2933 113)⟩,⟨⟨Z385,(R (R Z5132 u14 14) u78 78),Z385,Z385⟩,⟨Z1349,Z6534,Z1349,Z1349⟩,⟨(R Z2185 u108 108),(R (R Z7712 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3183⟩,⟨⟨Z561,(R (R Z5694 u56 56) u120 120),Z561,Z561⟩,⟨(R u93 Z1493 93),Z6726,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2394 45),Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1019 84),Z6136,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7136,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨Z286,Z4862,Z286,Z286⟩,⟨Z1184,Z6388,Z1184,Z1184⟩,⟨(R u39 Z1987 39),(R (R Z7550 u44 44) u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5161 u14 14) u56 56) u78 78) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z6578,Z1389,Z1389⟩,⟨Z2235,(R (R Z7751 u44 44) u108 108),Z2235,Z2235⟩,Z3259⟩,⟨⟨Z599,Z5915,Z599,Z599⟩,⟨(R u93 Z1530 93),(R (R Z6811 u44 44) u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2475,Z3542⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1035 84),Z6184,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1848,(R (R Z7250 u44 44) u108 108),Z1848,Z1848⟩,Z2731⟩,⟨⟨Z331,(R (R Z5066 u14 14) u78 78),Z331,Z331⟩,⟨(R (R Z1226 u20 20) u56 56),Z6434,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u39 Z2039 39),Z7608,(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3051⟩,⟨⟨(R Z506 u78 78),Z5224,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1438 u20 20) u60 60),Z6618,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2316 109),(R (R Z7800 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3302 124)⟩,⟨⟨Z768,Z5998,Z768,Z768⟩,⟨(R u93 Z1581 93),(R (R Z6864 u44 44) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2512 113),Z3589⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4753 u14 14) u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1107,Z6244,Z1107,Z1107⟩,⟨(R u109 Z1905 109),Z7335,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2786 u120 120)⟩,⟨⟨Z359,(R (R Z5104 u14 14) u78 78),Z359,Z359⟩,⟨(R u93 Z1292 93),Z6470,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),(R (R Z7660 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z539,(R (R Z5477 u56 56) u120 120),Z539,Z539⟩,⟨(R u124 Z1455 124),Z6658,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u45 Z2334 45),Z3352⟩,⟨⟨(R u16 Z802 16),Z6050,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨Z1628,Z6961,Z1628,Z1628⟩,(R u113 Z2551 113),Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25235 ok25235)
