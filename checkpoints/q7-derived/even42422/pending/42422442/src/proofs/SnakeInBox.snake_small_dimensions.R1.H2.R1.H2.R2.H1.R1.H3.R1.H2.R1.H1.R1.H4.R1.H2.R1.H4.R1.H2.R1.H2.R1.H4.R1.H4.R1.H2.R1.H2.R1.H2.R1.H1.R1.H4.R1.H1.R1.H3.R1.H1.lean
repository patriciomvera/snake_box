import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s36232 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826975227999) (lf 1099005862830047336) (lf 57349)) (node (lf 31338833174565) (lf 10939072542) (lf 8707655927592038826022) (lf 31338833174565)) (node (lf 141300197744825) (lf 963865983540641822) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321431) (lf 139651399532616) (lf 15101321431) (lf 15101321431))) (node (node (lf 2751668233) (lf 3473695) (lf 8560036922513145774088) (lf 2751668233)) (node (lf 91277957943850287122169870) (lf 1135014320024813612) (lf 8707836088069808390212) (lf 91277957943850287122169870)) (node (lf 15638012103) (lf 11677319208) (lf 15638012103) (lf 15638012103)) (node (lf 7047274535) (lf 1130534357481406472) (lf 7047274535) (lf 7047274535))) (node (node (lf 12147990681) (lf 3424597) (lf 7969876222341210996748) (lf 12147990681)) (node (lf 101716973740197) (lf 16107044899) (lf 101716973740197) (lf 101716973740197)) (node (lf 16175079625) (lf 9298023798844391161900) (lf 16175079625) (lf 16175079625)) (node (lf 139104127393965) (lf 1130522263792844822) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1286299) (lf 3473789) (lf 8560027923010472411158) (lf 1286299)) (node (lf 1007677) (lf 918820090991067164) (lf 1007677) (lf 1007677)) (node (lf 12691792317210438565912) (lf 9298239976024551850036) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577880243) (lf 1062946279485440048) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335431) (lf 70927023841377) (lf 1130538762775740532) (lf 1335431)) (node (lf 57728186064937) (lf 123156241842206) (lf 9445804913718660546598) (lf 57728186064937)) (node (lf 680003) (lf 1144014369366392862) (lf 680003) (lf 680003)) (node (lf 1153045214564942040) (lf 123159530176596) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7453250302387237781643) (lf 3457325) (lf 7969876220142187741192) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 1144014369366499382) (lf 9003056051943247773766) (lf 8781505959783715651726)) (node (lf 1663051) (lf 1080969471201902632) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 828747552983023628) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830433718291) (lf 3375457) (lf 9076861010750892507148) (lf 47830433718291)) (node (lf 65424633258023) (lf 702645106767003672) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262509879364) (lf 9298167914032467279916) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114734831) (lf 1130511269615927332) (lf 17114734831) (lf 17114734831))) (node (node (lf 794655) (lf 107212584501272) (lf 8560181045397803286550) (lf 794655)) (node (lf 2056371) (lf 94568469331996) (lf 2056371) (lf 2056371)) (node (lf 1008925627905540248) (lf 8855401025763917086774) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1135041812513849524) (lf 1044936279022436408) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1122437) (lf 141304224686273) (lf 6493893499862860808200) (lf 1122437)) (node (lf 59926672416781) (lf 109962102112296) (lf 9076689893756261417008) (lf 59926672416781)) (node (lf 8412670172895966150788) (lf 1080980466318344222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 138554572243056) (lf 1892515) (lf 1892515))) (node (node (lf 918828892453707914) (lf 3391803) (lf 8707908112678497615880) (lf 918828892453707914)) (node (lf 4362477613) (lf 1144024264971190339) (lf 9076897090125446414440) (lf 4362477613)) (node (lf 15906480331) (lf 1008922871206674472) (lf 15906480331) (lf 15906480331)) (node (lf 1080992019110461640) (lf 1153006726154289164) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118209782145159) (lf 3195245) (lf 8560081961807954444302) (lf 118209782145159)) (node (lf 105015642742935) (lf 1143997876691779608) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 8265096203806836424750) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129722695729) (lf 792724804284579878) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1368227) (lf 1134990677303123992) (lf 6789194542823244169252) (lf 1368227)) (node (lf 16980123837) (lf 9298077833243826683932) (lf 16980123837) (lf 16980123837)) (node (lf 2056415) (lf 112163071557696) (lf 2056415) (lf 2056415)) (node (lf 140204310323415) (lf 1130533261996294212) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 7969669054559328321544) (lf 4764852231)) (node (lf 130303739076749) (lf 138551552344104) (lf 9002893914660080746552) (lf 130303739076749)) (node (lf 40136939708425) (lf 1144052852273938462) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 1130494775062216712) (lf 7852564517) (lf 7852564517))) (node (node (lf 3288440841) (lf 3162439) (lf 7305586270103599759372) (lf 3288440841)) (node (lf 1466419) (lf 1135023662652096579) (lf 1466419) (lf 1466419)) (node (lf 1630351) (lf 7084333445201925619756) (lf 1630351) (lf 1630351)) (node (lf 68726792233005) (lf 1130531059349127182) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5973155865) (lf 3195253) (lf 9076689875064563744782) (lf 5973155865)) (node (lf 35737953542185) (lf 109961363914776) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571270) (lf 9371765743541136310324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507057856689) (lf 1098969578946330662) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1368103) (lf 918820090991370268) (lf 8560181053094384680996) (lf 1368103)) (node (lf 8523341871) (lf 100059182333982) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 138551351017536) (lf 8389369885) (lf 8389369885)) (node (lf 2056427) (lf 1130538759688732742) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 286727) (lf 115457138711704186097745982) (lf 1153049058358591592) (lf 286727)) (node (lf 26940786663433) (lf 98966985670686) (lf 8560118003799113007142) (lf 26940786663433)) (node (lf 141300197728433) (lf 1135002771930857502) (lf 141300197728433) (lf 141300197728433)) (node (lf 17114587351) (lf 9298113888429124780108) (lf 17114587351) (lf 17114587351))) (node (node (lf 110511187370119) (lf 3227941) (lf 7231916385199915925512) (lf 110511187370119)) (node (lf 131403519221931) (lf 1080959579020197934) (lf 9003056050843736145988) (lf 131403519221931)) (node (lf 128106595147913) (lf 900818886352863272) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798663) (lf 1130538755527983112) (lf 7986798663) (lf 7986798663))) (node (node (lf 14295670937) (lf 3424599) (lf 8560181039900245147660) (lf 14295670937)) (node (lf 103916265447589) (lf 1135039058432458864) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 9371846803936382615596) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368015970476) (lf 1130534358420930582) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 990895282651873420) (lf 3383707) (lf 9076545764274534137878) (lf 990895282651873420)) (node (lf 94905178124558540946620442) (lf 10469228572) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509781) (lf 105565330604086) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727329415253) (lf 1098975076504469552) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1597579) (lf 70927023611969) (lf 5239505895649074839560) (lf 1597579)) (node (lf 3154485291) (lf 1335326) (lf 8560118009296671146032) (lf 3154485291)) (node (lf 1728707) (lf 12885426206) (lf 1728707) (lf 1728707)) (node (lf 827427) (lf 9298239993616737894484) (lf 827427) (lf 827427))) (node (node (lf 3020136461) (lf 3457327) (lf 9445615746041636225032) (lf 3020136461)) (node (lf 26941189365801) (lf 12885450816) (lf 9076897071433748742214) (lf 26941189365801)) (node (lf 1663115) (lf 954873077803057192) (lf 1663115) (lf 1663115)) (node (lf 62129454227529) (lf 891797947766325260) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 47830836371475) (lf 3162467) (lf 7969669057857863204878) (lf 47830836371475)) (node (lf 93696104730989123407855638) (lf 85772107743256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832836821) (lf 139649520484396) (lf 14832836821) (lf 14832836821)) (node (lf 17114718439) (lf 1130522264732368932) (lf 17114718439) (lf 17114718439))) (node (node (lf 532509) (lf 819744752580083736) (lf 9445705825730765193238) (lf 532509)) (node (lf 9224227824150015983770) (lf 7379517370382741323804) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778323) (lf 123157516910646) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 1071957876786708536) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074117765) (lf 1157564759124345024) (lf 8559928836122088685576) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 123151745089571) (lf 8707908134668730171440) (lf 90673421238059478307651596)) (node (lf 12027736542807803314182) (lf 1080981565829988382) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990851) (lf 137997836312584) (lf 1990851) (lf 1990851))) (node (node (lf 3154370575) (lf 3522875) (lf 9445777875628221857800) (lf 3154370575)) (node (lf 62126769446953) (lf 13691543628) (lf 9445804952201567518828) (lf 62126769446953)) (node (lf 15906480325) (lf 1008923970718318632) (lf 15906480325) (lf 15906480325)) (node (lf 1925227) (lf 1130493675953225742) (lf 1925227) (lf 1925227))) (node (node (lf 7896026202252887867526) (lf 3162479) (lf 9076590795872761413646) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 6641602569237720039448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 123156980039726) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577380161132323209264) (lf 882796796832153638) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 29140078370853) (lf 107212852936732) (lf 8560081973902582349860) (lf 29140078370853)) (node (lf 12684992669) (lf 117658213859356) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 8265096213702441074752) (lf 1728667) (lf 1728667)) (node (lf 1144050111280365782) (lf 1130538759554515012) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 6125057697579801018376) (lf 9597689991)) (node (lf 8707709976289488486540) (lf 783720897659125804) (lf 8560262128882793775160) (lf 8707709976289488486540)) (node (lf 57730333745221) (lf 954857684640038952) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 1130504670667014152) (lf 15638241477) (lf 15638241477))) (node (node (lf 1204243) (lf 3293511) (lf 6789140486433576091660) (lf 1204243)) (node (lf 12148170899) (lf 14362001443) (lf 12148170899) (lf 12148170899)) (node (lf 16040681615) (lf 8855220876281263800364) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091627) (lf 1130534357884059662) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14563877015) (lf 3228023) (lf 8781695092272004923406) (lf 14563877015)) (node (lf 11511056563710483300376) (lf 116558433779736) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9076798002144061472918) (lf 8265060178308352278580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248952553) (lf 1153012774474874918) (lf 17248952553) (lf 17248952553))) (node (node (lf 88859811120682653817520134) (lf 963856087936163868) (lf 9445705833427346587684) (lf 88859811120682653817520134)) (node (lf 17114341567) (lf 123151745089566) (lf 17114341567) (lf 17114341567)) (node (lf 15101304989) (lf 9371864833728054919240) (lf 15101304989) (lf 15101304989)) (node (lf 68727329366077) (lf 1130531064315183192) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358887647) (lf 1099008061853302892) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 107215269134366) (lf 7969885243834116915238) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 1080962874132037662) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8657838169) (lf 9298167931624653324364) (lf 8657838169) (lf 8657838169))) (node (node (lf 109960357789828) (lf 3211559) (lf 8707655911099364409352) (lf 109960357789828)) (node (lf 105015240155279) (lf 1008905283517022260) (lf 9445795923012080205892) (lf 105015240155279)) (node (lf 128107668906181) (lf 900819985864507432) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 1130485979237498892) (lf 16577798375) (lf 16577798375))) (node (node (lf 810733705035399300) (lf 3293529) (lf 9002983962463372509196) (lf 810733705035399300)) (node (lf 16443187381) (lf 16912769148) (lf 16443187381) (lf 16443187381)) (node (lf 14430134419) (lf 8265096202707324796972) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574827) (lf 1153059503383511062) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2080612377) (lf 3506559) (lf 9002803823975835500566) (lf 2080612377)) (node (lf 1548443) (lf 918820090991149084) (lf 1548443) (lf 1548443)) (node (lf 123709622509721) (lf 109963377180726) (lf 123709622509721) (lf 123709622509721)) (node (lf 13724936101522781667380) (lf 1153018272033013808) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 1089541) (lf 70926084087873) (lf 7305541231908302716936) (lf 1089541)) (node (lf 15772000427) (lf 138546787147806) (lf 7305793455477668479024) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 13422362654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 131955757547606) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 3391797) (lf 9002902895471056437256) (lf 95118293049483)) (node (lf 3288719401) (lf 954873085252239432) (lf 9445777919608686968920) (lf 3288719401)) (node (lf 59928551710733) (lf 13422362664) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282160193960349040680) (lf 1044920335097200652) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 84023517546408279848181778) (lf 3342691) (lf 6789140487533087719438) (lf 84023517546408279848181778)) (node (lf 105015777091751) (lf 819738698689265688) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804037) (lf 7896026214343152943150) (lf 14832804037) (lf 14832804037)) (node (lf 1974385) (lf 1130533259848810532) (lf 1974385) (lf 1974385))) (node (node (lf 794649) (lf 918817891968114712) (lf 9076861016248450646038) (lf 794649)) (node (lf 4094074925) (lf 105563585773596) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608356753915930) (lf 138550679928886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975031351) (lf 1153059505665212472) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221798021) (lf 1157563658807279808) (lf 9076437670186895654920) (lf 13221798021)) (node (lf 130304007577771) (lf 131948912074792) (lf 8781713125362212110384) (lf 130304007577771)) (node (lf 118210990497927) (lf 1080987063388209182) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 1130480481410842632) (lf 7315726437) (lf 7315726437))) (node (node (lf 95667109314694) (lf 3522881) (lf 9003083039456151584776) (lf 95667109314694)) (node (lf 106114751783085) (lf 1135019269370642508) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306960629957) (lf 1135030259721961512) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 1130500273023090702) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910025) (lf 3309935) (lf 7305793436785970806798) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 6641611576436974796824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 138550143057966) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194349) (lf 972868789379727398) (lf 16175194349) (lf 16175194349))) (node (node (lf 88255274414894044026257412) (lf 774704902311346204) (lf 9076590807967389319204) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 9371954881531346681884) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 117660629778496) (lf 6510321749) (lf 6510321749)) (node (lf 1144050110474928310) (lf 972886381565771846) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 10134610055) (lf 3490065) (lf 8560027915313891016712) (lf 10134610055)) (node (lf 26941189316623) (lf 918828892922937388) (lf 9076861034940148318264) (lf 26941189316623)) (node (lf 12101532535098123534404) (lf 11543085096) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906676901) (lf 1130512367248523272) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161207443) (lf 3375437) (lf 8707655913298387664908) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 1144031961552699459) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843405) (lf 8855247897879028072492) (lf 1843405) (lf 1843405)) (node (lf 130307900154029) (lf 1153059502846640142) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12416393353) (lf 3342711) (lf 9003074035555431710734) (lf 12416393353)) (node (lf 106115288703129) (lf 9298167903037351002136) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603593) (lf 8265096207105371308084) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445818464107210014896) (lf 882802294390292528) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 127005338427527) (lf 1080949679992627228) (lf 9003074047650059616292) (lf 127005338427527)) (node (lf 1144019871287656622) (lf 918828887084204062) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16980353229) (lf 8855401035659521736776) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 1130537661385048152) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335429) (lf 9445881521099197104318) (lf 1153059509154873452) (lf 1335429)) (node (lf 31338833158153) (lf 116561319460894) (lf 9003056034351061729318) (lf 31338833158153)) (node (lf 1597507) (lf 1008906378532012062) (lf 1597507) (lf 1597507)) (node (lf 15101305049) (lf 9372081008709192351820) (lf 15101305049) (lf 15101305049))) (node (node (lf 9597722763) (lf 3326247) (lf 7969822176946659196936) (lf 9597722763)) (node (lf 131403384938639) (lf 900819991971561526) (lf 9002983994349209714758) (lf 131403384938639)) (node (lf 14564270217) (lf 12214255656) (lf 14564270217) (lf 14564270217)) (node (lf 16040911047) (lf 747682759690207244) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087519223940) (lf 3440987) (lf 9003056020057410568204) (lf 954862087519223940)) (node (lf 1499191) (lf 17046683715) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 8265105209906579554348) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735787) (lf 1130500274499485732) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 253977) (lf 734172511369134104) (lf 7305793441184017317910) (lf 253977)) (node (lf 1564827) (lf 6420241642551826022428) (lf 1564827) (lf 1564827)) (node (lf 119311307448473) (lf 112162400469046) (lf 119311307448473) (lf 119311307448473)) (node (lf 139104664576181) (lf 891813891691561016) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483134469) (lf 141304358904033) (lf 8781280757807751200776) (lf 2483134469)) (node (lf 1417261) (lf 95668450738216) (lf 9002893910262034235440) (lf 1417261)) (node (lf 8412670172896167502018) (lf 1080976068271767582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 9298240000213807661152) (lf 1876131) (lf 1876131))) (node (node (lf 112711552966797) (lf 3178809) (lf 8707836055084459556872) (lf 112711552966797)) (node (lf 7583703087) (lf 13423108168) (lf 9445795942803289505896) (lf 7583703087)) (node (lf 12249124496039062568972) (lf 1008918473160097832) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13282160193960214593576) (lf 1071941932861472780) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 118207768879251) (lf 3260777) (lf 9445480641351349747726) (lf 118207768879251)) (node (lf 135802102669479) (lf 1008889885857398808) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 8855301942174068244526) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926084202601) (lf 1107975678689460260) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 319523) (lf 1008913529116033048) (lf 8560036937906308562980) (lf 319523)) (node (lf 8389107741) (lf 7822338307344378200092) (lf 8389107741) (lf 8389107741)) (node (lf 2056413) (lf 109964048269376) (lf 2056413) (lf 2056413)) (node (lf 13798732086115580952630) (lf 1130522266879852612) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 2617319431) (lf 3293443) (lf 6493929528659879837704) (lf 2617319431)) (node (lf 130304007577765) (lf 548904) (lf 9445804919216218685488) (lf 130304007577765)) (node (lf 8486466154191170060422) (lf 16107044894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852630117) (lf 1130485978969063432) (lf 7852630117) (lf 7852630117))) (node (node (lf 122889) (lf 3227973) (lf 7305550241306580729868) (lf 122889)) (node (lf 131953275027628) (lf 1008922877850550356) (lf 131953275027628) (lf 131953275027628)) (node (lf 1958091) (lf 1144046255204073512) (lf 1958091) (lf 1958091)) (node (lf 68726792478765) (lf 1130511268139532302) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 48929945346057) (lf 3457393) (lf 9002893891570336563214) (lf 48929945346057)) (node (lf 31339772813337) (lf 98966247473176) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 7896026217641687826484) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248952559) (lf 1062940781927301158) (lf 17248952559) (lf 17248952559))) (node (node (lf 1026919682631049378) (lf 878307490923020316) (lf 9002839860469435924516) (lf 1026919682631049378)) (node (lf 4228309039) (lf 138548935098396) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 9371954901322555981888) (lf 8389369941) (lf 8389369941)) (node (lf 1040507) (lf 1062958374113345606) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13355901063) (lf 3326231) (lf 6494001586253917896712) (lf 13355901063)) (node (lf 61026049777679) (lf 1080958479508570156) (lf 8560181070686570725444) (lf 61026049777679)) (node (lf 119310502125765) (lf 900815587817930792) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892455) (lf 1130531058946473992) (lf 1892455) (lf 1892455))) (node (node (lf 14295441555) (lf 3490125) (lf 7969822179145682452492) (lf 14295441555)) (node (lf 11363464596172608782372) (lf 15033172035) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1974497) (lf 100067101294636) (lf 1974497) (lf 1974497)) (node (lf 132507057627309) (lf 1130500273559961622) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 972878684850667656) (lf 3375485) (lf 6125057705276382412822) (lf 972878684850667656)) (node (lf 105565532881048) (lf 139648178307096) (lf 105565532881048) (lf 105565532881048)) (node (lf 53332287332425) (lf 8855446060660679245876) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577896691) (lf 972874286937866288) (lf 16577896691) (lf 16577896691))) (node (node (lf 1035923583015338118) (lf 1134992876326379548) (lf 9445831934216913190948) (lf 1035923583015338118)) (node (lf 70922862534705) (lf 11543085086) (lf 70922862534705) (lf 70922862534705)) (node (lf 8523620447) (lf 131954818023496) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513899808129212) (lf 1062977065811017832) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 155653) (lf 69826975227967) (lf 1130537662458789992) (lf 155653)) (node (lf 22542605918217) (lf 13086556190) (lf 9002803832771928522790) (lf 22542605918217)) (node (lf 141300197744817) (lf 1008901980485435422) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843423) (lf 8265096220299510841420) (lf 1843423) (lf 1843423))) (node (node (lf 4899151881) (lf 3490079) (lf 8707610875103090622472) (lf 4899151881)) (node (lf 91277957943850287122137102) (lf 819750794189783086) (lf 9002983993249698086980) (lf 91277957943850287122137102)) (node (lf 13490512009) (lf 1135002771930857512) (lf 13490512009) (lf 13490512009)) (node (lf 7986864231) (lf 1098963530357309448) (lf 7986864231) (lf 7986864231))) (node (node (lf 14295474329) (lf 3473749) (lf 8560172032700990390284) (lf 14295474329)) (node (lf 12416622771) (lf 16107462768) (lf 12416622771) (lf 12416622771)) (node (lf 131956429390024) (lf 7527172396562072010796) (lf 131956429390024) (lf 131956429390024)) (node (lf 9298240007368016167116) (lf 1130531059885998102) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269907) (lf 3506557) (lf 9076536757075279380502) (lf 1269907)) (node (lf 516147) (lf 963856087935860764) (lf 516147) (lf 516147)) (node (lf 12691760790363645214744) (lf 138550545711156) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16309182643) (lf 1130533260654116912) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1597575) (lf 70927023841345) (lf 1153055655428358260) (lf 1597575)) (node (lf 57727649128457) (lf 123158389325854) (lf 7231952435987167510576) (lf 57727649128457)) (node (lf 1614019) (lf 900825483422728222) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 9298167936022699835476) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3506477) (lf 8560172030501967134728) (lf 1155085)) (node (lf 8781505959783715618958) (lf 1008911880586788928) (lf 9076843028238220197958) (lf 8781505959783715618958)) (node (lf 1679563) (lf 12885426216) (lf 1679563) (lf 1679563)) (node (lf 9076870068535266164902) (lf 1130504670935449612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 30238650343447) (lf 3408225) (lf 9076897039547911536652) (lf 30238650343447)) (node (lf 65424633159703) (lf 6346382606463792283672) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 9371954890327439704108) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203907735727) (lf 891802896575283236) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6510092319) (lf 89620398538776) (lf 9002902903167637831702) (lf 6510092319)) (node (lf 1400987) (lf 8264925057125391384604) (lf 1400987) (lf 1400987)) (node (lf 1008925627771322520) (lf 117659958689846) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1103514964915290292) (lf 1130531062167699512) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074084997) (lf 141304224555201) (lf 7231763262812585050120) (lf 11074084997)) (node (lf 59926403915789) (lf 109964249595944) (lf 8560262124484747264048) (lf 59926403915789)) (node (lf 1630279) (lf 14227767326) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 139654083887216) (lf 1990891) (lf 1990891))) (node (node (lf 918828892453707908) (lf 3440955) (lf 8781695088973470040072) (lf 918828892453707908)) (node (lf 62126769446957) (lf 1144024269602144328) (lf 9445831971600308535400) (lf 62126769446957)) (node (lf 13758980237) (lf 1080980466318344232) (lf 13758980237) (lf 13758980237)) (node (lf 128108541542600) (lf 1153059502712422412) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 819738705199775878) (lf 3244397) (lf 8707655914397899292686) (lf 819738705199775878)) (node (lf 135802505322663) (lf 900803493189976088) (lf 135802505322663) (lf 135802505322663)) (node (lf 103366625961301253300994070) (lf 116559910174766) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70926084186161) (lf 1130500274633703462) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1400995) (lf 1143997876692082712) (lf 7231916400593078714404) (lf 1400995)) (node (lf 12685058221) (lf 8265096193911231774748) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 9298077853035035983936) (lf 1826971) (lf 1826971)) (node (lf 140204310323383) (lf 1071964473856475204) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2617434119) (lf 3178761) (lf 8559964864919107715080) (lf 2617434119)) (node (lf 6936768500368374268044) (lf 139646432772131) (lf 7969885253729721565240) (lf 6936768500368374268044)) (node (lf 57730333745223) (lf 783720896249823272) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 792718755695558664) (lf 6778560549) (lf 6778560549))) (node (node (lf 401421) (lf 3211591) (lf 7969669056758351577100) (lf 401421)) (node (lf 3691421747) (lf 1144030862041055299) (lf 3691421747) (lf 3691421747)) (node (lf 1958111) (lf 7527055302971760164908) (lf 1958111) (lf 1958111)) (node (lf 110016824881924623630630988) (lf 1062934733740933134) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 48932092846089) (lf 3277173) (lf 8560262105793049591822) (lf 48932092846089)) (node (lf 31339638497305) (lf 8265060162915189489688) (lf 31339638497305) (lf 31339638497305)) (node (lf 8191327264458147414166) (lf 8265006135112823734324) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248952557) (lf 1130537658029604902) (lf 17248952557) (lf 17248952557))) (node (node (lf 30239724216359) (lf 918841536836894748) (lf 9076689887159191650340) (lf 30239724216359)) (node (lf 8523341855) (lf 105557411561502) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 139650862661696) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 1153030366660919366) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548871) (lf 115457101795695841518534718) (lf 1153059508886437992) (lf 548871)) (node (lf 57727649128487) (lf 100066497314846) (lf 8707691956389057855526) (lf 57727649128487)) (node (lf 141300197695665) (lf 864790088797028382) (lf 141300197695665) (lf 141300197695665)) (node (lf 2089183) (lf 117661435084876) (lf 2089183) (lf 2089183))) (node (node (lf 110511187370117) (lf 3260709) (lf 7305703361494888349704) (lf 110511187370117)) (node (lf 105015240155303) (lf 11678277678) (lf 9076843027138708570180) (lf 105015240155303)) (node (lf 14564270277) (lf 1008905279020367912) (lf 14564270277) (lf 14564270277)) (node (lf 7986798631) (lf 1153006725885853704) (lf 7986798631) (lf 7986798631))) (node (node (lf 14295474309) (lf 3178841) (lf 8707754992490189996044) (lf 14295474309)) (node (lf 12685090997) (lf 1135039060579942512) (lf 12685090997) (lf 12685090997)) (node (lf 16309199059) (lf 7822338316140471222316) (lf 16309199059) (lf 16309199059)) (node (lf 9298226494919463764140) (lf 1130537656955863062) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080563215) (lf 3408255) (lf 6789194535126662774806) (lf 2080563215)) (node (lf 1564861) (lf 1134992876326076444) (lf 1564861) (lf 1564861)) (node (lf 119311441764553) (lf 9371810780636921724982) (lf 119311441764553) (lf 119311441764553)) (node (lf 68727329169461) (lf 1130537658700693552) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1335443) (lf 70926889525345) (lf 5534653800828964536328) (lf 1335443)) (node (lf 3154468875) (lf 548894) (lf 9002839867066505691184) (lf 3154468875)) (node (lf 1613893) (lf 1135012667535654942) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 139652204838996) (lf 942183) (lf 942183))) (node (node (lf 5167620109) (lf 3178801) (lf 7969885227341442498568) (lf 5167620109)) (node (lf 3288719405) (lf 13087801408) (lf 8707908156658962727000) (lf 3288719405)) (node (lf 1679437) (lf 963880277192015912) (lf 1679437) (lf 1679437)) (node (lf 57731139051561) (lf 1130512367516958732) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 47830836371463) (lf 3195235) (lf 9076473702282449567758) (lf 47830836371463)) (node (lf 93696104730988573316399126) (lf 83565568311320) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771141) (lf 9372080991117006307372) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040911023) (lf 1044925283906158628) (lf 16040911023) (lf 16040911023))) (node (node (lf 794653) (lf 864780748853870616) (lf 9003056025554968707094) (lf 794653)) (node (lf 4362575925) (lf 8264961085922410414108) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 9298167919530025418806) (lf 778315) (lf 778315)) (node (lf 69826975260759) (lf 1130534360702631992) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 13221601413) (lf 1157564759124213952) (lf 8707502788712033533960) (lf 13221601413)) (node (lf 90673421238059478307602444) (lf 123156241842216) (lf 8781695110963702595632) (lf 90673421238059478307602444)) (node (lf 98531217821732469624815622) (lf 14362001438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 85221278965768) (lf 1990819) (lf 1990819))) (node (node (lf 9961448981879698046982) (lf 3350935) (lf 8781713103371979554824) (lf 9961448981879698046982)) (node (lf 7583703081) (lf 13690830915) (lf 9076897092324469669996) (lf 7583703081)) (node (lf 13758931085) (lf 14362001448) (lf 13758931085) (lf 13758931085)) (node (lf 7449976939) (lf 747682759824424974) (lf 7449976939) (lf 7449976939))) (node (node (lf 963870386017198214) (lf 3211631) (lf 7305739393590442262542) (lf 963870386017198214)) (node (lf 9076653869361651925142) (lf 8264916047727113371672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 9298167915131978907694) (lf 135804250415315) (lf 135804250415315)) (node (lf 13577380161132188991536) (lf 1130511269750145062) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 88255274414894044227608610) (lf 89620666974236) (lf 8707655926492527198244) (lf 88255274414894044227608610)) (node (lf 16980091053) (lf 8855446047466539712540) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 116561118134336) (lf 2056395) (lf 2056395)) (node (lf 1144050111280365750) (lf 1153029267149291588) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 10134560903) (lf 3326217) (lf 6493992579054663139336) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 878297596391964716) (lf 9002983986652628320312) (lf 8707709974640019669132)) (node (lf 48933166948361) (lf 963864884028997672) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 882790748243132424) (lf 15638241445) (lf 15638241445))) (node (node (lf 1237139) (lf 3342663) (lf 6494001588452941152268) (lf 1237139)) (node (lf 16308936883) (lf 14362632278) (lf 16308936883) (lf 16308936883)) (node (lf 16040648847) (lf 95669054717996) (lf 16040648847) (lf 16040648847)) (node (lf 132507057873069) (lf 1130537656418992142) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 101715094462601) (lf 3252619) (lf 9003056021156922195982) (lf 101715094462601)) (node (lf 106115288719541) (lf 117657945423896) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 8855355988668131672116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419314353) (lf 1153059504457252902) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 88859811120685952352403462) (lf 1008895937198424092) (lf 8707908128071660404772) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 131948911853598) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 8855392028460266979400) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658419772) (lf 1062968269717995608) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1106053) (lf 9445881521099734106334) (lf 1130537662727225452) (lf 1106053)) (node (lf 31339370061861) (lf 109962102112286) (lf 8560181054193896308774) (lf 31339370061861)) (node (lf 1153027620231151792) (lf 12080021534) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 12987084341976450695256) (lf 131955086458956) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 900803497552822404) (lf 3227943) (lf 9002803816279254106120) (lf 900803497552822404)) (node (lf 131403519221903) (lf 1080962874132160564) (lf 9445831951809099235396) (lf 131403519221903)) (node (lf 119310502109321) (lf 963870381587218472) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 738675560435449868) (lf 15638257863) (lf 15638257863))) (node (node (lf 954848893111255172) (lf 3342681) (lf 9076770938758344933388) (lf 954848893111255172)) (node (lf 12685058213) (lf 16912449603) (lf 12685058213) (lf 12685058213)) (node (lf 8929188018558074372242) (lf 8855392013067104190508) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574767) (lf 747687708499165220) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 253981) (lf 3539327) (lf 9076590800270807924758) (lf 253981)) (node (lf 2056381) (lf 963856087935942684) (lf 2056381) (lf 2056381)) (node (lf 119311441666201) (lf 9298059833138968330294) (lf 119311441666201) (lf 119311441666201)) (node (lf 13724904574675183108148) (lf 1153059505128341552) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 872488965) (lf 141304359002353) (lf 7969624018563054534664) (lf 872488965)) (node (lf 11745452171) (lf 138551552344094) (lf 7969876242132420296752) (lf 11745452171)) (node (lf 97926681115941660810297348) (lf 954875276826345502) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 138552827412566) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093899) (lf 3424565) (lf 9076689871766028861448) (lf 112710479093899)) (node (lf 62125695688745) (lf 963880277192015939) (lf 9076861052532334362712) (lf 62125695688745)) (node (lf 59928551661581) (lf 1135017065582231592) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807456308923179341512744) (lf 1130531059214909452) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 84023517546404981246148614) (lf 3178857) (lf 9002749776382260445198) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 864774695634059288) (lf 105015777091735) (lf 105015777091735)) (node (lf 16443416773) (lf 8264961095818015064110) (lf 16443416773) (lf 16443416773)) (node (lf 62129856946281) (lf 1071946881670430756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6510092313) (lf 954846689523949592) (lf 6494001601647080685604) (lf 6510092313)) (node (lf 8389107765) (lf 9371810766343270563868) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 139650191573046) (lf 1827037) (lf 1827037)) (node (lf 13798732086116386390102) (lf 891820488761327684) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1105927) (lf 3187075) (lf 9445372551661757775880) (lf 1105927)) (node (lf 130303739125901) (lf 131954482479144) (lf 9003074054247129382960) (lf 130303739125901)) (node (lf 15503909063) (lf 15033171998) (lf 15503909063) (lf 15503909063)) (node (lf 7852597349) (lf 698136016694919176) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739465) (lf 3547567) (lf 9445804897225986129928) (lf 1006739465)) (node (lf 132503030849709) (lf 1144026463994478659) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886822541) (lf 1144037459110920232) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 828747553117241358) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3825410071) (lf 3342703) (lf 7969876223440722624526) (lf 3825410071)) (node (lf 1515577) (lf 8264925054926368129048) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 139649654702126) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419363561) (lf 1130522264866586662) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 125906229502117) (lf 878296495806578716) (lf 9445525689442251440164) (lf 125906229502117)) (node (lf 4362592303) (lf 131951865233436) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 8855446067257749012544) (lf 6510321741) (lf 6510321741)) (node (lf 9372058511608756486326) (lf 1130522267014070342) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11208351879) (lf 3522833) (lf 8707601867903835865096) (lf 11208351879)) (node (lf 61026184060967) (lf 918841537910636588) (lf 9445795916415010439224) (lf 61026184060967)) (node (lf 12101460469257547055112) (lf 1135001672419213352) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16443547845) (lf 972862740790706184) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161436819) (lf 3391821) (lf 9002803818478277361676) (lf 14161436819)) (node (lf 1482805) (lf 1080987066810892384) (lf 1482805) (lf 1482805)) (node (lf 1974477) (lf 98967589650476) (lf 1974477) (lf 1974477)) (node (lf 132507057823917) (lf 1130493676490096662) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14563877001) (lf 3449251) (lf 9076861011850404134926) (lf 14563877001)) (node (lf 105565532897460) (lf 9371954879332323426328) (lf 105565532897460) (lf 105565532897460)) (node (lf 48934106603545) (lf 116560312827956) (lf 48934106603545) (lf 48934106603545)) (node (lf 1990771) (lf 1130511270421233712) (lf 1990771) (lf 1990771))) (node (node (lf 127005875298439) (lf 10940022812) (lf 9076861023945032040484) (lf 127005875298439)) (node (lf 1581121) (lf 963864884028997662) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 117661166649416) (lf 14832738461) (lf 14832738461)) (node (lf 141304224719085) (lf 1130538760896692312) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1597573) (lf 9408965512754617893054) (lf 1130537662861443182) (lf 1597573)) (node (lf 57728185999397) (lf 117658683621406) (lf 9445777892120896274470) (lf 57728185999397)) (node (lf 565315) (lf 1080963973643681822) (lf 565315) (lf 565315)) (node (lf 141302345474265) (lf 117661971955796) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 11476770955) (lf 3375405) (lf 8560117987306438590472) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 12215148598) (lf 9076770970644182138950) (lf 7010555477762724118670)) (node (lf 15638012041) (lf 900825483422728232) (lf 15638012041) (lf 15638012041)) (node (lf 16040911015) (lf 1130494775330652172) (lf 16040911015) (lf 16040911015))) (node (node (lf 954862087519273092) (lf 3473755) (lf 9076842996352382992396) (lf 954862087519273092)) (node (lf 31339772698647) (lf 17047249022) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632900) (lf 117659287601196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194347) (lf 828752501791981604) (lf 16175194347) (lf 16175194347))) (node (node (lf 4362330137) (lf 702645109250031640) (lf 8707745990788493377558) (lf 4362330137)) (node (lf 2056383) (lf 7527046286976412385308) (lf 2056383) (lf 2056383)) (node (lf 123709622395033) (lf 8265096208204882935862) (lf 123709622395033) (lf 123709622395033)) (node (lf 139104664461493) (lf 1130512370469748792) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630618117) (lf 141304358904001) (lf 9002641686692668473352) (lf 4630618117)) (node (lf 24741897609229) (lf 107214061027368) (lf 7969885249331675054128) (lf 24741897609229)) (node (lf 7822338331541218279556) (lf 13690830878) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 138553498501216) (lf 1925351) (lf 1925351))) (node (node (lf 774704907278172292) (lf 3211577) (lf 9002983960264349253640) (lf 774704907278172292)) (node (lf 35737416605737) (lf 13422362691) (lf 9003083092232709718120) (lf 35737416605737)) (node (lf 12249124504285601153036) (lf 13690830888) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132506789404873) (lf 1130534357749841932) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 100615582834823) (lf 3309929) (lf 6789194530728616263694) (lf 100615582834823)) (node (lf 135802102669463) (lf 1080947480969068568) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 105564793733166) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913457) (lf 1130538757407031332) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 352291) (lf 10939990040) (lf 8707610890496253411364) (lf 352291)) (node (lf 12953559221) (lf 8265060165114212745244) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 9298059838636526469184) (lf 1810587) (lf 1810587)) (node (lf 140204310421719) (lf 1044942876092203076) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 6789077433839769534472) (lf 4764803079)) (node (lf 103915728511117) (lf 1597480) (lf 9076897059339120836656) (lf 103915728511117)) (node (lf 1646665) (lf 1135039055815114782) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 738675560167014408) (lf 7315693637) (lf 7315693637))) (node (node (lf 3288457225) (lf 3260741) (lf 7969633027961332547596) (lf 3288457225)) (node (lf 1080969475564880044) (lf 14228414548) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1663119) (lf 16912449576) (lf 1663119) (lf 1663119)) (node (lf 68727060930637) (lf 1130512367651176462) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 48932092846103) (lf 3482023) (lf 7969885230639977381902) (lf 48932092846103)) (node (lf 35737953558569) (lf 8264961083723387158552) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 8264961099116549947444) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175194289) (lf 1130533259983028262) (lf 16175194289) (lf 16175194289))) (node (node (lf 1026915284114751620) (lf 900809546141335580) (lf 9445561718239270469668) (lf 1026915284114751620)) (node (lf 4228309023) (lf 139648446742556) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 131954281152576) (lf 6241820701) (lf 6241820701)) (node (lf 2072827) (lf 1130533262130511942) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 6789149491433807593480) (lf 13356032135)) (node (lf 91276186993368266130636814) (lf 1080971124496269356) (lf 8707755023276515573828) (lf 91276186993368266130636814)) (node (lf 128106595147973) (lf 963865983540641832) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 1062934733338279944) (lf 7449944167) (lf 7449944167))) (node (node (lf 14295474323) (lf 3539277) (lf 9002839847275296391180) (lf 14295474323)) (node (lf 11363716799950966136882) (lf 15033983072) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101173961) (lf 8265006130714777223212) (lf 15101173961) (lf 15101173961)) (node (lf 139104127590605) (lf 1130504671606538262) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269787) (lf 3391869) (lf 6493992586751244533782) (lf 1269787)) (node (lf 516157) (lf 85764591566876) (lf 516157) (lf 516157)) (node (lf 53332287234073) (lf 123157382692916) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443662547) (lf 1130522265537675312) (lf 16443662547) (lf 16443662547))) (node (node (lf 1035927981061849222) (lf 1135014318951071772) (lf 6789194543922755797030) (lf 1035927981061849222)) (node (lf 8657575993) (lf 1135001672419213342) (lf 8657575993) (lf 8657575993)) (node (lf 8523604055) (lf 9298239987019668127816) (lf 8523604055) (lf 8523604055)) (node (lf 9335178535360133824700) (lf 1130533264412213352) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 286725) (lf 115457138711704186634747966) (lf 1108013062084804712) (lf 286725)) (node (lf 57727112241189) (lf 94568939094046) (lf 9076590809066900946982) (lf 57727112241189)) (node (lf 106115557171377) (lf 1080959575597105182) (lf 106115557171377) (lf 106115557171377)) (node (lf 17114603743) (lf 8855392030659290234956) (lf 17114603743) (lf 17114603743))) (node (node (lf 4899282953) (lf 3178789) (lf 9002758780282980319240) (lf 4899282953)) (node (lf 97318524510375) (lf 864786796906020910) (lf 9445705851019532632132) (lf 97318524510375)) (node (lf 128107668906183) (lf 1144009971319816232) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927751) (lf 1130537656016338952) (lf 7449927751) (lf 7449927751))) (node (node (lf 12147957893) (lf 3359063) (lf 8707745985290935238668) (lf 12147957893)) (node (lf 12148170917) (lf 16107044931) (lf 12148170917) (lf 12148170917)) (node (lf 1728595) (lf 7822320301741961707564) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 1062934734277804054) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1269899) (lf 3539325) (lf 6494001593950499291158) (lf 1269899)) (node (lf 516139) (lf 1008892084880654364) (lf 516139) (lf 516139)) (node (lf 12691792317210438467608) (lf 139650057355316) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9224480056519836713138) (lf 1071953478740197424) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1204363) (lf 70927023743073) (lf 1153059509691744372) (lf 1204363)) (node (lf 57728185999369) (lf 131952334995486) (lf 7305739412282139934768) (lf 57728185999369)) (node (lf 1630403) (lf 954868679756480542) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 9371954912317672259668) (lf 942181) (lf 942181))) (node (node (lf 3020005387) (lf 3522861) (lf 8707745983091911983112) (lf 3020005387)) (node (lf 8781505959233624260750) (lf 1008913531800387648) (lf 9445777909713082318918) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 1135012667535654952) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 882790748511567884) (lf 1908841) (lf 1908841))) (node (node (lf 47830836387863) (lf 3490145) (lf 6493929531958414721038) (lf 47830836387863)) (node (lf 93694038668630720082395158) (lf 7084252369413516525592) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368595) (lf 131952938975276) (lf 14564368595) (lf 14564368595)) (node (lf 16175194287) (lf 1130512369127571492) (lf 16175194287) (lf 16175194287))) (node (node (lf 237593) (lf 107212584583192) (lf 9445624760937472376854) (lf 237593)) (node (lf 2056363) (lf 8264952078723155656732) (lf 2056363) (lf 2056363)) (node (lf 778333) (lf 9371909859828724056118) (lf 778333) (lf 778333)) (node (lf 9298262528114529304756) (lf 1062950677531951160) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221568645) (lf 141303419248833) (lf 7305550239107557474312) (lf 13221568645)) (node (lf 90671650296583557193433100) (lf 112163272884264) (lf 9002983982254581809200) (lf 90671650296583557193433100)) (node (lf 12027736550504451858498) (lf 1135023662652096542) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925315) (lf 9372081028500401651824) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 3473723) (lf 9003056017858387312648) (lf 1171471)) (node (lf 7583703085) (lf 1080976071694614604) (lf 9445840978799563292776) (lf 7583703085)) (node (lf 130305886871749) (lf 14227767336) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957033582792) (lf 1130485979371716622) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 963853893275631750) (lf 3260781) (lf 8781442890692871716878) (lf 963853893275631750)) (node (lf 135801968320663) (lf 1008889885857480728) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 117659421818926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926084153393) (lf 828753601303609382) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1466531) (lf 89620666892316) (lf 7305703376888051138596) (lf 1466531)) (node (lf 12685058205) (lf 116558702215196) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 9371864829330008408128) (lf 1728715) (lf 1728715)) (node (lf 140204310192311) (lf 1130534361507938372) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4764917767) (lf 3211529) (lf 8707538817509052563464) (lf 4764917767)) (node (lf 8707709976289488486564) (lf 139648916504616) (lf 8560181064089500958776) (lf 8707709976289488486564)) (node (lf 48933166964745) (lf 864785690750451752) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 1130500272620437512) (lf 15906709733) (lf 15906709733))) (node (node (lf 401417) (lf 3227975) (lf 9076473701182937939980) (lf 401417)) (node (lf 7717953587) (lf 1080981565829988419) (lf 7717953587) (lf 7717953587)) (node (lf 1826959) (lf 7895990184446622285868) (lf 1826959) (lf 1826959)) (node (lf 110016824881924623630630956) (lf 1130533258372415502) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10268893321) (lf 3162487) (lf 9076770939857856561166) (lf 10268893321)) (node (lf 11511025036863824265240) (lf 112160387203096) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798002144061571222) (lf 105565196386356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419347121) (lf 1107976778201088038) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88859811120685952419553314) (lf 954848888547205148) (lf 8560262117887677497380) (lf 88859811120685952419553314)) (node (lf 12953575607) (lf 109955994943518) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 7822338331533634011208) (lf 15101305037) (lf 15101305037)) (node (lf 70926889558125) (lf 1153059506604736582) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 155659) (lf 141304358953199) (lf 1071986464089030764) (lf 155659)) (node (lf 31338833174537) (lf 100060054863902) (lf 9445561719338782097446) (lf 31338833174537)) (node (lf 869299194305118384) (lf 963869282075574302) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843297) (lf 8855446073854818779212) (lf 1843297) (lf 1843297))) (node (node (lf 83572078723204) (lf 3309861) (lf 7969786148149640167432) (lf 83572078723204)) (node (lf 97318524477583) (lf 1135002774548742190) (lf 9445777908613570691140) (lf 97318524477583)) (node (lf 15638012101) (lf 12080021544) (lf 15638012101) (lf 15638012101)) (node (lf 6912794663) (lf 1153059502443986952) (lf 6912794663) (lf 6912794663))) (node (node (lf 14295670941) (lf 3211609) (lf 9076689873965052117004) (lf 14295670941)) (node (lf 12416622757) (lf 1144046255204073539) (lf 12416622757) (lf 12416622757)) (node (lf 14295916691) (lf 8265060173910305767468) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007367613317292) (lf 1130538756467507222) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6375596047) (lf 3441023) (lf 7305703369191469744150) (lf 6375596047)) (node (lf 1548467) (lf 774704900767809564) (lf 1548467) (lf 1548467)) (node (lf 119311441764505) (lf 7822320307239519846454) (lf 119311441764505) (lf 119311441764505)) (node (lf 13724936101522781798484) (lf 1107982275759226928) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1597587) (lf 70926889525313) (lf 6051162634893771505672) (lf 1597587)) (node (lf 11745468587) (lf 1597470) (lf 9076626843361478115376) (lf 11745468587)) (node (lf 46734412161093) (lf 1144019866924613662) (lf 46734412161093) (lf 46734412161093)) (node (lf 942147) (lf 9372081013107238862932) (lf 942147) (lf 942147))) (node (node (lf 5167751181) (lf 3244337) (lf 8560181037701221892104) (lf 5167751181)) (node (lf 62125695688749) (lf 918844280247222339) (lf 9003056061838852423768) (lf 62125695688749)) (node (lf 59928551710789) (lf 1008916274136809512) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129453998121) (lf 972862741059141644) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 47832447049751) (lf 3228003) (lf 6125057700878335901710) (lf 47832447049751)) (node (lf 101717107957927) (lf 774702701744472088) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368581) (lf 8264952088618760306734) (lf 14564368581) (lf 14564368581)) (node (lf 17114718383) (lf 1130531060825522212) (lf 17114718383) (lf 17114718383))) (node (node (lf 6510092317) (lf 900809545872900120) (lf 9076843001849941131286) (lf 6510092317)) (node (lf 4362575917) (lf 100066027552796) (lf 4362575917) (lf 4362575917)) (node (lf 778267) (lf 9371954895824997842998) (lf 778267) (lf 778267)) (node (lf 69826975260727) (lf 1130537659237564472) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1351813) (lf 9482770506746634698944) (lf 8781289765007005958152) (lf 1351813)) (node (lf 97318390292645) (lf 131948911853603) (lf 9003056039848619868208) (lf 97318390292645)) (node (lf 12027736550504384708614) (lf 1135024762163740702) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8929278100447367282850) (lf 138004279394331) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745222795) (lf 3408193) (lf 9076861008551869251592) (lf 11745222795)) (node (lf 7583834161) (lf 1135019267223158860) (lf 9445831973799331790956) (lf 7583834161)) (node (lf 15906611405) (lf 1080987063388209192) (lf 15906611405) (lf 15906611405)) (node (lf 16040960235) (lf 1130494775464869902) (lf 16040960235) (lf 16040960235))) (node (node (lf 963870385950048390) (lf 3244399) (lf 7969822180245194080270) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 94568200896536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 9371954891426951331886) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107241) (lf 891803996086911014) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88255274378863047984037892) (lf 107212853018652) (lf 8781442902787499622436) (lf 88255274378863047984037892)) (node (lf 16980091037) (lf 123155772080156) (lf 16980091037) (lf 16980091037)) (node (lf 1663131) (lf 9298113881832055013440) (lf 1663131) (lf 1663131)) (node (lf 1144050111280234678) (lf 1153059506470518852) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 11208302727) (lf 3244303) (lf 6789140484234552836104) (lf 11208302727)) (node (lf 8707709976289488437388) (lf 864785697394393132) (lf 8707908139066776682552) (lf 8707709976289488437388)) (node (lf 57729259970569) (lf 1008900880973791272) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 1130511267736879112) (lf 16443613413) (lf 16443613413))) (node (node (lf 1466515) (lf 3408201) (lf 8707610877302113878028) (lf 1466515)) (node (lf 12282388627) (lf 14362001475) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 7527082324569524437036) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127639757) (lf 1130538755930636302) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 119307280507017) (lf 3277175) (lf 9076842997451894620174) (lf 119307280507017)) (node (lf 101717107974297) (lf 8855446045267516456984) (lf 101717107974297) (lf 101717107974297)) (node (lf 1777753) (lf 112162266251316) (lf 1777753) (lf 1777753)) (node (lf 16175145137) (lf 828759098861748272) (lf 16175145137) (lf 16175145137))) (node (node (lf 100617059360903) (lf 1008913529384468508) (lf 9003056033251550101540) (lf 100617059360903)) (node (lf 17114325175) (lf 327710) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 116561655005256) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672658288700) (lf 1130533263338471512) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1138821) (lf 9445881521099734106302) (lf 1108015261108060268) (lf 1138821)) (node (lf 26940786647049) (lf 109955995164702) (lf 8560262118987189125158) (lf 26940786647049)) (node (lf 1153027620231119024) (lf 1144013269854748702) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321433) (lf 138552156323916) (lf 15101321433) (lf 15101321433))) (node (node (lf 109961364447366) (lf 3260711) (lf 9445525674049088651272) (lf 109961364447366)) (node (lf 96218744414351) (lf 12080930868) (lf 8560262136579375169606) (lf 96218744414351)) (node (lf 128106595131529) (lf 1008906378532012072) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 738667312957390860) (lf 15638257831) (lf 15638257831))) (node (node (lf 954862087519273106) (lf 3359067) (lf 8707908114877520871436) (lf 954862087519273106)) (node (lf 16443154597) (lf 16913031292) (lf 16443154597) (lf 16443154597)) (node (lf 1744981) (lf 116559775957036) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332567834670) (lf 1130494776941264932) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 4362330141) (lf 109962102112323) (lf 7969822184643240591382) (lf 4362330141)) (node (lf 1564851) (lf 1008892084880736284) (lf 1564851) (lf 1564851)) (node (lf 123709622493385) (lf 7822338321638029361206) (lf 123709622493385) (lf 123709622493385)) (node (lf 13724936101521842143284) (lf 882806692436803640) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 2483101701) (lf 141304359002337) (lf 8559919828922833928200) (lf 2483101701)) (node (lf 15772016811) (lf 139648916504606) (lf 8560172052492199690288) (lf 15772016811)) (node (lf 117111747322053) (lf 963882476215304222) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 139652339056726) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049477) (lf 3424567) (lf 9445624753240890982408) (lf 95118293049477)) (node (lf 4362477615) (lf 963880284506996808) (lf 8781713156148537688168) (lf 4362477615)) (node (lf 12249124504285601153092) (lf 1144024264971190312) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13282128667113555558440) (lf 1062934733606715404) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84023517546408279848181766) (lf 3211625) (lf 9076536752677232869390) (lf 84023517546408279848181766)) (node (lf 135802505339063) (lf 918817891967811608) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406084) (lf 100067235512366) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926084202605) (lf 1130534359360454692) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 794689) (lf 963853888912908312) (lf 6789149506826970382372) (lf 794689)) (node (lf 4094009373) (lf 109961632350236) (lf 4094009373) (lf 4094009373)) (node (lf 1810643) (lf 7822320312737077985344) (lf 1810643) (lf 1810643)) (node (lf 13798732086116386258998) (lf 1130512371275055172) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1006706695) (lf 3195139) (lf 6051207670890045292552) (lf 1006706695)) (node (lf 103915728511141) (lf 327715) (lf 9076861030542101807152) (lf 103915728511141)) (node (lf 14430036103) (lf 1135030259721961502) (lf 14430036103) (lf 14430036103)) (node (lf 7047258181) (lf 1130481580922486792) (lf 7047258181) (lf 7047258181))) (node (node (lf 122893) (lf 3178821) (lf 9076897037348888281096) (lf 122893)) (node (lf 132504104607919) (lf 963886874261880867) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854107422429315212) (lf 16107044904) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 1130504671069667342) (lf 1941613) (lf 1941613))) (node (node (lf 5972893719) (lf 3375473) (lf 8560172033800502018062) (lf 5972893719)) (node (lf 35737953558581) (lf 95667712540696) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 9372080992216517935150) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194345) (lf 1044926383417786406) (lf 16175194345) (lf 16175194345))) (node (node (lf 125905692565637) (lf 783715955829489692) (lf 8560118002699601379364) (lf 125905692565637)) (node (lf 4362592287) (lf 9298239962830412316700) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 123158187999296) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 1044943975603830854) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355835527) (lf 3162391) (lf 9002749773083725561864) (lf 13355835527)) (node (lf 61026184060943) (lf 1008900885470511148) (lf 9445804923614265196600) (lf 61026184060943)) (node (lf 12101532535098123517960) (lf 819750793317302312) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443547813) (lf 1130522262853320712) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537345171) (lf 3440973) (lf 9076590794773249785868) (lf 10537345171)) (node (lf 64325255864371) (lf 1080987068958376032) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843401) (lf 9297969755648862617644) (lf 1843401) (lf 1843401)) (node (lf 139104396091597) (lf 1130494776001740822) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14564139161) (lf 3187075) (lf 9445804900524521013262) (lf 14564139161)) (node (lf 101717040857240) (lf 131951596797976) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287348809) (lf 8265105214304626065460) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913395) (lf 891809493645049904) (lf 7986913395) (lf 7986913395))) (node (node (lf 819750800901554310) (lf 10469531676) (lf 9445795905419894161444) (lf 819750800901554310)) (node (lf 4362575921) (lf 1008900880973791262) (lf 4362575921) (lf 4362575921)) (node (lf 16980353181) (lf 8855446071655795523656) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131196) (lf 1153040262265569368) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1138823) (lf 2105473) (lf 1130538762373087342) (lf 1138823)) (node (lf 57727112224777) (lf 117653516083230) (lf 9003074048749571244070) (lf 57727112224777)) (node (lf 581699) (lf 12214255646) (lf 581699) (lf 581699)) (node (lf 17248821469) (lf 9371909876321398472788) (lf 17248821469) (lf 17248821469))) (node (node (lf 13624254603) (lf 3391789) (lf 8707691939896383438856) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 13087719478) (lf 9445705852119044259910) (lf 8781505959783715651750)) (node (lf 128107668906121) (lf 954868679756480552) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781959) (lf 792718755963994124) (lf 16577781959) (lf 16577781959))) (node (node (lf 1237015) (lf 3490139) (lf 8781713105571002810380) (lf 1237015)) (node (lf 65424767508519) (lf 1144052852273938499) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544200349672429731908) (lf 8855446056262632734764) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16175194343) (lf 1130504672546062372) (lf 16175194343) (lf 16175194343))) (node (node (lf 6509813785) (lf 878287699444989976) (lf 9445615753738217619478) (lf 6509813785)) (node (lf 1466539) (lf 8264916049926136627228) (lf 1466539) (lf 1466539)) (node (lf 1008925627905638552) (lf 116560447045686) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1135041812513980628) (lf 972878684984377400) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4630814725) (lf 141304358772929) (lf 6051171642093026263048) (lf 4630814725)) (node (lf 26941055082509) (lf 107215269134376) (lf 8560181059691454447664) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 1135019264605519902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 139653010145376) (lf 1990887) (lf 1990887))) (node (node (lf 918820095354028164) (lf 3277113) (lf 9076770936559321677832) (lf 918820095354028164)) (node (lf 3288703017) (lf 13423370312) (lf 9076870068527682142312) (lf 3288703017)) (node (lf 12249124504285601103884) (lf 1135019264605519912) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1080992019110461640) (lf 1130537656284774412) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118207768879239) (lf 3342697) (lf 7231916388498450808846) (lf 118207768879239)) (node (lf 100617327796375) (lf 10200793112) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 9371810776238875213870) (lf 65426915254295) (lf 65426915254295)) (node (lf 70926084202545) (lf 1153011674963247140) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 417827) (lf 10201096216) (lf 9002758795676143108132) (lf 417827)) (node (lf 12953559213) (lf 8855355975473992138780) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 9371846814931498893376) (lf 1827027) (lf 1827027)) (node (lf 140204310421687) (lf 1130531062973005892) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1543626759) (lf 3482023) (lf 7231799291609604079624) (lf 1543626759)) (node (lf 130304007577741) (lf 138546786926627) (lf 7305793459875714990136) (lf 130304007577741)) (node (lf 48933166964805) (lf 16912449566) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 1130493675550572552) (lf 7315693605) (lf 7315693605))) (node (node (lf 401423) (lf 3293509) (lf 8707502790911056789516) (lf 401423)) (node (lf 131954281685166) (lf 14227767363) (lf 131954281685166) (lf 131954281685166)) (node (lf 1827015) (lf 17046683688) (lf 1827015) (lf 1827015)) (node (lf 68727060930605) (lf 1130522263255973902) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3825410057) (lf 3539313) (lf 8560181040999756775438) (lf 3825410057)) (node (lf 35737953558553) (lf 100065759117336) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804653068487) (lf 8855256909476329340980) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303419347177) (lf 1071947981182058534) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1026919682161262724) (lf 900805692213452828) (lf 8560172045895129923620) (lf 1026919682161262724)) (node (lf 8523341879) (lf 94560953106462) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 9298239982621621616704) (lf 8389369933) (lf 8389369933)) (node (lf 2089211) (lf 1130534361642156102) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1122313) (lf 3408159) (lf 7305658325498614562824) (lf 1122313)) (node (lf 91277957943850287122169894) (lf 11544059948) (lf 9445624786226239815748) (lf 91277957943850287122169894)) (node (lf 110514274869385) (lf 1008901980485435432) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986815079) (lf 1130533257969762312) (lf 7986815079) (lf 7986815079))) (node (node (lf 14295670931) (lf 3375445) (lf 9445561705045130936332) (lf 14295670931)) (node (lf 11363716799950764785700) (lf 1135030262339436640) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16174915785) (lf 8855301941074556616748) (lf 16174915785) (lf 16174915785)) (node (lf 139104127590573) (lf 1130511268676403222) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 237595) (lf 3416479) (lf 7305649325995941199894) (lf 237595)) (node (lf 499755) (lf 774704900767727644) (lf 499755) (lf 499755)) (node (lf 12691792317210438565960) (lf 9298167918430513791028) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16443662515) (lf 1044931880975925296) (lf 16443662515) (lf 16443662515))) (node (node (lf 8486322024707295297670) (lf 1144003926019784732) (lf 7305703377987562766374) (lf 8486322024707295297670)) (node (lf 96718788228421268288241712) (lf 819750793317302302) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6376054815) (lf 9372026963314640552008) (lf 6376054815) (lf 6376054815)) (node (lf 2089087) (lf 1071984265065775208) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155655) (lf 115457138711704186634616894) (lf 1130538761970434152) (lf 155655)) (node (lf 31339370061863) (lf 95668450738206) (lf 9445525690541763067942) (lf 31339370061863)) (node (lf 141300197728441) (lf 11677319198) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827031) (lf 116561923440716) (lf 1827031) (lf 1827031))) (node (node (lf 79791760605869319544422404) (lf 3195173) (lf 6789194527430081380360) (lf 79791760605869319544422404)) (node (lf 97318524510351) (lf 1008901984982138926) (lf 8707908145663846449220) (lf 97318524510351)) (node (lf 119310502125705) (lf 819754091852234792) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927719) (lf 1107970729612066824) (lf 7449927719) (lf 7449927719))) (node (node (lf 14295441541) (lf 3408215) (lf 7969885229540465754124) (lf 14295441541)) (node (lf 16443154611) (lf 16107724912) (lf 16443154611) (lf 16443154611)) (node (lf 5839167571) (lf 109962706092076) (lf 5839167571) (lf 5839167571)) (node (lf 8855504637150434525356) (lf 1130533258909286422) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14832345229) (lf 3359103) (lf 7305658333195195957270) (lf 14832345229)) (node (lf 417835) (lf 1080949679992324124) (lf 417835) (lf 417835)) (node (lf 12691792317210304249880) (lf 8265006136212335362102) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2007157) (lf 1130534360165761072) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335435) (lf 70927023743041) (lf 1153059509825962102) (lf 1335435)) (node (lf 1400875) (lf 131948912074782) (lf 7969822198936891752496) (lf 1400875)) (node (lf 1663171) (lf 1008911876090232862) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 131955623329876) (lf 827459) (lf 827459))) (node (node (lf 24740957888523) (lf 3359023) (lf 9002893888271801679880) (lf 24740957888523)) (node (lf 1450033) (lf 12886237248) (lf 9076861042636729712710) (lf 1450033)) (node (lf 13758980235) (lf 1144019866924613672) (lf 13758980235) (lf 13758980235)) (node (lf 57731273269289) (lf 1130511268005314572) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 47832447000599) (lf 3514795) (lf 7305586271203111387150) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 8855139800492854706200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916741) (lf 138550008840236) (lf 14295916741) (lf 14295916741)) (node (lf 17114718443) (lf 972867689868099620) (lf 17114718443) (lf 17114718443))) (node (node (lf 6509797401) (lf 774708756306296856) (lf 8560262110191096102934) (lf 6509797401)) (node (lf 2056347) (lf 98966515908636) (lf 2056347) (lf 2056347)) (node (lf 761931) (lf 8855446061760190873654) (lf 761931) (lf 761931)) (node (lf 1135041811574325428) (lf 1130533261190987832) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1155205) (lf 1157564759124345056) (lf 7969633025762309292040) (lf 1155205)) (node (lf 90673421184014633310388236) (lf 117653516083240) (lf 9076770958549554233392) (lf 90673421184014633310388236)) (node (lf 12027664485213765386246) (lf 1008923970718318622) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925283) (lf 139654889193596) (lf 1925283) (lf 1925283))) (node (node (lf 2080497675) (lf 3506491) (lf 9076842994153359736840) (lf 2080497675)) (node (lf 4362477609) (lf 1080976073842098252) (lf 9076870070726705397868) (lf 4362477609)) (node (lf 14832738501) (lf 1135023662652096552) (lf 14832738501) (lf 14832738501)) (node (lf 131957033566408) (lf 738675560569667598) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 963870386017198226) (lf 3309933) (lf 9002803819577788989454) (lf 963870386017198226)) (node (lf 7010591510958326464662) (lf 10200875032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 8855446057362144362542) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577380161132323242032) (lf 1130504672680280102) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1351717) (lf 85766403506204) (lf 7969786163542802956324) (lf 1351717)) (node (lf 16980091061) (lf 8855401011470265925660) (lf 16980091061) (lf 16980091061)) (node (lf 2056403) (lf 7896161332227578953792) (lf 2056403) (lf 2056403)) (node (lf 135805189939383) (lf 1130537660042870852) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4765048839) (lf 3260681) (lf 9445408580458776805384) (lf 4765048839)) (node (lf 8707655931444491223180) (lf 783720904101576748) (lf 9002902921859335503928) (lf 8707655931444491223180)) (node (lf 57729259986953) (lf 918828887084204072) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 828747552714588168) (lf 16443580645) (lf 16443580645))) (node (node (lf 1225005487863463944) (lf 3260743) (lf 6493992581253686394892) (lf 1225005487863463944)) (node (lf 12282405043) (lf 1080981571400237142) (lf 12282405043) (lf 12282405043)) (node (lf 1958031) (lf 8264925065921484406828) (lf 1958031) (lf 1958031)) (node (lf 110016382146554406048989228) (lf 1071941932995690510) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12416393367) (lf 3211639) (lf 8707908115977032499214) (lf 12416393367)) (node (lf 11511056563710617518104) (lf 8265096191712208519192) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9076770979996205891734) (lf 109963242962996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175177905) (lf 1130538757541249062) (lf 16175177905) (lf 16175177905))) (node (node (lf 88859811084653856798556166) (lf 954870333855924252) (lf 9076770951952484466724) (lf 88859811084653856798556166)) (node (lf 12953575599) (lf 117653515862046) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 112163608428616) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366109) (lf 1044953871208480856) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 286739) (lf 141304358953183) (lf 1130534364192292972) (lf 286739)) (node (lf 57728185999399) (lf 105564055535646) (lf 7305793449980110340134) (lf 57728185999399)) (node (lf 9445602264933595545776) (lf 1008905279020367902) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510338137) (lf 123158993305676) (lf 6510338137) (lf 6510338137))) (node (node (lf 900803497552822404) (lf 3162407) (lf 8560081958509419560968) (lf 900803497552822404)) (node (lf 131403519221927) (lf 1144009973803499566) (lf 9076861041537218084932) (lf 131403519221927)) (node (lf 13490495625) (lf 864791188308672552) (lf 13490495625) (lf 13490495625)) (node (lf 16040927463) (lf 698136016963354636) (lf 16040927463) (lf 16040927463))) (node (node (lf 14295670917) (lf 3277145) (lf 8560262104693537964044) (lf 14295670917)) (node (lf 134702591025317) (lf 1144046259834699888) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 112161729380396) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 1153006726825377814) (lf 1957999) (lf 1957999))) (node (node (lf 86441664369572064459407374) (lf 3473791) (lf 7969786155846221561878) (lf 86441664369572064459407374)) (node (lf 1548459) (lf 864776894657396764) (lf 1548459) (lf 1548459)) (node (lf 123709622509769) (lf 7896107283534492270646) (lf 123709622509769) (lf 123709622509769)) (node (lf 13724936101522781798452) (lf 1130538758212337712) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 7158066364012550996100) (lf 70926889394241) (lf 6124949611188743929864) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 138549404860446) (lf 9445561724836340236336) (lf 11611234443)) (node (lf 97926681115943860034904130) (lf 963880277192015902) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 123159664394326) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217805837) (lf 3375413) (lf 8707754990291166740488) (lf 42334217805837)) (node (lf 35737416622121) (lf 918844288233209928) (lf 9076843038133824847960) (lf 35737416622121)) (node (lf 42336231399437) (lf 1080973869248479272) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040712) (lf 1130522263121756172) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 84023517438318590189256710) (lf 3309923) (lf 6493992582353198022670) (lf 84023517438318590189256710)) (node (lf 135802102669491) (lf 783709901133430808) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443449557) (lf 98967723868206) (lf 16443449557) (lf 16443449557)) (node (lf 9372026984762366017710) (lf 1062939682415673380) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 532505) (lf 900827138058944536) (lf 9445777883324803252246) (lf 532505)) (node (lf 8389140541) (lf 8265006121918684200988) (lf 8389140541) (lf 8389140541)) (node (lf 680011) (lf 131953610063926) (lf 680011) (lf 680011)) (node (lf 69826975162423) (lf 1130538758749208632) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1613957) (lf 1157564758318907584) (lf 9002650693891923230728) (lf 1613957)) (node (lf 97318390292621) (lf 131952334995496) (lf 9445777897618454413360) (lf 97318390292621)) (node (lf 14430052551) (lf 1144031961552699422) (lf 14430052551) (lf 14430052551)) (node (lf 1876069) (lf 698134917183275016) (lf 1876069) (lf 1876069))) (node (node (lf 11745222791) (lf 3473729) (lf 9445795890026731372552) (lf 11745222791)) (node (lf 91882494649641645491191848) (lf 1135019264605519939) (lf 9445840980998586548332) (lf 91882494649641645491191848)) (node (lf 15906480269) (lf 15033172008) (lf 15906480269) (lf 15906480269)) (node (lf 15906726091) (lf 792718756098211854) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253401) (lf 3285391) (lf 8560117990604973473806) (lf 1253401)) (node (lf 9076653869361651826838) (lf 9297933715856727310360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 131953073193006) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419363565) (lf 1130512369261789222) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88255274414891845003001860) (lf 774708756574732316) (lf 9002803831672416895012) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 9298167905236374257692) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 9371900858127027437632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1112522164304265398) (lf 972886377069330459) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 7969732104954111623176) (lf 13355786375)) (node (lf 1433647) (lf 900814494413422636) (lf 9003056044246666379320) (lf 1433647)) (node (lf 57730333745161) (lf 1080958476085461032) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 891797947497889800) (lf 15906676933) (lf 15906676933))) (node (node (lf 1728659) (lf 3457353) (lf 6789194529629104635916) (lf 1728659)) (node (lf 16308953267) (lf 14362894422) (lf 16308953267) (lf 16308953267)) (node (lf 1679561) (lf 8264952087519248678956) (lf 1679561) (lf 1679561)) (node (lf 139104127639725) (lf 1153006726288506894) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 119309428007063) (lf 3309943) (lf 8781713106670514438158) (lf 119309428007063)) (node (lf 106115288719513) (lf 123155503644696) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348821) (lf 9298077846437966217268) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248952497) (lf 1130504673351368752) (lf 17248952497) (lf 17248952497))) (node (node (lf 127005875364007) (lf 1080953531236483100) (lf 9445777891021384646692) (lf 127005875364007)) (node (lf 17114325167) (lf 783720896249823262) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 9298113886230101524552) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792889672121417788) (lf 1130534362850115672) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1204357) (lf 9445881521099733975230) (lf 1130538762238869612) (lf 1204357)) (node (lf 57727649128485) (lf 112155286855710) (lf 8707908129171172032550) (lf 57727649128485)) (node (lf 1153027620096901296) (lf 963870381587218462) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17248821471) (lf 139651667968076) (lf 17248821471) (lf 17248821471))) (node (node (lf 109961364447364) (lf 3309863) (lf 7305739390291907379208) (lf 109961364447364)) (node (lf 131403384971407) (lf 13087703092) (lf 8707836089169320017990) (lf 131403384971407)) (node (lf 15638143177) (lf 1080963973643681832) (lf 15638143177) (lf 15638143177)) (node (lf 16577847527) (lf 1130493675819008012) (lf 16577847527) (lf 16577847527))) (node (node (lf 954862087250788484) (lf 3391835) (lf 8781695091172493295628) (lf 954862087250788484)) (node (lf 9002857885867424759972) (lf 17046986878) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369477) (lf 9298113870836938735660) (lf 48933972369477) (lf 48933972369477)) (node (lf 13503521126143666995246) (lf 792723704772952100) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6509813789) (lf 131954482479139) (lf 8560117995003019984918) (lf 6509813789)) (node (lf 1564843) (lf 10469310492) (lf 1564843) (lf 1564843)) (node (lf 123709622493337) (lf 8265060179407863906358) (lf 123709622493337) (lf 123709622493337)) (node (lf 139104664576213) (lf 1130511270958104632) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630585349) (lf 141304359002305) (lf 8707493781512778776584) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 94568939094056) (lf 8781532981377116962864) (lf 8633859947400709554314)) (node (lf 125908377182341) (lf 1008918473160097822) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 131956428636256) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093893) (lf 3473719) (lf 8560262102494514708488) (lf 112710479093893)) (node (lf 62126769446959) (lf 1080973874818842696) (lf 9076861061328427384936) (lf 62126769446959)) (node (lf 12249052438445024641036) (lf 954875276826345512) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13282160193960348811304) (lf 1130533258238197772) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 100615582834835) (lf 3228009) (lf 6494001589552452780046) (lf 100615582834835)) (node (lf 101717107859607) (lf 963853888912605208) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 8265006131814288850990) (lf 1761367) (lf 1761367)) (node (lf 62129856946225) (lf 1130537657895387172) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 303139) (lf 1008895936929988632) (lf 7969741127546529169444) (lf 303139)) (node (lf 8389107757) (lf 9298059818845317169180) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 8855337980866691924032) (lf 1810635) (lf 1810635)) (node (lf 13798700558169410289718) (lf 972885282054144068) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 6124994647185017716744) (lf 1543577607)) (node (lf 97318390243469) (lf 1335336) (lf 9445795912016963928112) (lf 97318390243469)) (node (lf 15503777927) (lf 1144037459110920222) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 698140414741495816) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288457229) (lf 3195205) (lf 5534662810227242549260) (lf 3288457229)) (node (lf 132504104607917) (lf 963886881576763476) (lf 132504104607917) (lf 132504104607917)) (node (lf 1663175) (lf 1135039055815114792) (lf 1663175) (lf 1663175)) (node (lf 68726792478797) (lf 882790748645785614) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 31337759301641) (lf 3408241) (lf 8707745986390446866446) (lf 31337759301641)) (node (lf 31339772813353) (lf 8264952076524132401176) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415255) (lf 7379517383576880857140) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192074417) (lf 1130531060959739942) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 810742502000967812) (lf 864780749122306076) (lf 8707691955289546227748) (lf 810742502000967812)) (node (lf 8523358271) (lf 9372026939125384740892) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 9298167925027583557696) (lf 6241820749) (lf 6241820749)) (node (lf 1024123) (lf 1130531063107223622) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11208417415) (lf 3277079) (lf 9445471630853560107016) (lf 11208417415)) (node (lf 61026049810471) (lf 1008913530458210348) (lf 7969885260326791331908) (lf 61026049810471)) (node (lf 13490512069) (lf 864786790262095912) (lf 13490512069) (lf 13490512069)) (node (lf 15369543845) (lf 1044920334828765192) (lf 15369543845) (lf 15369543845))) (node (node (lf 12147957907) (lf 3457357) (lf 7305739392490930634764) (lf 12147957907)) (node (lf 64325255864357) (lf 15033720928) (lf 64325255864357) (lf 64325255864357)) (node (lf 1974473) (lf 8264961094718503436332) (lf 1974473) (lf 1974473)) (node (lf 139104396091565) (lf 792718756635082774) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 119309428007049) (lf 3219847) (lf 9076897040647423164430) (lf 119309428007049)) (node (lf 105565532897432) (lf 138548666662936) (lf 105565532897432) (lf 105565532897432)) (node (lf 48934106505241) (lf 117659824472116) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986896979) (lf 1130512369932877872) (lf 7986896979) (lf 7986896979))) (node (node (lf 1035927981531652258) (lf 1134996726765027356) (lf 9076897052742051069988) (lf 1035927981531652258)) (node (lf 4362543153) (lf 1080958476085461022) (lf 4362543153) (lf 4362543153)) (node (lf 6510338135) (lf 123158724870216) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345000124) (lf 1153059507812696152) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204359) (lf 70927023841393) (lf 1153059509289091182) (lf 1204359)) (node (lf 31339370061833) (lf 117660831105054) (lf 9076861025044543668262) (lf 31339370061833)) (node (lf 614467) (lf 1135007169977434142) (lf 614467) (lf 614467)) (node (lf 17248821465) (lf 8855446078252865290324) (lf 17248821465) (lf 17248821465))) (node (node (lf 11476787339) (lf 3440941) (lf 7305793433487435923464) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 1144014371850010678) (lf 8707908146763358076998) (lf 8781442908838841073806)) (node (lf 8560262138234951729288) (lf 1008911876090232872) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 1130500272888872972) (lf 16577781927) (lf 16577781927))) (node (node (lf 17044108140563) (lf 3318163) (lf 9003074034455920082956) (lf 17044108140563)) (node (lf 65424767508503) (lf 1144052856904466556) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262711230546) (lf 123156845821996) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 132507192058031) (lf 882795697320525860) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 532511) (lf 89620398456856) (lf 7969885235038023893014) (lf 532511)) (node (lf 1466523) (lf 8855211860285916020764) (lf 1466523) (lf 1466523)) (node (lf 977398781112287384) (lf 8265105215404137693238) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1135041812513980596) (lf 1130522266074546232) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 9463472261) (lf 141304224686305) (lf 6124958618387998687240) (lf 9463472261)) (node (lf 59926672416805) (lf 109955994943523) (lf 9002902917461288992816) (lf 59926672416805)) (node (lf 8412670170696942895236) (lf 1008922871206674462) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 9372081019704308629600) (lf 1892547) (lf 1892547))) (node (node (lf 918828891447050372) (lf 3359035) (lf 9445705818034183798792) (lf 918828891447050372)) (node (lf 62125695672361) (lf 1135017070347386952) (lf 9445804950002544263272) (lf 62125695672361)) (node (lf 13758980293) (lf 963886874261880872) (lf 13758980293) (lf 13758980293)) (node (lf 131957033582820) (lf 1130538755796418572) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 118209782161559) (lf 3178861) (lf 7969786151448175050766) (lf 118209782161559)) (node (lf 135801968418983) (lf 1134990677302820888) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 109962840309806) (lf 65426780905495) (lf 65426780905495)) (node (lf 70926084186217) (lf 1153059504323035172) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1351843) (lf 13087473688) (lf 9445480653445977653284) (lf 1351843)) (node (lf 12953559197) (lf 112160655638556) (lf 12953559197) (lf 12953559197)) (node (lf 1827019) (lf 8265060184905422045248) (lf 1827019) (lf 1827019)) (node (lf 135805995245751) (lf 1062957274601717828) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 7305586267904576503816) (lf 2617368583)) (node (lf 103915460010125) (lf 138549404860456) (lf 8560172056890246201400) (lf 103915460010125)) (node (lf 57729259987013) (lf 17046683678) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 747682759421771784) (lf 7852564549) (lf 7852564549))) (node (node (lf 106505) (lf 3342661) (lf 8781289767206029213708) (lf 106505)) (node (lf 131954281685164) (lf 14228676692) (lf 131954281685164) (lf 131954281685164)) (node (lf 1958087) (lf 1144052852273938472) (lf 1958087) (lf 1958087)) (node (lf 62129722466349) (lf 1044920335231418382) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5972893705) (lf 3178869) (lf 9002902898769591320590) (lf 5972893705)) (node (lf 31339772715033) (lf 105563317338136) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116066455) (lf 100067638165556) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175177961) (lf 1130534359494672422) (lf 16175177961) (lf 16175177961))) (node (node (lf 8412526040113556504708) (lf 900827138327379996) (lf 7969885242734605287460) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 95660598951966) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 9372026958916594040896) (lf 6241755165) (lf 6241755165)) (node (lf 2056435) (lf 1130537660177088582) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4899020805) (lf 3440927) (lf 7969741112153366380552) (lf 4899020805)) (node (lf 91277957880799342247591950) (lf 13087637548) (lf 8560262135479863541828) (lf 91277957880799342247591950)) (node (lf 14564270279) (lf 1080959575597105192) (lf 14564270279) (lf 14564270279)) (node (lf 7047274567) (lf 1071941932593037320) (lf 7047274567) (lf 7047274567))) (node (node (lf 10537345157) (lf 3391829) (lf 7305793435686459179020) (lf 10537345157)) (node (lf 11363716799950966136868) (lf 1144037461594194016) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16175079629) (lf 105564659515436) (lf 16175079629) (lf 16175079629)) (node (lf 130307497500845) (lf 1130512368188047382) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 253979) (lf 3441021) (lf 7969732112650693017622) (lf 253979)) (node (lf 499739) (lf 864776894657314844) (lf 499739) (lf 499739)) (node (lf 103971162662587912732344344) (lf 131953475846196) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577880275) (lf 1130531061630828592) (lf 16577880275) (lf 16577880275))) (node (node (lf 26940786663461) (lf 1144000075715338268) (lf 8560081975002093977638) (lf 26940786663461)) (node (lf 106115691389105) (lf 864786790262095902) (lf 106115691389105) (lf 106115691389105)) (node (lf 8523603999) (lf 138551887888456) (lf 8523603999) (lf 8523603999)) (node (lf 70927023792239) (lf 1130534363923857512) (lf 70927023792239) (lf 70927023792239)))))))
set_option maxRecDepth 524288 in
private def p36232 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6e418e820f03d24ee435b486d92d621b2a0fc6490c7a50762aa8458a78706e410681e72786021aa0dc68100c607a243bc94f10ed506624e8094a82f181c2278560a65f01ec99754158c161c84409533987de4ce2a09c48d0cd21af266fd413105e20a466f541399a2208c669414b807e023400e80be828f052c00f8146a82306fc02481d68f4f03ac08847a18f162f12386c7a70c6a1e82384c70d0c661c22a07c4990c4150363eb85dd015a4e54370824928172604450c95b1141229646988a4a81319fc35a45278a4e173aa03c6cd0e5d501604c80baa8071de4339879ea8030cd419783a8a7ff4ffc4d5819f133d4ffe0cc81af141d4ff61f58346a7f718c4319872ea5eb0a043ec92f4a7df232c49e489da7de22729fcc6b510a7214c49941cd836e00e412181cca7ef03ac08b53f5813203429f9c6070b9d4fc604c80be909706d40d88b5e8fa31f743ed884a8f9b1f3431e87d0a7df25f44c553e3a7c62db65b681a116754f8e0cc81b118a107f634f81fca7234f8c0d88b32964f4e440d28b2703262cea25ec3e709792ca69f68b2903262cf29f6c199034a2e229f5c99311930e2446988c886530ca49f4c98d116b25cc45a53e78d2e20343e553e5833206945c253e39666066462953e18f961f241a28562a7bf0cec2b153dd96662dfe0cc81af18512cce59e81a116dd06260c08188964b0f9c3974b21964a06bc0cf81a916412c965bf8b2503262cca5bfc199034a2dfa9edc1b503562ec29ecd38d179a06945b753d7813202f29eac185030202f29e9c8e312c325dc4b0422f838608bc01753d1863a07a29e7c3e70819214e42988e108914f36010864ca7971a34224c41d08914f2620e80670895222e4458963929e258a9e3c2e707514f160e0869b0c994f0e97b8862a78303c42a68512a77f25dc43248ad92d622b29dec6b32777079c9dcd2f7126522ae4ba88aaa76f23844ba8862a76b08b414d490192e62402973c7d725cd4ece2118493008a10fa9d8c64d0fbe1dfc2e753af9796064c62853ad8d1e1afa9d5c3d307f910c620d8430a75325d447053a7863a32429d2c1b703991fae3eb87eaa74701ac047477b8fbe1dec2e753a18caa11a435a539f8372018c18d81e7273b0d9444789751171027e116809f01a1030e07581128183030400a80c2a7371f7430487c5102d4e561db86e10fdd1fe63ee83e90c0a20f440b86970782179c3fc86cd0235169e3029394897b08b416882a0897312e42d384bca73317442bc8612a72f177436d92e6a72b1f7441e939387d220629c8cb2703322e1a9c7ce37103e38f29c6c1b1271706ac0d08b20882f17c43fc411b8fb61fdc3fc87790cda193208ac115002e046a20ac1bf008619d418781dc812f105c1c58414812b025c0098094a71301ac04a4857809e10ea42ac01110ae21529c3c09d098602fa9a3d2e112414c4e16893128017002c0009346a70b0fbc40d53838cd210e29c0c73b0cf61ada9bfc65703994df60e0937ca69710949a5537d866e07ea9bdc76d09021b129bcc55308b14dde0e0869503f14dd633d87390d6d4dce04f829501a14dc633386bea6df0cec3e75349801600049a4536d85de0ea29b5c42509021a4c22c536985ce0d229b3c88711754d963ff87391c854d8e4ba8932a5ab4b545df80ad17414d86075814890371f7440d48bd929e22f29adc42326b54d7e21181bf00a200ba9aec5090b9d4d6e22084ef087d25264ba8948a6b3135c9abc4dd0ab6173a9aacee91dce173a9a9c88712694d4633b80510879237648f88dca69f1db416e488792ee221a9a6c7790f9d4d2e2aa847f08b10a2e07683a881430614050428585160a141d453498caa1ad49908432a68f160c9918432921f253c487534589c2137c15053438d3e07ea9a0c1c103f94cfe0758142a5af17a496b4107821603ec01740f981f2041c017533d89c23dd299dc22d05414cb60c0932ca6731f74305872d10314cde0e086a103f94cd61e08412a6570604995494392d6250a999c7db0ff14cc64bb88d6a65f1a840fd490593122412484c97d1139216e42d8908a63f060498f532d8be64cae1df8188a653237448f888ca64f17c426a5325877a4c22991c8d712ee243296cc5f325b14c7e2fa931e902b1f7440a532191ae25dc49a531f879a062298ec9590e8d261e459897312fd22be4c38989115d4c6e116829ca6331a4435e46c78c621f2a362c6c50c621b1a98bc6970f9525664c3898912a9217642e8958a6030ed49805315a5c225e2989c3bd08194c461b892dca61f0e74152530d816e0622985c1c3038a0ea2984c22d04d14bf63ed83cb0e021fea438d2fd07f9217e42f8870a60f2334458c97d11614c1621384290b9d4b96972874aa6071b7412453018bc21b743f752ff85ce08b41e183a8a5fb25ec46643c583120f1408b52fb8ce610fa97cc88525ef25d444748d193260ff4430c86111a124a642989290c5d4bd69788808a5e704ec0bc52f1931e22a64ad88a8a5df0fbc1f38848a5db0a044aa88a79312229a975c0eb005d4ba6112874aa5cf1d1c3f792e592ae25ee4be897a90f7262443d52e39322220e4938882a5c326244c352df871a0d2296ec3bb08194b6e317893312ea24a296cc18101724b5e1e48188a5ab02a40558d0ea5a7190c31983cd0bea040c3fd81010f454b4636983a30b9d) (ReplayFast.packedGroup 6 0x1fb2226c41d08991fbe3eb87ee90131f64404487391a621ca462c927118923e649389249197249c47c486b919621aa008c91f0021244648f891091d3247c47448f792b623da477c95b11dd21be4ad886e916725cc45948c392fa230a42cc97d10b123ce4be88f2922b262448a491d929e25b2317c9310c5d246e497862e923324b431745b1923216c248bc91b0b61245648a85b0918b24742d848c3922e16c21c4c8c307112306462838890b323041c4401190b20042a16c7f30cda50b2a3dc06128f550fe0ba943ea83f01e4a0f541982ee5062a2ac06728a951ce2329472839b19740e653c188524f02a0ac7dd28294f2e03393ca882f1f6c20b48578846215a989c3e726254e4e3ee9392a707108c9c1537d80ee4df29a5c07926954dce0399372a5af060496b47858fbe1e1211bc1c3046d204e3ee8812902f1f7440b48198fba20620fcc1c103f107de0e081f683bf06fc0ef41dd837e07720ecc1bf03b1076e0df81da83eb07040fa443b884610ea220c42308811b4e3f086d28fef1f6c3fb47f58fb61fd222cc42508b10bc60e282f08a2710a428941d7837e075a3fdc7db0ff510f6211843c8873108c21c434580ee0d124bbc60b12ed24ae34e892aa8a701dca29548980e652229cdc3ed27354cde03d9336a6a3108c9a852fd8be24bf2a6cc4cb087951ae017863f03f1111633f841d286a11129c4c5090ac11e9e17987a6a68705ac9c441e98d0206e49a181e8a77b01b40e0828d03f109b625485ce84cf099c1c7826ca64715a49918586a6c71ccc35748c78b620e24463891c92eb082c9de48e18cfe53649b19408911f19bca354127837219fc20e9409126625d444788e1024e07a297fc3eb25fd231e49388c6a9bb0bcc08b54db80da517244cc8cb113125c61108970a907083ca4154d98372107444788e103d2112c18c85370291535e19683a8a777082c0dc938104e64eeaa63c697298d4ef60dc82730e764ef2a6ac04509260d3aa69c67f10a54ee610793d126874ee435a434583820d149a154d1a8621acaa67c5c50ad5527ea4f8132a987070419c869f03ed07ee0e081fb03f20cb4142545d8382517247fc97d11fd37ce29c8df2a69b1074a6145318d3e0ce49a645278a62149aa66c1b904f2079a219c41b0865532e32986b4a99306e40f4548383721a04a4141fd851e07f2a26c1b928f609e4a2654c7901a1f220fec07703820d140fe54c58cfe1122a60c1c129810336066802ea98714ec225542f837250ba997c1c106724cbaa60c337265d52fe32a867b0e761acaa54c653281151963bc867328c9517634f945ca9031f94720541da64250229f7d3ef10d525de396938492e31d0435947b98f72021a4b5c171295115762ae948092d3226431788cb1261259e03c941c929b14942e7492b884a01e42af845890f31b2c38b894d12d625a43db46838d061b2c3db896712e225dc465892b10f218bc00781328eaf1d5c360494192ee2502a5ec20d063a4e749e854bb92d62532a5cc2410cb612cc19a54b78e2e22644658952a77f19a429693be917f262445f8388a8bf1a4ca2f54b587d220ec209544f83720824a274127824e112aa59c7790f9152c643588cb11d6111e20e8446a95f1f946ff54ad86365152a55c1732953010404754a791c225d44858582a897019ca259454a94b070499754a382ca024aa25d44b113152861de8262a93f21e44658912a93b1d4c9d6443f884610faa4dc66729331a4435f54978b8a16fc2b0549583162cf2455c8ab111d21d64ba8874a9270c7c3db46298c52188ca41c31b03d151ae211804b2905189e31386250c4614fca13831f11d251ac3db5491862214bc3d1548f84de1c5aa46c30b06060ea29e8c1b927a1522e1398c84866b1b2c373432f865e0cd4127541d8d261094242941ca9130a349bb54878c7e19040175485883a0c8ca139455287350e4474548389a610f2a2fc66928bd52062ac85cea8ff05740435379884a1a442429378a8fb1a1438b547b8d0a112246bc97711ae15a2a3cc53911d251ac3d95477827e05e2a3ac05b089151ce02d9448a8e31df41d4546f8ec21afa1a1c33f06860ea2a36c977125618baa35c91f12dd51a60e081fa92cb25d44b254678fca391aa32c53306221e8aa31c1b900b24f4634593d0a8c31b34383545f88f61af2a2ec33903f5516e20d8037086551660b39360a8a31ffc66e53bf8846514211ac23507511ee69df88d68f6b1ee431587b4a8af00dc2b45451809e5142a2ac1b90d1a07a2a29c69526f95146248843ea89f09c40f3544d91d250e40f3544b919623ac9e55449883a1a2429c844aa88f05dc04a493d927a2262a22c013004619cc295843ea8871a0418d941b27721542a20c52d0225093e12d824f075150fe009801f287b14bc1888116a8771f343e786970b4d50e648f8896a86723a4a1986aea86f190c39745518ca21ad22a6c5510a9a173aa1ad4310d6950ce48f893aa8634ea4499542f84e6079aa16c7050c861e722b4c41b0cbe146421945678ace16f42b4458d8b1a14242b2542b8ef219cc32653b38ce614ac9d952fb88464beaa14c323283524f6465893d0d6104be20e844b025e21dc47354278d1214fc22553a3a812016c49d808710d3247c434434f82da4e8a1a6c34d072a0d3aa12c6670d85506e0dc941aa847052400b808ea843)) (q (ReplayFast.packedGroup 6 0xd3a5c1d4d50529113624392b7052a259c953849d001a4954aac921f040e019c035829502da003492a808f0062010c01f91f3224208f49d2888525ee4ea4a2a8319284614dc226449380c60c6ca644487801a4954aac921f040e0a543408493254e121ca9695250d6224cc97b94e7170645cc03184eb23624b1c0b6855504e6079418c9422aa4b0a5432a865327674a3c9d992ca97071a04a7381e722e609cca924493aab2487c340800d24aa081c14a80672ac24a3c9d984932596194ca558b8300d24bdc8b989330d621cc43a292cf0c3e140c26580d722415586aac921f00ce1a040069255040e195422f93f8aabf117caaec065286916c648085b0aab719d40ee555980da5562aa6c03d08be55340e740e981d224d2aacc2952956126414a555789320242aaac499069d554e2d98564812705ac04955518cd6076aaa7c887126a1acaaa6c887126a50229f9c50927e50a56020886d052954d6021886c86d322f41b4552d8e76286a12fc25f03ad541601f8090852b0a54a82550da51e19a49865505aa9a45ca14ad54f224200fc8d892b3001a49540348091011a116c14a921f00c6120c953853b0d1a112c47588992a1a05c4938429580d2553c890803f012254b4034917f258e553c890803f0122116c04c91b12566003480b901500ca14ec342844b11c623a4998893b2a0a4adc24a92ff0d2a4a3c8f981f90cc600f42188295095602fc9eb83c904c954169638069001a495439d950529ca54d2a82c069001a4954110820b042e49c490f91f322fe105496392cb0e765412aa7c00d01c64952aa6c00d01ba495297fc6950cd651a40fc81dd25fe076aaa5c67703b955261de840d2a8f0e5c134537ba6f64a9aaa2c76d0d81550e33b81daaa6300fca98554184ae076aa7dd34d0a76529a623c06b02d60232617c04303ad2e0ea55948300d646c259bc06f008a024250dc4df258d003600692b302e6286c04a4a1f80da023250dc00d09324aca006c041001a46c4436c06b02ca0232097c6070ac103a644381ce8197120c047400d823a15b402094fb22e6062caa092a70ace14ec00692b7093652cc04a921f02e249c41a6831b182d0036aa092a70a7615b408e856729f645cc0c5815500ba0104231867f269a04bc47288e711d203a4006886d121e24ec617848f251e1954aa195450196286c59b8a1f188e09bc04482d9005e035489081ab01622e0aaa2c60d0b09550e39886aeaa8301040379530aa7f01bc2448090a9f701a4a7d9271008254e60b8808ca9f754f4a7d8069202e4054a9c91f3008654fc95b820f243e4ef4146863103ea076c0ee82e704aa09341d483e509ee0b72a9fc49b2a7b01a4a9dc041012154e610d8201256e522490f5537808a12540485535a51e54ce022848f012153ee03480410122116ca7d848f251d53ee03494fb256e54be24d8090a9f754bca7d8173256553eea7d92a700d254c62418090a9f754bc33f94fb27524d340b291b0aa5f01a4046552d89064a9aa95c52f022d54a649a86b4aa4f138495354fb8caa53eaa92c4eb258d548e01e8433039e1454a6e54438d0208440f3534190a2211c200881aa3071a34033827329c50a6614c869b268145fe14c9442929b45fc29d91828a5314a44a6534d80ca4d32a90c7750ad21edc48e88daaa3f0dbc206551d84a61b448be551b8f6e247449c5519a642188aa8bc9350d5d50cea198448aa2b09d438b55138a661102a88c63b0e0545f604d82368d6f1adc8be550fa6421abaa86c207125d1d3634786650e9a1afaa85c26f05b1542633286beaa0f243c47354efa89214e4a7755058ca61abaa81c063290554061888534a9ff4ea49e554358cfe112432a9434a9fb195435a54fb92665022a7cc65503d153de296843ea9eb471c29e91d0a9e709c40f354f1808a19a421e4b3182a60c7c59851e78d221b0a8c1c53f23cd45fe8bf8539230553be473890f0b0952ce0368090a89f1a44a5951e3a89e47548da820b23811ae6036944c8d6f14ec29e91e28c471ae431186b6a9db24cc35752fb8a664bea3b5c76b0d89509e0379426894f129c0504f239e463c942e754eb983a0d5c60954e9a992004444b54e780be09c434081e6a9cb19543595439a8725152a5cc0612971538ea4293caa9c3194c35c54df8cde10f2a6cc0eb028952f6a5686c4a9734f2c3468271290952b64228096a9530c643e9548591d622640f3544fa89e472410391b8a89f083c11091b2a89b0a3ca21c69b03f150f633286bca8571a8422c54278d2611629f0c69f27c104be032812ea84701c4a1154218d0250829e1c05927854e8e23393a2a72f1f5c9cb43c583020f124bac68112e925c63288970a7771a049dd53b98d024ee2a06c68528994f9602c94bc8c4f01943135395841e510a9bfc3b728194b463f092d0a5a71f849695303876e4c0a986c42329b14c0601f808c931305d4a1e497d88c652a23abc68f0ead25ce39b94b892db0164a27462980c618a24adc4232855253e033948492631074a13492f80ce52b2496c1b726fd249e0d893e4924b1f5c9ca47f98ff2169a48fc5f326191fc63eb87f0839706dc0e541d1836e07420e7c1b7039d10be20d842e831f05fc0c741eb837207aa225c41d0895079e0dc81e683cb06e40f248058fb22012405c7d91015201e3ec880691a71f5c98047ed8fae) (q (ReplayFast.packedGroup 6 0x56ce28485629bcf379cad5432783c60c9aad5c1a11bed56a630085910c41379e6f395a383262ed26f3d5a1077a060408192d92aea03d408095a32b52210c422870d2b664c4c1f3836f1bf2379c6ff8ded1ace32c436d878b0596494c7c595aaab6b01cc01755b3ab522114421881d25b217fc1f18df91bce37fc69f86db057256c6389931cab5f1644ad6c455027a159aad5c25307520bc4abfc6352afd56a6ad095a30bd2569604b81752b4d568e2f483bd2aea4b6415382d705a20974ad293331bf237fc40f95a2ab4f180c31055a5854e37e4421881d1bfe568e2ff83e31a7e03243898809131e22a4140837d272e379a197c3bd0fba0fa4302883d049e205c208878101da0c0c19782f0916f22a445b55a183322d82acfc6f7266556764c188f90c25566e188870cab331b6c98ed31d1011565e74281511e15565647984baab271dec3d155918f6238c24c3c98705f5563e1ce8264ab1b0e5c132558b87d220f42094bd58dc22f52ac4c3e70825561e3d88806ab0b0b8c45f55838c02560aa68d4d10969560e2c486209197232c4c155818cea0762a6fc04f29bd55fe3218702a5bb0f941b592dcaafb14bc386557b809a075aabccbf7015e2e1aabbc66b03b155d62f4932aa30f07640eb8631002607e283ec5e90311417e1f2836f0821415e8c3905f00ce019482b505fa30e41f4031905ea30f015c02c805b230d4ede02c84650d1a021c9db844aaae7010c0ed54278912509a9b3cb8305ee4d9aa95c0eb02d2011ca955571808e04640c081870b9d4bae03892eaaadf1a340f3556d81da0bc214cc073053145ce14088a91181003600684e722e51ee601b81630f7215a2ab5c67709164c328bfc07322fd55a6434893b2acf1a0435a55658d024e82ab1c6430f45558618d818b17c155665ba8b77103e2de2a96c4cb10ad549e45f889b0491549617981750229548e3479522824319dc09055238eaa1af2a86c4850d894dee026937aa9ef198ca9152cf892e1af23bec77d05e14b2e0268675062a0772963c9070a814ade025843a88f311e4a7b52b38cae0d3a92ac67700a211028b9d25522e54a3e01b8086a243190c31987a2a19b195c42ac67b0d69153e075830d022d152618781dc8243014421f40a5883a06dc02b8033126a24cc49d8887275221a4496844b010e0484052885486134c84218400d801a0c24890425b89ae08de2a785490b9d003612d92b7001a433411b845b08de11b4959928f24e3012c265852d087508de92a9173046e549a92ac00d01b243328f9c27928850a5623b930c846f011c00690cd052a4b1c00690cd00b6096c95b867b046e11228d8c52d10ad08de04c800d219a016c963825b256e19ec11b88eb11d221ac49d91f3010e03940ae8151035e06c40af925524e246c4959807101d6262496586530d661ce4967861f08162a8c552802ea3e7096c95b8237001a433401a803723e64a3c33b84cb261a11042458533256625f496544e589ca173a12dc00d219a096c0729254a9e719a4246930ca5f7013c97d530d80964c32a68c8f7122d50be330834ea8471a1ca17537b8cd64a9e18681dc97070bdc5c1521f8cce1af280bc66308612e0e33081ce84b70034866825b01be4482252c48d0d81124625286d284bf1a4c360425b801a433412d8031006a097c8f9425b97061db480b8237258e0034866937b243e1a1ca118863010e116c24892a70d26138436091730cd609e48f9825b03cd508e9638687202e08dc97b93a903ce09e48b984e1254e1244224537b97061db480b8237258e0034866948922e64ecc0438863275251ec9bd53b388b61b129b3d36706c9405e00690cd00b2015490f948922e52e0e3b6800d219a4bfc0af92b284b700348668035112e21a4043849104b64a9a248c00d219a2e0c230804b251d096e00690cd09c20a52126c66909221b0a11bc00d219a405c80a82370026093495b8309224201248f98203042a086490f925524e21a540fd840504b61db416f534f8cd61b0a97fc4970d890c2600680df2199093600690cd043a01348f94237846e093489042918eda1b1212ac6a103f1093600690cd202e4054069917304aa4adc10882250446087490f927124aa47cc039828d03ea07e419683310c6207740ed8309049a0ea212ac00d219a405c80a92ff24aa522490f8203041a47cc938866b03ba076c12a824d06020ea414883ff269d4bfe00690cd202e40541048215243e47cc03992fe97070034866845b08c2543211bc00d219a08dc8f98203243e085492a821d256e00348669489052b03648b94237801a43345c19271046e487c108820905292e0e00690cd043e089414ad255256e097e12b9550846f00348669017202a08dc92a8223256e19ac34a86bf09ee1b0a11bc25f04ae076ca0886310c660c040fd8285003a07dc11b83310751097e184825e801b0a540069271143705dc243c49901291136a688448801b556490f800d0d1a1a1c50d92a6801b0034226434f807208f49d2400d852a00348f986610cc64eca006c487256e003492a9559243e081c1a98295069e2e0a226c00d24aa556490f820706a611345c1d1b1069a0c6c64c444d890e4adc00692552ab2487c103829502da259c9538067089a45cca798891110e2e0c947834f23e600f40e7804101d60bcc17b81170a5e4b2a1a7c49d0086) (ReplayFast.packedGroup 6 0x3c7c2598ce304ea03447634f49808a3d2478f84b3296d3d26022821703fe52dc2598fbb26ee3d22a5bc2b119c53e1676085cd0b763ae479994b71cfe011426a8fc30966319c10b81ff1f0952de75c85cd0b76085402784d51f864d562598c669ffb01342524f859eba4ddc7fe4a79a69629ae2a9834a93c752dc0f344a587220e8c134962f094a0e441d1826903060e640c289e31d8229ac14e81c114fe00ba535cec114d629c42e681830b86061453c81c1005e10942764ecb84ea03447474ec19d8258b475a4ec1847a09047974a7994f209d41388f5c94f317342e185bb0b923b2c139935494e3061406849e3894a0e441d182690b9a060c1cc85bb030a3e0474e8f851e2e29c412184d5084600bc0e0829d1e8229ac13c89d381a23b3a252c391074609a42e681830b7606144e98f811d3a278c78b824314e21354211802f03823d043208639146e08147be8755094929c678b82430306061453884b31ee2108c01781c10c723d0421e848f1cc6080c51b49e39d3a3e041c883a304d217340c181810b7606140df935f005e13547b884b314e602a44f149d387220e8c134962f07320e441d1826913a6139c14d8ec10b9a060c2dd81852c66090453c8a6b005e108c26a8a7109663d241388ed6ac673a647478e9304e208fc5354a7987320e441d1826913a6139c14d8ec1048229acb1984f314f158ce0c08241139e02ac5384a79857229e2b17c183030a076c0df8637005d29c60c1818514e229cc017554faa9e07fc10a8e5eaa9f3c4c1048e5aa93b527410b820b1e25527679581ff1ea93b0675a84e701ae3b8a4e9c5cd030616ec0c281c1005e108c31b84d51d823ad44e981db1e5d274e0c0823d13a53b062dd85cd08461354212962f047e197453996331d4a3aa401e8ec11d621d0433f845f042e553c4964ec18b76173421184d5047e29ccb1986370eaa29ec3a1949d1d8158ce11f8637084600e425996331f761d5453d8743293a3f2ab19c23f084a108c7d9865d0e8219fc10b892d2c63221c49a86b0ac5f18dc0c0962f0482274e53980ab13a558be0ed8e9294d7060c0c28a6b14ce00bab16c23f1d2558ae2708ea8a94f14e4a539448ac530c3c0ec5627885210942b156258386070414d5623808e4c7aaf4c3152bd1588611982a08f371e643cd864c849718f431887a2848f092c1be8246a99f181ca6784ecac3b128c26a54618ea25182b09c3cd0fed152e2a585ceabdf17d4af756078cda1c1432187a4abd319d40ef42a38c0e1154276429f85460e5c14f49258ba6567449255d589f22122ad0c8390e465682ae1c7c52c2556ae09e8178ab470fb43e755a187de2062700c3cd263e133c20b432f865e570c6184d9387d220f4b0d4d8d8bce581a197cc31065e57a4ad54bb78d3e07da5dac22905564dfa197cc31065e56aa5d4c3e705b10cbead08c31065e5734ad1432f9c020cbc61895a11a0e2ea45da881f176e0efc08195752a3e028c08082a7076e1b746b38ded0bb21fbc4c088a1049607246584bb7ab4630c25dacd57176a2eda6abc3c11086417a5dbc193176d2ed61df961d20bd2ea6618832f2b42341c3988bb503260b145d483bf020617a4aba8d8d014604046ab95d52c42364a140c0c92be60a04453889aac43210cb0f84cf2c1157561d886dd103e17643f789811142092c0e48c90976b30c4aea8193065e568468386dd058a2ed4aba80a30202359cadd8cb0abab30c4b1081932ba958861978c312b421cc46ff884303262ed4b0f83c10fee19b40c0810302020f04b0487a30c06128c3bd55d58bd25752b0fc3c1266558764218dfea5c717fc1f187b125c557362f483bf07d220f430295cd0821586e1dd83710821586603981f4ac2f24aca158348abc357844bf56158e265842b09c13f069558461f185ff1011583e3028620ac1b0fa441b8410814312a4050560b8ce2076ab04c8430fee4cccab1c66d2ac61c1aad0d5a11861581e4219332846f08dc27654378c7a50dab02c5dd0fdd580e0f68374ac0303bcaffc77f0a2557f6a0587eeabf71e04ab652e3825a202c971818eabd313e46fc55bb87620b8c1ab81c905f257a412548c18ce207621c4c1e307b605fc1c488c1116a22a4add55838bc6560aafcc3bf0821579e36e83b711a602a4af355f78cea19c43fd55f587ce0b5420942ff849657a417f55f384520ab412455f18dc217743f855ef879a4ccaaf6c5dd124957ae43088faabc70eb4af188cd07fa0e141c1824905f657a6459889eabc7242445895e2abcf502c12555e58f16261aaf1c249070e0beaaf0c9010a3d1bce0f693fc8dd71bcc375864ca7570d849d5551f87ca547aaefc3b30f161fb2197c32f1861565698e87470b5656544ab55dd8e264e5aaedc2d7296957062f383cb0c0a20d41f69333102e206437795c0ab7b0f2cade55d986c20b241fe55d78e262022aeac5e7176d4fa69f48806aba717a4ad355d18c0a20d431055cfa5ae011c05880f5005d57360ba8620ab970b8c4c3c3b3130e1fb2ae4c8b510fd56f62f395bcab8f1a6c0fb55c5a8da238a197c32f2b87067c6dc55c18d2e046a392c725053956fe10191feab7b20fcacf55bb864a062c13d4de784c619c40ee432fab56379cad183bd2b16060419795749bcf379c70055b987d20ef441b84132b6f4c7c2fa825d266556261de82d12b11)))) (q (q (ReplayFast.packedGroup 6 0xe645388f7505394ace1c8839908193e362e685c309d93e2614e8a7109d93dd634a86be9e3f4be40f34951894a1d444a88f751e3d3de67bc846508c23eda7bccfb308d63f427bac66528c21a3c9674f1f889a3bde0538eb101c239da754c04d2bd1276e00d864c92a31134053895113b603847584ea5893e0cba4edc68f094a1d441c883a304c619c435f4951889a12943a883910746098c33893ad1ced113625283a303060e440c2844d12a2276c9af826313a5276e26f8a6f08da119c4ed4a6f9cde117c7354951889a029c4a8846701c23aa42708ef692a325440538e4f1cfe396c39d867b0cae085cb1892b292a311340538183030a4d7c5378e4f1cd6117c73784e112a129be0c2818326be029c23680e11d4911360538a6f089a03840538f79030a060c9af8ea5014e088c33d94bf1e3e24cc75493a928e911360538a6f089a1cec7ba8f799ef23ae24e9c66f13a53de62738ef69eeb029c0708a6e889b029c53780e108993dc624584c91edb14ac21c444d814e088c74986571e3e3aa433f805b08993c7e27080a71def036c0708e8e9d9713dc1974a6f814e038c7274a4180ce25d2509c2172565276e26f8fb293a71324a3049ad80b6112a4d3c183030201340894999862a046223ec4df1cdd029e74e8ecb13a63df478f80a71eda3a7425283a3072226b44d381bf0382098c78b8f410072195c10d86811332290435a8a37126a24cc05793311f1a10c47ba847d1ee1269e4e98f7d1e3e029c4ed8f6d07220e6420689a693b7274c7be8f1f094a0cbc4d6c4692c5658ea4d3c1811642060c0c08185011600bc31b89a704363c5c0ee84251eea108c7b8856d0b86059496581091dee589c7c4853b0a322b5a4d3c9cd035228f2053c0a702e258d24ccc181037e272c4cac2051e2d049e2118425093d029e78f89d31efa12940c180a7028a050c18c833706763d0409396371ef258cc0f480590082398a093c5c90ada58eca0b832e814f3c7c0c18185267a049c21180a7005e07047a041278ada047e0c181810b76172408995010221029e77b806313a63df434084a51e3e4cf4b1d8e9d0746060c1c88181030a108c9af802f04c63c5c01c8657040a029c08f81591cc611f40938f74823f269c0548998814f018c0dc8181135a26544ed8a6f1426029c08f812329d158ee22d84691ee258e633792d0ac6f11bc2348e632c5701147b8533d9d3a01047654f79840a084478b80431cc53c7e4e98f7d2c563a747bc933d1cc6119c78f533d808a3dc422f933d01aa3b3a7bccf792c5258d67658e9cac67195432b8f7100a23c5ab16c67d0d6958ae7bc89d31efa1294a848f71030a060cb15802f1d3a10947ba8f7908be58a4765562b93a63a741d18391037e098c7be81bf1e2e07047a0820503024ddab14c499065d5426337848b25a3132421e49d393a64d5496884a4a96f1d7c35f547d80b60864a3e5487841a51f60b180869f1b07047a080670d1a06fc78b818325ee4ea49a6944908963bdc7c68537029a0cec18c8f6d040251529bbca370152272a9aac183030a521a4e9c4a51d3a0e8c1cc80411cc6274c968c75f2a114b3e27786c093a71a3c34a829d13a53ff624d86c09f8719943af92ce93a7061406989d29f0b0c746434ed783060e641cf8145029a05bc1a44ec18a724eda32ec75f0d811296252865d1d3a3b0476b8f709e931ccc3584f1f9eea13840698ece9daf01147654ec18cba3a747c084a51d82090c78b80431d97037c7314ec18b76173421584d50cba3a747c084b307220e8c1348d0e8cbb129432e8ec1008239ea760c65d01c23ad25ccc4e11dc5254606b8e528cbb129432e80e30082393a32ec0e10cba139c06d8e8e927f12cc23684308cbb129400c801b07220e8c13485cd0b860e642dd85c925a22e6414e865d127e0854111821f1d820e7c2e48e931d623a84335869528ba2542760c0e1127d251e4a388dd0861254632696290f0924fe32e83a307322e6414e85bb0b8617342e492d1094a006400d839f1d8224fc2158bef042e084c73b8e670d2a19a4a2e864d0f0a1234a12493f9d82393c2528b9912a21cdc365826f1cd625cc49f894928fa3b2a760c041094925460208e7e8cbb2e64252803112a23b045f7823f0cba4e9444289491dae39fc0228fc29daf09bc1d183990d961cdc38b86851d9601149a28fb29d970e8c1cc93451cdd3b061c883a304d209bc1cc82a10b9a16ec21584d51d823b2c36587371dae393c4b9893f268a2524a3e8e6e9daf010c0718e929d9739fc0218f329d83196c018823f274a2214444894912863b049aa8eb89d831b2c39b871712e61a14b154bef97de01440228e5a97df39ac0218f1e92a32e64252803112a23b045f7865d274a22144a483a3073209bc0708eb9268a1b2c39b87170d0a3aa24a8c3a307322e64150826f030606149af80e11d723b2c9a286cb0e6e3aa4342805b0e2e112447489509d973a94230962a97df03847494b9997de2e640c280d71d9603447294ecb81c22fbe5cc8391074609a42528ffd1f0a3b047498e4f042a2fba671c05928452fbe1c883a304d206147658c6297330e441d18269094a3ff47c28ec119c606045388e8f04ea2e640c98bee99c716ec2e684a5008a13541c883a304d23ff47c28ec1030a3d2467181cd1112250c4b980d701a23b5a671c045030a) (ReplayFast.packedGroup 6 0x2947df85331e5e198c22d941d094a1e9c73d84831fb2126c7fc80a51f7e14cc7978663007a116c0c1818108661454020811905e655323d3c9a71fb2016c0528fbf0a663cbc01e84a508b63b8c7f584971ff208743d38087029e3bde0c08b288f4f12947718feb092e3fe44d38fd90cfe016c05287a71f7d3b8e4d38fd900b601f40528fbf0a663cbc01e84a508b6170c2e4856d093e3bdc782856302b240340438203042a3d647c0948901b23b8a806c4a500fa269c052856d093e3f647df85331e5e198c01e845b072216ec432886326624ea4a2b843328e64d348088515202a1a143338779289e40343ce880d26653bde252807d134e02942b6849f01b23b8c0388ef7134e3f6402d85331e5e129422d94891eb2080c34694849def14cc25283a30722060413280a7173313bc06049a7814a3efc2998f2f007a129422d847f09023fac7fc821d134e2e6475ac15f010d2e662998f2f094a12047fc821d014a3efc331803d08b60e9c2e681830b8617244329331110e10cc21881cf125a14541799571015a3ad24d3c05517311e9e3d388628a6714cc0218e7b0092037c75a4533837e02947df84a50306170c2dd85c9030a14cc73d849909063fac7ec92cb202214d428c89a7011205940178f052c4e5402538c07313330a3453845498cea1522299c0df0a651e9e9d496408a6712940c081851d6a13bc05e40a5ac6a02947978051094a123c73d803308ee3f6402d848b1fd612347fc845b0306060477b87a7010e21a449d897d202214cc4cc47a78cee0144252848f1cf612347fc82250f4e077277bc051094a123c73d848b1fd6060c0c0814f02c604443d3c30d1f49029602784a5091e39ec019848d1ff2087432b84771fb219fc2458feb08b6060477b901112fa24d405293a3110e3c140a787a7039d3bde252848f1cf612347fc821d0cae11dc7ec8183030214cc089814f274512962528ef71f7e0cbcb238ee300ea01a47ec8e7b08ce11947fc93bf1fd5591e77b8fbf2c86035475a5635ac863ad2b17c18b17bd3bde77b832eaa8b0bcc08c4ef79dee39ec236846108d63fe47ec8feb2c7a129403a8ee301b63e0278fc66b2a893bde25280130b9a0e8c1c885c300d201b4037806b1dc63f6422f845d1ff23fac77b866b2aa23c7c13487578eae13b278fd63501ba3e0277bcf0503163d641cc839f1e5e50647d283470402299e18d8be0894b58bc7fc8f1f1d6a1294b238fbf14ce3bdc06a8ee29def061427380d109c240341468fd90cf63d6422f8067290a08441028e7b00863cba533d6471f7e3c7c252962f1ff2061453384e101a23f64146867f08be3d6403394850422024473d4a67ac8e3efc78f8eb52c5e3fe41d1818307220614197845f08da3f6473d842509be00bc77b826b1dc607047ac83a303020e6480682a504f227540548a66ac8f592473d964701215926b178ff9030a060c9af8f2f0846591c01781c11eb208143408f1f094a0164b248ee309c23f642339484ac933c7c0698eb4a90b0614a425647830a060c9af8f2f2c5e3fe40228e7b043a3c7c2528eb52c8e3f6433f846700b6034c771948581a209bc1468449290a3d62b23c0451cf63c7c75a84e101a63b8a78fd62f1ff2590c7df8f1f007e39ecb22c46d065d3c7eb178ff92c8a3f6426f900d0cf61094b218fbf0caa060c0c08185017658dc01784e104723d640df8ee31e5e017c13c803d040a3c7a97cd2f927495916b178ff92c8a0cbab21c04b2c855916233845f1cf63efc01f964389964f52b1fc3a3072206040c280bd01820124132562fac7e58bca828e7aac5f58fca798fbf2c863d6402c962f2c8a3f64230868d27962f94475889903ce09bc06493f51dc559167ac962f0746060c1cc8185084a138426f8ee3201a0a9413c8a39008e00bab17c20904063e04797804904ae58bab21d63f2c8610940239636ac8758fca798fbf2c763f62b20c461089158fe14884a4ac7b1db497f563b88c20cbab1bc183030a070403d802e9e3f3c7c9d25635809206040c28257017558ce34986be9def060c0c28ef6ac63194410886b2ac5717841dc87ee84ab01ec12a544183060604a205625ac4a3d041118f54ac4b08241088f7ca76f39bc2318a6f2a1239ca968c347040e31d618d8c749fa329bc73b4f89917e2482767c1590a764eda74ecc17019234c2501c0a714063a7406f80d51cc601a47674a0381ca038c06e8e4f00d23a3a4e6ca03139a117c2348fd094073ecc7dd84631f6d27367c48fd48d8318dc31c802e889b19bc022848f25a1029e36080a707460e441cc844d037e0704131949d146e273411e8a0314e257a6273829c9407070474c83992c4a3a3c1388a38939b06044e581bf01523a4a226c44d00821b0422680a7030606040c2802f0c6e273404682c7140627640c98a10aa0314ec56b54e98a322b7a501d35507220e64988951f03ba51a4a4e49cd940606040c989cc9f1311747f346c1889a12942e683a30b860e64332875f09361b0434786950d263e22a3ac0432c5d3ea63ae86be9e67060c0c28423008a00ba4dcc9b913da06445114ef7837e010c01749519e664dec7d4444d889a254477b52cf83060604026830d02ea04427b6c48b1ed9254696789510b9a170ca3a869309d951d69678951094a1d7c3328f8d267b120436052cf874612943af866512a2)) (q (ReplayFast.packedGroup 6 0x3d1605286cd0ec239dc19784df14de19bc7a24ded8a3237b27c0c31b03d107f673787611cee3d9408f8e6b14de1954a04893329fe397c0fe955d1cad3d1621183910b764edc00c811b129f13243814761814a1d347c08e5f1f1a39bc0528f650ec2047c2e685c309da3d1474393b300ce06144a78f951cae09bc03880d09e8b3d947a280a49f033e340528f650b9a170c5388f80a02b062c5fe50118caa11a44ba4f9d8cc63e727fec013007e029a7fcc0671f293e7601e8f9c9fd7019ca064fd59cb63ea601e866327493e9637c80bc9f43008c9e64f9d88624ca49d24f99891a58e27cac68d29c53e3634980a50cca1d7c99e4f69837e01240174f659406011c7fc80a49ea312ac7a6c65508613d06366880d0e9e1cba793c4772c713b7e23b853389924d4208fc0a5023e3c9c2998f3d1e72029cb1280731dbd3cf679e8f7d043a3c5a79ec223042a3caa76fcedf0a673c9c2998a031cc639dc79c82171cb53b7e7938f3d0446036c76f4f3d9e4e3df410e8f3d1e2d3c9e7938f3d94063ce60248fa49e4f14cc7f589509da719947d44999a68a09524a8d54f1e823c5c1018e62823f029429985cd0b860e642dd85c904be26643328761023e3b4c7a289510e1e206c7b48a791e4e3d4435f86930ac23d8479e8f390732170c387881b1eca3e347a64f618fe63d5620588489ea3097c08f8ed31ed23c9c1cc85c31e8a2544387881b0b9a16ec2e48f550cf21a4c2b08f511e7a3d8479cc2031e463ce47c6c5390ffe38d27b0cf611eca3d343ba87ff28f251ca7a8ced31ed214cc3b08a790d8a0e642e18f4512a21c3c40d840b09ea213a793cf5104063c9a7b4c66504b21d847aa863b0e0e3d7627786c49eab1994a374f458ec21994a4c49518e9a3b4c08f8f5d040608344a84ed38cca1d847ba411f8ec219947ba8533023e395c72f825f1ce61d8433285c307320e7c2e494990aca0d447438da3864614f46d1411f8a66047c73d8a78823f097c3b086650306170c2e4949902ce3b4c08f8013028a58cc2b04ed3891a1b12758c051094926660528e7b13313a3e4b18792933314cc78989990a663a3c749ca711ca53a3e29981811d8e3b4a4ccc5331e263a4c4cc801300e63a3c0698f451d6126662998f131d2606044cc8e8f01a63ac4763c25d099e0302749c25f043a14cc7898f551ed2004c0258e9301a626647634f6984be08742998f131eaa108c0e08183030a00bc0398e8f01a63d147494f55843a3c9c2378f131d4a109412a9637051a011c74780d31d251e9e3d38e771cbe083c7334a7994f2396c72f82011ccd3d160c08185277d3cf679e82031ed13c6e02794409e273d547ca8e769d1f3b7c10e8ec68f4f1e9c7cc4a7994f208641068f1294f33d141018f1a84bf3e347ce825f002601cc7fc8e8e84bf3e7453c825e9d1f036406f8e8e9f3b3e3412f84971eaa39ee02684a48b33166473d4f559f3a3d541018f2a9f3b084410e8f129f333e841088f449f1b097c24b85331cee3e3472f820f040a399c9678e5a9f1b097c2998a79002601cc7fc8e531da703547274a7988fe17342e18999289a13b212fc53307320e7c769825f1e0a39dc7cc8f8d1cce083c72f86a1294a29e4a154f998a66004c03d84a51f2b397c1028e5a9f1b0cbc12f85331cee1ab43b383a30732137c2708e531f1a397c152820505b2096472d4f8da982395c7acc18b18b13c16042832e9da70cbc0428ed29dc73f542308fba9da70cbc299963d1fa2013ca8447a7844a08347aa45338b9a170c3d38ed300da1ae429986a1133213b2299c7a70a663b4c0368f8d065e3b8c78286b90b9a170c9de946909da01b41cc839f28ea3d62782c1c100da3ccc4e68425008258da771c7610d2a50f2769cf8d1da61e9c782853320223b8c80a4f8d9da61e9c78285331f1a404424d90149f1b120c3d386b900da26647c64ed38f4e14cc9ea8ffd1f2a0cbca0e876705ba0b7c1468ed29f2b3e8403681c11e663e541cc839f1f3211a4a528f591f3a51d62aa8a6aa83b120c1cc839108221d9435c85cd0b86507414684eca83b01b40c280d105b23b4ea0e8ed29ffb19943b086951ff94f563d38f050a660e441cc90111f421d849ea8ed328ea0b7c208849b0ed551d6034818501a21d840c093132a5e2c8404586c4a83b097406a8ea0a7ab14cc3d38181030a0354750803f277f097405d47a78f4e004c7fc8a029f333e847cc845f1f293e96338826103b51e9e053803f1f4a060c0c293d5005e07049df87a6a7ab0e642998391081a40324f6d3d5032a068c4f653d593b2065c552500d830240329dfc49b2a0906b650889c9035a288a80acf2b04023d52808d0110436083c78950119e3608147a2500da01a28440d489c8a01b064c0cf89d89ff3133c9ea4feb8cca1a54a5b49eb830227ac0c98a209fb32bdc7dfc9f3032e28a2299c1710a653e9613094749f031d342764f59890650aa797c49b0d893c1602184a48a6714cc009803f014e06042e185bb012a39eca07840b16413b8e3b086c484bf1d84332825e9cf706049ec46c18306061436049a7872216ec38487070cda1fda4cac183030a1914323802e8f4f52747be89951e8114ce22680950932047a252c2592c15029625280a50a663cbc3d38e7b0932126c7fc89a704363e940208171023d269e25287a71cf6120c7ec849b1ff2) (q (ReplayFast.packedGroup 6 0x1764aef4e7f87825832737c46b28ad399e1db95f09cb7179cae84479809e11e272bc20b29cd24c60328930923f1cdc34282750d961c5a3bec181123d077e33881de860f0c1c3be46c98ce61b22729c0512a8536361e08d8c9c9717d4b094c75892a53c237dc07b28551bb63ed8181079a1fec37d86ed0b9e143c3264bef8312588c05f4bd787c6201a4e9c5fb2b0d269e41d9392900b3abc75685ce86434b8440488050b5a0c8445f499590824cd215bc3d70e260adc98e4917853a0a8404c95b4918f0f0cac7831689a314e489441df809209840ef44c5898a13442e74715806e19549d1867f0caa502401b893512664cc49d484330ae626b21c0c6cb0e290dfe1c0837f122d1ece01a865727451df6076877c8f1f0164a2147858caa543ca2b4761a662221ca7b46c9809e544a2e6c65126c5166601e86630865145e2f584a327e512be10794f888fb01ac07581650291115e81f81ff20791126897913704064102172c183030a3da211dc7f303fb187c423410f88ce11b47d940af8cde3dc201ccf65014a1d9c3b08e77023e02940578679021e39bc01c801300a64edc9fc87611cee0294057863b0c623d9432a86571cd6396c12c84c90e0d00e608780af0ec239dc9aa8039009e29ba01cc0af1eca043c73781fd0cf200e44718448807302bc31d86310ec239dc0529331110e269c01c870683fb019c0308e931cbd043e0578457021d05ee3d5946c821f02bc34c8e7f0d3a1a8472f863b0c6219e43b08e77023e02940878ed71ce61384729827900be079c44892f7110e24cc01c93a10e0e1324735410f815e1a641cc869d1d0e1a841cf8e5706a2043c2708e52821f397c1918e7f07460e640628279054a4052057c7611cee3d9405285c3073207f473f80af08b608ec7358fd108d239cc087817b287e11642a98e8710363d849b28e8a82f702bc3b0823b1fa239dc73584691ce64d2c72b84e11ca607f473f811f07460e641cf8e6702f601ec72f82a5068e09e463a417b9cce043c11d8e6b095e396c01e80af0ec23f4473b84691ce64d2c32a845b03fa39fc33d811f014a0e641cf84590aa60d2c0bd8885126600e40e786b105e61ce429782e52c0d05ee3b08e77015e08ec73584691ce63f449a58e5709c2394c02e92f7290611f2087c23b1cd612bc72d803d015e116c3b08e771fa2138472984691ce64d2c72b805d03fa39fc33d811f1d06043c7338b83110a4bdc4b294831cbe01eca1585370aa63a1c3ba9492821f3a0c11d8e6b095e396c01e80af08b61d8473b8fd109c2394c2348e732696395c02e8655083607f473f867b1eca047c0ba8517021e0de4205817a821f1094179810f039e58dc4428e5f25ee533228bc1b70cf6060c0c08113022a004c1798459039e14dc2a98885110e3a1c4b289350eea1ac449487110f6512be0528e7b1ec911f6a528e5e85cb1fcc745423b809e02bc05287611cee3c9c9db40af83fa39fc7b280a5015e096401c8e5b110e1d8473b811f126a4332057c1fd015e39fc2cc878504760b94735848b065d0b963b08e771d06194c08f847d1cb601340ed423b814a39fc3b08e770b324cc44d38709023e1fcc0bdce8b0e723352057c0a503fa39fc3c287611cee166499889a70e0e1b2438487e312c2221c33d8e4b023e0e9c2e6818302f606042e183990b9239cc3c789332752274c3f98e8b10321ce44ca841b0caa3aa472d81b7007a3ea4a368f4d0866073c1d882e50bae145428b82f32ae2393c11d80af2af212bc5eb85ff07c6231a4cac7611cee39cc05281fd1cfe166499889a70f0a1c1c3c78933275219ec4ca49d38ec239dc73980a50cf6274c4cace6b009e26547938e6f269a51ec72b80711ca5274e74186531ce6060c0c085bb0b9210ac28c85690a6a1e540189544934f13245f7478f9ce61d8473b867b023e1e3c05245998ec239dc33d811f014a24d42cc8e730f1f4dd474594cb27423a0c73587f309921c222ccc9350ec239dc33d811f014a532c74193751d16187ca168599065d1e163b08e770cf6047c052864f0cde19c43368e6b1cb63a0ca94847d807a060499888870ad210cc5c181cf1ce61454a928e6683fb1d8473b811f014a060436681fd1d0e19f423e87851e823a0c32987750d6a24d4998888712c200e44e98e6b134e1c24a3087e30ce21e343c78e5b0a2a146417982f71ce604540ba8e669e833d9408f80a50cda1fcc38287030472096425584c91cb63e747354ed78aaa3b5a3c2c0a50ec239dc36681fd09be0e7c2e48e6f14de4edc23184230cde0064739864d09923db43c2447d8ec239dc0fe8e870cfa02943668f65023e170c1cc88170e5e09bc14782931cbe394c02f81e71122221c01c847d09be274c537447d9e8a11f20fec4df03f92fbe73589a78956133c7a6803b1c9d00e63b08e771eca047c052823904ba00e20fece6f1e822fbc22d81fd1cbe4f2c05286cd11c6221c4d387611cee3d9408f80a513a6590c11c803984b2393c72d80391259269e7b2811f014a39ac27789a7047209647ea41fd814a2fbc7378f4103fa070436683910b76108c337811b09de1c0a7a2cf65023e3d127a0cbef08b63d9408f80a51e823d16137828f1ff2397a5f7c7611cee3d9408f80a51e8a3d04137828f09be397c737868100ce079c7ca889114de4edc22f888713a600c45f782391259) (ReplayFast.packedGroup 6 0x476eb5e8e370dba207c04b82a705e60b641f38411077e300c0e491db2bce0d5c5d556c386423522b5ed39107ca417cb0d83bf2d7a5b0660796bf83262e92b5ed39120be0efc71b881f012e0a9c60196bb8392579c5e656b9a816091a601cb9503262fa25d1cc0303262e8a194c12d06515ade5a2819917d12d4e601819916a5255660c819916b50c8638987d90dba08a419089550e8d49ce09e806902f1347666681c91a392ea65d48410a3b749cc46091daad6b560446087f492d30eac17d41e5837225a40f256b384ba0b6a1d7c3af272d588698f962317de4fc4b1056b1a11a423c231908aad5f17bc9f953b18d3a4ec2b56c4d70ef55aae11483b110b15aa624c94aaad4f08a468f56658c0e5992b52d623022d59563e18e111a421b7c71c47c3acaa1b6c3e15655acaa3472b51c3cb075136ae33987a29b0f361c6d556a18ce21c0ab1ac0270042034213dc38705c258d413d558587b25612b4fc7830a220bc2b4ec6f72ce61fd2b43cdd52d0e36a2b34d6691b515a6e012801701795a6625085cead2f1e2c2ec8986ad2b211cac4538fa71e38ea09ac78705f904c638992e2800f04d40038130ad270ecc80a5587ab0e1b9ab48c6db2b295a3e318872ead1b0bb41a5568b8d025322b44c3bd08255a1e1aa8d7aad0b1de43e5544187da5102b41c6930c995a063bc824b0f95577eaef8d3307ba35326c3cd87105a369ab3fcd37105a351a194c3dd0f620ca44e9567d84ca012493ac66b03b90a0e40f871324e909fe141838504fd163609f86070b1959ee5db95c71035552e028954aacf30b541f3840eacef199c3cf435b86b6356c1b08d8686b70d5c1ad8d62aceb005c00f808cace709a413296718092556ab37c4830ac5550ea7b954318f959b60138019017959ae6d48e3d2cd31ec471745598e5a15623cac3e705aa26523c8c70f263918963ca86250f21599e32b81ceaccb13b4227850284930eb412446cf8d9e13b2b31c0130225598600e8013017d597e014801b0175597601f94b2acb7117c7fc48cb8972232caf656599d1a1cfc73e56579d0a1f9473e56558dc23832253c2330166129ab29c4cf0e115946356874a8f9f190c31d87ce8fe31b743f8564f8cda1c12b26c69f0f9d592e0e181c10539591e0669646ab93182440d4325ab920c924aec6710e0908d63f08234914b22944ae5649854201dc14d5647853e58840f6802e8ab31564276556faade31b41628cccaadf0af41658d1c854355bc15050cda19a37529aec5eb26b9590e1888e4aac831de4363879cac7314442e75637815a1b7c2eb9594ac6b07841a35613abda502cb09563391e623fc25b85af0a351fc61db824928161fc2b18c0a32659584e05686e1048d12461148490ac1b0104089432187c2229c190560780e2050aadac3e92b69581611482449ccf21042084491876e399ca058490abe31a743e555df87b20f846d655d787d21bd2ae8c69f0f95570e10d91feab7f0f7c1f08c56ab6f41ec834821b210156d641d86f4ab2b0ae41f087132b293d867b08c9f0596374aaa8d551239256fc8475551aaa2084410e91b2ab1f17d498f825d0ff5561e4a18936aaf301a4036829aaadf1caca34829aaacb04ec379555da12a481c10191d2aaa341ac1029078a90f521c6d4469b8d361cbaaa7c60b1032205c39387bcaa9b210404b554581923522aa1c2b10596351aaa0c21f0446082490455318e5a25dc34f877eaa5f0b9c1a35529a12642543f290909f4b3e94131552592f24b844e95513a9fe39a41108e78aa0316cc2db84eca9ff39947b782251efd53e625184eca9ef0ae41588ccca9e300fc04754ed83c6369aa73cfb12016089474654e38d221f2aa67c0690122533600a80d0a927144c2e74305860a0ea2a43c35f16dd50de34b94370f9552161f48410a90701dca26409f80e2027aa3ed5c7176e2052a3cc06d28d151d622d86b48f5f17ec7b447ad8f5a1ebca37c92929d9517603b94cea8872edc99b81f500ee159a866d0cd1c7550d6a1a8daaa8831f1440d543da60a046a37ac7212819105e37a8416a86b33440f18d4aa85b04f42288566a85710b425c4321864209f2a0ec06901214e169c28d46a81b182c40c40cd819e03329fcc27b070e0caa9ead13b2c3247ea9e6d3f500264fc29dfc07703f14e160648c50a6eb17643f74af58bb21fc253bca7514ee1932579caf315ea19323e1c6dd1a191ef63e187bc8eff0a749ba82a08ab31f749c285cf0d3a1dfc2ac87cea6c74d8c0c453b7809255429d9c07328b94dd60399468a6c7011c05f533d8312011c9f8533b87de4cea994cd490192314a1e1c6350c621f3a180c3c306014b9649993a928f54b3e0258440a3e71dfc326512980da07d2180c26506020ea2866c82d1c6d40fe2ec86dd0fdd3d8616382cd19991ef63de864c8a17142c29a44918dc23d82118c231092140f60249540a02f1b6c97290158db658127eac78928d93d8605682488e371c6c38e864c856f209c15b471588be1c523c2c46f0f091d963b28f609f671a04b184f9580b2521a7c6c46528f93dc6331954c895f11a42574f6d88be50d27b4c3e12bad173633d85cc9e8b194cb164f4180b65902537c3ed2b85043e0878a6e9e4f0f2cadb4ed7841e5592756c05923e52f5e2ff8bd693a70f744e94ea980de54c2749c03d202d3a1e033956e9d07))))) (q (q (q (ReplayFast.packedGroup 6 0x2fbaa1ec6670cd60c5a195c3dd06554fa63d88dd086574fa41954bb3976602ac6e253d587ca0f9c99b538f8c1a4e429c2c1a1259f06ac5c4521d863a3262595c1b103422caa175d54105d6082c110907a85d75504840820721350ba617483a105d6524a90ac43d003219328ffc6390c8e1c2a8fcc6712ae5476e72983150a6946e600a801301a146de3378438a27719bc9674d038966340a87cd63f014d4336037907f808602425c0cbf9015a02a45c047bd8f7a206a837c0432839361e0318f809ac7358c7b08d87040a0874adb4f619ac6089410795b69b0f41b410891b49ac7358c6c38201043256da6c3d2090406426a6b1d1d5237208348384d5b9ab6358c102821d20fd358e8378211236d356e8f290b7040648526a3cd4723f647fc11290789a8f351c847820f210d351e108820d2451350622c863d0a25333607b81050199319628493f309ae158a44ec89d199a0ac41558c64999b338415e8c7697ff312c2b78c4297bf2ffc15a82c717bd2ffe5ff82b117c526ae0ce89aa944717542e985d11c1122de2e284ec913b0b0415a82c718c51ca68a6909901a643e2393c01f00260462319c5fd025a063a2d6c6490c6e1e8a1d7d5f3113a3da21adc1c9057e474a19fcbf503222d2a193cf69262a4052141d3150fdd08d611a8ba3064e04049ee4235864e08d414183ed2d0e0fbc16e838b1ec22e8c3058373227648bc06290cd27aa392caf7866d199e350491493ad0d7e1a4440942838b5a0c9c45b83af06b62e8c14183c923b608d43ee818126164ce4305947d1032205c393872926520cfa2d6c3270b5a08d21d7cba305060f2419392d9144608d43ee818126163d84305954f1032205c31886330e1e4ca41d74283864e2e8c14183cd27ba22dc6668d470392433419382df1ec22e8c8e980ff03ad351e67d819f17e933366b1819f181d314609d81ed06990a0e5d1957b046a1f740c0930b0c16206440b87270e524ca414148b7993e067c5f44283864e0b7c7b090cd0506474a19fc373064e3d848fd8d5b245d0c9e11a83e9064e586c9c84283999e0a0c6bd432d87520cb414d4285867e0a12193c23507d22e8c1df8413046a0fa499c943d28fa1f745d183bf03024c2c305881727261c9c39493290f521c3c16c91f906a64b64a7b837502064e3c1938d7b199e35246d48e3b1c1e38840f186db0f164872193d5431a8e4e146668c511b0e369c6bc83df04fe0b8c45b8326a9ef060412895fb075150f68fc836f27214ca60c0943ca2774ca489d54ed82061e8aa1ec5f52879533633a879ea86b25546ea538f82061c32978d37306850ebe8668e371baa38ec1d78e0ea41b17bc0c451f9846a2e8c1df9484901758d4405864ca3e701a4a66808ea3b7374c0cf8c50954b2ebcb034a239446067c55251738e721cd48b34d879a8e53b46664d5b9b0e50d4b3f882d03c6327a6a0c2050422470484380432ab6077433887f49a5b0fa4b444c03808602325d7c025003e03425b1d30523e6173a4edc3571b51202e7d0802901a116b699c82dc85ff152433a89da85f7182c26f93928507072468f427d8f020bc211ace3d12aa375414183c12722417c11a95892a862e8c72595ef02063c9cb1181010cda025caad8171049607dc35f9551199d08d614183c12722417c5d181811c9657bc98f866d060e09f41f38235099e1c1a140c1c9199d09f61418ba3263e028c72593912bde1b54080878704fa0d4cab782ff1af509f614183c12722417caef8ba3263e028caf786d51c961e1c0808e37012e0a9c1408d7b1a3e35241d882e30fb21c4c11495f316c6226c44f85ad25c2229c459880b04fa0c7417d428199ee34cc6ad8c190e2608a41d8828097472f340c98c5296c708a417183b122e60354a934b5382fa05fc5c242ff999e347c0e482fe96730b6420942ff87620bfa141c955050637523d2c66d0f4925560cf8c5291a323440d4819f170923465d78193184d0c8646889d2850738ec14183212b1238dc5b195df17464b644aa83712a862ce41d996c51a5a56646454b39a3b647e46a4881f0e26078c9cb8b39186d255640f8b5312aa1c4c15c85dd0db656549cb874701aa0df49764ba3903e2e8caf3871329ee35046014b63903e0dbc1b58b5327b2550c38983e125b2255436d9397263a0ecc2ff8c0e92ab30dc0cc8b6285070c84ac483bd1c6e025c20882a707ca0a0c62a8d4b286a1c4c9c78b3885070ef420883e5079e025c153958912aa0a0c90696c525e256640808d2cab33207c38981e31672040460752f18202322a906c81f18062e8caf387131a83078c6298b3981925844978827e8507562404b82a7077a10441e783e512aa207c1d98b3925b2040c8ed82e323f20d5c14196971a8147e640f8c7d2bba32e28edc81f1a6657746cb4b3998062e8caf383570507078c1414955903e2d4cb5b93d912aa1c4c0f192d905060d7c59c8b630bfe5662141c81f0506571c90643219c6e4e441908371271e38ecab78d1f23b6040c3868ccf1af61b740e48e210f1647e446092cca3b7300cb5d96c0864338ec9c88e37103e0c845fa81930bfe2e741df8103082234441f38ce71ed2262c4bd8e83020233ba190d3911c6e5af48ed832107ce586c2088c0f077e5afa190c3b7103e025c15383212d865b160808d5a86430edc40f8ba30642579e5d581931831) (ReplayFast.packedGroup 6 0x3d5c1a3831b041a3262535d4a514d61bea9f7c05702ae4a3a311cf6f1df2015c0ab862327de4a3ab9cc4e11dc9235e7c5934b0c463dec46b8934ae6f1ccc26f8f86989b1f843ef842518995cd6742895d8a6a37b2130c7e10fb62574381826109563944b99c03b1e99001636b800528d952c62968120a70310343e8494fa962021a2a8c7e10fb6154431187312e624e044a7900eae631f843ed894f1f05214e02d8852ae5f155cb96c7df0fba1a7c3e4454f809a153ab95c7df0fba5caaa8cd5191cdd57c63ef87dd2be15cae34e85530f915ca632a846d28b55c9e7da84df1f895c96328865320263b7c7ef57218d0201647b986550d6a195449a893b266221a4a2d928f0a2a053c026830d022e03ac0a88ef8a99b1f7c3ed94cca6c301c49b054cd861e533214acf5700b23dfc7ff9423112e038475988e90cee0a549e58fd6a97352e47eb84e101b63b82a5cd18329725c847ff57239cf203947bf572189ce3b829afcfeb1dc201c4075935f01325c7e06f8eb2ae3b1f7c3ee87c90f9614dc18c9439a87225cab41c7e10fbe1094b4153f18092095c9f854d388ce016ca69571b82ba4a3ab8cc0eb02d20522b8bc7e10b960e9c2e085b91f923ed4b8ac4252761238601984672746053c0b188e101a601c476e570780e22382b81c7672e053e56b70842b0e625c0c7ca8f4f1fb6016432887331fba1a5c7f093b908b611bc090852d2e0d3e56b70867708461f842e583a70b8216e40df93b10d323e5480e873300193e56b70869908563e548078f5f0ca201649dc846f2dd25c1a7cac67708561cccb859463052a225c75b886900663e54b748fec9f2b11bc7ca571388ce0164a6957118eb61cbaa84c6810ca625f43598f9f0e6654247d3493f8066194449f570f896610c2b86c52b0f395c2e7a58f4f1dbe3d6ab84c05927715c0e3f087db2e055c1e7e98fb91fde1a64b7057058fc21f6c39887331cfa5c0e12c895cae03137c740528f88da4a3ab7fc059084a1f843ef87dd037e5b84326864f0cea5bfcb8097050fa6154cb8157059f023c32b81c7df0b821f742e387cb0ac95c06b7f87df0fba3c0c8038fbd2006055c3e98037010e154c4328fe9266239bab7fc7df0fba5bfc8038fbd0fa611ac2a98fe8adff1f7c3ee846f08da3f247dc85530fa55bf6233846d1f693d263288f48adf73fa42338e74adef0c74b7b56f99f9a118474656f78fb61f746c48db1104636cab7ace891fc211847e456f39cc23d3c2308f4aade30e4c1cd87db0fba103442456efadde39d47e984611f715bbeb778e6d08ca3ed2b77c45d08d639c2a71c7df0fba538ab76cf9f08c63e6ab75c52f0f395ba633b8478adcf067c0c98bb091a34f6c46856e5adca117c2318fb8adcb3f4c2348fb4adc705949fb56e18fc21f7c0df84230cee19320f2c2730d960792a70c7e1074a0e6c3ee94e11e8e3e5c34094bf29ca3eac3988699268a1cbaa70c4250fc21f7c0df94e10c9a19e434c94fd27023f12b6fd00f297e3f02a70c6710cea5b7c3408f5b1ec61d04a7056df92e2532c80956dd8cfe1a047a756db889a3f12b6cc44d1f4d5b5e2268fecadab5b5476d8ecd14823ba2b6ad3a925ee395c7af947b1e9d5b4e7eb8fbd08c239e2b68c6550ca63f1ab5ec3c12d7941fe036907ead9f195422f9408ad9b146432f8792ad9314e434487b6ace30c34a0854a3877a0b5c20947bd87d61ef2003c53b000d4efe24c9504a53b012412b81db0c624efa315c30f2ce1160ea7d853b0c56160c3c98961121922ee0358041294522e6b66929d216918a618d8365117222ec97b8628917722ec45c896125ee5b229ced39d28a94a7693e846b25395b36b6690bf08c24a12b66c45d08ca42a2455c06704e6508c45582cead97080490353c984ae394a9dbc257276d25ce34693c8928f12cc01d894712e55b263c9862b0925222e44581cea0b71a144944d79a132055482d4d1d9a3a35e2b63d08908ba422a702cd130dc238125c3c1ab170d5b1630095b2ad871c9ca9d56c1abe65412b5fd41d09d94c8e28c9322acc7007cb314c738dbe31ca3fac3c10fe95af642187f6ad770f04421841285870b0c1fe56b78782210420b568986aa0ff29f5c7d904524fac7b456879d061e2caf055e7abce11b42339230ab1f0f2cac7423b8ec608ea3d9c21d0f653e3601a8f8c8c670f6c319567f87463d9436a839104d1238603388e08ddb17d437656098bce582248bd64b122d585e03c9616933b26744e481a7134126760cb819d13392b5e2aa9606956b06cc4cf49ab834626aa558cad7156a15bc5584ad78aea15e456b546b838251aa1f8c3f1075122de30385628b7b16f445b560780f21162af9c01d002602ea626c6a10c993116626856f188955beb308188862b17d418a956ea277134c89d55e7a46a118491e52e5a5ca1732aefc5cd2bbb50c47a055b7a4ee42ae85090ab216d5666847908908be422aab9c63108b155be1e387faaab7009400b80beaa5f03bc0895513837e556aa7fc5f50ff5351e6a394fea79f0eec9e7527f8ede10326a3d513043e088c7d14a3da9fe54ba51dca3d056a28ea175c2eb1a8d49de93b927f08c24a52aadc1c304c9553e93b90a12157117c855527788ce11b493b552f9eee39947bf952f1ee5550e338870aaa831b547b2552f80b63db2a7bc13f2a5d51f62fa931f0132)) (q (ReplayFast.packedGroup 6 0x1a9c9a8865d02420cd4b7787572df219aca9191e72dea0e4c1cd92ff299a1db4207893c928b1f6c3ee946690f3116c9a781208cbb001c22d86a726a20cd4090866b2dde479cb7a87e10fbe1f6c3ee81bf2a461d5c7ee8fe50ffe21e434a864d284a197458f8fdf0fca3f6a43cc00708b61a9c9a88335024219acb7791e72dea39c4a918fdd0eae3f943ff96f32c7a3f741d2839b0fba0a747bb820929151a9e090845b10f21b14a7986a68eaf187c3ab49418ed2212243cc121000e0cd4b77887909fe4bfa43cc1210eae0e6c1c9887908264f7446892d9020255ea49ec7dd08c23f147b98f970ffe0fe410f8ca690f3172c2dc9703276e13523abc7db0fba1da442346a78b9616e43538e530ebe1352353c3a507261be43b682688243048400383352da639e47eb84652df655acb8f4121866a001c317845b02421a9c73884630a5a39d2353c46708de14b47e9462fadfa39c422f8e6c8c5b0c34aa545498fb61f744234007866a116c021800724ea552c2a48fd72dca154e0b980948a93001caa5804324ea1524034806b00da116c31780950c5a3ef42a98efc8c5b0e6c1d2829b08be11747bf8ee11eae3fa413881770c5918be19a80072a96010c93a81d70a9201a412b862f08be3b8406a8eb28c5f116c04a8fbd02e65b92003c45b000e02522a9c39b074a0a6c7a58ed91ee609c4105962e800f152403485c100460cd43f085cb0fbe06fc00385531fae19ac353864c8aa7152403583351dfe01b47a780691db6053c179839b07425b743178f9b02ee154a317c353041e0c6c1a38be101924e7a003c549029e0bcc035806d000e118c31788790eae05cc780487982e63d4a3abc31b041e4e72317c1730aa70cd418696ec800f1524034806b00da014c19a85530c5e3b847ab8f030eae09bc003830d1f45001e346814f063607ac44a88770316001c0b98fe88eaf3c0c7ab8ee1073617043f087dd0742171c3ab875b0e5e0b7434b837106a2401c2b58fa30a7e0c7474e47578b82172c276462f8a9201a419a845b0b96170433587568aa7152403485c100d601b419a85cb0aa618bc353c68f09d918be1cd83a505363b847bf8f571e0609c4316837103162f7a316cf031eae0e6c1d092d11f45154e1cd83a50a9201a4036829b00461f843ef81bf0c9a19ac0e98f7f262222722a4c04308b6024219ac45b066a4334316452ba596400a19ac3352e8218bc7de85c1084a06fc2dc87e10b960e9c33b93b1200e31347ab954b05e60c347d1808327c90cd6317845b08de14ac2a986ad04461a9c1128211066a3ee47b98f971e965c0cb9594cd04aa529437d8fc11f923f1c137828f063214dc3ba88791f890cd621284430fc2172c1d385c10b7206fc0288e530cee552cb709351024208e462693b105e61a6425585152e163d1c7b38f5f0a920cd47b189450d531dd47474553888606fc2a98e530cee5b849a88239189a19e434c84ab0d5224f4b748fee927b5b8434c86790b8210940df85b90fc2172c1d386772762313422187db127a1ac47a487310e761ce4b988eb11f2a3fb480c8fa70c3e4d0249ed3510956394c11c89351266250497b8ead127a1b9e36587330dcd24f676f97388d535c2c7af86cb0e66561c7a445539f721aa47e397251e96529437d831909be14dc2a98fc51f9219ec49e87752a355c9634084df1f8a24f449992f71d5a138476c493d8d623d2439d89199f821aaeb818f728d53109422187e10b960e9c2e0839b0b720e840df8675299a31349d8971706923e5c90e8f4a8a5718bc212844308b61f842e583a7072617041cd85b90fba0e840df864f0d56194462693b12e1614ac7dc96d12e2e3f04a66823b2e060d247cb8fcd081e3dcc18e83f9191d14ae1cd83a12a960484b92830f0a560d247cf921d1fe518b6317974108b639e47368e5326a218b435586510d5239f437c8cd48c5b2464316862f1cda5b8434c8e81037e19dc6268e6108b6048428a86792a960bcc72997411cf20e941c98edf261a24f4134894512825c144b189350d62083c3c98e69061e3a1248cc1bf0c5e39b433b8c4d1cc206e4b7086991d02170421285b90fc2172c1d393b11d1219e422d8edf127a39f44a186cb12321dd47acd2cb1d0924f6b7086991d024d442558e53047219dcba08e79074a0e4c76f930d04d239f4b8283348c5f06fc3ef87e1084a18bc32686990cf217042dc85cb074e4ec4626974308da195420d845b219a39847448e8109c2395413c805f1eb2399439d820b127a395a7acc1b92e0a5c0c73e86cb0e2e252c4a9946d11321dd40f38e85041e53347344b318ede3a32317d74308d211b422d82758cea19c432a841b09c209d4029807900f601bc72c8e611cea39f47428e550d02137c74086cb04f218bcb958e888c5f06e43ba83230c5e22640f54275809a137c27086710caa106c8668e751cfa3954740873304ea035472842758c6213848668e5515ae396402e84df1d023d6427984f903162cc406088d104ae12f47328275180d2cc633a8e850c6211642a98e890eea2b5c72c8e810ce239f429b8b31029e04040ba868317da304c1ab8e6896633a2472c842507360e84ba28e6906962cc2ba2c1bf061a075c05881070b453d667ac8e58ae875d0422d973f219a39e2ba0c1bf0cd65a0ab9fc4e12e7b0364770573b9f460e6c1d08f0314d6) (q (ReplayFast.packedGroup 6 0x1c8058ff7203e3f3432a8309203223ac7c987410d5e24cc9d484e7298a018477848eb8612406432a80070fc21f7447586310e5e139c137828f1de23dac0308ff9277208447d88a1b1d1923ae32a800711d640f476184b31e9a235499893a9126a24c4a048f1116023a74a418f6a9d3b083c1088fb1188e3a32580c7e10fbe006c02193c51d1a08447b548eb806200ec0ed82571d850c2679c97031d863e4c06b84e71de10026475830900121cec39987391f265c0c80c4009801218c447583091602048400387dd1c8637e466a87ff0932539c587c04d254d2c063ee93651fed0c2647587a90e1e048422180090d4618c434480070b82171c0fe8fb90ac219541848b011fda1ccc3578933275224c47808077066e5162580c7e10fb61f743818a3d89e2211a184c8eb03fa3ee432a80090c621a2400387e10b9617042dc87db0b8e3e7c51e8f392e061c0c4028f7b095600ec110830929f928f60fe88eb1f721954344841d000e3fb439986cb0b9a24cc9658ff10eea2c0449449979f4e089473e48eb82423fa40fe80070fba402c3ff88eb1ff63ce4b818eb31efe1cf46fe849901c239e2475c7ff0e6a265a004c8eb001206fc3ef87e10c9a006c0ee8fa10242110c74e8f5d161e0c34aab8e7d2e0628f2587cf5d061a2c3a7aec733160d2c3e221812100fa28f4b818b0f1f4e08945294a3d9a8e294c39d8a3c9d3b006c0ed95571cf23a747fd8f392e063acc0708f7e9d3b2c1c6f8c7371efe095cb8f400991d604843388009161e1ccc39a81fd20152c3e0908ffb0e7207f480c47e98932154a061c225006e05749d14009824223ac33886370c9e1a2400383930b7206fc0048ffb1f821abc49a893326624ea4498947b1e0e3b94026816901d601c401780991d6e00ec21985150312030a004c6cb024223ac33a864f0d121074003800903fa1f6c3ee8df916023904721858b0ffe389c80590250f1251ba0fec7db0fba07f2004c6750c9e23ac09080070fb61f7400489970ffe07f480547e78fce1fa47c48612932f1f7472140098d961a2420e87dd0d5e24cc9d48949126251ec00489290eea3c2c7758071132e1eac6fe838119b212641378e8503f22b9e1088f62932f37c44d684991d09002634486af12664ea400494c491d71a243d481210886107400385c10b8e3fa47dc85610caa23ac33886751fda3fc439986cb0eea1abc49a8b0128d923ae32a80070fc2172c3ef85c10b721f6c3ee85c7037e19344758fed1e725c0c38188051ef612ac01d873b128b543c21848eb8e661b2c4cb8b0f15ce1eaca3741218eae125c090866b08861f843ef85c107361f741d085c7037e23ac4a287a90ac24b2c51d8e9d26f63e7c10f8cdd1996296c3d8864d19321a541a44e9d8eae125c475894502424b2c51d85c10886171c3d485610a7251cc47193311d3a3d74737937b1f2d3d7609089450b82110c3ab84970b8e1ea42b088eb259628ec29c8e9d26f63eb274ec21f199528ee2e385b90a6a170422187a90ac23dcc7bd86a71f1525164758757092e048433580070b72171c0df92cb0a6a28ec4a28e9d1f1e003479c80e11d7d3a763f087df0d22193435f875f1fda53a48094a3b88861f7c2e087dd0b8e3dcc7e4869127c23a747a549458eae125c2e385b90cd64b2c29a88eb0242110c00387e1074a1f7c1c985c107361f740df89450d221f2c3e493e10c9a1afcb1387550ed20cec14e840f147653a47b18f8b1d3b0824b8e4a3b9ef63d4c1048a3a928b1d5c24b85c70b7219ac9658535024206fc7c78ff3204214647ae868f128a1cdc74e4f5d8fc21f7c56f864c928b1aec34a8cc304123d9a475c757092e048433585b90b8e5c0c3b693ad0d7e3dd43488e9d259614d47ca88eb1eba25147e490211fe614647134f5d8cb619647e349458d96170422185c70d22158433c841d0fb61f749688f531fe206e44a287751fee51b47ae8848a5a314e47184f958b8e16e429a85c1088615848098fc11fda1a9c00648eb8eae125c33592cb02421db49d686bf0d223a7433c8f75083a1b2c4758fc71f723d2c7e48659037251cc3ba95c491d71cd4365866b0eda1afc34886791eea10743ed87dd0cb623ac7f88ff31fee3d4c3ba8849037251b47aec40b11223b7c7cf48eb8cd61db435f86910cf23dd475890211ec651cc9bd88eb1f5a226476fc20d28c53ac673788d527523d0274ec0071f8a3fbc80e803728e6238c99885692596406a747d2cb20252f7e2598804963f3f347fb9457204924f63ff800c90f332d4657871318f11d5e003832e824319ac0908b1f0ebe3d72090c1210cd6110c2e585c10936548c83784ec824319ac22185c10b72171c736812125963a1436286bf092e1a4429a8e750ac23a24353c5190cbb14e470d43358ffe3a02090c66b0fc21f7c0df876d0eaa1da474081211d121a4432692cb0ed23a343ed96571629048674687ff26f63a34732839307361f74734840f07f2378a003c39307360e8422d8335000e048433586a726a25bbc8f396f50cba548c3ab88792df21a54b79893d1d022c7c73e89451d0a4bfca66876d069239a420796f6963f1f843ed875f0e0525163ff8944927b001c22d86a726a2197409083352dde1d5cb7c866b2a46479cb7a87e10fb611847e287ff127a3f1c5ef8703163d2f7e3af8b1f928a3f0249ec00708b6) (ReplayFast.packedGroup 6 0x516c28a854e82f73fb481e8bde8187002439886890242110c003817b01863fa47cf86550c4e1abc7a98933275224c478080770eee32c4112907f1ce91dde24f816518050cd69658ff08187002427b80c2837b1f9c65340c38242030c004817b066a200c7bf8fa3000e0e4c1cd81bd0eb2402c207851f87f2326a0dec0c3024200240bd8335149223ac73c8803000e3ffc7bf88e50ec63fec32d897110021b2c30f881d1c9a1f543ed87dd09ee28fc0de8689083a1eac48d88e91e8106f66598cad0baa184c49188ff147e1b2c32d8689083a26b4471933128da06f4a2d87770a3d29267d187a9088617041cd83a10b8e3c0c2b5834b148314fc18f8c9292e31f7465a849901ca39e2472cf7f1f460e4c1cd87dd2016103c1fc87ff194d200e3ee876f0eb6402ca288ffe866b1cc409083810ede1d6c19a8ffe8703001cb148d46866b04848058fa30d121ffc1c088eb1cf2351c10683351ead0e067d187a9088617041cd87dd0742171c781856b069614fc18f8da4866b0484b818ffb0cb600dc0038f4111c6239499894bb08620e04259826f253a3aca061c17b00121cc43448121000e1954061833510061abc49a893326624ea44a489311df623ac7348d47006e0844b81875b1e9a3d1c7d38fab09660e04751826f2539200e39886890242001c2e58393073616e43ee8627044a08843578933275225244988a551a8e39647308b012e061dbc3ad8e8d1d020e04137929d09aa0624728841107f62eca19ac803044a29546a3876f0eb60cd474648038caa1cc4344800710063ec43ff86af1f5624cc3ad93a91a8e24c44758efa90071954003876f0eb23dbc6a38fab1482126483f8f4681871cc4344800729ca24cc9d4893101863bec4758f411cd1030e00387dd018613dc65a40c3800e1a2439894e512664ea449886550c4e295449a933110061ffc4b880c31d1925c63448731000e539449a933112664ea449886550c4e200c40087ff14aa10743b1861f12e2292252ac0072c51292600394e5126a19543ea87db0fba392473e81bd1eb125c634487312bba5392401c655100625c43ac8f0911d6030c7404971a03e3c447b5875b11d645fc7c98e8d01b63bc2401c00707260e6c3ed881d100632cc41184111935200e40e839307361f6c3ee85010932337c3f39679081e5c0c3ad900f1e123d7c740929d127e3aea3f3cc9f104232920bdc0090242001c1c9839b0fb63ef47dc8f9702f63f343f388030ffe3f143ad840f1ee60fe464d8ca50a02208464f48039f7a3e5c3f387dd19b91f9e112820f1cda3d2c184c49920fd05ee0908fbd1f720024344841d000e1f743b1876f0eb23f047b98fc50ca21b2c4b88221126a24cc9d489311dfa23ac73689ad14aa05ec66e41bd8d961dd4a3681bb037a298c5248a5d10061f9a004c0090ead01861a4820d274d002603081fd0011081e7a586271f2d00261038061001204842218fe91f723fbc24f8309192e3d4c03387db0fba13d47b6884d0416102c7bd4c978fc21f6c35c8f7b0e8213bcb508fec861319540038f9f06125b3c49993a90c4e3d4c8bf8f888c4f019c9dc43098442083c7bd869b1ea5081e03080090242110c003820706123fbc24f80430c4e5bc44a2c0431f72195434480070b72171c20a85350d5e24cc9d489311e020c34b7146278b82110c3d485c70ac20e6c1d0869b1ea6019ca108f9f188e3c041a883230a7e3682184c1fd00c1081e0fe8fe880c3002409087db061201847de8fe91ffe189c7fd82071efe1a6c7ab8945093239e46f48c97299a52048014c979eae1ea41cd83a11f460d24106831d192d37a624c8e79006e196c0038de90db61f94218900311aa533497b8edf1f4537a624c8e790fb61f747238825046a34262cd8b770102336a4a2cffb000e1f6c4a28dff000e172c2dc87dd103e1b7436d8d091bd236de12b84d4928b001c1c9839b0fb61f746fe8dfb10461f946db9003299a1042103c1211f7a189c7fd80070fc21f7c3ed8743040e3d5c8bf8ee1128a2adc6fd93c50fca19d480149458932036c73c42078e860a9c0908007040e32bc24c9722840f1d0c00387db0412081c73c8fa3093253346fd87e52005189e00387e10fb63ce433897030e063acc255803b0c4e251421846279efe001c1c9839b0cbe400ca668fa3081e0fe43138f0311d6351c6514945ae063dfc79c8eb3000e23549d4893101c23c0c4758e7880c30c240048689000e1f843ed80611fde3f1432a8df5201e3ce433897030e063aec7c384ab00761d144a24df58caa1a24003873f0d5e24cc9d489311e1223ac7a08e8080c31a2400384e71f12238c4749331127637d403087450d5e19447ba406189ce3e2447193311bea0184474893b0d12001c48c8f5d2ace1abc9dc82110e7e2c0474e8f829beb001c3f087db1e7219c4b8187031bea12ac3a28e9f2e663dca030c05b00ca01827c4c0071262531402d806180c23b7472a88eb1d893dd67728fc100c21954a194df5800e1f843ed87dd0ce21c0c27884ef1bfa37ec4108df49ebb001c3f087db12323d747b98ed100c2531447188e9266224ec357873f1f063ce433887031d3e12acb994f5d800e5c0c34d8ecd1eb6018439f94328d371f843ee828f0d353a76b818fed14363e9a580ce7d2e06399248cc6550ca22462475c0432aa90c2600486890242)))) (q (q (ReplayFast.packedGroup 6 0x134b6880090ada171c2dc8535000e07a432785191f923bf4103816b0a9d193e02681e90b82110c004856d0b8e15842dc85350086193c32e8c471e19193e2e084430ada171c2b085b90a6a1a9c70d820f0a723d9a0f4c0090ada171c33f85b90a6a001c9a688e7123a07a428c864e83d33f247a5877506465b22026c0092da219fc2b685c70b7214d4003804d03d24d34473891d0c9e14647e487752d920c6418f947910063e5a327c53b0b82110c2b685c70ac2386a0f4c5c1088600242b685c70b7214d4b68804d0ac2010c0f48c471e1a14e411dc7db1c66386c3c5830d1aed07a62e08443001215b42e385b90a6a5b440268561000e1a9c110864f2e061ae411d8f9511d224ec2e681e88d4f1704221856d0b8e15847d786a71f2d193e51d8f8e847700242b685c10886171c2b085b90a6a010c35c8a1f02aa07a680e86a71f890556003947b02ca0e6c1d0834b1d8a0a34894404d8cfe002400394db0d3e0d14026934d1df6088477c86b9277a3c24a3d8ec4809b0024a6d867f000e23a449d86af009a07a411d851902a908ee7cb8fc104421aaa0f4c67f0e661d040aa85191f8a1ae47b9404d868a536c77d8221009a3be439986b91e1105560aa94fa809b3be4b818f06801f056ca7d4009800e0024327823b001e01347dc8f9f1fe607a4112820f044239d47a98f7b0d3e5c0c35c93bd1fda3fbc9728edc83d33e7c7f986530cfe532c49992f7275223ac73a81e91ea60d14aaf8f00870329347ea8cc283d3019ca8181e912e63c0418c853708f90136007823b000e1d5c24c83810fd2246c33f87db0fba532c66e8cdb12664ea443b804c92371f6c3ee8e8d19ba336c43bc821103e333c2808cd48fd30e043ab84990476003c32781210fb6539c6a39703132e1f9439f84f71c8106f666f81bc8703193c30f838087f34ea4475438187260e6c3ed87dd108e49fc3e841f98fb63ec4a578fa6809b23ac7e6400f801204848038fe91f7a08ec32780070fbe0e6c3ee83a1009a18c433887c90f963fec29b855706323c0c1a3800f2c5239e2007c0651f46001c01b8157001e0e044a7400f801e3ffc0b4c75b0d35003e7d18157006e019432f841d000e1f6c34286cb0896238c47388e9266221dc2188433026612ac259800f1d66246c12b8789282203040808b76809b002409090070c9e3e8c7f48fbd000e1f842e587df0b7206fc02681db02d21a7cb97972d0c9a3e84781955703f239e40ab83f907025c0c81e944d05a63fec26a8eb31ffe37c42598ac687f3290c2c989a482d33e8c0038f5702d21fa473c416980ce00dc106971d0d2e3ffc7f58ee102d2218ca3f4169a5ee4ea4497945512e63c0c18c853702d24d8211dc121047614aa184c76f03f908ee327839307361f7418486550ca25b4448c8fb91f2e3f0415382210476103c7e6833587f2328a184c007061224cc9d4833525963f1c47596291d0923ae33f8f408fab4ea43f087df1486193434f93cb1e9505ee2e585c10b72171cb81817a86130cd433f864f2596001c7d686b5044a083c74283091ec5193e0048121000e1f54a66864f2006408433f96d111ca3d8c49f893311d65c7435986970e62406c0fe8739204924fe4728f6300ce19fc3ee92f72752112c29b87cd06325154475c21114363a12327c7d5299a002409080070c9e401c7e4867f2da22954744893f204e251435789352662516c28a81750a9e23aa4a2c73f0e8a0034b818f8e91d73f2452a8e89006e533409090072da23c343ab815111d6409c49fc1fd0ede03947c748eb94aa3a243ed93a304463e3cb81800d0fca3424400cb710fcf068459f464f8faa0484003880111ca1f9c7ab8b0f02ea193c31884870ede5c7473c82091efd1f9e3f388e502ea193c243876f1cc203947a148e58fbe1f7434f83390f951f9e003864f0ede1f9c105971d100718c458747e7800e2c3c0ba8631090e1f9c73248018faa07f4327c121000e1f7c3ee8b0f061a05d4abd864f0c6219c41ba87c906760ce429b848710023ef473c8ffb1eae00dcb8e89730412238c7bf933104ae10c42598eb2900319fc3ee87df0f9214dc2219057089623a449d86af2cb21f9c7ad873f1ed51f9e108971c8fab002422187df0b821f742e38ff3161e18c43e493df0f951dde6598ca90f163222313c043061a05c4061d675022d0026090844300121cc406187570c4e3fa44a2849e8c4f1d5c06180090e621a24090841d000e533424c87e70c4e39e432a86af12664ea44988e59161e05d42a785150eed189e00480c30eae1f9c28086890242001c587830d02ea55ec32786710c4e1f5449a893326624ea4a2d89310a2a153c783893f1d22095c0728ef88c4f2c3c32781750f52110c00385c10b8e189c2b58f031262238c998880128b5189ea669003161e18c4186957b02ea4df43138f5711aa0de41ba92f705ae0c647bf820928a91f9e24c94cd0a021cc43448121000e3ef473696d10d5e24cc9d48931135a3bf429b816f0fce200628a859c8fcf001ca6681211f7a5b4434487310d5e24cc9d489311dfa126473692f7126a25847e387750f260bcc0b78b0f0c624df41ba8f4b06320844a2a47d58e621e3600386ae8eef195400386310ce24df40028e8520263d8ca2d93211f65001632a87750d5e24d499889612e5210cc217878d000a39f2313c65f000e) (q (ReplayFast.packedGroup 6 0x13847664155854e0e941cd871709c24d1413982551d99002e01d870f0ca200240038fb5128e3aac00594bf126605540728e7082ab002401d8651000e035c0aa93bf25963f4c7cd8fb5054e0e4c1cd85b90b8e3f7c29a840d0a320fdc64e415580d201b4b6a40d78b72171c20a862702e2121c29a400b801200ec00386511f6a251c755804908361ccc36585c10b721f742e382210416088c7cd8f4f1ce2536c20a8c4700da4efc7f08fdf1dfe15ac7e9853526021dd429e8519029e38740058ad50f5a1a0a01dc00903a63ed47ed86712e063ddc1678fd705fe39c402181dd007608841868f9a80773ce4755803b059e3f5cb818f770a9e3f7417f8e710ce2010c0ee800707260e6c3ed87dd297e24d49988f4d01ae12ac76d815500d21d8c837808d1fca14040de8371081d153e17f8e711e723aac01d82cf1fae5c0c7bb80070fb61f743a8815509563d34998893501ae3b6c8bf8f4f2dba41bc10594e509f61d144238fe485ff3ce4755970301c23dda167d7031eee3ce4755875f1e5e038473841d3ae82074c7fd8f392e063acc7bf80e10477076c73c41d389be001c3ee81d3054e5c0c48c8fc1201e106c33d81db1cfa00dc11d82cf08fe32d417f90130a9e5cac006454f8fba32d451f867b1e8a1dd43ff893312524064388876f195d0bfeb8184250fc2172c1d385c10b7206fc33a8309276224f480c42cf9f82001c7f68e8f04c315a499093a084775c0c0ed8e7d006e001c3f087df037e265c1088f5b0d4252949be82ff06320ce47839013001a0cbc23f8fed0a7a54820e9c3a50736074c4cc823b1e8608440ed8b008477082c1118e6103b7120c86641d3859e074c0ed8f8304c24c8411d41db83b6403c79c91f91d76038474041db800e52fc49a893b266221a411d81db006e00ec73e8ea91d6d076e11d80070a9e076c0eb86310cea404c2b48fed061a11fc9a58fa704ea4fbc783454f8086012473e80df1d6d08ee003960b047600c47a842cf800e0e941cd81bf1f823f147b98671189a3d2c14e8273277631e402c84831cd9074e21280070fc2172c1d385c10b7206fc0e982612dbe52fc3388c4d2762538480e94cd1e8a406a130c655000e21547c341d3884a001c3f085cb074e17042dc87dd037e24d499881d31f0e3e0c79c86711d3e4ec401d8f8f1e9a12ac0aa876328a23e4a0e9c93325ee06fc0e9900f0ce231347af8e5709c23ba20e9c93526621954003867b0e76074c657847f09060b3c338815504c212ac01b8430859f3fb473e87851d1d074e39d867b126a4cc432a8425000e1f841d285cb0fbe0e9c1c985c10b721f6c0df82cf0d3a4ec4375867503a609a48098ea91cfa1e14a2d8fed0a2a11fc3bb42cf8e7624dc456893325ee08e41d2839b0fb61f742c1829d0a9e3d9c00682730ec6321464182cf1046409a2c1c3a5073626622a7c3a507260e6c14e854f0ec609a47ad8ea904e61e3c73e454f800e1f742a794511ed5153e3ee82730f1e321463c87ff09063a3211dc7e10fb6550a103c6db0dba343a0f4c6d7125105563f087db2d4101363f087df19621aec026412180765c3a026ca5b0c99002696581550cfe0134004856d0242110c00387df0b721f6c3ee85c7037e14d4b6881e91f8e1ad44998939275222f49a68efd040e54d424f8e6d0eee51cc4d682f3061a3f2429b85731f2e1f541b286312951081e2b685c70b7214d40038ca92a6a127a0f4c155009a002438a867f000e07a428c8e852a6a4e84785893327524d320f4c155009a001c33f93491ed9055602680090ada048422180070b8216e42e38fbd259614d480185191952127ca9a85631e0614ec65f404da59604840aa8fbd009a00242b68443093e001c2dc85c70a6a37b480141558cfe0134004800702aa39b410882231e963dcc0b497031f8a3f042e68933275251cc9a68fc9068a3bf20aad2cb02420024026867f02aa07a41038671161d081e004856d0b8e16e429a8121009a110c24f8007040e37b474282231f15081e004867f009a081c8098eb11cf9081e004856d0b8e16e429a8121009a110c24f867f040e08ec5738e848477001c2e585b90fb614646f787e504761b7436d8d051b6e379211dc5190f0a2cc46f54207801215b42e385b90a6a0484221849f000e1f6c0b482071d023a14b8285191bde37acb2b8b30840f15b42e385b90a6a19fc00382072bbe406a103c0071bd907a66a38e692e0608444cb8f4725963eb43c287310e661a6c7d54155824200240268007044a4b2c736856d0886127c2dc85c72e69013696580090ada048400385b90b8e14d40268fbd2006189c0aa95351e0505567d185190cbe15b422183930b820e6c2e3811d0a76003c0ad85630d1a1a142c18f571ffe0d8435c840d1b8d0136004856d0b8e16e429a8043000e19fc02681e9269a3c2c623804d0012001c33f856d0b8e16e429a81e9269a3c2c0218fad041e08847b18f8b068a1ae450f8155203507a600388e91276189c7d6820f04423d8c7c597030d72404c2e6901a809b00242b685c70b7214d422185c1009a07a4103811d0a76158c11d8009000e19fc9a688e91276171c22185c10ada04742b187df07361f741d083470fa61a5c2a7820f04163eac7b785cd2e063e9a2a7cf471e9614640074207809a00242b685c70b7214d4021862710da3bd41078efa83d3) (ReplayFast.packedGroup 6 0x3e6c335803b000e1f843ef87db037e19340bd8a61009a294c36d84ef148905ee3358009043e08347bb8f4f291240f476d80d31d55035e7cd866b000e1f843ef81bf00c23c7c3268f77043e290a030cf9b07360e8434886951fc201847a74043800a5d0402180d702f63e8c1068f572e820954146973c82f7010c01d9741000a137c7ff86cb1f7a196ca66900307ee3fa4737851911b2236c4a1896302aa402c39a87e50dc61b9431284b304720bcca088eb282ab1f6c3ee81218ede3d5206bc043000a5d047de803b000e035ca66812108fe32c2090d0031f7a16e43ed87dd0b8e3fa429a85191952331c3f2900b0ede102c661884d0db613ec65b40d7ae82001c7d180d71eae01640908fe90f7214aa090d741000e0e6c3ee83a108fe5cec65a8555125632acb0b90070f62324206bd7411f46001c0df82550d42313414686751dc2400c02a87b91fd211fc9a5973a80875d040028007074a0e6c02189991efe52e47ab4043ae823dfc10485831ead001600480052e4e001409081550076035c3a08009000e16e42e38e711fba3ddc0218a5502d23d3c0bd8f9b299a14d4313417ba72a21b477f40d78012001c2dc85c701ae05547388fdd1f3629547e981bd25963f7c29a8519198605ec65441bd8442083c167417b9f360e4c1cd87db0fba1d6c3ac85011eee3f9420782210379035e06b815583b65c0206bc00901ae39c2090c0050d4a00ec00480070fb601f40908fdd02aa05eca668fdf03a609d40fe8fe50fca335c1118211059f3ddc0b48f4e84eb1f6c3ad87591eee3f9411187e519b5074e7ef85b90fb6171c7e9849f0a6a14646f78deb0fca1d647f2417b80123f7403e86a5000e0e4c1cd8f9b044a05ec24f8caf0eb61d647bb840f0a3e3f920bdcf9b1fba0e4c1cd817b0eb61d647bb840f066a3f920bdc0070fb61f746578cd919ae07f443b8fe482ab00dc01d86510012001c3f087dd0e621cfc3a08fe51eee05a47a796dd042201640aa8f9b27723f8434b872f04de4f0c0b181fd1fa505560048007299a07f47ef82611fa5048601b80050076001c3ed87dd0242533426f901b02aa1cc439f8741203e3e1c0fe840b1fde21340af860d2645055601b841b0ca21f6c3ee81551ebe06e4340821100b23ecc3c2893512663fbc99892f708fe5cac7a694c9196632d480e86d70f590556a5283190672407433e87750d5e1e144998fef12ca11fc3db85370df50486002803b0ca2048426f847f0d4a001c1cd83a11f5608940bd934b14d60d1c7848f5f19220c7cb7f4121884a001401d8651000e1f843ef85b90b8e06fc09084df1f5605ec32686750a6a08940038fef1f56058c01b81bf0fbe1f84212865102f6193433a901b2646183428c87db0fba0554398873f203e098466386810dba3d7c4268c6905a209520bdc6a10d3a3d7cb84901c82ab001c9658fef2a32406a090c425000a00ec00387e10fbe06fc09086790c9a19d407286a500fa351c01b973711ae188a090c6a500fa351c01d8651000e048499889350d661d04b9b412181ca10943f087df037e3e1c7bd86991cde193433a8f8a800b00ec32886a5000e1b2c399867b000a055416781d302423dcc7328f6f1a8e106c17f86b3127621a49f78ef902f63dec3c292cb1f1505ee3ee847f0aaa32d451f892b195651b43d58f8e824300140e982cf02aa19ec01d873304ea0bfc998838107ee00ec3288009000e06fc20a82250d6624cc49d92f710d204847e38675189a5c5c76f8f4a82431944003803702423d342178ff10cea05ea217c007006e3d34255822502c64a3c02a92cb1d7a4fc47754415a5963eb21c0c03b000a0b3c0e987330cf6055413a82ff26621b2c003841507023e5c7378f9e870319443ed822519b61e1c2e385b90a6a4cc43f28b1f0ede29441c04415800a0b3c1fbc47f0ead0bfe33d87330d961944003893512961acc7d98225090e3d1a13ac03b0ca2001ca8b8e6d0076194436a80070b72171c99889610242394412b903d282219d413a82f31d0a15b428c86250a6a10bcb2b86e11d1a1dbc68941d3859e055433d803b0e661b2c328800707ee24d4499933125ee252420a848703a639b409082ff1ca1121ea47825483a74cc401d8651000e074c7568f4b02420bfc74d41d38076533433d854f03a606e4108805929920c64243454f89c23baa243c67b0d9657c432884870eea2964a36448789c23bb220ac0071cca160c7a182112e410fde01d86510f190b3e0aa867b00761ccc3288009000e3ed47bb8e71059e543c00381211d560bfe12b9670859f00dc33d87330ca2001c7cd822529ca24d449d933110d204847a68eab09564fc476d80552e35055601d87330ca2002400385b90b8e076c7da8f77001612647e985cd126a4cc44b081211d56095c965941123b63f7c17985190c4a10bc37087e51a261dbc7f2400b80861c3c2e585c12d7d001600581db00160a9c33d803b0e66194400383a50736001473682230d6624cc97b815513323d2a0aac2730f1d0016005867b00761ccc32886d5000e251c0aa80e51ca218ac742950f083619ec0038b0f04ea14642b4800500023a244ba932f1cc109d673a847f04e9055600382a70d4a351ca5f89331292002c33d803b0e661b2c0aa871704de09cc12a8e6082ab001c01d8733297e002c06d8933129219ec365815483a7))) (q (ReplayFast.packedGroup 6 0x16743ee86490c7e1f2481380051e7e10947f28b1b15de1ec429f8a9d1e220cdc52d8f6b0406503c74641b38a6e0e4c00283a102921454016801b08463f3408b83170d361a6432f84251fca1f6c31f802308521aac22d858f15f62c544df8789036615ac81386890d520744471897328d23daa0e8c4231f9a001479f803d036e1f6c322863708324cc4443946d1d26074436c84ab04721c2c80c46a98d120c6419b87b71ed625bc474897283671f7431f86490f960dac0d98aaa82931a6456f84231f9a001479f865f0fba18fc324814905e61aac22d858b001e1f2446d86a9204d052654b80051e7e108c7e6865f084a3f943ee863f005a008c32482f71f621aac22d858b001e1f2446a9027275224c47888149066e4f2c7b546ab957a10947f284230046006c04796f88d4f08747b8469b805a006ca6e469988463f34214853529d23fda347c4270852408c81285ce8d074d1c309462b955e2adc3228637084e10a455f87030db6029419a85cf0c562b0a33bc5c30c4119d633a903901b2437a33ac0df01aa4132338c67101be03948784671a122038c81b466b81aa036481b4661a096037c86e465d93f6064c5194659830217a419a464f85a24c92316d2d90e0918ae40f90188c4f207c58d46258c4a2b1c3708a7a8c4b1b6c36e8a728c4713d43114331866248ea311c3811579173657d81a1145915d61b893ce8ad30f9c9da45518046006c048454f8bd21882299c53f21c5147e4ce89b88703006c011845b01220e0221ac3bd2bb50e0621184250702103c22d86370c7e1b0a217d23308c248ea207d27708ca11bc23592788703103c1c087690a3e10ba1c0c40f0702108c21296ef117210d4299851f0ebe109c2148afb0aea15e45778adf0bda4cccb0f83911556173c4148609163514ce22d863f0c6e1b0c217451f884a108c28f852b88ba118c851443587022bec21284231172103c58a882f10422aacaeb8b1a885f109421190aa881f18dc31f845b081e108c212954f0d7a42da207c6370c7e116c212840f08ba10ba207c423084a116c31f8637213e428423186bd214504be2128429025d0e061c0840f08ba11942118463086a428a28fd09f090f11a4856440f89f20e04211842508b618fc31b840f213e10be23486bd2159103e1c08423084a116c31f863708de11ac35e92788703108c21296ef085e121c1c0840f09e2109400d80292b4e17a405e80df220d0e06211801b005211841c085e50bd202f406f9100890f1094211954f216e10d622d863f0c6e13e435e442f884a108c7bc8e72882b180c2e7440f884e10a430b861d0b9d0fde1b694f68703180c982435d8c3e4a4a19ac7dd0c0a4c12198d2470a7e463a17fc49b05210b3e19894d6852b18c431d870684eb198401e888b2d9908ee036896a843f015c10f42218cae1aca10fc03502ae086404341f9877e57d20e9c1d303d3039406e904683a744fc06c908c837b579cacc41ad876e1b742ea87ee82f7312c2b88c4281fb2fb4070c6ad18b1035e04b840d0782211a030c9ed03590146366968f0e0500ee6678e370d5a37da007c03d0865002e2f396bc80133e4c0708ec2800f14ec7884005a59600143168005000e014433b935a800f035c00296e12a960bcc02880070a2a0024247848d08ee002c7348fa31f3e3eb47cd865300b600ec7d786970d3e3eac7a382112e265422005c005001211dc246848f2a9603f4084851501ae5b8433c800700c21a5c34f800b279205ec0de8e851cea39c47408e610ca6003c1078feb1cb25c1c72a41bd844a1a7c5a3816302ae3fc47e98f531d5e3c0432988e082f70014b70869f0d2e035c33c80071fd239e47eb8fff1eae003c106935f1e05002e00296e100c21a7c34b8009091a123c0038d4700160a5473c400b800a0024247848d1a8e5b84030869f0d2e11dc33c8677000e002c2a8893325ee05ec7a78fdd19c63dda0bdc0052dc219e400388528017002c7384061800a002423b848d091e552c08480d70b82171c2b0817b00c2351c5a38ccb02ba3a2473a85391ce105ee2e085c70ac23fa473c8fd7200e058c29c8b6a80c30a9c002954b001210d423b848f02121454030822502ba2d1a030c5c101ae171c2b080052dc219e4aa582f30fb62c047428e891cea39c43288775083a14e43c98e0b15d238cc0f4895e80130014aa583930212035c33b8e53000e0e943ed87dd26a214cc9868269012a00240bd81bd196237fc112965700c2539a0decfad0fb61f740fc80618ede28f2004c0052a960e4c0848e530a660e9433b930d04d2025428a80d72dc219e417980072e821a3c34886950eda00247348f9b1f4e3e7c7d58faf1e8e107436594730372238c7d686590eea51b2004c3a107361a4434a83490fba06f4004806119222d0c43c835d05a2326a0dec5c10b8e15847308e891ce239d418e85391b1d018634a869100c2083402d8f531ece058ca53417b82123e8c7f48e7902c62d8206bc005091652c2021c0431e86083c7b74043841608847a3403b8eea51249e98792801739947308e810416460a004c68f0d221a5480e8fef1f563d7c0b193e4800b0024002803b001608ec7eb400b8cd65d04738849b2a46002c7ee403b800a00240218fd726f600ea026c7690d7d00ee004839b07423e6c01d86910d2a3f847a78349041a487201dc00901ae) (q (ReplayFast.packedGroup 6 0x409c2b58a40843f1f7c3ee95d0818f031c813821f0d7757c47f2421f818e409c7b58fb1000a3cfc34d8e8d04321f843ee868d043e225c743849304de3c440388ef112da09e47c9901f0d2e5c4210fcf6b0d1a031c8138fb1000a3cfc34d8e8d043200d43ef87dd10d223747c68ff7043e40945c1888525ee3a1c2498f1100e2155c77887d304f21a5c80f421f8fb61f74b20944529c614547e697292015031e7b580531f62001479f869b1d1a086401a831d27a2224444b888711d22e0c81280c700f23f9435d944a818f3ec40028f3f0d363a3410c80351ed6014c9e88891110e2e0c812889711d221a418e8f11043e1aec7f28455018d1aee74694732df251147fb40c79e223dac02980051e7e00d40db83a5073601d477884df203e0a9413c8a8317fa34c409480c700211aae3ef87db0d551ace0028f3f0fbe1f6c17982f72cee4092355c6672dd51aa60028f3f0fb60bcc17b957d20491a6e3248f6b04763ec41cd83a12a7601a40358ef11e220d1cab0468f8c621f2232cc6972e3908ee0028f3f04763ec410c82011d1a3dac324c041296508ee0028f3f04763e4c3248e8d043a0a44805464982e2025211dc0051e7e08540ff8e8d04763daa322cfcd2032001479f83a50b960e4c2dc8ec304d613541218d028a6b14242c485348c7f0b94132463787d25722316c1c9048d18ae89d8dab0ff50b9600d82e5014d189e5ce86df179506760ce8b7d034e2cb20cec197033a2c8a312c3ab2bb1006e00d819f1459188e48088f48037006c55545cd8c0a204a2d6c3ed1031154615c83e12b610dae1b59368884f17e47b4442587ce0b4498d430f906e4e4a109d1e3061e084c10b81ff24110c3e18782012b85006e00d85cc88472ea404b41b387c24faa089c3e91029043e15f955080c31754ace81ac805b0f9c16a840c80530efca8f401b8c46187c00d4023874a154200dc6230c32006c00583c10fb6188c31b86490c2a4c141cc94910821006e27c81b3005200b42d386230c7e18dc011801b0c92044c30a80610f3a165490f808f021e277c0d289ae821f10942118715260a043c80441b3805a169c31186370c92165c3ce81130c060182089cb070c4e2c52014c6450c6e13e401481130c5a1c0a014c4f92aea060401685a70c4618dc21280230036192421180291b1a06cc1f395892bf202fca4892ff2aae185427d930500c21c5455b8abf103e2b0a0d9c02d084a008c21380290c06034427641138c0606ca030c1130d1d00b60168afb09f20182271c21503fe085c8404381a36a4704104906c861f47ec1029228824f0dbc989402d8d5600b4030875b0eb21acc1b88096805b1acc01680610eb61d443aa87590c7e18dc011801b0d56025c1b7946903ba049c00d863703ba296c354812fa3a647bc10591be824f0ef4ac694a2805b018434d802d155620a458d402d80c21d6c3a887550eb2138c31284f7012e587c2f687f50d36183431f802d0046006c324802928d602442d6836b06e20c3c2d187cb070204bc0938a428c4b138c3ca80608c3742a436c90b489c7138c030869b16350a0e141961089c7208458a4335906e4cd2030c4e30dae0cd435d878500c21c443ee86590c0a186c30c801b005202ec312461b8bce18ac1c8933280c31aec27186d71022018430d8afb0dca06d40d589d880c31f7498281810c3e01823c2c3350c8a18dc38386bb09e2191431b87050e0e133c98f80608db3117c86446bb8f0a0cd427186d70c8a18dc35d86d91b1a13c438346d98f0a1b62312c6450c6e1c1421384230c491aee32286370e0a597c3ee842708461aec57d86050c32189698284d5014a18945858a810dbe2b423c2c78509c50cd627183350f0b19642e647218a5e392a19ac4e30dae1b64390883d0c160fa440b83bd0c6e1924a4c83350eef164482f943a866b1094011801b0846023427a8619065e0cd43abc10f0ead1c868068619066919761de958a8c57179c19a4551800a0992271c63f0c8a1cbc36b863709c61c8430f84f50c3213c42a887db260a0e4499994612b1240322a8c6190c3e18fc31b8425084618ac32e93050aa21af438a465d8c8a18dc38180a503024034ac486250cb91d5e7718fd08e432bec271863f0c8a1cbc36b871107ce1aec35983bf0e4205d4208472195f61aec0d988468e2b18bcb6947118d562bea385c005074a0e4c16882648dcb20440d988508d5706d435546e385a215a236cc6bb15f51b5e31185cc8d7706ac0d089c88d6b0efc20641279ab6049c55846b3834206c44d046ab834228421c0c45b07011a6e0da869a8703168c1c046a994b62a5c0e48a7e8d37182c39089a715551a261b58410882f17d41e695ef082e1a2234cc3cb2b3d1a2637b8bee8cbf21042cec6f72c3d147e80a86db130223dc25c4429909e08d220cd1cf237a082483a41d1876621c474141b38fb606042fa930482930b9c1b583e5068d044e0a4930503a206cc2118fcb084a3f8c0c080230036147c0898595065e11840478e8a82270604016801b022507462118fcb030210a431185351fea146450c89e7032e2b620d9c42302924c147e584251fc60e440c0839902e605d4745841108c201842cd832e82930e841c980050d3205240d980051e7e05d47d882f7152d06ce0ba831682931a640028393074200b400d81490a2a045c18b81b30d56) (ReplayFast.packedGroup 6 0x1a040f981fd02ee1cc43ac87630d623e1c7c189351266221c97b81cd1d3e53c4029806903ce09e47684241840a1a047bd846308d23ddc7b9806f09be11347c38f831e9224d444381cd1d3e05c4a78415582aa001a11dc4e11db9088607496e4843f00143ed87dd02423c620f9c0050fba195c32881571e321d9479841cf8fbe1f6c339970c82af001432b86531e6d050610b81ff1ead03a62e085c729b6159437d40db800a397411f8e7c807b001406d803d1e61036e11f823d1d6d031e00283a50726098c4478022807b090474b400f800e00263b486c4800f08ec65880072016003c7f280c70b82171c004869129c6036c19d8563049a03a2004ccb1000e402c0078fe5018e17042e3803d0ac215ac00480e9a8325be2004d4d51d1a58f4a798008807b332c003900b0a6e036c01e902681b71f7c3ee86910f9100f6003900b0d8a003c7f28537018e14e429f8ff71e2205bc27c85a0800f003c7f280051e7e195c01e8ff708c6001c813853904761112003c0c7000a3cfc0038205043a3daca6d8e8c800f003c7f2803d1fee118c06387dd11ca3dacb8e863101b61f3418c833b000e50e206dc00f1fca03a480f803d1fee118c0028f3f0cfe031c2e085c70a6e158c4b9934301b600d474640e9801e3f9401e8ff70fbe17043ee85c701d23dac9f0800f1fca00f47fb84630b82171c81385611be503a623180051e7e195c102806701d2409cb169431289103a60028f3f040a118c32c40db800a3cfc3f087db11c623a4443893b125a088411c87310e661c1480c403d801e3f9406d8e8d08ce001479f803d0cae534ca04403d818e001479f821d288e3a32007c23b001e3fdc01e80e920161a4c12640e9800a3cfc32b803d001e3fdc23c852d0cde215c80c84ab01d23b0c12181cd1112250c37384df203d03a601e800f24e23fda02fc673189900f61978fcd00be402c236803d1d19036ea2380c680bf003c7fb803d1d1a1384b1e8ef101b63e4a01ec00f1fee01bca55400f81d2409c2e0839b0742171c2b6805f1f9a003c78885650a7a1bec7b583510646363c234846b2016509c746400f80be3f34063800f08d64d0c746400f803603a4813805f001e402c34987e10fbe00f455c864c807b3f342b685b90b8e199c4ae9024801f001479f8fcd0cc600f406387df0fb619f423482612742409449a831101d6059c9988761001e011c28a87a50c89017e074805f0d421a4c805814100f207cc074805f0d421a4c0a08f6b039e055c74641f3818e11bc0498e8c8283409c7b5856d0b820e6c1d085c71e2215941a88da280bf15b40749027000a3cfc2e085c70282402c32b805f2c5a24cc97b81f31e221594a1486fb1ed507ce074814100be031c0ab8e8d039e4df47b541cf800a3cfc813900b0cae58b401a893b10d2016475a415780f2031c049c0450125017e07490270282402c33e856d018e17042e3846f1d1a01bc26f844d09c2116480f90191de215947a494c112663dac97b827900be079a0a0c01b0fc21f7c334921509e6517a074c32f01d2402cb958ff70d3a05043f087df00de3e84746866908d63f320a0c01b01d2402cb958ff70d3a1f843ef81411d1a11ac7e68669282613cc90a414192d6031a074c92b1e22031cb958ff7000a3cfc0748e8d29b63dac102868100c60cbc2348fcd09be1134270901f20323bc4365873304f2278a074c92b1e22031cb958ff7000a3cfc01a821d00ae0564237808710c64bdc47295f11ed60c64b4540c79f621a6c74680c70282402c07486bb000a073c79f40e9a04e050480580c70d363a347d880051e7e03a47f294a51f62001479f8e8d043248747b540e98cae086401a84670f6650246c8835901d105067d880051e7e1a6c746821907260e840a08ff702c6055c81381f3204a0c5c17b87751ace2a549f2827508ca3dac7e68fe50cd231320f9c01b02ae409c34d8e8d1f6205047fb8163000a3cfc10c80350fc21f7c33381f30c9a5a0c34a8fe51d823daa0f9c157204e1a6c7468fb102823fdc06381c11ed60c7454c846b25f63f320abc0c729c50506063814129c6409a0a0c01b1f621acc063869b000a1f843ef839307421aac18b8d671abe2a5418e831f1ed63c4434a8ad70c9a3f9433496f8818f1a6c74680c7201605040e081f31fca31340028f3f1f6200d410c831902ae4d9c81286732c8a3f320abc14103e63f94350869b1d1a3ec40ab81631e222b5c7fb40c7828207040f98fe5189a1a840638fb1000a3cfc34d8e8d043200d41cd83a10cce19a48128fcd1706223446e8e6f1fee4de456b834a83e7006c0a081c10fc21f7c0f9900b0d2a1b5c32641f3800a3cfc34d8e8d1f62073e0ae87b282830c647d880051e7e1a6c7468219006a0e6c3ee83a11ed60d241a3892b1fca51544488897110e21a45c18f8d204a3fdc3548557039e513c32b900a818f3ec40028f3f0d363a3410c803507361f741d080c70632087c0f98f6b068e050403c8fe528aa224444b888710d22e0c7c690251fee513c3549667201507ce0638fb1000a3cfc34d8e8d04321f843ef807300f607cc0f68ef11fca3e8436b900b08ce31e40648be48daf3ec40028f3f0d363a3410c83930742199c334943d204a5be417b8c88843f0e6c1d0834900ee0d2a063cfb1000a3cfc34d8e8d043217042e380c700f601dc7f28f11043e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fbc340815306364e7c6b087131ab9073e00081cf001d078610d82051e8d073e19785c10b8e158c1cd83a1068e00141c983172dda086c0ce81cf1ea63f4c780815306364e720e7c46302c23f7c7a78eff0c520c6c2b88d58833b069c231819c834f3e7c17b8ff0833b3f7c17b8f9a81d30e841cd83491f3e3d4c0748ff282d705ac0ce8ced0db633c20cec6e10dba35aa0b5cd6f19ea1b7c6c041559d12001472e8e6907360e84730834901d308047c2400f801e03a43b5800682433e5c17b8fc681d3003c003800107360e4c20687db0fba250201ec005007a3c6474f82431f05003e0008007001e0e4c1cd840d0481003e003800f065e39e4b9f8fd71cf211941848fe8801f02540038001001e01bca9d40db98361b7460f400f8ede07f40b28fe91fae00147968fa3072617041cd83a10b8e3c0c2b1832f0a76010422e94b31f7a0d1c7ab92fb06360c5c80182f71ab1000600387db0fba003c00080e902423f5c06d8e7902aa01a404a81771fd20cbc22e95331f7905567bf80dd1dc103a6000800f000e036c73c84e11dc203a406e8f7e81d3138426f83a50736102c184876f26860b7407482a481b71f6c3ee80e502423dfa049c05b08ca53ba000c15501ca024c003815503c2137c06d8001065d036e15383a507360a7410f800507263984740873b04e631fc3b1826501b6318a000c00709be05543ef85c10fb6171c03781cf034e06740b581770aca1164120863100020dc43cf400180de171c003815503c2137c0d3819d02ee073c2e0816b0aca116433c800103c9069e39881fd034d073e0038155054e0e4c0e741e582ae137c10f81e5034e1ac20cec06f072616e4a788189033a2c844228b26833b0e941538393000a098c3ed87dd108e06743b1803c83cb055c0fe87310d6106760ce833f1739000603784df03c20554003800103fa5cac0bb876329e20792000c00703c200040aa41e5874a0a9c1c9800504c624d4443815707360a7410f803d011e00c44968f3b1e2a07947984001854e0e4c00081cfabe20904a8f8094800324d44438ea9043e001400090211e7650bc75f400189be069c0ab82a7074a0e6c14e821f000a19f435889350002221c0f98f14834f1cec3a08fef201e11a4b6d40018cfa0e941538393000a098c037815709be24d4499888725ee395ca1481cf007a069c0f28a13274a3aec000942283cb06e40028f351e6e09cc365877514d251b20e7c005089a073c1a784e11d91073e2e585c10b72171c40284691d4d069e0028f071e6205ac50994f11d6d024e0038155054e088422281e1043e00141d2839b034e073c2318223053a024c7448f671e763fcc80e817706b209cc30f873b19ce06d44554093800e069c110815503c2087c1538445039e118c111845f001e1f7c3ee81e50f961f34318823d0aae5becb72806b012508f615383a507360a742e085c70ac607f430f87310ec61f441f9823d02ee168c130827500ce22aca11803d11264c34a5d91f31f82247c76c42758a5a3d2a130c52d1f89079600381a7044205540f0821f054e11140e784630446003c1c981e503fa187c39887630fa20fcca8f8095047b398474080db1155079615383a507360a74231821f2df63d4c0f28fef04e6318a111c7df0b821f742e3875903fa3fcc98b93df298d073e3ef85c10fba171c7f081cf0eb24c5ca6381fd27bd073e11e8f4f054e0e941cd8274834f001c0aa82a7044211140f0821f074a0e6c0e78223034e08f4130875904eb0a747ee827319d5098611e81fd2dca113469287411fb508f60028f250fb608fc11e8fdb1d561d8cb2941a78f52055400385c10b8e118c0d381e503fa187c0bb835083cb0014794823f04e9069e231800702aa078411182a7088a5b7410f8005034e3ca413086570f0e07920d3c00702aa078411182a7088a087c00281fd0c3e05dc39887590fa2069c1f988ab1e6911161c98023018e1d8c0fe96e486b317042e3823f04ea07f430f83518ec6168401e856b00d653c213ad6d72dc9069e32b81a684c3172c2e085b90b8e5b947f88673261a038c40241a78036118c003815503c2088c3d496dd043e003c3f087df14fa069cb7281e52dae19cc3a0864d1a4a1c7435141e58fba34a4231841d0f5217042e385611fe25b9468d87752dae1ec40f287411fde1d6469241a7969a001c2e085b90b8e187c3e885a11a3e15ac0d3806b174253c499542239e9e118c22f8f531e96187c0bb852d0b4508860aa81e11962087e002821704163c520f9ca131d35073e738841d0cfa001472e8657036e18bc2318e7503fa073c3ac87631d0a3a0473e87751e921b2c96d41e182aa001c10f82a70b06078447285c10b8e07cc19b832f0ad618bc11080c71d1239c472c84630a7e39d463581fd0ec6036a0f9c0e503e508860f082a7000a11bc233862f1e4a3f4c06381fd0ec63f6c11f8c7083e752940f082a71ce232c43178463018e39d40fe876301b631c20f0c005042e088c72e4155800e05540f08f4303e6399410fd343043e02540bb8221065d087e036953283e70e941cd832f08ce26647bb41e1843e07cc732820503c23dec2378cb083c3087c0f98e65040a187c1268f772e5605d47c781e107360e842d085551df20d441918b2b19290936233832e84831f6c3ee95d50fa107ce10f81f304820cba0f9c21f040a) (ReplayFast.packedGroup 6 0x195e00c802b02e20442139ca7d04e61032326c6410c721afa324c64916121b7c56646498dc21b74562427384e60efc58886dd160652b47ec419784e6065c32483bb0c9a18e40e0864b037e1e7c20c8a568c9b07040df8a7d0c9a295caae823f20ee08248df464d8fca2c42324c413032f09cc0e181c50c920ea40df81c112a2060450089cb14be28dc0cb86dd15ee21145274649880e295c3208639038206fc02682128c8b2c441b3c367152916861059070883310642d092030406424a097c1c1037e04ba317d087040647ea1b3c78b15b509ce7b2930b077e006401380bb038206fc13983670ce243c48e5920101aa450c3179249040a4dda317c019093650721b3c6470c7218ba139cf6526160efc1b38019004e02ec323863904e618be38284f323fd09ce06e80e321ba139c0e080e321da070c14e911d04e62a1c0d589d486cf0d9c27c8b0286cf18e400c80270176191c39887050c5e0d9c878462f858a29f2314cafd0dba29d22d7c0190042009c0c080bb014d168e0e181c5077a544caa083a88b4308540ff90848b0305740a89194870b0ef400c81c3037e009c16b8fa52a2509264c0898511422184124838507f911e623c8581141d160e323863925b20f2438195128b0306a44e245578aae064c51786dd1409155e4fb86dd139d15563358660895f137c2b34493929a1adc8ef4479833e064c4eb444583021f6c1e6930a87e719040e0864b038a0d1c1a683ed0f910da64118b1086cf27cc0548a7c86cb2a9c1acc82f16210d463748351103216cc2df9333071e1b4a1a8c38b072e4ccc2db86d2869f1c8c40d4349a94a109219fc52b213d0c7600283a50046098c3a7819c8613007400980bc84eb0b9c37942618fae17644614243896e16bc28e42418e5a12f211ec0c7102d02e6251870125fa02e427792fb264d08ee22788b6845f181441e83e9102d088e396933a844317a4b074059806a080c02c92f9299107f618f831b240907ce8c9831d2309022e0458089005d079e32a8059042255a494740998132011c00d40c78d2e4ccc36680c683cb18049c441e1809644ec22086730ff5006e00d92ea839f006c3de41cd803648520e5c01b199906de00d9646834f006c38d40cd803603320cec01b122d05a600d95ce82af006c375415580361bb207cc01b01f1048600d879a820f006c083411b80365702074c01b045d036e00d87f8818f006c08d406380361932017c01b005d003e20e905a800f211c11a4001800e003c1848007001e187c000839307364e0202fc5d92d0d010e022843a801f0cbc021800f00be018c23784690c9239b2031cfb908da192473a405f800e0004007804300c6017c00286530382031c794821b01b631343378fed0c920014794821b1cea137c01a8fef170619ec9a98f4881b71a947e9867f2df65b5c06d8887126a1ac47a487411fde05a47bd40db9fa61a94b7d80051e52172c2e085b90b8e0734b2e8804818f018c02f8787000a0e841c9831708de118c06d8f25033a39c410d844d1fb6031c7ee867b1e9224d444381cd2cba3aaa063c0051e4a05a43ac8f77018e08fc3a08cf081b711bc06d84df0c923a0206dc1c1189a19bc23780db0c9239f206dc67b08de018c02f8787000a0e841c983170ca61f6c39986cb0c923974270821b05ee39547a489351266221c4a481cd0396545472882391cca132c3b7816a80c71924090405f80be1924031405f838211bc233846d1fe23f4c02f8fb880c7070473a8e8508c611a4738805f1cd9010e00780010086018c074812101b6055473a8e8508d24bec736415588de11b47f892fb1f7104867cf846f1cd103a6730846f1ea5036e00283a107261e1c18b80db073603a472e8e7505ee118c0aa8e7112560d1c72c831b190d03a600283a107261e1c18b80db08de119c7948fd3006a069c5c180e9110a24ac97b95031e01018e007800101b632c2021c00700c61dbc02140db800a036c0f08f1c81b7001410d820f1e29010e000800f000e018c45d839b0726103402183a1068e036c09081571edd04860908157800a0e941c9839b0eb21d8c14e8265113904867a1831b1df1036e647819f17c1018e0078001000e018c45d812103c21f841cd87db07420d1c0ab8f9f1ea63c0418d95031122221c97d8fb91f5208e4b278fed065e036cb72818b0475055e0ab92fb02b63d2a0abc12103c2055c97d815b1f2d055e0ab92fb1dfa056e234832e82af1f6c3ee815b0636540c44a88bd06ce0fcc4244121800a3c747948f15041e4bec45d8f211de619542348d8680c7003c00080050b9617042dc85c702ae048478e8f291e2a083c34088bb1de60c6c0319503095e3e0497b8f2108c624cc79186b109be113479a87331e61048645d8001001e073c197806f03c2137c0f2846902423d1c7d58f971df65b6434080631e9224d4499888725ee07340f38ea304de09e49fa8ed482430e6c1d0834703c206dc0ab800507260c5c3ed81211ec63d7c77a8f4b05ee058433d844d1eb61ccc7a486cb1b0235745498c11126624e4494812d0342243c3c48580824300141d08393062e1a040908f0b1e123bf417b8161089a3c1c3998f49182224e40cf836882431a040ad831b0926225497b88bd12660d9409082f7089a406c7a4901283cb0e6c1d0834703c200141c983170fba3e7c7a98f01034e)) (q (ReplayFast.packedGroup 6 0x1c142f785572616191c32086390c9606840cc8fd9149618a453b89b702021a6c0e48a908bdf145c2ce85ef079e18e432382d10e0a19842abc1810aae029228bc59d0bde191c32086390c96202c36080c903421b4c28b883d1dde071228bc6470c821cbc06481930c5e4c2c0c085171dcd1b4e064864b0c72191c320880b13d60714985872f15fe1c4c77446c18d82068454346c1832627540c08661a61618be27a80008b3b17bc32586390c8e19041f3880b07d20f9433084030c5e1b040e08a0b1402167450346c19516032438991748c5f070454f8a35151e299406481e3227117be40f8b17038a06042bd43658a1216242b240d186ca03445514381838206fc1c085ef0c5d10de29384370d8117c62f887fa86831ab40428474867b0d0419e83a88d77190c38346b78952149a359c6e111951ac616993088d570f34a7f46a98d86140435f452386de1f32263c43d087e131c25f85230b9d06de1f581b68bdf0a9c2f74583879e160a295c4650a55109e412842686a320cc1a846a3808221b20f2c58903c90d3e1f7834e86d70f941b545358bc614d2011c393004508c637882308d3700147984697800a3c72340c0051e3119e60028f3e835b20ac0d643838fb64ca2196c3eb065909ee1c1827a8c8b0f649fc4569878258220dbd64b036d0e7e1f7953085d30e7c17444d386a63d8223cc609047b0f041f4823c861f14242c5823a847b20dc11e830e87eb0bb409b93fc863b0f3c33c8a7d0382070c1538479063a0e2c1de83c90e4a1a0218ec31d0ad22a2a18ec31d150a067c503431da7fe0a9ca8986d509a6040c34b86390c9604043cf864516220c741f58a0b1412283c1fa87eb12fe22cc222431daa261b547b2801900564c2c18e90248d2f067c55344d3aa261be40e181bf2cda098a23cc67914fa0a9c2c1847909a62a241658a3889a7160c269468186b22a1233cc2b5154e19e413782a7056203740729635140206840cc8a4b134652b4422817120a519e615c82b1149d07160e181c50fba0fa41d4466b8fb65a8a2b4c66b0e16070421283850e9e07e2269c26f038200640e181bf084a19ac1de85690e16000413193d708b612ac26984eb09fa07040df86791ff23c547ce8f4a8cf33c947ce8fb48cef0fbc1d44673951a2a2440f8a8e8cc3191c32083e91649048e0918aa6842f0b8c194412f838204bc10b9207040a493a10bc1ff042e486a2f7c1c1037e0e040ff821520f5168e2d1803c8b3b1c4c0f19220879f0f3c55385ef036a2bda222c35505c625a21e7c5ef004e0f3c7ec88412d6e0f042fa859d26c50f3e2f78661088a19cc1f383e9079e17d41e086390c9606840d88a35140e28944cf85f90e26209415c810302024c7436a87a30ff519ce1f396350c8e19041f4872f0c72192c5438a21046a2bcc57f80c908060ae438991448cd70f9c16885a28cc317bc7ec46598bf2154232bc1c1037e439c875820121dd17be2f78649833e28a22f7c5ef10862a9a2f7c5ef0af60f342f380271e4e13c45f745ef8af6392c2f3801900562a9c04b89892b4d16be31c864b020253b22bdc9f3032628a228bc9d513de1c4c4fe4141aa263b4c0a044fd877a070421282d107ce544c2d1874d02810da61b48b16898b190432594152b461bd21afc5bb0ced0d660d489f2843f1814ad041fd85c65a5a0a1c8351c95048e588882d160503461ac8af6807b00f41f2821f01a20f9c010802b03fa0dc40a184c50382295c5148a8b1376078c091918483fb192c01e83e907ca19043e5821f07ce13f41af8a5683e7145c0fe81f3231507f619181fd23f5145e91681fd23250d7e0e081bf1516078c8d9920523f60c7c1af8219230a26ec0b2907889fb00f41f384c5898a2a2a139cb1104e62bda10fc21f007909c60e081bf23a65b2c917421f87ca2a6a0e6c1c9239d065e40f8f6881a328a401e81cd032e00ac01e83e50042050c1f3802701a20fa4320864b0f96087c0cc89a8843f070406484c5226e45241919124832f00f410f83e70042009c0688197019209c4262c2ab056228da138c6390c96451c0c987a3020627ca10fc03d039b0f9c54541978f0e065c0058a2903422bda0cbc03d14fa065c8ff8b11032e0fa41f283e7145205fc54d83b70fae191432586410f961e1c1e781c1004200ac54a8b1715160b8c11496ab039a21f41398af7043e0534575812d0f6218cc8c482712325087e2f5839b0732142429a86010989065e1f483e507ce065c5818b11076e28a454d817f152a2c5c54582e3103e17fc0d9419787d20f940cb8b11145213fc57b8a9b162e0fa413983b70c8a0f9c0bf8a95151608a40e6c7d7079e0e6c1cc82e31192264c4e9851715d5065e0cb84f7157219143c386470c8218e432581cd043e2bdc29a8b110c9619043e58ac90dc2003458b8a9b0f622baa10fc6451f7e040c4dd857b16222b2413989250bf22c5a0cbc6450bc617bc7ec403d832e1f6c1c984130fba087c4238763032e1f6c53e839308261f7410f8847103a000400c8027007a13f405f427390422c5a10fc1970726104c53e8639032e1f6c32388450e0a087c2788648843f3e0c1628b02828307040df81411efe3c641028f42828307040df821f02823cb20cbc197038607141e085ae811b0064010808c832f065c1398659077e0eec32b4659838607142d7c5af0751) (q (ReplayFast.packedGroup 6 0xe1447b817f096a285a1cac1910bae11ca1b3c557107a2c642b98367032216bc2ec87d709ea106c210841f157628ac2b8817f072916be2ab8843162516662ab81910836108420e83bf20be147447e8905070a15040bf87b1141909ce3eb87a904e515ce1bf8aec870b108420f87d90bf624520c8c385155206442b98add0b322c622d1c4f115a516662f1837f0c0a00bc117883d0f5218842b68597145616640bf89b5133627042fe85e10fae09ca2ccc199145509ce210841d04e515ce0c8837f09ea15cc571883d2b9a167c11045738ae620f458c45738bd2569c58c84b98c2a06043ee85a709b214a20c8c19115ba040c515819913790ee63908358832306444fa436786fe17ec2ff8a1c86b3180c27e41918aae06443fe8add06ce178c2cb95a702fa1f64210841f103a210c4228b130bc20ee4462898309e20d620c8c9bd032228aa1f9c5d7070712dc311851c86ff13c456583830aae0dfc2c885890ada106c20f857313660fcc47688f30b322794aba80a3096e12e42ee86d51b1a2b822ccc41b083e02ac2ef84b68ae70dfc2b6841b0842175c2b989030a3915ce1c1855706fe16442b6841b083e23bc47b83f3096e028c05595751335131626d85ce87db106c210841f0bba13121bfc60109e2160c2f486210aae13f45659575014620f4422881d0836108420f8b130fae177425b88f106fe15cc1f68a2686ff107c20d85dd096e23dc210851f06fe0d9e1b38a2a8b0727d40c98a2a8ae7211441e8b0c8aaf0e1455444fd8bce210c31044c58db653421bbc421083a0dda244c8351c010d96300836488f300042e7447389e22b2a22bc5e708ad11862b88aec88af20fc310427384e64b1a1f9c41b083a020c23943ed82fe17fc48a43cf887610e40099572872b16c428e4385833e28aa1c1c4f515750e06173836d14dd0dde13989070a850da647f851c863b2114a5142618bfa05fc210841f0ae6098418e43678bfe2c6218ec90706390d66582901515950cce18d9210864720f4310431d88421074092854286171e1c00542ed87764f1a02cc32300b10126116838d05da09943588049004d0b0e161928d08c24a92161c46d08ce49f215dc6f7106657ba139c41f0842230a138c3cd0bea588211ec74912b2584210ac5e70ff508266bd8e210f1638ea0e7c4c9236d072e1d682c2838b0f34a3e4111804e044408b80b12419070e1e48188838317641ab82e32bc906fe1ca930e834f1b343674019803208f20b4c01908f1026600c80988117006404540c78032031a00dc0190035055e00c81ce82ab0064b41414180322d8a097c0190395048e00c838282430064b8a411b8032069a066c0190199041e00c815681f300640aa40db80323cca068c01901f102ee00c8120811b006408340638032046a026c01902d100f600c895a805f006406d402b8032018a013c019005d0086a3887f680330064010812f27fd0086320863906ce070452b81bf0426013401540198056207401380d106ce070452b81bf011a084c00c80210c960f3c01e967701760e048e091fb245654fca9b8091093a1984911845b244e1a3428c859911aa4ea49a68165231502ee013855714ad00f60918027804e2a9c1b381c114ae06fc0468213005600f41de85830eba544a013c08d004e0d9c0e08a57037e084c3208639154e0e1435f402794ae0d9c00c8027007a29b405d89d7057a02a432b412382020d62046c12f011a048a097c02b14ae0d9c320803d077a050401583670802168a091c02b14ae0d9c0e081bf02e255443b4864c81a3295c15d831c80570f3c0688367005600f41de8a572a261b5408f81c504e6048c0688367005600f41de8a572a261b5408f81c509fa13e4097419b88ae082410a912c825f295c158867282470d9c015809706ce00ac01e83bd14ae544c3208639038206fc0918171296e5542091c3670056295c2d781c1004206fc09193012aa1048e32086390d7e03441b3802b007a0ef452b95130daa047c0e284f904e503461b3802b007a08e452b81c1003200840df831d04e254e4aae402b8056023652b82c7154d00ae52b83670c8218e40e081c3037e00ac32480d106f20ddc185939b06d23e447c9812f2aba5004a4686c3093a122419985668057295c1b3808d005603441bb402b94ae0d9c01580d1011b09c41b484c5024500ae52b83670382008401581bf028a0fcc1bc830b03360fb41b4808d2ab90fb652b8367038200840df860507da16ec4a8940f12d5034652b83670c8218e40e081bf02e2557406895508cc3295c1b381c1037e47148fe82012449192652b836704e2295c1b381c1037e084c320863901a31aa4068464787c24bd22bdc5290b3d066e0cd857a8b5f0d9c0e181bf294200f20cdc5af144215ec4d5819b136d18a61cc85c3103116be4d58ab48af7283c4d58aa28aaf0d8454a45178dba4b9a1f6c7dd07da4c2a1b4c369154d0d9e2bd85170aae0b541b38a07034213e45434367879e145c1b38a2f034218a21b3c5170aae0b5c53e8a290aae145c32586390c8e0b54320880b0c92066406481bf1376040c08085af06ce2a540e491328c9328040d084f9149518a627c8afc8bdf1754ace8e828aaf155c57b81b5154d167621691588aaf13e428bcb030a2e0f3c58845178c922a9c28b83bf0af5145e514859d079e191c31c851705a2) (ReplayFast.packedGroup 6 0x201c3d4942d0c2118de09c80268c230f2407a82fd004e071c0588262813f178404f86110c6e18340d881a127c620944158b412b722cfa31bc385086a06c40d08b4110422cfa308c5e1013e18dc1e4881d20be03fc08186110342040431c85f5263e56e43fb8f2701ea02c4b408097004e05d40b881670ace01d40e9463998ba20ac62c4637870a10d40d0860f98be208462e409f8c1a027c1f0c1012721027e30693910342178496c810301fe027c98f817d070a56e40588c3b0206068462181a118b203d401381a107c2301a2b0c5930ac10f8607a82b90ba6068462f85f90e26109c4c7899110ba23e422a87490c264e64352856d065e022c24f409f834231740d092d91876040c0d08c430342301c0d08c1307c2178421a81a10766316415c9397202e1c3c352809f0b52183c02f409f8bc2068496c810314460f8421a8c591d06260c47c898111ee0ecc30485ef273215b4197844f013e028c058851f06fa10ac250849f09da2ebc045409f8c6e1eec304944107d21f741e48181038655b42da95010752027c45b457381d20ea21f0c1a118ba068496c8c3b034212d41f08c06896b068462f43e18206068462181a1182617e425a85ef0ada0f822b0c027011656aa1f0c60703424b6430685f90ae60f846088e830bde25e42bc92e1065e201c404844f0f521c3ca4b8561285a59942da93f5038517860d081b5185112d62fc85ef0af23b2a230c1250bb60f042fa846102024cac05185212c3e417c36a84b50f2a197c27c841d0bc206846ba8d191b3e56ec66445e197ce305c5f995bb181912d609285211c96176c2fa961f08c2040c08084b50bc2188e27895628bc3176c09284610a4212d42efcf27012e180c0ba84fc896b12d411a4543a6c6026c1d483072ada1aac31a86ba8a4304942ed88430b4512de00f8013022d030e02080c2888b148435540118022225a20fc0b5004d0c7637e86ef005504861e187cf024104967198445083e168c2228461024a12dc1f3831d0a86177c0c98c4905962f9a2a1d3130972040c02685430e1a05c406e80e5019e413a092c5a309f211140928dd08bbf2f1c1658b92896f11146a282b1199511c611684b686870d0c3c0964c888b1114719446980d60532222c4450326312a222c5a309e22f242d185db088a1184ae6810302020ddc238854301ea03fc1df83772aea04042f4810303020f9c30180cd09ea4adc00086c508d202fc119809d0752173c3c1851288d3040c38682d126261b8c926923902ea05c437d832f08d2553a222c5a309e2168c2ed85df1792168c2ed844509f211c2222d575014613e42228e350bc238c21aec35d250517862ff8e0b0db615446a245df84422f22290c7870a41176e6e8819f189516be1c5940c8b4712d47174599a8164c0a2c1c81d0e26191a2bac0b7265915ce41086db0cb1155e98a8e828a8735dc3c58e1a8a8308b43ac87630efe099431881dc8a371f7425189770c1657fc2e744b985a215d225bc72d073e109225ac1a11895129e3ef936c824b0b347184011824a0042230c46116d50df636d84ba86f71c4c36d82b9272e1d1c1be837b25d911ce1db903e88e338c440f8e3488c306646254445989e312461a8c01103e1774b484421ac061b8a20fcd1b057a332a20ec41d19ca0af463d441d85560ac4635441ba2fa0ea21f9c4a7004d08862f481810fba18142d3822f107a088426c84b92c02173a1f6c8af17ad0e5604c931e866b0fa419a4049820e01221c2c5f50cbd0dfe15395ba86ef21140fc43518e320d421b4d30708890d9e22a80b686971a44185c2610d7d09ce265817c81f31f6c0c085f50946173c288850f089e114c22a80f925f602dc99381010cda1e8a05bc0b3016e009a063c80d018d098633386650d55064622a88b6831b08a432340198bea0062092c18d024900663058018831b0684515417d809e1b24220866f0d55049657c817d024a09842ab8191031a27fcaba80a30b46106c210841f07e506362ab81910a2a0dfc27a818d0b0657342cf418d8aae00bc2d3860502fa04941b3841d044218844fc85e50fae56d427382fb13c227c48ad8fcf07da06344e3417d824a09841b3819109ea15b40be8571158208844ee417d824a09841b3837f15e208844f4412583220dfc27a8125156611840c885db083610841b4812506fe155c1308af109ea2acc20d841d11da11c4ada8ae50d5a291a092c261145617f41c28395061605f409289c282fb155c1308a2b070a0e542fe830b025a2a841f2811d0322176c0be836706de417c6ab838d163a09cc1a5430b8322176c0be85570836108420e854306ee241c3eb88ff163a0c2c28d43958bfa06442ed85570836108420e822f0f5215041b48906870b064427a85711575098627a832f04c215cc0c885db02fa0e1447e841b084216c2130c4f1072a15cc2fd8367032213d423985af096a2ab44f085710b32285c13089b0896b0e542b9819109ea106c21084b502fe12dc47a8901142a16c62b8851c896f155c20d841f096e028caba89c6896b0e542b985fb0fb20d9c2ab841b083e0e141f688f1096a12dc36a86e1014655d44f889d1077a0b5caa394a28b5f155c20d841f159e27e4aba80a3146212dc0bf838511e111ce2b9819109ea11cc2b8832e88e7155c00587871b1a1b540c8841b0842107c28d88fd1206)))) (q (q (ReplayFast.packedGroup 6 0x76211ec1c91929052e1eb8320820b1ab411e403da93600f492f40f781ee0414013410b8202040caf795631c95008e5b7830309f2008c59440bb8572191a011cb65004602ecac18843103a55d4023822109ea000418984db270e136425e8b790c5e2dd205dc54b004613d41978857021602ec0a58b7516d21b6c1d7842d252218bcac4870882972ddc05dc5e9077e3634005814b2ac64cf405d414b8c0217a42a782212aea06043ed8d8d00163c9c12d8253012e0bb4b21943f267e5a04238856a817718042a785e903021f6c6c680bb04b6069a085c32f2aea028c0c0881d108600045bb8b7516d218bc21683e70d66147c5a683b3262608b4a468b5881f71c4c15c823c804713e45b28b7516520ee4011828b16ee207c36d810b2aea028c0c085e30aa2180c07d814b0a9e260427a852511ee0004b4c837c8297207caba80a30db604942a8810b029603ec4bc92e1075903ee07d810d2bda5a4c5a4828316a1052e59e9575021a042c07d814b16b10a0e06686eb08424c4a0a5c603103e1b6c2ee80a307665a4c14189810e1e23dc1be862f094203340db84bd09da102c0a58b4703ae598427a936b0df6358a145c54b1651008e59485e90046180c2d2862080472dd41dc85e92aea088430182e9008e0efc0c0828b0c86008c33583e7262608b418087888cd7088440e862f16f1190e110881d16f20b44317cb77071e2d52145d575077217a4110860305d220745bc804701460efc0c086d504a615445aa83e726260a2c317948c8517045c317828a85d304945bc8047077e0604384933d26c65984aad94d90136027408b82e90c861c445ba46438c864b743e6800d0f622d72321c40307523c1ca4a8ee48773190c59488430771190e30184fd0b4b13d42cf41fbaaea002c6c6866d1086179c1e087db26c60a54383809b013a190c36681fa875f207c5bb43ad93a62d721a7c71305050c0e5af819f167908de1d6823681db4c4c11683e70cd64c7cb1180ed06060d3c20f438f8bba1b6c1bd80d52b2908ce1c7823326c508de05686df0b4a0eba0fdc1fb2aea060430185cf0a9e14a4aad93cd046e144a0fdc18107ce104c2089661267a07ec15245518aa216962d2959484d74954135433fab6e103c19f454b96f2088641e822f0c0a169c3ee81810bd208842a784d90a951e7e36e81ad0f3b502c3c0479b8466009a3c9c2a92c091e3e1628cfe8e4b08cc392478d98b2109c60347898516045a3c2c2bf25d11e0615f862c8eeb4fa46c4476b93a630723b2c6df1bb91d8630696948eb7068459e4751857a18b23a7cbf70dc2316a392c3eb278d07c60f8829e817717d4af782950175012600280488e472fb40e48bf888db06840d88b3485db1f6c1df818107ca0bb414596a488a70684597411b8fb6181c236877b0b9e02ec08d84530b791c7636f8bd48e3702b40558ba08e3317d40b44715ab6a317a388c6db0dbe2d3a379c6db0dbe2fea35dc7db062612a422a808c864f207c19344718a121aea224c2d108e10dee40f837a86fb17741be419b8336112215ac2b50de50cde19b944286270604b57430586260c12176c3e505d91b0e1ea86c287a7181c6324249875a0922180c0230601048e1e68122878f0f4c1ea8c0681770f1c05d87f68de71bcc69c82c519c11bce15c82ab19f90ad616682b5058233a2236c6070de6564a0f3c46d03cd1bd61f382d1045a064445b83490541012611680488d133d9437a967e8ae70f94344433784aa530c19b8566861f0c3c281427d84fa15ca385c2610d791c1662c882518bd1b5e36b85668da718dc36946f987ca129a274c60709d21b3a024c1ed00920b941d446e783de1b9a37bcf6514061bd636a963e80930bbc0f780488de71f6c2f693f28de30b2c1588d4e8ddf04fc25746ed85723352363c6350d8d1bae07d841e8dcf1f1c1a646d78a1e1f2a047c041011e193e035806f2b6512be30394410f8a12ba2dfc5670a1e4f9a134d67d04d115961d486d704fa15922d9c2d1045a0ef46f3864e89ab16cc2df84d48dcb18c4a8845c98b921b5a1a4c4eb06910a2e0c1828a8b4302042d046d9a66e5864ae381f5176e51722d0d55109c6168483440b58a1202d236bc5c72d3e0ea2369c59304751b3e35880cc8d870f5c1e88c208d831f141a643dd87ba317235dc3cb0b6a143c3fb864926651ac60c196388cef1f7411686768d1703fc01346638ede1da4175465f80e24cfa02cc68b0cc6016209cc13d0272197a354c6ef22421aaa1eec3dd188519ce16682b51a9d19be228849e8cc335946f0878b1b95197e20f931e8cb316d4aa946578f8e1efc7d0461ba4ea552c24f4305800a0c12161c2c30c35193618e86aa8c9716f445b4637827a18da20fc0b1083d192637e87a2816b16d428881c3016a045a065c06f019519062e885d3186512e62c9942c87df0b5caa6409f834206ac04f8b88869f580c06686e2813f4e3c1a7809f103a56242f0434f869e027c2f09589024e0fbc09384b926260f9c07f822d03024c7c33580f502ce05d4afd80b1004e184622a856687df0b443068471108d0f763c58c12869f027c1a782d3045a06842f084b9024e0e1462e84b50342040c62185f90342304c60e878b1d060ecc2f7897912fe15b42bc92e111660f74197434f85a608b430483ef0e460d3ca2087c10efd0f7607f83dd05c6) (ReplayFast.packedGroup 6 0x1aca0f7c1a1018e17543f18061013e04942fb856f0c26248497080190462040421041ad820e2ec406387e300c2027c0928103034219ac11881ee820f041c0d68bd9020e06b49c68107018e0184156835190820d42156c107035a2ec20d8c233065906b636681a103622cf40638061070a12f2083c449020e0ab40d887e7018e018408192d9013e288c23085d3073e06840638c5b181231142a54107a70a12f4224938f263e06840638061020603d404f841f020e0f9c116931305a22ffcabc8175019e074a083c1ad0206031c030809f034217e40838bff0c262484970878c86a30d441b883ee867f0cfc7524449803212d2212c7b1183907be0808c0a820f040c320404985a608b41f584a70e2a07bc024810704c90e7e063806100321d821a1c2d10051006600c85e0848303344bb872d037d08c62fb80c70c8d06b606392d900c1055e16883bd12ee1cb40ab84250d120d0c33b40198032031c9c78061024e11220abc22d05a20ef43ee860b048225dc39680cf084a08c41cf815725e21bfc31f4019835a00649c241ad836206b2154c1a1171106b63ad81ad270a040c063809f024a17dc36681a117fe310c2f78101182506b606380612b6a0aa422980c700c21f9c0d08b2d167606b45da80a3265a11b2154c0c700c24e2a0dfc343037d078e303864b0e5615ca063c1a1018e14949c740c78342304c0f180c703421c120f1c5e1034206c459e9385077e207482f8103034207e40c082f309da17d472595ef082e4c7c1c2957b0cda092c3d1951d003a51a40108c0717da307439182a903c60d5c1ff91b489db0684063860e86a3528c16b83970e210a2615882ab17b9068e3178bc882270ae416282cb18c5031e1a881a3103a13b406393851e4e34b2063c3e9103a13b406383c10fba0bcc73f83350c1a4e1472595ef263e19b418383a90da245f4144811306ea1de4a76460d87822074306905f00324f62276c351034218e21a8d5b509da0d44179881d0c16505442593db1c96048c081824a89db0684276471585a64c6a154c723183a0aa45fc438987620e22369d17b22f2082c8c042a98552078c8d94427884e378a367c7d92a4d1aee4bd96928d071a0c35942af87560abc9d5432585c60d5c19243db8a221b4a1a7c81f069d0b9e1b682e6864b0f6c192426ba56e09aa1c7c81f071d109e29b877486875cb41a143d58d9e4eba1e8c3ab07a10bc61ea8426818f0e4406340f381e60bc22a0c2d30a8103e635d80f88e230f2cb4e4343873a0d0a010c7df0041131e24584c680c306840308103259d03860708c308dd7022c97980268daf0cfc197408598621b1407e91c880c306845fc80610342310a030c06109ee0212366c1a118b902160d080848ba31b7c05687808a3703d428d45a589525992042cc590bc24e142e885a518260214386957b17da1b343cf96310e1117460428c5c8b5303fc99680b30ac1021603084f7010a068462c408583420b142d285e100c24e142d480190ba2317c2fc86d70c262ffc30685a50bc2006498f80a32c462fb49c38085038a30ecb3286df0e1e18b445287468daf0ec498f80a3124624244588bed0e461e0409ac2450daa0e1c09a86aa8b5306846094579906e2ce21c1c6df0f21021607a931f2c4602cc05b84cf0ac212e4355836f2d01018619781a10b4a02142bc85e100c2317460985ef0bf21c52030c5a5010a15e462e8c59182601842d4805e810b06842f09385263e028c1c180852d6e30ea042d3850b4a094c2bc8c130d8a03f45f68723010a47940b9907086cf0d9c99642ad83420ab2367c1a1170d1b3662e8c590e46310c36e878b23e11ace62f876b18951a860e491f08d3f372c2168db88cd7068461245d3834230aa1c4c22905520e222d5c6e10ec90e0e2e9842d0af2090c49186130b5616a41c1424391e623fc121436986d20f461e89688884f0f8c1ef8d3c87130b8c1ab83888843304460a8427084111c6162847082970eac1aa814a8c5f18bc5ed46478ade17ba321d4c128a6127a317c7b1175916962d2938e8a2f0edc28b45a582024e122ccc7670ede57ba243d4a5090e51a2173c2e72aca03dc0c287248a570b54a5a44878d3e159a1f9c28d03da0fca207c60709461b3a19fd5b7067e103c295848685431e6c15041f18e3e07c22b9c6d70ac5152e2fb86830f5d0eee1dd85728a4b040496742ad83562e2a0d6c229055a16640d644ed985220bc62e434f8dba0edc1a741a389da31640d18dda89db20c425ec1a1185111c6389818c8843068460343b986da04fc3e3834d0d42159a1d7c70f29f10bc63c182f085670acc3568748865717fc09687b106550c9609683250c6504de09b968c875b0ecc3c585d9075a141c2b895e0875b1e2c57a4203840641d48f6821123790df68fa840b23ad081600b80130299076631881d88407080c102821d2109080e90c8203218908061be83ad0436080490b43ada3d6083c8dd437da4da475c102920a86430c841be820f044a420a1bed217041a430210cc37d075a086410d90c0875b427410e926c86fb475c8f5822520e50c86936909d0422482a189c04f08790c0e03c814485172fd41458c0e818f16ec2e180c70c5109ae8db826a8603322c1718c9485db35346d681e319a50ba62058234851707245f442838d8a4752063c0c7102d094e1e685f52bee)) (q (ReplayFast.packedGroup 6 0x134029957501624b6407a80ff0146088408180c90bfa0ecc108821b0e260c9c40f92e3002236542cd836f0dd5086e11081031c5508462fe81971c2e1b6c1d681bb89ea0cba0dac0c9024617a403187e305e606d442481bb0422165cad3421185b60ad42f487e30cc21c348a384f12b4e1c249e690f302e6037ca9441bb9bb6040c0d68dca836b040c064812300c61f8c17986610e1a06d415a82db228e13d419784f10376215c27092452472117491f41d780d24fd20ddc6610e1a451c2f484f1267a187c27385ae836b372c6ed81ada5b2370436d83ad09ea36e20cbc197103e155a091c01918a600646a4810300c600641ef80c90bfa05fc11a881d07661f8c3eb82f31baa38dc710800704120ae42ec8e8307d225e44bf898510f6229c4598633031e36a408e836f04f623241148d1f25b2383c6679017130e086c17e4063824613e40314129833e3172031c12918ba067c031412980c604a40cf8c06821720d4085414380323522094c063033e04a42fd81432bde1b5415b8c588287067c40e8c590f5e264c43082af17d904a60318123033e0bcc094810b18bd04a641a8c5e824700644aa806380c6048c094814309f2041a0a1c3bf263e21041c280a32bde417c36a814309f2006463e8ce71a660af4add414389f2006407a83bf1082417c29b931f2d6e0e14b30814d2bde1b54051814317ea306414495bb17d1050e42096b7070a17d41df933d05e6588c0eb905f019200643fe85372cd21f348959135025a04c611e8cf6825304c42788128826304a40318019018e352400c92d9103a314c00c85fb019238dc2388d1e8253048c09481431aa2048c094814318ba018c091812902860efc06481ad20be39040988db0835b018c0918129028655d40518103103a06b40da8e291a2e382436f8550836b207470a8e412c6e349a0d6c81d2aea028c026805300fe39020a1c2f3108606aa094c0190206018c2fd87d90252384471c8c551a96388c2eb82350e260ae40bf83e30192141c40e961101f64c744c5898f118621bc45484b101ce09fc1088cd0825300640818d490032314c00c8e0f003205fc11a881d263e028c2fd87d90252141c2eb8e372c2a15444c586d511fe050c461412980323882091c0630bf6048c09484ff013d04a696c84f100320ad46138d3719f6031c6e980c90452160a091c1ad00c6048c6f08103263e04a4af782f32d66392c0be87fd0496501c6ed8dc11a761c4c15c923709ea1a7a095d56d07e104a605185fb103a30a41f18ddb1a760324b0a89911106063c0958ddb1a7601fe27a801181921c4c97180c907c617ecb0a87130572263c4c880bb065e21bc454885d110606ec11582b301ce09fc3a4818f00fe506c0948010824700642fd87d9184e375c6df8d37018e374c0bf83e30206048c40e82b91b92262c4c895b10a0e175c47f88c50daa050e2568444824700640638dd3103a5852031c0630246050c27881a082874b641df81b507d25adc2bc41238032018c09184f11bad048e0318123003213c46ec4123803212246ea40638246018c0a141b58032088471d406380c6207409183bf20be06043ed8e4b2bde4c7c183951d07520fa411882f3018e06ae07a96231c9617d408195a7131215a479380968247378400c812300c6207472595ef0cda0bcc98f8417013a06d408185f50302182cac9412380c6207406382f31bc6042e0818e4b2bde19b42fa81810c0a092c89087a302461dec26c85cc818f006411a40bfab72042a031c01900c6031c0d680bf2b6a06aa05fc3bf03021f6c98f9623108202fc725905f01360c1c1d483e9046313e40f7c01918ae35341768cd31b5a032419241b589f237620d6c4f9013d031e00c80c7086a0e140d5c4f91c7d031e00c80c709f2375a063c0192b7a0aec6ec406385e6018c0638103035606d40d68e2c836b0064081810b0ad238920d5c01902060bcc0d58709035a38fc6308d2b1aaa386472295750dbe032427a93cd256e0cbc2169156835b00643848103044259547088c551a9634843868209019202b488f93cd22e106ae08182f3021615a40d0410b906e042a063c0630356031c0818dcc818f00640818dc9018e373a0d5c06305b60ad4179851503561c246e18d010b56198438692528357006428a82db056a05f40e281ab185a34f46ec8dc509ea03246de842d227906ae04f80c7906a042a031c01905e6040c03180c7035638b41108e228357006408185f52b7238944218f272b49031e00c81031b9237346e784f502fa031c6da406380c6050cadc81a11086177a0d0c0191c79050e08382211c8d041e00c8e3a80c7018c6f0801902060bcc0be8107184e30b427a80c71845041e98f80a3020605f417985fd013e13d41978571018e362c69e82f11b8a04b406485d7085a063c121887c818f180c27a85f50206060441a8e5b028657bc0b9824b243e0c74b5682c280c7006408183c905e6018c6eb8dc320fa13d46dd92b70cc21c34216857106b9018e98f80a3013e13d4031832f1b8a377c21685710bae090c4768341194d027e6ea8019836a06ac00c938e80c30d5c10b40198552031c03081ad020e07bc1a181a1018e0184081809f17fe1f8c09285f70baa006434141ef835a041c0d081031886068406387e300c2027c09285f70baa00642b7861312424b840f782d70052) (q (ReplayFast.packedGroup 6 0xbbc3e494c70d220a9403484d28253349c1bb8e412aea0efc2f481811c2a08cc38493630dbe1be434d809d0a26185c2e7410f99b6049c69381c907620dbc014810f0aea559462882e10f520fb417c410f9a4e390470a87090dbe0df205fc10306ee210c6c6800b2b123804ab14085817613e4042404983020f2496b80b10091021605f8085021e067c62f8c1d02963162087c0bf010a004413784271b12378c08182e30bf6274c6148dcb06520cac4c6812d0a0e0d5c42d85470a8a15c47fc40bf820602ec0858085017e043c0cf8c431d062614430812882af0b341608d248253307462c82cd07a1043e05d8085021602fc3eb86050bd200440c08dcb0a0e17647418979185221ec6c4817f0bfa18cc48a80c50942156205fc1291bc1021605f8103010a043c0cf8c5918be310c16683d703a20d845f6410f817602fc08180850fc61c3442486611bb6372c0d68cff0dba4b342788708810b043c05f80bb0a6e055c62c8c5d059a05ec12982df0e4613d4042417b98be0f5c6218c5925b230ec5f68625119e13d44778c3102f610b41a04157833e043e08180bf00220fac05d85371bc2376c6148de30fb60f34b11931f0bfa0f8c07a81bf19fe094c16282df194607241ad81cd016e07b409d815722f605d40b894f50696043a0e6ccff058a37041c18270837f30a46e585070bfa05fc1f585e90a6e060411692d9094e370428985d7037e23f427a869f0b6236e20dfc7d9122a128420a415787d65594628839d05de531c0ce40bf820602fc0ab817d833e31620abc0bb02fa02fc085870d02ae0b340cf8c430f160b7cabd8723239d02fe08180bb1bb6042c008870d0cc202fc67f82c505be55ec0e68ca282fb02ec08581290176042c6f04157802202fe29b81810792013407f8677003e090205dc0191af60064008853702620efc08181bf017e14ac3ca81f904121c343e680bb103a041c0be822b2af6055c0e491f6845704c400880bf07ce06fc1df81f901fe150210dc0191b3636bc74186dd0f3905f600c83b3192a330409a8cd282af00641d98cf71a22348c09ac78b0bb2063a05fc019017e1f8c09881030e1a08240ab957b037e06ac11a8211057a07248e7840b13b6476205fc019017e207411a40bf8032055c0df801102620f9c05f817d265a028c0d58123000e0ec429b80bb03422f5c4c589091162084415e81c9026a18b20bec019046a018e2a48063108d02fe0ab80110262040c29b8181017e17cc28d40bf803255ec08180bf19a23484384965504121c343504157837e004409883bf07ce040c29b8181045a4b6407f93132b120b442d985490752055c058822d108e05f407a830702ea05c40ce868b0d561d34066829b00f60cfa0dfc011026206fc00c87e3077e417c01482d5024e55ec1b781030a6e06042a482090e1a211c10d85f3265a03d42ba8c51101e57fc26185ce843700640d587e30f861c2414091f0837f00640838c53026203d41b783bf20be004429b8181043615d4ab28c5105de531c06781be843704c40818011077e049c82f881d06de39fc0d5931f014603d42fa802905aa1524153957b07ce14dc0c081c504664d8c37c809d0a26173c0d082110032383c00c81c907c60ea417083b10bfa14dc71b86df0ba24c7444f88a312121c3c28184dd1166217c4ab81bf054a0be419e87850926039c24c818b20a9084600c8cce83df00646d441d785821b8405682492bd906ae00c8d1e82970b340a541978d3208d2091c01918a5004600881011a5e048c0808011032e08840d58c131b0a06d427c8d7e836b040c6b985d901920dec1a78d6d25b233ca0d5c123032e04040088d83035613e4091800b1b1a040c08086228357048c080819710864b641c281aa832f040400881970367067c6094197802204046b2418faa4a1fb2098c0192869048e0088101023b00646bd409f9c0a1b7436d8d0a810f01a405b407f88b6021a031d31f079a17d40c085428023027c27c810300fe004404f80630a6e3164621882d0a0e047427a8c30823b310c0bd805e813f0064629807f833e004600884f90022027c00c8c530032040c17980630fc61c341048197077e14dc08e807f054e52d43e680bb024501fe0c780191a920bcc29b95b50f9a02ecabd81ef23ee01fc00c8130831f0064aa2411d8032040c1df83b307ca00a41b7905f054e207441d811d12f23a0c710411d803217f40bf87d710f6229c0a195bf0192063c08e827b2d4e22fa0cbc01902061f8c29b843505ae082438680290f9a02ec92d812381ba038c07291772246075c86a40bb803259aa03fc3df02fe0ecc3eb812d05c61ec431992e310fa220443f8859115222d413b864480230044091807f00c6353c0818d430442354c40f850700be15c427a8d3e80ff34ec008c123002201fc62c80bb2aea028c110810300c60ae462f85fb032e310a05dcc5925b2018c1d980bb0bf60c9c61d40bb8442317a03fcc290023048c0da810300c6004471384f104550046031801101ea55d40518221020617f415c80bb016e014c0cb8e2b103e01fa0cbc78b0bb206cc0cb8d28836708a43f840bb8442040c06485fd02fe0ecc108821b0e260c9c40f80bb1a160e1c0d9401182064b640088e27045755d405183bf0192141c3c585d91c2613d46fc8571085a017cb19881d10fa417c3198dae8023) (ReplayFast.packedGroup 6 0x36bc692809d1afd03ee07d819f17f2027460940fb9b32357c67c86df2bc503a66ed8cff1852370434f86df2336062c8ab40bf8bd20044230962301ea18042c88457079a1f6c310881d05be02fc27882df2c464c7c1e687db03024d8c04d81b7059e2274aa88ca318e2337466a8c81046e32ea05fc5e903021cbc27884e9036102ee27a81308163055c3c78dda813b0ec41b4404d8262040c1e6931f0bd2004423081810c021f6c0129623270e173c287862b0b2205e4026855b0dad021609f86c080c3105c0e2809d0235013698f962301ea158404e8593020617d43ed818102f24d5c139849e8093026c2b2403d80320a2a012c03d01fe004423083c9004a08b41f383430b9216cc05886370dea00f401281752625009601e80ff25b200442308103004a164430085e9009a1884110813d108a13d421d86c508aa56bc0249437010a192a024c01108c200942c8804d007a17a496c86010c42211407f84f508aa2074081843b09fa08841b7927300920cbc1ee8061017602fc3c58d431c4e381c1c78e2a817f36146bf81b51a5d02ee6a88e471c821ab407d40498d8a1c34197804901fa01843568d4f1c26389c064859c80c3337466a8c8119760e3c66d4049a5424a2422e92ac804b00f407f92d90022118408180bb017e0094024843b00c2001c16b80290d8e07740748105026a025a074c0f501d10416024803d020600442308061004a4b6400382d7005202ec36380bf288603fc21d8105026b479c22a81710dad041607f82d700521b1c0ee83c90d6a0e5c082816a80c3006401280bf017600f407f801108c2040c1e481810fb60e1409c931f0d520d2c07a80b1004e0184b4094430d8e57ec355958f1c960774a8e83a90802052a030c36f0f8e05e4939872f00de192a024c025017e02ec01e80ff25b20044230810300921b1c220806109ee001a074c3c901d2107c13140078032001a030c385263e0d2c07a80b1083e022c337404981fe0f24014836f20be0b5c07a856100c2211a012c019017e02ec01e80ff25b2004423081030fba1c641f484350f8a04d43868209004a0ba41e4818101ea158400e827c804b004423087c50c1200f41f4967b0e321f7407f92d90792060469686b5103a0d4c024827d004a0f6a024c0190092022420c8cb9192a322c66885dd2b9505ae00c814b8426333a09ac4350a0504ae07280dd209d02ee01e80ff002211841e480bf01ea04ac20f80e9265616d432c8167282e02ec16b8de72a9104ae05f80112b5a118205fc03d002211842c980bb05ae02fa082c75d04d102fe01486d902ea05cc04b80190cc6333a05dd2d90a05012622880890c3500f6098804d01fe007c05d80cd017608b4098801108c218042f485910c422074026813d01fe0f2401e8105000202fc10f82d30eb207c4024829f00f615ca05fc01108c204f400f818110924bbc05f8564820b007c00e86010b22188428084b90ac221243e28372807b02ec11681310022118430085e90b22188440e804d027a0f2408181810fb6042cade86a909ea56bc22a864b03c61f1c3df870f07d607b4a00870b0c9a0a6c153832f020a067c07e8c1317da0d8401e41059bb6328c6f18105185100f6934803d08ba499205dc13109f202ea094d24501ca42ea05dc131017617a400884610c021644310804d109202fc30085e90b221884424881d009a04f496c95af032220342e282a324e60d4c09481b307560f1c33983fd033e233462c8c5d0d7630ea094cd650206372c6f081fd1b1102fe09e84ae817700442308131009a04f41e4810325ae16440c087db02161aa4ad781910a1e02ec09596812a3a085205dc01108c21644026813d0bd20f2408192d92b7a4b5c0f081910b8a1154ad784f50cae09849fd82a3010b01a436b406181624c7a02fc019032d004608080bb09e2004405d8061077e02fc07a80ff2aea0ddc02f85e9010a4cf4abd96610e1205ac646812909ea0f9cad386c5012208641b7840b054104a62cd94ab02ea1b1410c4085802202ec03083bf07ce040c1bb931305a205d40b8822d09ea4d1413586c50dad018602f81b31ac9017e05d801100be207403083bf07ce10440ba95d280c3017c05d808500c213e440e810f025204d4413817c826b067c62f4129abde1b5498f80a3020636242138c291b9604b42fe850709ea36e42b88545120e23cca158e011b810186042805f103a02ec0088061024f13e4087c10f024e20b44118e42824f376c40f8de2821f390472388271bc1021602f881d26720042030c3eb0bd206041e681031c9657bc33687a3094e08b4700823280bf02ec00880850206088405f805f00c2043c09a812729d630740fe8c42824f021408180110176017c11080bf00c2043c09a80f501fe55d40518377024e04a40a58e271b3a0b1436e95ba82970ecc3c585d91d06063c4c08daf11420af436e862c826b0ecc64c81351989049e1d9801107ce08b496c931305a20d4c0ce82170e1e36bc64c8d9905964e5a087cdb31c56070466e406198ba336c6d880611c8d017e0428103002202ec05f8127005255ec153810f0252017c66281c92c2613c4703405f8a0e017c2b881ba82533454283805f0ae213d4683410f877e417c1b780290022049c07a80ff04420f9c08183770a6e317466d8e471a4e072408781290aea0fccab28c51073a))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c4c582e1121222c417e85d10ea21e1c36a81ac816f0044230813f18a20d3405b8027051e16920c1c2e7023904de0c183f5050a04da043d31f051a07140438d6283c306c40c9821e836b07840c981b4807b00f40c981b5039206c201dc08b05a20b540ec80c7046e20dc1f381ab166603ec0808063002203fc98f80f5023a02cc23081c90ac200ec1414237853608dc11ec10101f508de0f78357023908c60d58227839204720e3c199024506b62f8827a81170b44abd82ad038e0b5416882a7018e207404580a3044e4f641ea829d036a09f436e83b7048e2284084898126ea06b2113c1c7044e07840cc81010511089e051822702ae06640808800844f0434063881d076e04049f186dd048e22844c087ef0bb208dc0cc823c83b70edc1508241048e1764afe408b85aa031c40e82ad1cf60b441f382a70116076c0c08101265a008c1828199044e07840ab937f0461076e063881d1ca6071c15393d907aa0a740da827d0dba584c2aa81b309aa076c08481ad0bb20ebc28b408b87ce0a1c0458304853b0a740c981e10dba055a156ce7b062a03ea14ec19303c2055c05496b92c550a668c388c12aee30bc190429398b2317436d8c3a847f2e6c36e8bc084171bcc5f886dd1879065e3a78c38819f2e7c38e8bbc81173bdc06781970116076616a80db8816031a053c9510416004c172408b819e0dbc04583a307ce036c14e877f00e652949aa8695014e012c149832e81b70e447b286d5032e033c1b7837101160e8c14c84eb065e036c362803b05263df4aa5949d04ca3cac11f81ca81b7022c067819707ce0e44209836f053213ac19783710ea60a4c10880db0559065e045832f03b2065a149c9cd02ee1d5a0ecc0cf01160e4416086c506de060c0c281d900e60a34a528027014e0b947fe804b1e7a3f420ecc0cf01160e4416086c506de0dc4149859102ee3c4c156834900ea076422c42c1908a57d2156cf132a961d5a149c0cf0746170c2dd83e70c42102caf440cf81160e441f384e1005a1044989840d14e2033c30f86c5065e2734729819714f2036e03480da832f0604097cb9703262fb2067c3e7072210345389313005a022c28180cf025e065c0c085bb023e0b3436a80db2d8258720cbc181019b06fc0c9819681170e441f380cd081a0dc40668f650daa060c0c2808b07460e440c08293004e01cc03a820b055a0994a028a02855b0dc40c181850116186c2cd82108417254493a96251cee397c1058e6285273d9436a8013014e13bcb1f40cd830609bc146829305a20b540668183030a022c0a78181006213d4063840b05860b0406f803909de2e040c982ad03650b3653c95770f4d0b0622d82c11d323a8475c868727850b0e0c08b98858306045cc8e4e85770c1c890841a80c30efc2fa884100c24ccc1ba83e50ece2652030c3bf0bea210499986e90fee19b4b5b818100224c7c0308460856f0c34abd42b5a5b24f62159d55104210abe24a8045087d006600c830080470064011420980320822049c01901250ab600c862685530064214403b803200ea152c0191a390a8e00c8b5285430064b2a429b8032521a145c0192b7d0a2600c8b4a8503006471c427f8032384213ec019179d09ee00c8e0e84ef00642bf427380321612138c0190af909ae00c858684c700645d542498032365a120c0191c0508f600c8c3e846f00645b3423580322e12118c019186d08ae00c8c18843f00646074219803233ba10bc0191ad1085600c8b56842700646b841f1803235f20f6c01916b5078e00c8b7283c300645fa41d7803234320e8c0191689073600c8c8a8397006463641bf80322fa20ddc019192906de00c8cd0836b00645ce41b380322eea0d8c019174906b600c8bc2833b0064669419780322e520cac0191971063e00c8e0c82fb006470f417b8032369a0b5c0191c6d055e00c8c548297006462b41398612541209ac1010099007600e84a9086d04ae278885682371f7c3f0802a815702ac5c680ad172102ae05480ab18cd042e1c59546820b01bc22c40fd8032315c0c98bd0813b04ac04e40fb80322e8a074c019179902ee62c819517a5013609884f9026213c40088461026202ec02685910c0217a4310884902060094377881d01d2067c62e8c3b183a2fe4609835503ad03a66ed8cff1bc237041db80ad0d3e147a05fc19f07b9027684980d9228d013609884f10262009402684f5263e5984b118090809b00442308181026218042f487db004a4c7cb1193870b9e143c2c8845702060f3402682610f460854267829509ea1c2a026c13102060f3498f85e9002211840c086010fb6009405182530b22115c0858621103a01341a9809d042a1b5426781c526c6026c05d80bf01d21b0c0be80fb033e310a07dc32f033e2fe461d81cb2bd650aa074c0b1059e0b7caa8832d18e233746628cd5197658dc64040bf817604c498f85e9079a00940088461013a085426786010b22115c36a804d02ce040c0c087db2c464e1c2e7850f0c5614140518621103a36e40588dc11bb6372c614869f2856175c47a88fb11e6240443989570a3a1d2c23780e70316417204ec131009a059c08183cd263e17a40088461030218043ed80252c464e1c2e7850f0c56028c129859108ae042c31087870fe6092c89080bb017e15cc27080b109e20d4c40e80e901f6) (ReplayFast.packedGroup 6 0xc64a1281690159021e14282cd2392021c8e14099813245ea083d2d5222903f62798018816f3c1404181d080c3078c0cc814a807b06fc0cc81d0803313e400395b505160a9c16b827b003200f406682a30e36030416a93d9036a03f411e82290fb207841d887931136561445f80b707ca0dbc0ce8157176a124440e82f502fd00f627c82d70032249c011823d0079006600c84f9000d00661df82d709f2071c011823d020609ec00c83e520be018440e81ab176a041a00cc2d7047a09ec1538731015a006410484910355071e27c81c6864717a4191427b89f209ea191c0112b52118217bc193177d0b3e17b8194841708c4167820b11d90c861de905e862b2e9c0c98c12822f038418a8116863b045c62c431581c20b1c186c193172d044e089827d057a3492070c0e117d90c2e32c95a8833f2dec0cf8b8e860f14f48704305adce0be205fc0bf0cc10c068f291e1055a477217ed289255a0ab495042f9971206a461442f1a46a48f4156924285df48cc160923084c70bbc13182b918ed0bbe1318ca085db144c26242e986de04c2173d26b24c20ab493342e588b61aba13bc45b04ed09ce22d827285c7116c21942e188b610c2138c45b04e109ae22d826a85b7116c22542d388b6111a167c475065d0b36235832e858f1ab419742c58aee0cba161c465065d0b06231832e855f117c19742ad88ba0cba142c46f065d04de09b8284846708b411942278202089a123c5ed048d0aae24d8008828319a415740ed830203b207cc60701f1046e08d8140854b385c4118e14853b17a402083c4810f19a41894085865e021c9c18084853714842ed961f024900f601e80cc85330cc429d8539232504de09b91a70a7e4aba147d14b01a643da143d18d066214f49204285a3424a5429e92a285070a0c142873522e643040699114850b430c8b480d3222d0a0e0c187390e7e45bc069911c8503127c27d86c884871c240d685548107020c197420b8bae090a0fdc4f103f5065e105819684ff542c0034263858e098a13ec6ed1901098e16582b11a7109261f28374848f1e5c2854245893a1b12120c06f09ae05f422c41bd837a0cba11bc731046b207406341cb858a0b2c0e54231885a0cba113d32b00990186030819c8433048c10c8101032603a210cc1bb0462089c10c423184220bcc0ec81bb0461089e1138210845713c401140a98e362ee40548d0a843f436486b853b21b5086e0cc8022842f06ec0d541c58e2606820ddc0fb0367040401241b1815a1cc4063419d8782399a0cac19509f208220cac3dd032a06746bf8d831ae6176410482211b0a207c0d8802519e606cc16286dd0fde26040e284f510ba59446b341b187ba06645ac419d8cc206745ac804d03522e9a0cec1af0cc106560c98ba6831f35fc720878b1c4d05fe87e90e92b020a643f290fa82d3472c3f291ce815b071c599810702d6085c00c835102d6041c10b8019047a00944684019826206ac11e8019015a063c060884107825ad410882bd007a439a056c84100c2025a00cc23d054e06c40e681cb003206ec0ca83b1015a04c4420800704520f6406680110bea57bc0df846102d21b540bf86cf033906c62cc823d0182063c09882a710820f0400396b5036a0a8c01e8e95043608d413183890361086e1148193076a08ac10f82452b0a226a10bc4f302d5075e0a182ab0355055e13e819302ad063e38d818f03ad085672195911b5d084e0e28cda83e3317c40f8c5c83db1e845ec41db8c6a1a3a0ecc11d16660d8c10841c5998a1e2c64641c1804613c459941b387660edc67941ad835a06cc6398cbc83671b7436d8c66835b384c63786e119ad063e05680a9036505ee3ed817a8307060c8658739219d060e399873f21a505f62f193f280431fdc99980210c9105ee3ee810f000104de29c853b235902ee05d8dda823f0fe4431411783262f4a079c6050645039e2848511022d022e300859109f9021e04396c72119021e217846b08ca48c2042d6b1010a48ec237923c810b119423392428077102c84d4007828600ec10882d10356071c16a80c7103a076404582d1054e03fc0428007010e039c0f8827d03920a72073c1e10dba047c16a80c7081220741f382a70392584c07380d50152098c0d983570d2e0df489884c1099a0a1c1d480f309c9039e36e80c7103a1e04450898111a603a2043c0871002008c10a81ed0dba4cb4051837e810f0a9c08380c7103a040c09b8011024a0edc36e817b0426021c2ec898110de228447b885d048e594419780f50b52085c9cb901709761c3c10e84a12cca0314073417b818e2074add821a826f028c056932d04fe085c12081c10491001e07f81c705aa076416882a7026e2ccc081800702f602b413d417b820e089c063881d2c26076a09bc08501fe0b5416882a7018e207401e829d01d1021607f81c705aa031c40e81d905a20a9c5b682a51afe0a04b09818f026e05ec1ea800785aa031c20480110efa049407a83f3010a001a09bc281018e20741ab83d5020607f40be40ff87c203ea05bc22b0326098a043cd7f03e211cc109403b8286071c10882d5018e20dc3ed840903b2022c16883e700762ccc173813701f6060400880ff263e1184051813f0dce0c2c043818302d606840d58231024602dc1d887db05aa031c204881d03b20f9c3d4828517ae)) (q (ReplayFast.packedGroup 6 0x1548e2805d238e019483586811e2e019c1668087238619a402784bf087e1374293406780aa12048e2405580ca0154835403380ca41ac02e91c700ce058c01991c080cf01948358093238a003c02e91c700ce470c166802309f62cca019c06520d6024c8e2805b00ba471c03391c3059a00cc8e4945323661a3404f82db11ce02640e8409f80ca41ac04991c5001e14dc0618146812701748e3806520d6019c8e182cd006612048e4406780664724032906b00ba471c33480670586471498684e121ce034c897406780664724032906b08f6471402ac00f01320702019c06520d601748e386a5006655441128345013247048e894c101264712019c06700aa050449d8033013d0506033814100ca41ac02e91c7050a0154a3a86510992472a0a0c06520d601748e382850cfe02a2019c06520d600cc26590e6813f21a4033806520d601748e38285013201fc23b805b23890266032809920d5019e02a84ab00ca41ac02e91c7050a470c0a0814b006e19549d0932105c10156032906b00ba471c14286a5013e470c24f814102964e8449d886900ca41ac02e91c700ce47040b1928f00aa1384897406780ca41ac02e8067238d052e032906b00ba471c14286a52aa2089432191c082831a94032805d20d6471c142849f0cf6052a04fc06520d601748e38285013e02a623b91c480cf059c033409f80ca41ac02e91c7001e019e0af802280cb027c02e91c709064714032853b0d4645ea032c05d238e027c24d91c900ce470424791c30906471433f80a91dae46cc0208a1f0d46053c8bd827300ca06e2054c09f00ba471c03391c11272243c0b0827280cf027c24191c50152050404f848300ce47120a0c05d238e14dc29d81408153027c24191c50186019e0b8849b239219fc24791c300ba471c0208a1f2366019c16d88e7121e02a4138414188fa45ea061c05d238e14e429d816923a102a628a8519239e0c44061409f80ba471c04f91c50582472415691c318ea13cc02e91c7013e471416091c9015208d415591d2815301748e3809f238a0b048e482ad238631d40a085eb097e113433486811e2e02a414d853926324742054c60126b9027e02e91c70d023c5c0bf84f109f2055c8e1815b23921a4c35e84d71e2e05fc340805d238e13c40ab91c302b64724a13817d09f2199433391cb239e14640ce803f21ce099c259809f1c120984054419d80ba471c78b868102fe13c40ab91c302b6472433391cf0a32135ca13817d09c244bc26f91cd296646cc14f82791a85055e022815682ff0104270912f09be4734a5991b3053e09e40a14157887a010c3188240825b4cbcaa84031a2f60674159833903de04b4091400f80ba471c161807d00ba471c00791c302ae00c40d0853b22f60d1424695508063003c8e1805b00ba471c018917b0a7605fc8e7848d239219fc4be943105b505fe00791c300ba00c40ab807d28ca05e2018c00f2386110c03e805d091a05fc140800f238612340bf84fb239219fc02d814f00ba471c8e7865312fa24cc49c93a32752243c018803305b609ac87380110a2a03ac0b3913b0182231c08c417f80ba471c0d0853b22f605fc0b391c082ff05fc8e441d1921e09ca0d0c05b029e06820e3c67f04e606e6a8382da834301748e3827312164ea41694157829e01740ab91c6801f053c02e91c702ae003c280814f00ba110c03e842b093e471ca4d91cf023f146473788db121e09aa007c05d088601f4215849f006e016c0a791c7023e235446d88df2752243c435947300fe4744348800f26e2473c28c826a82d30cec8bd400f80ba110c03e842b093e471c9d4947323a21a4402d87550ebe47348e586850cb61b2c16d85370a7645ec1a291b30372083400791c10ee64dba0abc09323a1047e02e844300fa10ac24f91c71cde473c3338037029e047c3af91cb0cb60b8c28a809323a21de407f87a2823f199c02e91c70d7e526c8e8853928e6239c48782770a2a03fc125405d80ba47240b4849908fe122c83591c52386016c0d08157029e047c9474157834205a424c906b08fe471402d848b238601748e48099006e1954947802310ca12ac0ab409981be03640a890e7013244ba0d0c169093241ac04081a123a607448e881c7046e166c27d802283a305a424c906b00ba472411291c12aa24ecc06c912e838f05a424c906b010201748e482252382122c8e180370caa11fc8e2805b0cfe0b9449a893326624ea417082db095614fc011816f22f506860b4849920d601748e482252382187c040955108fe4714599859302de168c8bd80d90a7e44bc9d991d0833b41ac8e491c102ff0894108416982d201748e4817f238a09340ce417f82fe06848e184cb21ce071c06f906a838f068459b91c2834305a402e91c92c8a06720bfc16902fe06760b9906a82ff01740bf91c882d3025402e91c920d659148e1819d099605a20cec05d23920254835817fac8a46c48e1405d80ba13e40bf405d80ba41ac24e819d0a06017483594190ed2025c098419d89e605fe02e824520d5017602e91c5092e58ec8e194f302d3037c8734157a6620b8202ec05d2a19052e26f91cc80bb13e4a8687550ed247348e9805d236601ec9bc91d1282a1ffc0d0405d890a1a4c27087550ed23f0c8e591cd0d96474c398896722f644bc02e868704f21c5c4a9889903d6) (q (ReplayFast.packedGroup 6 0x2b6421812280c30ae403081990bfe1c4c0c6828880c7210c9c88843108205ac0318055057209bc35580ff106e17d43ed83bf0302040c0dd822702464b4c12580c90e5e02b415d8403038a4512056c843037620dc42083e505d2035a031c84301fe20dc42085f5032200440dd8227099e02b41df829526c6018c2d283e7280d064642193908293009401180250569050e3038011038104fe996877d016603ac9fb8027027a0042085c0fd000e09bc16c81bb272103a60568591027e03a4284858d2b065b142f18191103a135c000855d030a0342074c0ad0b2213c409f80e906da0e0408083b910ae05e427c80412a7604e4a0e86c508aa01b413a864b02920fdc16e94070216227406640e9815a1644278813f01d205e4b61953b0bd204d40d983bf2add03a61b78056815b04c4056802901f502b609881bb0065026607480e10132084c163818e813302b404c82c1033903a618080e9059e0bf2074c2e7232e453c0c583dc815b4a0c94c82af255901c614282cd2519013603890be8067001c07e950a805b03f4209401989ee1cc427c84f303c601fc00c804d037608f40c980e9020600a405687e30e1a082401681430192451c9e684e1237243cc91f843b01be48e484982ad02e64912016c10309f208f43988029015a1f8c104870d077e01fc27b81f9005a1da40198171249a48fc1269092809b13e4098401989e613e400c804d03c713cc10d404d809a23420bfc17f1885035e13f80d683c3054c84c41d7907a52120e8c0fd2959030e30f80c2839704045bf802283930a641434147a44a421c1269228818707240618147058249ea0e4d28125560abc94b40cf8326033a0cbc197019d071e9ac9606832f064c0cb41b9a122410482c818b032d06d626b825b0af506ae40e861d08f1068698f8708833b062c8d1417f846230ea0bac17502fe0b0412690b882ff42bc142929682eb430495582c3253d05a60b190b9214a056c860416382c64a04142928682c7591416692aa8297052c94082c324f5052e166963b252d051e06192868283097c8028133801e332a096d6632e31033e0678ba10dbe08fa08fccdb19ba208c65140e5854a3702061c15b055a4a7a02ac14300aa03fc003811d02d61aacaf781ab01ca03fc12980c3007903961f3883701fe040c01480110d6a5a04031817502ce03d4308857480ab03fc02a802527b901560a195ef0d5608b407f800700a9038e88182ad221d033617882ef055e056c91d40c3857e0724001404d847a0132049d6a92cdd021e04380930a7a14fc8ad409389a2449a043d16122ca14ec8954071a192056c854403389c200ca032c06522a6456c157916280cb01948a8815b22b9019615682c122a9014e85f90c9058242d2019d4a509be0a7a004c08701c6039403f80330012014c032953b09f21b1408b903480cb13d403f4053808e13c49eb400980fe021c01984f501c60374072807f054e0174a9d902903d2014ca5e86c500120dc427f875f00ca0302029d0490582056c08b90452086211426f888f0ee100ce043807f054e007c009803300a604641b893cf295a024a029c08701c60374072807f00a6529403790292be60c2437184ff0125014e02e807f0bc603cc04380e301ba039403887cd00a6030c03581e9208a14e482840c3843e0c2427f84fb0d8a045c09b4071827a5b12029c07f054e049414d85212d76025c1f38171083a40a438083088067014c04380e301ca01fc02e814f00d201cc038807502f20dc439380c3006640bc81590310a7603349bd902d03fe5b1466540cda06240d40e382c0818713c4184408781ba039403f82a700ba060408183bf2aea0c8c2f48101002203d401288451086021c30081130e1a0f9c206817102ce3a14094904f0aca4cf49b982970aea13ec265908521a2014c00490a720224312054c09f221e44241569102813f027c88082af220d027e160815b21fd02668af916b055e4562049c6f104f9021e10982cb031d01fe10b82bd0421017602e80678b36164c00880fa80bb01740dd8067039605aa033c05700ba019c07d80e301ba03941538731015a1f8c03f81bb03ad01fe1df810307ce07e4016931102ee0824386903b209e1da4a9690c5214e138415790b080cf015c02e81bb054e00a40da82bd01990046008846080cb528c1de839704d1017602b82a70c3e05d404b404b8096132c9eb4057826a5b9c09a82f880ab0f2c3f99672806703940719032806319cc131400f99321ec466e400380ca41ac02e91c7006645ec0ac80552382019c8e4822500060c6418d91b3294a003a001c08700ca41ac02a91c100ce4724112805d238e0a14019917b00ae0564001807f10ce243c13984f50061000e032906b00ce472402e91c7050a00cc8bd805702b2000c01b91c3012614ec0544093a93e09ca043c06520d601548e080672392089402e91c7050a00cc8bd805702b24744a7a831f04e6242c489887510d604cc001807e801f47140078b4680ab01548e2806520d600cc8bd805d238e056403391c9050a11dc8e180370caa079c8d9808723a253d433e8273121a242c48894a52662259449d831905c20b943da84ab0e621ff4011836f09ea0aa2043c067239201748e3806520d600cc8bd815900aa471414284772386079c8d9811f239e015c0968531251e14dc0e8886680cf) (ReplayFast.packedGroup 6 0x169c00340e58c02001a070c615000d036e2c4800681af165c00340c98b2a001a063c591000d03162c78006817f180c00340b98bc6001a05bc839000d02d630280068167211400340ad9086001a051c83d000d026e31080068133187c00340938c3a001a046c619000d021630b8006810317a4003407f8bce001a03ec5e5000d01d603a92332c8a423203ac28502b6422202fce470f6236c2023c4f1000d00d600385c70b7217041d385cb00ea00160038035000a011c30f839b00be104c2089447000201f43ee87db005a5564b1e808480bf00d4002804700bd01f6003807d006a001402387db0b2e1c3403f808102ee02fc7424081800e1f6c2cb870d000205cc7428e6907f6198203fc0070c3e01f401a8005008e0e6c2088413005a05dcb1e807e80fb001c01a8005008e187c3ef85b900fa56a42cb807302f61ddc82f8f050fb61c343ee82130266408203ec007006a001402380010fb61f7403e802309fe556203ec035000a020c023c0070b36165408a400f83da0652002c007006a187c3ef87dd000a166c2c784990b2a11fc27b849709f6122c0118047077650ec0078e89034a068a007c7db024a1f7403e8081001d01f60a8812d1e19011e17987db0fba043c03e8678800b01cc0038005008e000401a861f07361f6c3ee817b2c360214aac4005808e1b140038001006a187c00283a507361f6c3ee84ff0ebe1db41328413023e03040728f050e363942042c08300ff045c73c4047a95600d400283a1003e511c18b81730a5e583201ac04705e600d4003861f0cf2000424c847f092e122c03ece8d1fca402c3538fcc806b001c3ed87dd024e001c0238101021a187c01a807d0b3d00d61cd87db0fba13dc0878035082501f61cd803b0825011e003861f0646011c0e0405f800e13e40bd4047800e011c2ca80010fb61f740cc84f9006d011e00385b90312011c30f832327ee12dcb54800704561f6c386805e80eb188427a81aa80e713e40034069a1360b0484b406389ea001a030d35929b1016e031806100b5018e0b080611af1017e062959680330f9496f951e800f00640034015802a004c0464025850a48f2003c13100c60bcc063939100fe03ec00380030206009402f82090e1a0fa484981710d69018e07f811c80bf031c427803d108d015608580070456066401a810b000e00ec07e8049845600f409282c50442000c04a80370d8a038485b861f219100ee01a810b000e08ac11080fd000600f402a80950d8a0124070803720c643240a9803a80b707848304055806a042c45d9575000e08ac2f48221000600f40c0819901fa1b1430080a301c239e402a856d0b12153430f8c430986432410581f11c25015631090b70816058484d4049833208aa01bc1f118b100d627a810a800f042caba8047007a0efc0c081b306460404081801101ea4e1c27a80068067059404940078e1a180420584030b2203f40d580e92a5a172404d8637004e05e4939806f05fe30bc04c40038092000c0089390800701241f08007007a000c019870d0412164c0ec853700aa122c27b847f092e0dd4930823524de499c32a80370cfe07bc02d82db11c64cc4b9482e10956008c04081cd03fa06da019c0491e0a0842003c0030092040c2c580b68007000c024807d00be4e42001c049007a001c96c800309de020c400828909464cb42f98607099e132c279823502d6000436e86b106ce052a003c3bf0066008c041800700c600d499e85b50cbe08ea031c0070066008c041844f0c0e01f4031865f0159018e024856307c202d201ac0b90045001e02480330046001c01a826f00c22a940314033809200f41df807f037600641508709006601f406c86712286061c99e40198032048a01ac0fd01b5000e99680b3077e1df496c804900fa00f4081810100fe03d431b857502f20adc104870d0066000c8c8809d025200d403980750832480c767923e809301f4034822b0646187c02f80850802059c00885e90646185c30f881d01ea04040d99575077e060427884f526c60004024408580d208ac03e80110bd20c8c30f805f0012185c40e9575008e06cc9c3810302020efc0c081790c6e04fc04d84f5000206ac9ac85c908060212062c19907b902e603e80ad82be074a034c4f50105018e0af80d902ba4532030c15f0b01017e008836f28ed01560858029272100f6012803d01fa01540fd80c6807b588c98f85f5077e00943fb87db0fc6060404b83350826590c1f281b1064600f202ac0250bea0efc3fb87db0302017caba82210366588c79380972d76590c1f2803d8c06188427a852f2a5606d44c4859f2d0203bc2b54025807a015442180ff004a03b202ac03d00c617d43ed83bf2c464cf40c8840f002100f60648843108205ac01e87f300aa0ae407f80ad04a6000c0918063018a20dc40e85f50fb60efc0c0819900c24c7c99e81430206004401480f927ea128c3bd968105761e8c03484b90802199c10c8146807b018c5d791b90192210c07f85f5077e1fec06b802502924c7c08881df00d201cc05c85a1007902e6421884102d6018c1df85f50ff6035c05c80ff02922ebc01291b902225a940c6852100ea0e540648503092e3e64123864d0d2207240cc82cb037d06361ca80b9061d035e03185f5077e4c7c267933c8193210c01980ad815a210c07f81990291)))) (q (q (ReplayFast.packedGroup 6 0xf7418a819303d901ee03d8109011201f40b0813e8113031c0bc813d00f603dc0c281030212040401a808b00e6018c42b814f067e586c04b804d09c20e5c9ea80370142030412b8d63061901ee063817901d600d404580e500e6011c044806310ae0cfc052855b0abe137c26b84e126b255c4091815f0102013433a831d03e21ce417b819300f605ca044c0c702f204f401a80e50172142404480d082c3011c0638179027a03dc0c2803500c6053e42b833f01264d62086c1a30326312c2128c5e81b701cc04c815d16ea020c0868055077e104c1f380da821b01cc04c815d16ea06bc6ed40db80e602640ae8b7500aa04c401e80db033230141588bea81b742540cc8036806b0e4c01a40b18a2202c2047c0db011d038e03186c480a301440718533220d038e29c830680a34394889853b221900e6028803880d31ca403482c3051d034e06a8064819340ec88882852231027e221809f01c502ce03984d7008e005c0098d4108b204dc318863b21f21a2438340059e360012052c0a501663f9c1668fba81670a14b228fb6814b39dc739815b1cd500b62cf800781ae036c06480a503820664069810d077e001c0b080b30059034e06b8b28814b2dfc06b81c0805b0924016406180c202940be817502f60384046814f008e008c06380d72a5a10e421d8635002e144c09b84db0aa90016002808d01c246c4027852d099612fc26381370c6a034c07780c70a25053e04680e1014a053c8d8852d099612fc069813682ab011c21c414380c2050c0be81748287050c860807325fd050e02380610d4a46c40bd40d3809e03bc1e2952e80c301840be842b02d2034c0528e7d00b64194860809901c2011c03984d709be13840c1904b1c26062c11885291881016e046807902ee06240a7805a81a7591406c84e122cd0186023806101a63fec7e0866902a9034e0c88061014a135c27081950302050ca969383222a034c8b34181814a06041e7419580e60184362928680c301840c8c1912149058e26e804709ae061c0b14191808e39f4052818d90ae060605f84d70a4d018603081450301062605f84d7026d06060308285014a3fb40c0818789ae011c0a1885683033fb405280bf09ae011c0b1c527079d018635280a502c601840bb81c10d4a058c04c815d23364a4403984e109be455c182818b01fe03b401b4177811a0384a0f84d7008e04dc01180d7278101860468fc1014a053c030817682f705ec94390a5049a49ea0bdc17b2c8a0abc8574177a336054485241458a5a04aa028c05121660b04863405185860a149514025804a0142038c17700e205120bdd29f2c7643020bbc17700e249220bbc07125721cf495a4145828a4b2439d9256828b1d1439c925080e301c40a287330e8249620a2c071257e1cdc92740718e6a1d0c39f924a804b01c4161802480e3422c160908e809b013403892b12c8a4a12078c0f1254a49f4b2290b481e303c4157824d215104de0af85cf013600161c9800481e34324b1d928c81773d941cc9311014e06b2058c50d0b3d01ee1188bc480b703c409b40318ec600c2028d243211a093491d4039a17a4abc126929a806300c401c8709015a0b7a01cc0310d8a014404c94df067e016c04986d5103a00040d9807b015a102c372817900da071c7dd8fe7059a00e203dc05b03660c12018c6c500a20264a6f833f00b6024c36a881d00023d9403a80b10366051401886fd024e01ec0bc82eb26b21bea03dc6c5067e13840b386c5161e02ec37d807b01d2121a018c14501321b1402894df00ea02c419f84e11092088c018414580b60264362805129be01d405883bd2a3e0022058c709015a02c203ac075246a490c166908e826f4d640a2406180f2018202dc09300b6039c0e181a081cf4fb4011405b80464fb436280510132223c19f84d709c2008c042818102be03bc02d870904ba107c22a8521058a074a02dc0ef004602b4b1181cb06f2039c181805a80a322ec04a81710d8a026404280412a76507403781a700a222dc290801100da04dc18280a3015a076c38140518b7a015c05180ad00a24c4c3844127833e06a40934173a14603648aa408f81ca023a093c19317c5033e3848b810156033c10040b78b7e22da044c18504d901b61828161022d01ae0bd817302e2031c072806b24e601bc044806d116e03a42da809b024e02dc03292132342062c932831b1839049e3528065030e05dc0ad9199024e483a0bbd19f242205dc0c5820f17c1061e92e815b24c505ee020817a82fb01cc362417b80c602420bbc333233d00ce07280c70a12193c0208033012105ce07280c7023a193ca9941278316083c533411d891e04aa05bc6c50ace1a4407280b70ae502eeaa884e303361b4c0c580bb059230a2024c127023a03f41b9869d01465a12003c049000d05ae0eb800682c30744003415f8356001a061c0c3000d0576191800682af0c2c003415382ae001a0a5c359000d03ce079800682930a74003414786be001a0a1c17d000d022e0458006827f56a4003412b8256001a098c221000d04b62a78006825313f4003412786ca001a091c22f000d047e0f28006823b14d400341158cba001a005c00b000d0446b5d80068217355c00341039b26001a07fcd8d000d03f6ac1800681f7569c00340f98ad2001a07ad43b000d00be017800681db) (q (ReplayFast.packedGroup 6 0x440018067002601b2001c00300121f34008810d0036006406b8073003a00848039005008e023404c84e7258a007c95e957f001a1cd418e401d8042000c00487cd0022043400d806701ae01cc803900522da02649628047006e062c8d6816d00b60814863843b254658ec945401b8026004400c800900ce035c00187db00fe02b400583c108220e64010801b0f32007c036801c80430024033817c803b000c008802f021604343e68013015a025c07f8ec70039007e5d780bf05d9006e005800901ae092c0858003001200bc3e68013015a025c1e080ff0022006403380730846045c0fb825904ba006ca67810d0071006e3e68d630266446c06f90c68027004400c800900ce035c001807306e20dbc362801b08160ffc20282d9002601fc01780ff04a2008408b802880270dc400480d700e6006400d82d90816019c008836f02e205bc0198003003e048c00993fb022e1c3404486c5004e4aec96092c303aa129410a873500c1004e070808d006a1c3436280470872009426b80130112009c0ee80171a82173c08b9000804f1b1401340138d8a011c21c870d0472004c0ee81170112431494492c12356486402c91ec803f006c205800900e6019c362817106de0dc400880d70006148c1e1804705f610e4012401b80e6002406b8067003200441b8836f02e200cc001808d01c2006c29187cf01ea0f0c076802f022a18f426c80470176046a00dc00901c2023403980670d8a05c41b880d70246006c00580ff02224484125866d015e0e64015877b09ae01740de401b8012026403980670d8a05c41b783710022006406b800300764fec00f80250036073c038401f807618c431a800300120384046803500e6035c033801900220dc41b781710066138422c804109ae007c05394928077000c00480e1011a01cc06b8067003200441b8836f02e200cc362803b004a138402180b303b9010e02086c503360374aa840418e1a084c04e403b8012019c06b815480671b1412a81f703ea18c41258013001610fc01240118006004200cc00300220f9c00480d700e6006405695892c36011c07c40298f9a050200cc0470031009e08b820302664b02012c70d0112045c95092892c76431200dc7cd0e1a08540c792c121aa093495440198012017403380730032006c04c95888037030496a802480330b4436281170e1203040cb81068013052c0318009008e0062004c2910011006600d953d0031006e00c8003002204e4092801b0052009c037953b003100a600c8003008a10f431881db020a059402880d5010d009e03280d50151006e0048003003200440b880ed005e03cc081816b0d72137c17f80b900fa0ef4060801b008602a427380d2803703040398709091e0b64617826f032e0804055911522164414b2d90ec8013011c00d8003003205c404b8521014602b400880732d3603041de93132a3e1f34004846903924cdc0f98db31b6236bc6cc838f1a69006e00c8041000600640b880970a4202b4008807300c600c4aa480270036547c1c680250226559404840278006004496a40258e12065c878401b815a01cc38480a300061f3400490f521e20854103805e8033006400d80bf004a0dbca8f92dd005205e49598393009e03ac09d80270d6e0462012c03300c6006c00780030df60092019c00f003600cc031802580120092019c0bf0252011c00c801b006a018c019818c8033006c0078003067e0124042809300c6135c05286fb007604dc0bc80ef125601e400c814c8093018c00d80970077003c00d836f001201d201cc117003b45b406a911a8037018c05f8129008e000c00880730036007404d803100c20a4c17b831d03261b6c5ec401d80061bec05f8129008e004400780730b6a16dc2dc80b9079e138426f809301da013400e817901d624ac03c9607029a1b941b5831d2ae20a0a00ec00f00060044039836f0a46045c097810d1e0a431a00dc00f067e006c05c812a8037011c007833f26a200d405f8003002203cc04d840b02f20c4c42b804f03b6007401c801b01a202f4034813b00ee134c099403380e61a2405d400f80e6038a001c07301c6000c0358443008e031c0078081077e05740d9933d02ca018c07480b70c95003e007806301d1003e03180030066003c08e806b0886031c00480cc801f018c001811d02e201ac2218073008e031c0458139013e0354032906f299e4c4c14680ce8007022c03d837100920dbc004803b001e000c926908f0e1a500c06c811f09c24502001c07b00920dbc004803b001e011c00186c92125000e03980030141003e023803b0dee01ec1b7800906e20124aa5808b018e012c203840101920f7410981932aa2003c19b808103664cf402a82332c91032601a80c70172059c1e9404b82ba03f4044403b80f60dc4045840b007603f4044808b00f60dc420580fd0e1a00ec02480c9218a037c06c9119009645aa064c03b01c9012608080f700f6022c063833f06de011c1b880492b36529401a807300120154084840b07fe051c0ab95fb09c204f41278063022e032406a916a827b0304abd820304850426063807b06de0024031807480ab022c0398054820301ec063833f06de011c1b880f70092022c03983dd0012064c007805581020efc0d9933d0006015438481b881ef059c03d40e580e6028603181168113) (ReplayFast.packedGroup 4 0x404d8031003a003406586c5002a030a00ec0bf00c6011c000809b0062002c0118083002f050c00ac0730016008c0cc8b7f007a0a4a000c0630016011c011808310ae026400088bb215206640bf400f808e000c0734007817e001c096400d802a005a005c00302690016004859e80030074005808d01c201cc0048001000a1b1400680f10382054474581b4801b0514005c17d009a002c00790bf008e4ac4011935123d20874006400f82fa003c029828505864a92007c00f009a00040b1400f9d160a14804400b82fa0134000800525f6003c16281590016014c7458186801f020c85f4005808e018c00791af003e46a40048023000a4694126809520cd001604680091e1e3c440c4800504b602c4065806f1a8200549f6401f801e46bc7878f1102b60b04142919d234a054c8334005a0ce018c14291a9001211fc00296452339005e00b803f0291004600880090b3e14b400c833f003b002404a401b813201cc08787210609002e2ed800b02490066004802c802702fc096401189be038404c85ad016a026404684d709be204c3148120801b000c09a81268013015c001c01b0026004400480d700e6000c081816b0e1a02241de80470e12065c06092d5223d000e0048003001a004c00c800900e6026416c8096801b026419040038012))) (q (ReplayFast.packedGroup 2 0x2074003400d801e000440e8063017203ec00d817d0021002e0048b2880030004005800301022ca2005c00101020c12000c00b00060004594400b860a000603180470002002c04a4001817e002c0118001002a020c00c800d013500560058023010603f4047800d8062005a000c0bf00e6002c031804710ae) (q (ReplayFast.packedGroup 1 0xf45bf40118332031400080db03e204c45bf400f801a03142a9400d80022074001c013060a000440e80470006004c07340078002207407e800d0002) (ReplayFast.packedGroup 0 0x48007000220740318005000500260068009008e008c007800b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36232 : (runProg 6 (evenMask 217) (s36232,get4 s36232 0) p36232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h74 h79 h80 h84 h103 h104 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36232 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3228,Z6662,(R u1 Z3 1)⟩,⟨Z991,(R (R Z4190 u79 79) u84 84),Z7573,Z991⟩,⟨Z1639,(R Z5229 u79 79),Z1639,Z1639⟩,⟨(R u109 Z2409 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z158 8),Z3464,Z6812,(R u8 Z158 8)⟩,⟨Z1172,Z4364,Z7749,Z1172⟩,⟨(R u104 Z1850 104),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2579 49),Z6016,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u74 Z497 74),Z3710,Z6994,(R u74 Z497 74)⟩,⟨Z1335,(R (R Z4709 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u104 Z2073 104),Z5462,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2780,Z6268,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3877,Z7314,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1472 29),(R Z5064 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2265 u60 60),Z5648,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u113 Z2934 113),Z6474,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3267,Z6704,(R u65 Z26 65)⟩,⟨Z1007,(R Z4234 u79 79),Z7629,Z1007⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5257 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2484 u80 80),(R (R Z5844 u60 60) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z244,Z3531,Z6841,Z244⟩,⟨Z1198,Z4511,Z7784,Z1198⟩,⟨Z1871,(R Z5369 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2617 113),Z6058,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z516,Z3758,Z7029,Z516⟩,⟨Z1375,(R Z4904 u79 79),Z1375,Z1375⟩,⟨(R Z2161 u10 10),Z5501,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u103 Z2821 103),Z6364,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4056 u79 79),Z7364,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1495 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2293 u124 124),Z5694,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z2995 u124 124),Z6510,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3305,Z6736,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1111,(R Z4274 u84 84),Z7658,Z1111⟩,⟨Z1763,(R Z5294 u79 79),Z1763,Z1763⟩,⟨(R u113 Z2514 113),(R (R Z5869 u60 60) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3591,Z6869,(R Z297 u72 72)⟩,⟨(R u8 Z1215 8),Z4587,Z7840,(R u8 Z1215 8)⟩,⟨(R u104 Z1953 104),(R Z5398 u84 84),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2677 u84 84),Z6098,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z558,Z3811,Z7112,Z558⟩,⟨Z1403,(R Z4936 u79 79),Z1403,Z1403⟩,⟨Z2210,Z5567,Z2210,Z2210⟩,⟨Z2853,Z6402,Z2853,Z2853⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4115,Z7501,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),Z5163,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2320 109),(R (R Z5722 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3042,Z6552,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,Z6772,(R u1 Z101 1)⟩,⟨Z1140,(R Z4308 u84 84),Z7694,Z1140⟩,⟨Z1822,(R Z5312 u79 79),Z1822,Z1822⟩,⟨(R u49 Z2531 49),Z5980,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3642,Z6923,(R u8 Z365 8)⟩,⟨Z1254,Z4667,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5420,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2754,Z6148,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z584 16),Z3843,Z7143,(R u16 Z584 16)⟩,⟨Z1424,(R (R Z5018 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2236,Z5597,Z2236,Z2236⟩,⟨Z2879,Z6438,Z2879,Z2879⟩⟩,⟨⟨Z936,Z4155,Z7533,Z936⟩,⟨(R u29 Z1568 29),(R (R Z5196 u79 79) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2339 45),(R (R Z5750 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6596,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3235,Z6670,(R u1 Z10 1)⟩,⟨Z995,(R Z4202 u79 79),Z7582,Z995⟩,⟨Z1647,(R Z5233 u79 79),Z1647,Z1647⟩,⟨(R u109 Z2420 109),Z5800,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z176,Z3491,Z6819,Z176⟩,⟨Z1178,Z4406,Z7756,Z1178⟩,⟨Z1854,(R Z5342 u84 84),Z1854,Z1854⟩,⟨(R u49 Z2589 49),Z6024,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u74 Z501 74),Z3719,Z7003,(R u74 Z501 74)⟩,⟨Z1344,Z4714,Z1344,Z1344⟩,⟨(R u109 Z2110 109),Z5472,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2784,Z6280,Z2784,Z2784⟩⟩,⟨⟨(R Z721 u80 80),Z3881,Z7330,(R Z721 u80 80)⟩,⟨(R u29 Z1483 29),(R (R (R Z5070 u60 60) u79 79) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2269,(R (R Z5660 u60 60) u124 124),Z2269,Z2269⟩,⟨Z2952,Z6482,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3274,Z6713,(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4242 u60 60) u79 79) u124 124),Z7637,(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5265 u60 60) u79 79) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2494 49),Z5848,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3540,Z6847,(R u8 Z261 8)⟩,⟨Z1202,(R (R Z4543 u60 60) u124 124),Z7794,Z1202⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5375 u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2640,Z6066,Z2640,Z2640⟩⟩,⟨⟨Z525,Z3765,Z7061,Z525⟩,⟨Z1383,(R (R Z4918 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u74 Z2175 74),(R (R Z5507 u60 60) u124 124),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u103 Z2830 103),Z6376,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4074,Z7382,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1499 93),Z5128,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2302 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,Z6518,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3312 u124 124),Z6742,(R u65 Z67 65)⟩,⟨Z1119,(R Z4293 u84 84),Z7673,Z1119⟩,⟨(R Z1788 u39 39),(R Z5299 u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2518 113),Z5874,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3596,Z6873,(R u8 Z308 8)⟩,⟨Z1219,(R (R Z4610 u60 60) u124 124),Z7845,Z1219⟩,⟨(R u104 Z1962 104),(R Z5403 u84 84),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2681,Z6116,Z2681,Z2681⟩⟩,⟨⟨Z562,Z3818,Z7116,Z562⟩,⟨Z1408,Z4953,Z1408,Z1408⟩,⟨Z2217,(R (R Z5578 u60 60) u124 124),Z2217,Z2217⟩,⟨(R Z2865 u40 40),Z6410,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨Z894,(R Z4124 u79 79),Z7506,Z894⟩,⟨(R u93 Z1534 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),Z5733,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3046 u124 124),Z6564,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,Z6793,(R u65 Z115 65)⟩,⟨Z1145,Z4315,Z7712,Z1145⟩,⟨Z1832,(R Z5320 u84 84),Z1832,Z1832⟩,⟨(R u113 Z2551 113),Z5988,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z406,Z3649,Z6948,Z406⟩,⟨(R u93 Z1286 93),(R (R Z4681 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2019 103),Z5427,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2762,Z6156,Z2762,Z2762⟩⟩,⟨⟨(R u74 Z595 74),Z3853,Z7159,(R u74 Z595 74)⟩,⟨(R Z1439 u60 60),(R (R Z5039 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2240,Z5620,Z2240,Z2240⟩,⟨(R u104 Z2883 104),Z6446,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z960,Z4167,Z7551,Z960⟩,⟨(R u93 Z1583 93),(R (R Z5203 u79 79) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2359 109),Z5760,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3176,Z6632,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3245,Z6678,(R u1 Z18 1)⟩,⟨Z999,(R Z4212 u79 79),Z7598,Z999⟩,⟨(R Z1655 u80 80),(R Z5243 u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u16 Z2454 16),Z5809,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3500,Z6824,(R (R Z190 u72 72) u84 84)⟩,⟨Z1182,Z4450,Z7762,Z1182⟩,⟨Z1858,(R Z5353 u84 84),Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z6040,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u74 Z506 74),Z3730,Z7019,(R u74 Z506 74)⟩,⟨(R u74 Z1349 74),(R (R Z4722 u60 60) u124 124),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u109 Z2122 109),Z5489,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2789,Z6292,Z2789,Z2789⟩⟩,⟨⟨(R u16 Z778 16),Z3885,Z7340,(R u16 Z778 16)⟩,⟨(R u93 Z1487 93),(R Z5079 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2275,(R (R Z5669 u60 60) u124 124),Z2275,Z2275⟩,⟨(R Z2969 u60 60),Z6490,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3284,Z6722,Z35⟩,⟨(R u93 Z1077 93),(R Z4247 u79 79),Z7643,(R u93 Z1077 93)⟩,⟨Z1735,(R (R (R Z5274 u60 60) u79 79) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R (R Z5857 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,Z3564,Z6853,Z281⟩,⟨(R u8 Z1207 8),Z4564,Z7822,(R u8 Z1207 8)⟩,⟨Z1934,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1934,Z1934⟩,⟨(R Z2650 u60 60),Z6078,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z535,Z3774,Z7084,Z535⟩,⟨Z1391,(R Z4925 u79 79),Z1391,Z1391⟩,⟨(R u74 Z2180 74),Z5526,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2840,Z6384,Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4087,Z7390,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1505 29),(R (R Z5145 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2312 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3018,Z6532,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3316 u124 124),Z6746,(R u65 Z71 65)⟩,⟨Z1125,(R Z4299 u84 84),Z7678,Z1125⟩,⟨Z1800,(R Z5303 u79 79),Z1800,Z1800⟩,⟨(R u49 Z2523 49),Z5956,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3619,Z6878,(R (R Z347 u72 72) u79 79)⟩,⟨Z1229,Z4616,Z1229,Z1229⟩,⟨Z1967,(R Z5410 u84 84),Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z6124,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3824,Z7128,(R u16 Z570 16)⟩,⟨Z1412,Z4966,Z1412,Z1412⟩,⟨Z2222,(R (R Z5584 u60 60) u124 124),Z2222,Z2222⟩,⟨(R u104 Z2869 104),Z6422,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z908,Z4131,Z7510,Z908⟩,⟨(R u29 Z1554 29),Z5186,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3050 u124 124),Z6574,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3397,Z6800,(R u65 Z125 65)⟩,⟨Z1154,Z4334,Z7725,Z1154⟩,⟨(R Z1839 u40 40),(R (R (R Z5324 u60 60) u84 84) u124 124),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2555 113),Z5996,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3671,Z6977,(R u65 Z447 65)⟩,⟨Z1304,Z4691,Z1304,Z1304⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5439,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2770,Z6168,Z2770,Z2770⟩⟩,⟨⟨(R u74 Z605 74),Z3857,Z7164,(R u74 Z605 74)⟩,⟨Z1451,Z5049,Z1451,Z1451⟩,⟨Z2244,Z5633,Z2244,Z2244⟩,⟨Z2888,Z6454,Z2888,Z2888⟩⟩,⟨⟨Z981,Z4175,Z7558,Z981⟩,⟨(R Z1604 u79 79),(R Z5213 u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2363 109),Z5775,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,Z6644,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3261,Z6688,(R u65 Z22 65)⟩,⟨Z1003,(R Z4228 u79 79),Z7620,Z1003⟩,⟨Z1659,(R Z5253 u79 79),Z1659,Z1659⟩,⟨(R u104 Z2472 104),Z5816,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3506,Z6832,(R u65 Z221 65)⟩,⟨Z1193,Z4474,Z7779,Z1193⟩,⟨(R u104 Z1862 104),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2613 113),Z6050,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u74 Z510 74),Z3737,Z7024,(R u74 Z510 74)⟩,⟨Z1360,(R (R Z4727 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2150,Z5494,Z2150,Z2150⟩,⟨Z2815,Z6356,Z2815,Z2815⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4050,Z7353,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1491 93),Z5088,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2283,(R (R Z5677 u60 60) u124 124),Z2283,Z2283⟩,⟨Z2979,Z6498,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3298,Z6727,(R u1 Z41 1)⟩,⟨Z1095,(R Z4258 u84 84),Z7649,Z1095⟩,⟨Z1759,(R Z5281 u79 79),Z1759,Z1759⟩,⟨(R u113 Z2510 113),Z5864,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z293,Z3581,Z6864,Z293⟩,⟨(R u8 Z1211 8),(R (R Z4578 u60 60) u124 124),Z7836,(R u8 Z1211 8)⟩,⟨(R Z1947 u40 40),(R Z5385 u84 84),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2654 u60 60),Z6086,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z542,Z3797,Z7106,Z542⟩,⟨Z1395,(R Z4932 u79 79),Z1395,Z1395⟩,⟨Z2197,Z5538,Z2197,Z2197⟩,⟨Z2845,Z6394,Z2845,Z2845⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4104,Z7495,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1510 29),Z5158,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2316 109),(R (R Z5714 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3024 u60 60),Z6544,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3325,Z6767,(R u1 Z91 1)⟩,⟨Z1134,(R (R (R Z4303 u60 60) u84 84) u124 124),Z7684,Z1134⟩,⟨Z1815,(R (R (R Z5307 u60 60) u79 79) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2527 49),Z5968,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3635,Z6892,(R u16 (R u8 Z358 8) 16)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4656,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z5414 u84 84),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2743,Z6132,Z2743,Z2743⟩⟩,⟨⟨Z574,Z3829,Z7134,Z574⟩,⟨Z1416,(R (R Z4988 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2229,Z5592,Z2229,Z2229⟩,⟨(R u104 Z2874 104),Z6430,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R Z931 u84 84),Z4148,Z7519,(R Z931 u84 84)⟩,⟨(R u29 Z1564 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),Z5746,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6582,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3430,Z6806,(R u65 Z129 65)⟩,⟨Z1167,Z4354,Z7735,Z1167⟩,⟨Z1846,(R Z5330 u84 84),Z1846,Z1846⟩,⟨Z2575,Z6008,Z2575,Z2575⟩⟩,⟨⟨(R u74 Z489 74),Z3677,Z6985,(R u74 Z489 74)⟩,⟨(R Z1328 u10 10),(R (R Z4699 u60 60) u124 124),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z5451 u60 60) u124 124),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2776,Z6248,Z2776,Z2776⟩⟩,⟨⟨(R Z616 u80 80),Z3873,Z7307,(R Z616 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5055 u60 60) u124 124),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2253,Z5643,Z2253,Z2253⟩,⟨(R u113 Z2921 113),Z6466,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z985 u84 84),Z4183,Z7565,(R Z985 u84 84)⟩,⟨Z1624,(R (R (R Z5219 u60 60) u79 79) u124 124),Z1624,Z1624⟩,⟨(R u45 Z2385 45),(R (R Z5783 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3208,Z6654,Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3229,Z6664,(R u1 Z5 1)⟩,⟨Z992,(R (R Z4192 u79 79) u84 84),Z7575,Z992⟩,⟨Z1641,(R Z5230 u79 79),Z1641,Z1641⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5797,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u8 Z159 8),Z3465,Z6813,(R u8 Z159 8)⟩,⟨Z1173,Z4375,Z7751,Z1173⟩,⟨(R u104 Z1851 104),(R Z5338 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2586 49),Z6018,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u74 Z498 74),Z3712,Z6995,(R u74 Z498 74)⟩,⟨(R u74 Z1336 74),(R (R Z4710 u60 60) u124 124),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u104 (R Z2082 u72 72) 104),Z5464,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2781,Z6272,Z2781,Z2781⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3878,Z7318,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),(R Z5067 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2266 u60 60),(R (R Z5650 u60 60) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u113 Z2939 113),Z6476,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3268,Z6706,(R u65 Z27 65)⟩,⟨Z1008,(R Z4236 u79 79),Z7633,Z1008⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5258 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),Z5845,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3533,Z6842,Z247⟩,⟨Z1199,Z4534,Z7785,Z1199⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2626,Z6060,Z2626,Z2626⟩⟩,⟨⟨Z518,Z3759,Z7034,Z518⟩,⟨Z1380,Z4906,Z1380,Z1380⟩,⟨Z2164,Z5502,Z2164,Z2164⟩,⟨Z2822,Z6366,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z787 16),(R Z4058 u84 84),Z7367,(R u16 Z787 16)⟩,⟨(R u93 Z1496 93),Z5110,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2294 u124 124),(R (R Z5695 u60 60) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z2996 u124 124),Z6512,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3306,Z6738,(R u65 Z64 65)⟩,⟨Z1114,(R Z4276 u84 84),Z7667,Z1114⟩,⟨Z1765,(R (R (R Z5295 u60 60) u79 79) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R (R Z5870 u60 60) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3593,Z6870,(R Z299 u72 72)⟩,⟨Z1216,Z4588,Z7841,Z1216⟩,⟨(R u104 Z1954 104),(R Z5399 u84 84),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6100,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z559 u79 79),Z3813,Z7113,(R Z559 u79 79)⟩,⟨Z1404,(R Z4942 u84 84),Z1404,Z1404⟩,⟨Z2211,(R (R Z5569 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2855,Z6404,Z2855,Z2855⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4119,Z7502,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),Z5173,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),Z5723,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3043,Z6554,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3351,Z6773,(R u1 Z102 1)⟩,⟨Z1142,(R Z4309 u84 84),Z7698,Z1142⟩,⟨Z1826,(R Z5313 u84 84),Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z5982,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3644,Z6925,(R u16 (R u8 Z367 8) 16)⟩,⟨(R u29 Z1255 29),Z4671,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5422,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2755,Z6150,Z2755,Z2755⟩⟩,⟨⟨Z585,Z3847,Z7152,Z585⟩,⟨Z1427,Z5024,Z1427,Z1427⟩,⟨Z2237,Z5603,Z2237,Z2237⟩,⟨(R u104 Z2880 104),Z6440,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z941,Z4156,Z7537,Z941⟩,⟨(R u29 Z1569 29),(R (R Z5197 u79 79) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,Z6598,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3237,Z6672,(R u1 Z11 1)⟩,⟨Z996,(R Z4206 u79 79),Z7583,Z996⟩,⟨Z1650,(R Z5236 u79 79),Z1650,Z1650⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5804 u60 60) u124 124),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z182,Z3493,Z6820,Z182⟩,⟨Z1179,(R (R Z4410 u60 60) u124 124),Z7757,Z1179⟩,⟨(R u104 Z1855 104),(R Z5347 u84 84),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2590 49),Z6026,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u74 Z503 74),Z3725,Z7004,(R u74 Z503 74)⟩,⟨(R u74 Z1345 74),Z4716,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u109 Z2115 109),Z5474,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2785,Z6284,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z729 16),Z3882,Z7332,(R u16 Z729 16)⟩,⟨(R u93 Z1484 93),(R Z5071 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2270,Z5662,Z2270,Z2270⟩,⟨Z2965,Z6484,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3278,Z6715,(R u65 Z31 65)⟩,⟨(R u29 Z1056 29),(R (R (R Z4243 u60 60) u79 79) u124 124),Z7640,(R u29 Z1056 29)⟩,⟨Z1712,(R Z5266 u79 79),Z1712,Z1712⟩,⟨(R u49 Z2496 49),(R (R Z5851 u60 60) u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3545,Z6849,(R u8 Z262 8)⟩,⟨(R u8 Z1204 8),(R (R Z4544 u60 60) u124 124),Z7818,(R u8 Z1204 8)⟩,⟨Z1924,(R Z5376 u84 84),Z1924,Z1924⟩,⟨Z2644,Z6068,Z2644,Z2644⟩⟩,⟨⟨Z530,Z3767,Z7066,Z530⟩,⟨Z1386,(R (R Z4921 u79 79) u84 84),Z1386,Z1386⟩,⟨Z2176,Z5508,Z2176,Z2176⟩,⟨(R u103 Z2832 103),Z6378,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4078,Z7385,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1501 29),Z5133,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),Z5700,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3011,Z6520,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3313 u124 124),Z6743,(R u65 Z68 65)⟩,⟨Z1121,(R Z4294 u84 84),Z7674,Z1121⟩,⟨Z1789,(R (R (R Z5300 u60 60) u79 79) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z5875,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3613,Z6874,(R Z326 u39 39)⟩,⟨(R u8 Z1220 8),(R (R Z4611 u60 60) u124 124),Z7846,(R u8 Z1220 8)⟩,⟨(R u104 Z1963 104),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u49 Z2682 49),Z6118,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z563 u79 79),Z3820,Z7119,(R Z563 u79 79)⟩,⟨Z1409,Z4961,Z1409,Z1409⟩,⟨Z2218,Z5579,Z2218,Z2218⟩,⟨(R Z2866 u40 40),Z6412,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨Z905,(R Z4126 u84 84),Z7507,Z905⟩,⟨(R u93 Z1535 93),Z5183,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3047 u124 124),Z6566,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,Z6794,(R u65 Z116 65)⟩,⟨Z1146,Z4316,Z7715,Z1146⟩,⟨Z1833,(R Z5321 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z5990,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3651,Z6959,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u93 Z1287 93),(R (R Z4682 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2022 103),(R (R Z5428 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2764,Z6160,Z2764,Z2764⟩⟩,⟨⟨Z599,Z3854,Z7160,Z599⟩,⟨Z1440,(R (R Z5044 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2241,Z5621,Z2241,Z2241⟩,⟨Z2884,Z6448,Z2884,Z2884⟩⟩,⟨⟨Z962,Z4170,Z7552,Z962⟩,⟨(R u93 Z1590 93),(R (R Z5204 u79 79) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),Z5770,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3180,Z6634,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3258,Z6680,(R u65 Z19 65)⟩,⟨Z1000,(R Z4214 u79 79),Z7599,Z1000⟩,⟨(R Z1656 u80 80),(R (R (R Z5244 u60 60) u79 79) u124 124),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2456 u40 40),(R (R Z5811 u60 60) u124 124),(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R Z191 u84 84),Z3501,Z6826,(R Z191 u84 84)⟩,⟨Z1184,Z4455,Z7767,Z1184⟩,⟨Z1859,(R Z5357 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z6046,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u74 Z507 74),Z3732,Z7020,(R u74 Z507 74)⟩,⟨(R u74 Z1350 74),(R (R Z4723 u60 60) u124 124),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2133,Z5490,Z2133,Z2133⟩,⟨Z2796,Z6350,Z2796,Z2796⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z3886,Z7341,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1488 93),(R Z5082 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2277,Z5670,Z2277,Z2277⟩,⟨(R Z2970 u60 60),Z6492,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3292,Z6724,(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),(R Z4248 u79 79),Z7645,(R u93 Z1082 93)⟩,⟨Z1736,(R Z5278 u79 79),Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z282,Z3566,Z6854,Z282⟩,⟨Z1208,Z4567,Z7825,Z1208⟩,⟨Z1943,(R Z5380 u84 84),Z1943,Z1943⟩,⟨Z2651,Z6080,Z2651,Z2651⟩⟩,⟨⟨Z536,Z3793,Z7092,Z536⟩,⟨Z1392,(R Z4926 u79 79),Z1392,Z1392⟩,⟨(R u74 Z2182 74),Z5527,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2841,Z6386,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z796 16),Z4095,Z7489,(R u16 Z796 16)⟩,⟨(R u29 Z1507 29),Z5147,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2313 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3020 u60 60),Z6534,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z3318,Z6747,Z88⟩,⟨Z1131,(R Z4300 u84 84),Z7679,Z1131⟩,⟨(R u103 Z1808 103),(R (R (R Z5304 u60 60) u79 79) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2524 49),Z5958,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3620,Z6880,(R u8 Z354 8)⟩,⟨Z1231,Z4619,Z1231,Z1231⟩,⟨Z1969,(R Z5411 u84 84),Z1969,Z1969⟩,⟨Z2731,Z6126,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z571 16),Z3825,Z7130,(R u16 Z571 16)⟩,⟨Z1413,Z4974,Z1413,Z1413⟩,⟨Z2223,(R (R Z5585 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2871,Z6424,Z2871,Z2871⟩⟩,⟨⟨Z927,Z4132,Z7511,Z927⟩,⟨(R u29 Z1555 29),(R (R Z5187 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),Z5743,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3051,Z6576,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3399,Z6801,(R u65 Z126 65)⟩,⟨Z1155,Z4336,Z7726,Z1155⟩,⟨(R Z1840 u40 40),(R Z5325 u84 84),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2556 113),Z6002,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3672,Z6979,(R u65 Z452 65)⟩,⟨Z1307,Z4694,Z1307,Z1307⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z5440 u60 60) u124 124),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2773,Z6240,Z2773,Z2773⟩⟩,⟨⟨(R u74 Z606 74),Z3861,Z7165,(R u74 Z606 74)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5050,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2246,(R (R Z5635 u60 60) u124 124),Z2246,Z2246⟩,⟨Z2893,Z6456,Z2893,Z2893⟩⟩,⟨⟨Z982,(R (R Z4178 u60 60) u124 124),Z7559,Z982⟩,⟨Z1606,(R Z5216 u79 79),Z1606,Z1606⟩,⟨(R u109 Z2364 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3195,Z6648,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3263,Z6692,(R u65 Z23 65)⟩,⟨Z1004,(R Z4230 u79 79),Z7622,Z1004⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5254 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2473,(R (R Z5840 u60 60) u124 124),Z2473,Z2473⟩⟩,⟨⟨(R u65 Z226 65),Z3527,Z6833,(R u65 Z226 65)⟩,⟨Z1195,(R (R Z4502 u60 60) u124 124),Z7780,Z1195⟩,⟨(R u104 Z1863 104),(R Z5363 u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2614 113),Z6052,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u74 Z511 74),Z3738,Z7025,(R u74 Z511 74)⟩,⟨Z1368,(R (R Z4728 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2157,(R (R Z5496 u60 60) u124 124),Z2157,Z2157⟩,⟨(R u103 Z2816 103),Z6358,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z783 16),Z4051,Z7357,(R u16 Z783 16)⟩,⟨(R u93 Z1492 93),Z5093,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2286,Z5688,Z2286,Z2286⟩,⟨Z2990,Z6500,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3299,Z6728,(R u1 Z42 1)⟩,⟨Z1101,(R Z4260 u84 84),Z7653,Z1101⟩,⟨Z1760,(R (R (R Z5282 u60 60) u79 79) u124 124),Z1760,Z1760⟩,⟨(R u113 Z2511 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3582,Z6866,(R Z294 u72 72)⟩,⟨Z1212,(R (R Z4579 u60 60) u124 124),Z7837,Z1212⟩,⟨(R Z1948 u40 40),(R (R (R Z5387 u60 60) u84 84) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2660,Z6088,Z2660,Z2660⟩⟩,⟨⟨Z546,Z3799,Z7107,Z546⟩,⟨Z1396,(R Z4933 u79 79),Z1396,Z1396⟩,⟨Z2198,(R (R Z5539 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2847,Z6396,Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4110 u60 60) u124 124),Z7496,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),Z5160,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2317 109),Z5715,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3037,Z6546,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3333,Z6768,(R u1 Z92 1)⟩,⟨Z1135,(R (R (R Z4304 u60 60) u84 84) u124 124),Z7685,Z1135⟩,⟨Z1818,(R Z5308 u79 79),Z1818,Z1818⟩,⟨(R u49 Z2528 49),Z5974,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3637,Z6894,(R u8 Z359 8)⟩,⟨(R Z1251 u72 72),(R (R Z4662 u60 60) u124 124),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2748,Z6136,Z2748,Z2748⟩⟩,⟨⟨Z575,Z3830,Z7138,Z575⟩,⟨Z1418,Z4997,Z1418,Z1418⟩,⟨Z2230,Z5593,Z2230,Z2230⟩,⟨(R u104 Z2876 104),Z6432,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R Z932 u84 84),Z4150,Z7521,(R Z932 u84 84)⟩,⟨(R u29 Z1565 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2336 45),(R (R Z5747 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6584,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,Z6807,(R u65 Z130 65)⟩,⟨Z1169,Z4356,Z7736,Z1169⟩,⟨Z1847,(R Z5334 u84 84),Z1847,Z1847⟩,⟨(R u49 Z2576 49),Z6010,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u74 Z492 74),Z3679,Z6989,(R u74 Z492 74)⟩,⟨(R Z1330 u10 10),(R (R Z4700 u60 60) u124 124),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u104 Z2067 104),Z5459,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2777,Z6252,Z2777,Z2777⟩⟩,⟨⟨Z618,Z3874,Z7308,Z618⟩,⟨(R u29 Z1468 29),(R (R Z5057 u79 79) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2260,(R (R Z5644 u60 60) u124 124),Z2260,Z2260⟩,⟨(R u113 Z2927 113),Z6468,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z986 u84 84),Z4184,Z7567,(R Z986 u84 84)⟩,⟨(R u16 Z1625 16),(R Z5220 u79 79),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2394 45),Z5784,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3209,Z6656,Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3233,Z6666,(R u1 Z6 1)⟩,⟨Z993,(R Z4194 u79 79),Z7576,Z993⟩,⟨Z1643,(R Z5231 u79 79),Z1643,Z1643⟩,⟨(R u109 Z2411 109),Z5798,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u8 Z160 8),Z3488,Z6815,(R u8 Z160 8)⟩,⟨Z1175,Z4378,Z7753,Z1175⟩,⟨Z1852,(R Z5339 u84 84),Z1852,Z1852⟩,⟨(R u49 Z2587 49),Z6020,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u74 Z499 74),Z3716,Z6996,(R u74 Z499 74)⟩,⟨(R u74 Z1341 74),(R (R Z4711 u60 60) u124 124),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2083,Z5466,Z2083,Z2083⟩,⟨Z2782,Z6274,Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3879,Z7320,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1474 29),(R Z5068 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2267 u60 60),(R (R Z5651 u60 60) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z2942,Z6478,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3272,Z6708,(R u65 Z28 65)⟩,⟨Z1009,(R Z4238 u79 79),Z7634,Z1009⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5261 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),Z5846,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3534,Z6843,(R u8 Z250 8)⟩,⟨Z1200,Z4536,Z7786,Z1200⟩,⟨(R u109 Z1905 109),(R Z5371 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,Z6062,Z2628,Z2628⟩⟩,⟨⟨Z519,Z3762,Z7056,Z519⟩,⟨Z1381,Z4910,Z1381,Z1381⟩,⟨(R u74 Z2166 74),(R (R Z5503 u60 60) u124 124),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u103 Z2823 103),Z6368,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z4060 u84 84),Z7369,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1497 93),Z5122,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2297 45),Z5697,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2997,Z6514,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3310,Z6739,(R u65 Z65 65)⟩,⟨Z1116,(R Z4280 u84 84),Z7670,Z1116⟩,⟨(R Z1786 u39 39),(R Z5296 u79 79),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2516 113),Z5871,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,Z3594,Z6871,Z300⟩,⟨(R u8 Z1217 8),Z4606,Z7842,(R u8 Z1217 8)⟩,⟨Z1956,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1956,Z1956⟩,⟨(R (R Z2679 u84 84) u124 124),Z6108,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z560 u79 79),Z3814,Z7114,(R Z560 u79 79)⟩,⟨Z1406,(R Z4947 u84 84),Z1406,Z1406⟩,⟨Z2212,(R (R Z5574 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2858,Z6406,Z2858,Z2858⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4122 u79 79),Z7503,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),Z5724,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3044,Z6556,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3352,Z6774,(R u1 Z103 1)⟩,⟨Z1143,(R Z4310 u84 84),Z7699,Z1143⟩,⟨Z1827,(R Z5316 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z5984,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3645,Z6930,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u29 Z1261 29),Z4679,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5425,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2756,Z6152,Z2756,Z2756⟩⟩,⟨⟨(R u74 Z593 74),Z3850,Z7156,(R u74 Z593 74)⟩,⟨(R Z1437 u60 60),(R (R Z5026 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2238,(R (R Z5605 u60 60) u124 124),Z2238,Z2238⟩,⟨Z2881,Z6442,Z2881,Z2881⟩⟩,⟨⟨Z958,Z4163,Z7546,Z958⟩,⟨(R u93 Z1580 93),(R (R Z5198 u79 79) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z5754,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3169,Z6600,Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3242,Z6674,(R u1 Z12 1)⟩,⟨Z997,(R Z4207 u79 79),Z7587,Z997⟩,⟨(R Z1653 u80 80),(R Z5241 u79 79),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2435,Z5807,Z2435,Z2435⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3495,Z6822,(R (R Z188 u72 72) u84 84)⟩,⟨Z1180,Z4414,Z7758,Z1180⟩,⟨(R u104 Z1856 104),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2591 49),Z6028,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u74 Z504 74),Z3726,Z7007,(R u74 Z504 74)⟩,⟨(R u74 Z1347 74),Z4719,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u109 Z2116 109),Z5476,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2786,Z6288,Z2786,Z2786⟩⟩,⟨⟨(R u16 Z733 16),Z3883,Z7334,(R u16 Z733 16)⟩,⟨(R u93 Z1485 93),(R Z5073 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2272,Z5665,Z2272,Z2272⟩,⟨(R Z2967 u60 60),Z6486,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3279,Z6717,(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4244 u60 60) u79 79) u124 124),Z7641,(R u93 Z1070 93)⟩,⟨Z1723,(R Z5267 u79 79),Z1723,Z1723⟩,⟨(R u49 Z2502 49),Z5852,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3547,Z6850,(R u8 Z263 8)⟩,⟨Z1205,Z4555,Z7820,Z1205⟩,⟨Z1930,(R Z5377 u84 84),Z1930,Z1930⟩,⟨Z2647,Z6074,Z2647,Z2647⟩⟩,⟨⟨Z531,Z3769,Z7082,Z531⟩,⟨Z1388,(R Z4922 u79 79),Z1388,Z1388⟩,⟨(R u74 Z2177 74),Z5516,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u103 Z2833 103),Z6380,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z793 16),Z4082,Z7386,(R u16 Z793 16)⟩,⟨(R u29 Z1502 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2305 45),Z5701,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3012,Z6524,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3314,Z6744,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1122,(R Z4297 u84 84),Z7675,Z1122⟩,⟨(R Z1791 u39 39),(R Z5301 u79 79),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2521 113),Z5930,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3615,Z6876,(R u103 Z342 103)⟩,⟨(R u8 Z1221 8),Z4614,Z7847,(R u8 Z1221 8)⟩,⟨(R u104 Z1964 104),(R Z5408 u84 84),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u113 Z2708 113),Z6120,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z564 u79 79),Z3821,Z7121,(R Z564 u79 79)⟩,⟨Z1410,(R (R Z4963 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2219,Z5580,Z2219,Z2219⟩,⟨Z2867,Z6414,Z2867,Z2867⟩⟩,⟨⟨Z906,(R Z4128 u84 84),Z7508,Z906⟩,⟨(R u93 Z1536 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2326 109),Z5736,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3048 u124 124),Z6568,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3385,Z6795,(R u65 Z117 65)⟩,⟨Z1147,Z4326,Z7718,Z1147⟩,⟨Z1834,(R Z5322 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2553 113),Z5992,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3653,Z6966,(R u74 (R u65 Z440 65) 74)⟩,⟨(R u93 Z1292 93),(R (R Z4683 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),Z5434,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2768,Z6164,Z2768,Z2768⟩⟩,⟨⟨Z600,Z3855,Z7161,Z600⟩,⟨Z1442,Z5047,Z1442,Z1442⟩,⟨Z2242,(R (R Z5622 u60 60) u124 124),Z2242,Z2242⟩,⟨(R u104 Z2885 104),Z6450,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z979,Z4172,Z7554,Z979⟩,⟨(R u93 Z1592 93),(R (R (R (R Z5205 u60 60) u79 79) u84 84) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2361 109),(R (R Z5771 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3181,Z6636,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3259,Z6682,(R u65 Z20 65)⟩,⟨Z1001,(R Z4215 u79 79),Z7612,Z1001⟩,⟨(R Z1657 u80 80),(R Z5246 u79 79),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u104 Z2466 104),(R (R Z5814 u60 60) u124 124),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3503,Z6828,(R (R Z192 u72 72) u84 84)⟩,⟨Z1186,(R (R Z4458 u60 60) u124 124),Z7776,Z1186⟩,⟨Z1860,(R Z5358 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z6047,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u74 Z508 74),Z3733,Z7022,(R u74 Z508 74)⟩,⟨(R u74 Z1353 74),(R (R Z4724 u60 60) u124 124),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2136,(R (R Z5491 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2809,Z6352,Z2809,Z2809⟩⟩,⟨⟨(R u16 Z780 16),Z3935,Z7346,(R u16 Z780 16)⟩,⟨(R u93 Z1489 93),(R Z5083 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2279,Z5673,Z2279,Z2279⟩,⟨(R Z2972 u60 60),Z6494,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3293,Z6725,(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),(R Z4250 u79 79),Z7646,(R u93 Z1083 93)⟩,⟨Z1749,(R Z5279 u79 79),Z1749,Z1749⟩,⟨(R u113 Z2508 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z290,Z3575,Z6855,Z290⟩,⟨(R u8 Z1209 8),Z4568,Z7833,(R u8 Z1209 8)⟩,⟨(R Z1945 u40 40),(R Z5381 u84 84),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2652 u60 60),Z6082,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z537,Z3794,Z7093,Z537⟩,⟨Z1393,(R Z4928 u79 79),Z1393,Z1393⟩,⟨Z2183,(R (R Z5529 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2842,Z6388,Z2842,Z2842⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4099,Z7490,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1508 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2314 109),Z5710,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3022 u60 60),Z6536,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3319,Z6765,(R u1 Z89 1)⟩,⟨Z1132,(R (R (R Z4301 u60 60) u84 84) u124 124),Z7680,Z1132⟩,⟨(R u103 Z1809 103),(R Z5305 u79 79),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2525 49),Z5960,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3632,Z6881,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1236,Z4649,Z1236,Z1236⟩,⟨Z1975,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1975,Z1975⟩,⟨Z2734,Z6128,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z572 16),Z3826,Z7131,(R u16 Z572 16)⟩,⟨Z1414,(R (R Z4976 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2224,Z5586,Z2224,Z2224⟩,⟨(R u104 Z2872 104),Z6426,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z928,Z4134,Z7516,Z928⟩,⟨(R u29 Z1556 29),Z5188,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2332 45),(R (R Z5744 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,Z6578,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3422,Z6803,(R u65 Z127 65)⟩,⟨Z1158,Z4350,Z7729,Z1158⟩,⟨(R Z1844 u40 40),(R Z5328 u84 84),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2557 113),Z6004,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u74 Z486 74),Z3674,Z6980,(R u74 Z486 74)⟩,⟨Z1311,Z4696,Z1311,Z1311⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5441,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2774,Z6244,Z2774,Z2774⟩⟩,⟨⟨(R u74 Z607 74),Z3866,Z7169,(R u74 Z607 74)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5051 u60 60) u124 124),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2247,Z5638,Z2247,Z2247⟩,⟨(R u49 Z2895 49),Z6458,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4179 u60 60) u124 124),Z7560,(R Z983 u84 84)⟩,⟨(R u16 Z1620 16),(R Z5217 u79 79),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u109 Z2365 109),Z5779,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3206,Z6650,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3264,Z6696,(R u65 Z24 65)⟩,⟨Z1005,(R Z4231 u79 79),Z7624,Z1005⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5255 u60 60) u79 79) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2475 104),Z5842,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3528,Z6834,(R u65 Z227 65)⟩,⟨Z1196,(R (R Z4504 u60 60) u124 124),Z7781,Z1196⟩,⟨Z1864,(R Z5366 u84 84),Z1864,Z1864⟩,⟨(R u113 Z2615 113),Z6054,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z512,Z3739,Z7027,Z512⟩,⟨Z1369,Z4731,Z1369,Z1369⟩,⟨(R Z2158 u10 10),Z5499,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u103 Z2819 103),Z6360,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 Z784 16),Z4052,Z7361,(R u16 Z784 16)⟩,⟨(R u93 Z1493 93),Z5097,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2291 u124 124),(R (R Z5690 u60 60) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z2993 u124 124),Z6506,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3300,Z6734,(R u1 Z45 1)⟩,⟨Z1107,(R Z4272 u84 84),Z7654,Z1107⟩,⟨Z1761,(R Z5283 u79 79),Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3585,Z6867,(R Z295 u72 72)⟩,⟨(R u8 Z1213 8),(R (R Z4580 u60 60) u124 124),Z7838,(R u8 Z1213 8)⟩,⟨(R Z1950 u40 40),(R Z5388 u84 84),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2675 u124 124),Z6092,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z547,Z3800,Z7108,Z547⟩,⟨Z1400,(R (R (R Z4934 u60 60) u79 79) u124 124),Z1400,Z1400⟩,⟨Z2199,Z5541,Z2199,Z2199⟩,⟨Z2849,Z6398,Z2849,Z2849⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4111 u60 60) u124 124),Z7498,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1528 93),Z5161,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),Z5716,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3038,Z6548,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3335,Z6769,(R u1 Z99 1)⟩,⟨Z1137,(R Z4305 u84 84),Z7688,Z1137⟩,⟨Z1820,(R (R (R Z5310 u60 60) u79 79) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2529 49),Z5976,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3639,Z6896,(R u16 (R u8 Z361 8) 16)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4663 u60 60) u124 124),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2749,Z6144,Z2749,Z2749⟩⟩,⟨⟨(R u16 Z582 16),Z3832,Z7139,(R u16 Z582 16)⟩,⟨Z1419,(R (R Z4999 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2232,Z5594,Z2232,Z2232⟩,⟨Z2877,Z6434,Z2877,Z2877⟩⟩,⟨⟨(R Z933 u84 84),Z4151,Z7525,(R Z933 u84 84)⟩,⟨(R u29 Z1566 29),(R (R Z5193 u79 79) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z5748,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6588,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3462,Z6809,Z141⟩,⟨Z1170,(R (R Z4358 u60 60) u124 124),Z7740,Z1170⟩,⟨Z1848,(R Z5335 u84 84),Z1848,Z1848⟩,⟨(R u49 Z2577 49),Z6012,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u74 Z495 74),Z3707,Z6991,(R u74 Z495 74)⟩,⟨(R Z1332 u10 10),Z4702,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R u104 Z2068 104),Z5460,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2778,Z6256,Z2778,Z2778⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3875,Z7311,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),(R Z5058 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2263 u60 60),Z5645,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u113 Z2928 113),Z6470,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z988,Z4186,Z7569,Z988⟩,⟨Z1628,(R Z5223 u79 79),Z1628,Z1628⟩,⟨(R u45 Z2395 45),Z5785,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3211,Z6658,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3234,Z6668,(R u1 Z9 1)⟩,⟨Z994,(R Z4198 u79 79),Z7577,Z994⟩,⟨Z1645,(R (R (R Z5232 u60 60) u79 79) u124 124),Z1645,Z1645⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5799 u60 60) u124 124),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z165,Z3489,Z6818,Z165⟩,⟨Z1177,Z4402,Z7754,Z1177⟩,⟨Z1853,(R Z5340 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z6022,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u74 Z500 74),Z3718,Z7002,(R u74 Z500 74)⟩,⟨(R u74 Z1343 74),(R (R Z4712 u60 60) u124 124),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u45 Z2084 45),(R (R Z5470 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2783,Z6276,Z2783,Z2783⟩⟩,⟨⟨(R u74 Z715 74),Z3880,Z7323,(R u74 Z715 74)⟩,⟨(R u29 Z1477 29),(R Z5069 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2268 u60 60),Z5658,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z2946,Z6480,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3273,Z6712,(R u65 Z29 65)⟩,⟨Z1042,(R Z4239 u79 79),Z7636,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5263 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2493 49),(R (R Z5847 u60 60) u124 124),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z255,Z3536,Z6845,Z255⟩,⟨Z1201,(R (R Z4542 u60 60) u124 124),Z7789,Z1201⟩,⟨(R u109 Z1906 109),(R Z5372 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2638,Z6064,Z2638,Z2638⟩⟩,⟨⟨Z522,Z3763,Z7059,Z522⟩,⟨Z1382,Z4917,Z1382,Z1382⟩,⟨(R u74 Z2171 74),(R (R Z5506 u60 60) u124 124),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u103 Z2827 103),Z6374,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z790 16),Z4062,Z7377,(R u16 Z790 16)⟩,⟨(R u93 Z1498 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),Z5698,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2998 u124 124),Z6516,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3311 u124 124),Z6741,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1118,(R Z4291 u84 84),Z7671,Z1118⟩,⟨(R Z1787 u39 39),(R Z5298 u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2517 113),(R (R Z5872 u60 60) u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3595,Z6872,(R u8 Z302 8)⟩,⟨(R u8 Z1218 8),Z4608,Z7844,(R u8 Z1218 8)⟩,⟨(R u104 Z1961 104),(R Z5401 u84 84),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6114,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z561 u79 79),Z3816,Z7115,(R Z561 u79 79)⟩,⟨Z1407,(R (R (R Z4949 u60 60) u84 84) u124 124),Z1407,Z1407⟩,⟨Z2215,Z5577,Z2215,Z2215⟩,⟨(R Z2864 u40 40),Z6408,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z883,(R Z4123 u79 79),Z7505,Z883⟩,⟨(R u93 Z1533 93),Z5179,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2323 109),Z5732,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3045,Z6560,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3355,Z6778,(R u1 Z104 1)⟩,⟨Z1144,Z4314,Z7702,Z1144⟩,⟨Z1828,(R Z5318 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z5986,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3647,Z6947,(R (R u8 Z376 8) u40 40)⟩,⟨(R u93 Z1281 93),Z4680,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5426,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2757,Z6154,Z2757,Z2757⟩⟩,⟨⟨(R u74 Z594 74),Z3852,Z7158,(R u74 Z594 74)⟩,⟨(R Z1438 u60 60),Z5037,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2239,(R (R Z5614 u60 60) u124 124),Z2239,Z2239⟩,⟨(R u104 Z2882 104),Z6444,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z959,Z4164,Z7550,Z959⟩,⟨(R u93 Z1581 93),(R (R Z5202 u79 79) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3175,Z6630,Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3243,Z6676,(R u1 Z15 1)⟩,⟨Z998,(R Z4210 u79 79),Z7588,Z998⟩,⟨Z1654,(R Z5242 u79 79),Z1654,Z1654⟩,⟨(R u16 Z2442 16),(R (R Z5808 u60 60) u124 124),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R Z189 u72 72),Z3498,Z6823,(R Z189 u72 72)⟩,⟨Z1181,Z4418,Z7761,Z1181⟩,⟨(R u104 Z1857 104),(R Z5352 u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2602 113),Z6030,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u74 Z505 74),Z3729,Z7016,(R u74 Z505 74)⟩,⟨Z1348,Z4720,Z1348,Z1348⟩,⟨(R u109 Z2121 109),(R (R Z5478 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,Z6290,Z2787,Z2787⟩⟩,⟨⟨Z750,Z3884,Z7336,Z750⟩,⟨(R u93 Z1486 93),(R Z5077 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2273,Z5666,Z2273,Z2273⟩,⟨(R Z2968 u60 60),Z6488,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3280,Z6718,(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R Z4246 u79 79),Z7642,(R u93 Z1076 93)⟩,⟨Z1733,(R Z5271 u79 79),Z1733,Z1733⟩,⟨(R u49 Z2505 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z267,Z3563,Z6851,Z267⟩,⟨Z1206,Z4556,Z7821,Z1206⟩,⟨Z1931,(R Z5378 u84 84),Z1931,Z1931⟩,⟨(R Z2649 u60 60),Z6076,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z534,Z3773,Z7083,Z534⟩,⟨Z1390,(R Z4923 u79 79),Z1390,Z1390⟩,⟨(R u74 Z2178 74),(R (R Z5518 u60 60) u124 124),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2835,Z6382,Z2835,Z2835⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4084,Z7387,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1504 29),Z5143,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2306 45),(R (R Z5702 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3017,Z6528,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3315 u124 124),Z6745,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1124,(R Z4298 u84 84),Z7677,Z1124⟩,⟨(R u103 Z1796 103),(R Z5302 u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2522,Z5954,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z345 103),Z3617,Z6877,(R u103 Z345 103)⟩,⟨Z1223,Z4615,Z7848,Z1223⟩,⟨(R u104 Z1966 104),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2713 113),Z6122,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z565,Z3823,Z7122,Z565⟩,⟨Z1411,Z4964,Z1411,Z1411⟩,⟨Z2220,(R (R Z5581 u60 60) u124 124),Z2220,Z2220⟩,⟨Z2868,Z6416,Z2868,Z2868⟩⟩,⟨⟨Z907,Z4130,Z7509,Z907⟩,⟨Z1553,Z5185,Z1553,Z1553⟩,⟨(R u109 Z2328 109),Z5737,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3049 u124 124),Z6573,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,Z6799,(R u65 Z118 65)⟩,⟨Z1148,Z4330,Z7720,Z1148⟩,⟨Z1838,(R Z5323 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2554 113),Z5994,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3656,Z6971,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u93 Z1293 93),(R (R Z4684 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5438,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2769,Z6166,Z2769,Z2769⟩⟩,⟨⟨Z601,Z3856,Z7163,Z601⟩,⟨Z1445,(R (R Z5048 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2243,Z5623,Z2243,Z2243⟩,⟨(R u104 Z2886 104),Z6452,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨Z980,Z4174,Z7556,Z980⟩,⟨(R u93 Z1594 93),(R Z5208 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2362 109),Z5772,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3182,Z6640,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3260,Z6684,(R u65 Z21 65)⟩,⟨Z1002,(R Z4219 u79 79),Z7618,Z1002⟩,⟨(R Z1658 u80 80),(R Z5252 u79 79),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u104 Z2469 104),(R (R Z5815 u60 60) u124 124),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3505,Z6830,(R (R Z193 u72 72) u84 84)⟩,⟨Z1190,(R (R Z4460 u60 60) u124 124),Z7777,Z1190⟩,⟨(R u104 Z1861 104),(R Z5359 u84 84),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2612 113),Z6048,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u74 Z509 74),Z3735,Z7023,(R u74 Z509 74)⟩,⟨Z1355,(R (R Z4726 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2138,Z5492,Z2138,Z2138⟩,⟨(R Z2810 u39 39),Z6354,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z781 16),Z3958,Z7347,(R u16 Z781 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2281,Z5675,Z2281,Z2281⟩,⟨Z2978,Z6496,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3294,Z6726,(R u1 Z39 1)⟩,⟨Z1091,(R Z4254 u84 84),Z7648,Z1091⟩,⟨Z1758,(R Z5280 u79 79),Z1758,Z1758⟩,⟨(R u113 Z2509 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z291,Z3577,Z6863,Z291⟩,⟨Z1210,Z4576,Z7835,Z1210⟩,⟨(R Z1946 u40 40),(R Z5383 u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2653 u60 60),Z6084,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z541,Z3795,Z7095,Z541⟩,⟨Z1394,(R Z4931 u79 79),Z1394,Z1394⟩,⟨Z2189,Z5537,Z2189,Z2189⟩,⟨Z2844,Z6392,Z2844,Z2844⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4102,Z7494,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),Z5155,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),Z5713,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3023 u60 60),Z6542,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3320,Z6766,(R u1 Z90 1)⟩,⟨Z1133,(R (R (R Z4302 u60 60) u84 84) u124 124),Z7681,Z1133⟩,⟨(R u103 Z1810 103),(R Z5306 u79 79),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2526 49),Z5966,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3633,Z6885,(R u8 Z356 8)⟩,⟨Z1242,Z4652,Z1242,Z1242⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5413 u84 84),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2742,Z6130,Z2742,Z2742⟩⟩,⟨⟨Z573,Z3827,Z7132,Z573⟩,⟨Z1415,Z4986,Z1415,Z1415⟩,⟨Z2225,Z5588,Z2225,Z2225⟩,⟨Z2873,Z6428,Z2873,Z2873⟩⟩,⟨⟨(R Z930 u84 84),Z4146,Z7517,(R Z930 u84 84)⟩,⟨(R u29 Z1557 29),Z5189,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),Z5745,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6580,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3427,Z6805,(R u65 Z128 65)⟩,⟨Z1161,Z4352,Z7734,Z1161⟩,⟨(R u104 Z1845 104),(R Z5329 u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2558 113),Z6006,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u74 Z488 74),Z3675,Z6983,(R u74 Z488 74)⟩,⟨Z1322,(R (R Z4698 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5449,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2775,Z6246,Z2775,Z2775⟩⟩,⟨⟨Z611,Z3868,Z7170,Z611⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5054 u60 60) u124 124),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2251,(R (R Z5640 u60 60) u124 124),Z2251,Z2251⟩,⟨(R u49 Z2907 49),Z6460,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z984 u84 84),Z4182,Z7564,(R Z984 u84 84)⟩,⟨(R u16 Z1623 16),(R Z5218 u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2383 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3207,Z6652,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3266,Z6700,(R u65 Z25 65)⟩,⟨Z1006,(R Z4232 u79 79),Z7625,Z1006⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5256 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2478 104),Z5843,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3530,Z6839,(R u65 Z232 65)⟩,⟨Z1197,Z4510,Z7782,Z1197⟩,⟨Z1868,(R Z5368 u84 84),Z1868,Z1868⟩,⟨(R u113 Z2616 113),Z6056,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z513,Z3756,Z7028,Z513⟩,⟨Z1370,Z4732,Z1370,Z1370⟩,⟨(R Z2159 u10 10),(R (R Z5500 u60 60) u124 124),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2820,Z6362,Z2820,Z2820⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4054 u79 79),Z7363,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1494 93),Z5098,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2292 u124 124),Z5693,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z2994 u124 124),Z6508,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3304,Z6735,(R u65 Z62 65)⟩,⟨Z1108,(R Z4273 u84 84),Z7657,Z1108⟩,⟨Z1762,(R Z5293 u79 79),Z1762,Z1762⟩,⟨(R u113 Z2513 113),Z5868,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3589,Z6868,(R Z296 u72 72)⟩,⟨Z1214,Z4584,Z7839,Z1214⟩,⟨(R u104 Z1951 104),(R Z5397 u84 84),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6096,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z548,Z3810,Z7111,Z548⟩,⟨Z1401,(R Z4935 u79 79),Z1401,Z1401⟩,⟨Z2209,(R (R Z5548 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2851,Z6400,Z2851,Z2851⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4112 u60 60) u124 124),Z7500,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2319 109),Z5720,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3041,Z6550,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3337,Z6770,(R u1 Z100 1)⟩,⟨Z1138,(R Z4306 u84 84),Z7691,Z1138⟩,⟨Z1821,(R (R (R Z5311 u60 60) u79 79) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2530 49),Z5978,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3641,Z6897,(R u16 (R u8 Z364 8) 16)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4664 u60 60) u124 124),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5417 u84 84),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2750,Z6146,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z583 16),Z3842,Z7142,(R u16 Z583 16)⟩,⟨Z1421,(R (R Z5009 u60 60) u124 124),Z1421,Z1421⟩,⟨Z2235,(R (R Z5595 u60 60) u124 124),Z2235,Z2235⟩,⟨(R u104 Z2878 104),Z6436,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z934,Z4152,Z7532,Z934⟩,⟨(R u29 Z1567 29),(R (R Z5194 u79 79) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),Z5749,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6592,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3463,Z6811,(R u8 Z154 8)⟩,⟨Z1171,(R (R Z4360 u60 60) u124 124),Z7748,Z1171⟩,⟨(R u104 Z1849 104),(R Z5336 u84 84),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2578 49),Z6014,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u74 Z496 74),Z3708,Z6992,(R u74 Z496 74)⟩,⟨(R Z1333 u10 10),Z4706,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u104 Z2070 104),(R (R Z5461 u60 60) u124 124),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2779,Z6260,Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3876,Z7313,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1471 29),(R Z5062 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2264,(R (R Z5647 u60 60) u124 124),Z2264,Z2264⟩,⟨(R u113 Z2933 113),Z6472,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z990,Z4187,Z7572,Z990⟩,⟨Z1637,(R Z5224 u79 79),Z1637,Z1637⟩,⟨(R u45 Z2398 45),(R (R Z5786 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3216,Z6660,Z3216,Z3216⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36232 ok36232)
