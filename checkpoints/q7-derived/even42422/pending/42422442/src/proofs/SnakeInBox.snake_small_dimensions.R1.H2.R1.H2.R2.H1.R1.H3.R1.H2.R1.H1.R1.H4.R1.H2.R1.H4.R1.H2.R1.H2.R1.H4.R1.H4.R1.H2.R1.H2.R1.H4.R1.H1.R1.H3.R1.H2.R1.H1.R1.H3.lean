import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s39037 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 139649520484396) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101532535098593320968) (lf 1044942876092203076) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 13282160193960348811304) (lf 1153055655092715542) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5033271307) (lf 95667980976156) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664227982) (lf 698136016694919176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 8707493781512778776584) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 1153035866164822072) (lf 17114734831) (lf 17114734831))) (node (node (lf 98966046916740) (lf 123157516910646) (lf 98966046916740) (lf 98966046916740)) (node (lf 100617327796375) (lf 1130494775464869902) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687688) (lf 7674512144379207122956) (lf 123159866687688) (lf 123159866687688)) (lf 13798700558169410289718)) (node (node (lf 8191210140077751713934) (lf 9298077834343338311710) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 1130538756467507222) (lf 12685058205) (lf 12685058205)) (node (lf 15101305049) (lf 8560027921910960783380) (lf 15101305049) (lf 15101305049)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 138550143057966) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 1062963871671484496) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 1153029267752779812) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093899) (lf 109961766567966) (lf 112710479093899) (lf 112710479093899)) (node (lf 1466419) (lf 972862740790706184) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 7674521149379438624776) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211025) (lf 9002983993249698086980) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782210711) (lf 117661435084876) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543157) (lf 1130537656418992142) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 7969876222341210996748) (lf 2056403) (lf 2056403)) (lf 2072827)) (node (node (lf 95119098552453) (lf 7379481348182792060968) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575607) (lf 1130533259848810532) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 9076680871163843870740) (lf 1925351) (lf 1925351)) (lf 3424537))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 3020251149) (lf 117659958689846) (lf 3020251149) (lf 3020251149)) (node (lf 59928820162629) (lf 1130537661385048152) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 1153051257985663012) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1215997189164187654) (lf 138549740404776) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 101716973740181) (lf 1130484879725854732) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262711205956) (lf 1153012773199069192) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1153054011731837160) (lf 9003056057440805912656) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5973155861) (lf 7379454319987958022172) (lf 5973155861) (lf 5973155861)) (node (lf 516147) (lf 1130517865612050452) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 7969660050658608447502) (lf 15101305037) (lf 15101305037)) (lf 14093884496544902398014)) (node (node (lf 10846928735012546469894) (lf 8855337967672552390696) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 17248559289) (lf 1044926383417786406) (lf 17248559289) (lf 17248559289)) (node (lf 16443580645) (lf 6789140491931134230550) (lf 16443580645) (lf 16443580645)) (lf 3162407))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 1062952877763625100) (lf 9298239987019668127816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132676) (lf 1108015261108060268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 1153040263003439142) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013723795) (lf 109962840309806) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1130531059214909452) (lf 1499191) (lf 1499191)) (node (lf 16577716439) (lf 9002947931467330224136) (lf 16577716439) (lf 16577716439)) (node (lf 8389566517) (lf 1153055659521900632) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478164998020038606868) (lf 9298077833243826683932) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056347) (lf 1130494776001740822) (lf 2056347) (lf 2056347)) (node (lf 1827031) (lf 8781587005880947834894) (lf 1827031) (lf 1827031)) (lf 141304224555201)) (node (node (lf 1035927981128999046) (lf 98967589650476) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14430052487) (lf 972878684984377400) (lf 14430052487) (lf 14430052487)) (node (lf 7986798631) (lf 8781532967083465801750) (lf 7986798631) (lf 7986798631)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 7046897705) (lf 7527091332868290822190) (lf 7046897705) (lf 7046897705)) (node (lf 13490495625) (lf 1071964473856475204) (lf 13490495625) (lf 13490495625)) (node (lf 128108608430249) (lf 7969741127546529169444) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476787339) (lf 109961632350236) (lf 11476787339) (lf 11476787339)) (node (lf 7583686701) (lf 698140414741495816) (lf 7583686701) (lf 7583686701)) (node (lf 62128917192777) (lf 7969633025762309292040) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 9002983986652628320312) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080563219) (lf 139650191573046) (lf 2080563219) (lf 2080563219)) (node (lf 135801968320663) (lf 1130511268139532302) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 1153002877862707212) (lf 778323) (lf 778323)) (lf 140204310323415)) (node (node (lf 15101075613) (lf 138549069316126) (lf 15101075613) (lf 15101075613)) (node (lf 16980091037) (lf 1130494776941264932) (lf 16980091037) (lf 16980091037)) (node (lf 15101272273) (lf 7969741118750436147220) (lf 15101272273) (lf 15101272273)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 8560118005452542083208) (lf 105565196386356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906121) (lf 1098992668690514000) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 8781587017975575740452) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 1294366) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 1062934733338279944) (lf 16308936883) (lf 16308936883)) (node (lf 1080987069898653896) (lf 6789140484234552836104) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584161873) (lf 1153049061109858372) (lf 7584161873) (lf 7584161873))) (node (node (lf 963870386419851410) (lf 139651667968076) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115288719541) (lf 140754333843470) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956932425629850) (lf 8707800028486463782924) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2072701)) (node (node (lf 125905424130181) (lf 9371729708147047514152) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819292335) (lf 1107975678689460260) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 8707800032884510294036) (lf 1876069) (lf 1876069)) (lf 3440925))) (node (node (node (lf 1543626759) (lf 3162479) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 139650191573046) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1062977065811017832) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639757) (lf 9076626837863919976486) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911371) (lf 100067101294636) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447573) (lf 1130493675819008012) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 8560117987306438590472) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153054011597586640) (lf 1153051260938453072) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1261056277933621256) (lf 7379472334386467536924) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1548459) (lf 1130531059751780372) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 7969732108252646506510) (lf 14832738461) (lf 14832738461)) (lf 9445881521099734106302)) (node (node (lf 10847144912193109417990) (lf 8855355982071061905448) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953940561512800755716) (lf 1071947981182058534) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676933) (lf 6789149499130388987926) (lf 15906676933) (lf 15906676933)) (lf 3309863))) (node (node (node (lf 4899282953) (lf 3416479) (lf 4899282953) (lf 4899282953)) (node (lf 7449468943) (lf 131955086458956) (lf 7449468943) (lf 7449468943)) (node (lf 8707854107422429315212) (lf 1130537662861443182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 1153051258119880742) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 1425454) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 1130534357749841932) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777753) (lf 9002983960264349253640) (lf 1777753) (lf 1777753)) (node (lf 138554908754148) (lf 9076870070726705397868) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14832345229) (lf 7379472335485979164702) (lf 14832345229) (lf 14832345229)) (node (lf 4362575901) (lf 936833944711200790) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 1153040261392826382) (lf 1826975) (lf 1826975)) (lf 1157564759124213952)) (node (node (lf 31338833174565) (lf 7527172396562072010796) (lf 31338833174565) (lf 31338833174565)) (node (lf 126458200129670) (lf 1062950677531951160) (lf 126458200129670) (lf 126458200129670)) (node (lf 15638257831) (lf 8781587010278994346006) (lf 15638257831) (lf 15638257831)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 8855337970971087274030) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638143177) (lf 1107993270875504708) (lf 15638143177) (lf 15638143177)) (node (lf 132506789159081) (lf 7674674287159932289060) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 42333143932939) (lf 138548935098396) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362444841) (lf 747682759421771784) (lf 4362444841) (lf 4362444841)) (node (lf 1513271053890756680) (lf 5534689829625983565832) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17114718383) (lf 1153052358839484472) (lf 17114718383) (lf 17114718383))) (node (node (lf 30238650327059) (lf 1572928) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 1130522263255973902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 7969732107153134878732) (lf 1810643) (lf 1810643)) (lf 1144050111280365782)) (node (node (lf 123158188507292) (lf 7084324435803647606824) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592303) (lf 1130511269615927332) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 8560117993903508357140) (lf 843877) (lf 843877)) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 112162266251316) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 140751448268880) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 8560262117887677497380) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828891447050372) (lf 95668786282536) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1089971177462849682) (lf 1098963530357309448) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14430134419) (lf 8560027915313891016712) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 8560262142076933308496) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1543675913) (lf 139653010145376) (lf 1543675913) (lf 1543675913)) (node (lf 864792845495992488) (lf 1130493676355878932) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389402717) (lf 8707836057283482812428) (lf 8389402717) (lf 8389402717)) (lf 141304224719085)) (node (node (lf 810742502202318980) (lf 98967321215016) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 17114325167) (lf 828753601303609382) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 8707836061681529323540) (lf 7047258149) (lf 7047258149)) (lf 3408159))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884133) (lf 9298122889031309770816) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 1130537662458789992) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 1153029267886997542) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671480967) (lf 117659287601196) (lf 10671480967) (lf 10671480967)) (node (lf 103915996881045) (lf 1130504670935449612) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384979) (lf 7969876220142187741192) (lf 14564384979) (lf 14564384979)) (node (lf 16443662547) (lf 8707908156658962727000) (lf 16443662547) (lf 16443662547))) (node (node (lf 221203) (lf 94568469331996) (lf 221203) (lf 221203)) (node (lf 1564843) (lf 1130534358286712852) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 1153012773601722382) (lf 8523620447) (lf 8523620447)) (lf 141304359002353)) (node (node (lf 100616656707719) (lf 6715398563727063498796) (lf 100616656707719) (lf 100616656707719)) (node (lf 112163609419908) (lf 1107976778201088038) (lf 112163609419908) (lf 112163609419908)) (node (lf 15369543845) (lf 7969822184643240591382) (lf 15369543845) (lf 15369543845)) (lf 3244337))) (node (node (node (lf 92368171745412) (lf 3359103) (lf 92368171745412) (lf 92368171745412)) (node (lf 131403384971407) (lf 9372081008709192351820) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712271) (lf 140754334629998) (lf 1712271) (lf 1712271)) (node (lf 69826572574767) (lf 7969876246530466807864) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 237589) (lf 105565196386356) (lf 237589) (lf 237589)) (node (lf 93696104703966975552176150) (lf 140747891376140) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288969) (lf 9003074032256896827400) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980596) (lf 1153056760375722092) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551960965571011592206) (lf 9297933719155262193694) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107765) (lf 1130531059885998102) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 1153056754067488782) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162371)) (node (node (lf 2751782921) (lf 8855355984270085161004) (lf 2751782921) (lf 2751782921)) (node (lf 44535120437257) (lf 1130537659237564472) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023655) (lf 9002983967960930648086) (lf 2023655) (lf 2023655)) (lf 3227973)))) (node (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 8855355985369596788782) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 972891879123910736) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 1153022670682914852) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797121270128132100) (lf 95668115193886) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11216124835161132335144) (lf 882790748243132424) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 16174948557) (lf 8707529810309797806088) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946257) (lf 9002947964452679057476) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171532435) (lf 131954818023496) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558581) (lf 1130533258372415502) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 7969822179145682452492) (lf 1827019) (lf 1827019)) (lf 1144050110474928310)) (node (node (lf 10773348923201055662084) (lf 94569274638376) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8523341879) (lf 1130522264732368932) (lf 8523341879) (lf 8523341879)) (node (lf 1594336947366314084) (lf 7969876226739257507860) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3162383))) (node (node (node (lf 11074183301) (lf 3260777) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 9372026952319524274228) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 1062968269717995608) (lf 15772246155) (lf 15772246155)) (node (lf 68726792429645) (lf 8707908128071660404772) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1171471) (lf 109962437656616) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 140747891343368) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852466245) (lf 7231871349203642138632) (lf 7852466245) (lf 7852466245)) (node (lf 132507057856721) (lf 9076770976141740277840) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5972877321) (lf 2064508) (lf 5972877321) (lf 5972877321)) (node (lf 105565532881064) (lf 1130504671472320532) (lf 105565532881064) (lf 105565532881064)) (node (lf 761885) (lf 9076861010750892507148) (lf 761885) (lf 761885)) (lf 9445872513900345000124)) (node (node (lf 1026919682631049348) (lf 9297978760649094119464) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575609) (lf 936839992360697894) (lf 12953575609) (lf 12953575609)) (node (lf 7852564549) (lf 1153049057888632852) (lf 7852564549) (lf 7852564549)) (lf 3195173))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 112163608428616) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323533) (lf 1071986464089030764) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 8781587019075087368230) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1543675923) (lf 139649520484396) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 1130517865075179532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 1153029265873731592) (lf 135804250415255) (lf 135804250415255)) (node (lf 16309182643) (lf 8781713147352444665944) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269899) (lf 7896071240443822080028) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 140754333892628) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 1153029266276384782) (lf 8523603999) (lf 8523603999)) (lf 141304358904001)) (node (node (lf 127005338427527) (lf 95669054717996) (lf 127005338427527) (lf 127005338427527)) (node (lf 1761481) (lf 882806692436803640) (lf 1761481) (lf 1761481)) (node (lf 7986815079) (lf 1153022669743390742) (lf 7986815079) (lf 7986815079)) (lf 3424567))) (node (node (node (lf 109962438189190) (lf 3506559) (lf 109962438189190) (lf 109962438189190)) (node (lf 855780147877691534) (lf 139654889193596) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040681615) (lf 6789032397843495747592) (lf 16040681615) (lf 16040681615)) (node (lf 16175194347) (lf 7969930289725995352120) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339626117) (lf 138550545711156) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 1130485979371716622) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509769) (lf 7969633027961332547596) (lf 123709622509769) (lf 123709622509769)) (lf 69826975260727)) (node (node (lf 10671546511) (lf 100066161770526) (lf 10671546511) (lf 10671546511)) (node (lf 12953559221) (lf 1130534358420930582) (lf 12953559221) (lf 12953559221)) (node (lf 15101321433) (lf 7969669061156398088212) (lf 15101321433) (lf 15101321433)) (lf 3227907)) (node (node (lf 57727112241161) (lf 131952938975276) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 936856485035114564) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282160193960349040712) (lf 1153049058022850582) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260747))))) (node (node (node (node (node (lf 90117) (lf 3293521) (lf 90117) (lf 90117)) (node (lf 57728185999397) (lf 9372080991117006307372) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027399365) (lf 1130531062973005892) (lf 14027399365) (lf 14027399365)) (node (lf 13282160193960214593576) (lf 1153056754604359702) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9597722763) (lf 98966515908636) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1130481580922486792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 6051171642093026263048) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735727) (lf 8560262128882793775160) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 810733704834072708) (lf 131953610063926) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968418983) (lf 828747553117241358) (lf 135801968418983) (lf 135801968418983)) (node (lf 15034163400) (lf 7969660049559096819724) (lf 15034163400) (lf 15034163400)) (lf 140204310421719)) (node (node (lf 12953313437) (lf 131951999451166) (lf 12953313437) (lf 12953313437)) (node (lf 16980091061) (lf 140747891458070) (lf 16980091061) (lf 16980091061)) (node (lf 15101305041) (lf 6789149498030877360148) (lf 15101305041) (lf 15101305041)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 828755251310133384) (lf 139649654702126) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668971721) (lf 1130533262801600592) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960235) (lf 7969930278730879074340) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835723) (lf 112160789856286) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691421747) (lf 1130522262853320712) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 7969669054559328321544) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695761) (lf 1153040265016705092) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145159) (lf 131955086458956) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825639465) (lf 1107970730014720014) (lf 3825639465) (lf 3825639465)) (node (lf 1728667) (lf 1153029266142167052) (lf 1728667) (lf 1728667)) (lf 2089211)) (node (node (lf 125905692598437) (lf 7527055300772736909352) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 1071946881670430756) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 1153029266679037972) (lf 1990887) (lf 1990887)) (lf 3522841))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 9371909859828724056118) (lf 3020201997) (lf 3020201997)) (node (lf 44535388872717) (lf 1130538760896692312) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091627) (lf 1153052357497307172) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1215997190170861578) (lf 139649252048936) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 134702591025331) (lf 698140415009931276) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544200349672228290580) (lf 7231952413996934955016) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 1085498367919587536) (lf 1153049061915164752) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5973155849) (lf 92369446043676) (lf 5973155849) (lf 5973155849)) (node (lf 94905178124558540946620442) (lf 972862741596012564) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 8559955861018387841038) (lf 16980386013) (lf 16980386013)) (lf 14093884496544365527102)) (node (node (lf 10847144912193109426215) (lf 109962437656616) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1153027620231151800) (lf 1130531060959739942) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 7674584207470803320854) (lf 15638241477) (lf 15638241477)) (lf 3211559))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 9372026963314640552008) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 1130538762238869612) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 1153049059096592422) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161207443) (lf 112161863598126) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 1062934733606715404) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038103) (lf 1153035862943596552) (lf 14967038103) (lf 14967038103)) (node (lf 13724936101522781798452) (lf 8781713156148537688168) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10478164998020038606860) (lf 131951865233436) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9224227824150015983770) (lf 1130504671606538262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 1153035863346249742) (lf 17114587351) (lf 17114587351)) (lf 141303419248833)) (node (node (lf 1035927981531652230) (lf 9297969755648862617644) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1892567) (lf 1130522266074546232) (lf 1892567) (lf 1892567)) (node (lf 16040927463) (lf 1153029266813255702) (lf 16040927463) (lf 16040927463)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 7046766601) (lf 7896026214343152943150) (lf 7046766601) (lf 7046766601)) (node (lf 14564335817) (lf 1130534361507938372) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388489) (lf 8560036937906308562980) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624500363) (lf 112160655638556) (lf 13624500363) (lf 13624500363)) (node (lf 4362461225) (lf 1130485978969063432) (lf 4362461225) (lf 4362461225)) (node (lf 12396716473473078755400) (lf 8559928836122088685576) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114718439) (lf 1153040264211398712) (lf 17114718439) (lf 17114718439))) (node (node (lf 3691241495) (lf 109964048269376) (lf 3691241495) (lf 3691241495)) (node (lf 7010591510958326464662) (lf 936833944174329870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 1153003977374351372) (lf 680011) (lf 680011)) (lf 140204310323383)) (node (node (lf 12886196380) (lf 139648580960286) (lf 12886196380) (lf 12886196380)) (node (lf 9298023808193998979228) (lf 828752501791981604) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821465) (lf 7231952420594004721684) (lf 17248821465) (lf 17248821465)) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468488) (lf 8855337974269622157364) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262142083443753096) (lf 1130537660848177232) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 9002947946860493013028) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552966797) (lf 138549069316126) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 1130533257969762312) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 7231862342004387381256) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 9076861041537218084932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870385950048390) (lf 131955757547606) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974313) (lf 698140415546802196) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 9002947933666353479692) (lf 1810525) (lf 1810525)) (lf 14020088513050675347548)) (node (node (lf 99517413499013) (lf 6715425583125804515368) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 1130538757407031332) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 9002947938064399990804) (lf 7315726437) (lf 7315726437)) (lf 3490077))) (node (node (node (lf 2617368583) (lf 3211631) (lf 2617368583) (lf 2617368583)) (node (lf 95119232770189) (lf 109964048269376) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 1130533264412213352) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639725) (lf 1153022670817132582) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671480971) (lf 105564659515436) (lf 10671480971) (lf 10671480971)) (node (lf 101716973625493) (lf 747682759690207244) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856315822162) (lf 9076626821371245559816) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1990771) (lf 9076870055333542608976) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 7527046286976412385308) (lf 1269787) (lf 1269787)) (node (lf 1548443) (lf 1062934734143586324) (lf 1548443) (lf 1548443)) (node (lf 16980353181) (lf 1153011674090078222) (lf 16980353181) (lf 16980353181)) (lf 9445881521099733975230)) (node (node (lf 100617059377319) (lf 112161460944936) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 1130534359494672422) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 1153012774138593302) (lf 15906676901) (lf 15906676901)) (lf 3326247))) (node (node (node (lf 9740205152082650513412) (lf 3441021) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 9298239989218691383372) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 1108016360619688046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 1153052357631524902) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1946329107) (lf 138550143057966) (lf 1946329107) (lf 1946329107)) (node (lf 65424633159703) (lf 1098963530625744908) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 1153040260990173192) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513980596) (lf 1153052362329145452) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 121506572181645) (lf 7527046288075924013086) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140541) (lf 1130517865746268182) (lf 8389140541) (lf 8389140541)) (node (lf 17114587295) (lf 9076861011850404134926) (lf 17114587295) (lf 17114587295)) (lf 9482770506746634698944)) (node (node (lf 22542605918217) (lf 8855337969871575646252) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 1130533261190987832) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 9002947939163911618582) (lf 16577847527) (lf 16577847527)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 109962840309806) (lf 128104447402149) (lf 128104447402149)) (node (lf 14564270217) (lf 1130538759554515012) (lf 14564270217) (lf 14564270217)) (node (lf 1080992019110461640) (lf 7969822192339821985828) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217805837) (lf 139648446742556) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583670313) (lf 1130494775062216712) (lf 7583670313) (lf 7583670313)) (node (lf 12396716473473078755400) (lf 6789068426640514777096) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9372026984762366017710) (lf 7969930296323065118788) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47832447049751) (lf 138551351017536) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 1044920335231418382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 7969741114352389636108) (lf 1810635) (lf 1810635)) (lf 1144050111280365750)) (node (node (lf 15033958558) (lf 7379472340983537303592) (lf 15033958558) (lf 15033958558)) (node (lf 4362592287) (lf 936838892849070116) (lf 4362592287) (lf 4362592287)) (node (lf 876645) (lf 8781478922788425629716) (lf 876645) (lf 876645)) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3178857) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 9298077846437966217268) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 140754334384208) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 8707836070477622345764) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828892453707914) (lf 98967321215016) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1482805) (lf 1130537656016338952) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 9076536749378697986056) (lf 16309182611) (lf 16309182611)) (node (lf 132507192074449) (lf 8707836094666878156880) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825393685) (lf 1966192) (lf 3825393685) (lf 3825393685)) (node (lf 105565532897460) (lf 747682760227078164) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321693) (lf 8781623033578455236620) (lf 6510321693) (lf 6510321693)) (lf 141304224653533)) (node (node (lf 1026919682631073957) (lf 7379517376979811090472) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 17114325151) (lf 1130504672680280102) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 9076770943156391444500) (lf 7852630117) (lf 7852630117)) (lf 3440927))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 131954281152576) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 1130538761970434152) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823917) (lf 7969930279830390702118) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222791) (lf 131952938975276) (lf 11745222791) (lf 11745222791)) (node (lf 134702322458773) (lf 882790748511567884) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967054551) (lf 8560172030501967134728) (lf 14967054551) (lf 14967054551)) (node (lf 16443662515) (lf 8781695132953935151192) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286299) (lf 9297933718055750565916) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 1130537656821645332) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 7231952417295469838350) (lf 6510338079) (lf 6510338079)) (lf 141304359002337)) (node (node (lf 127005875314855) (lf 7379481350381815316524) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026932878649892996) (lf 1130538757541249062) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041038983332) (lf 8560117995003019984918) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326257))) (node (node (node (lf 109960357789828) (lf 3383707) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015105872015) (lf 131956428636256) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040730767) (lf 140754334679156) (lf 16040730767) (lf 16040730767)) (node (lf 69826438324271) (lf 8560172056890246201400) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 434197) (lf 109963242962996) (lf 434197) (lf 434197)) (node (lf 93696104730989123407757334) (lf 140754333827084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794713) (lf 9076861008551869251592) (lf 794713) (lf 794713)) (node (lf 138554908639412) (lf 1153055660998295662) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10551960982613777399830) (lf 7379481342685233922078) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 1062934734277804054) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 6789077440436839301140) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3187075)) (node (node (lf 7046766631) (lf 112161729380396) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745221) (lf 1130538758749208632) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 9076770944255903072278) (lf 16577781927) (lf 16577781927)) (lf 3293509)))) (node (node (node (node (lf 1409359877) (lf 3440987) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 112161863598126) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 1130522267685158992) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110232232) (lf 7674728330355460833316) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887797121271134789642) (lf 98966650126366) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1369155862459154472) (lf 1130511267736879112) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 15101206729) (lf 1153002877594271752) (lf 15101206729) (lf 15101206729)) (node (lf 7584211053) (lf 1153035866970128452) (lf 7584211053) (lf 7584211053))) (node (node (lf 118209782145171) (lf 1638472) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 1071941932995690510) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 8707691942095406694412) (lf 2056415) (lf 2056415)) (lf 9372058511608756486326)) (node (node (lf 10773348927599102173188) (lf 9297933724652820332584) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4228243487) (lf 1044925283906158628) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 8560172037099036901396) (lf 1892581) (lf 1892581)) (lf 3211535))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981860438154) (lf 138550545711156) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1679437) (lf 1130533263338471512) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 8781695104366632828964) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603750411) (lf 112161460944936) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987297813) (lf 140754333794312) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973254165) (lf 7674593206973476683784) (lf 5973254165) (lf 5973254165)) (node (lf 141303419347153) (lf 1153040265822011472) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5973155863) (lf 2080894) (lf 5973155863) (lf 5973155863)) (node (lf 516157) (lf 882790749048438804) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 6789068429939049660430) (lf 8389369933) (lf 8389369933)) (lf 9445872513899808129212)) (node (node (lf 1368103) (lf 7896071247040891846696) (lf 1368103) (lf 1368103)) (node (lf 17248559295) (lf 1130517866820010022) (lf 17248559295) (lf 17248559295)) (node (lf 7852564517) (lf 9076861015148939018260) (lf 7852564517) (lf 7852564517)) (lf 3227941))) (node (node (node (lf 1171591) (lf 3277175) (lf 1171591) (lf 1171591)) (node (lf 1062944631225090188) (lf 117661166649416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 1130534364192292972) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 1153035864956862502) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 98967723868206) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 972862741059141644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650899) (lf 7969930263337716285448) (lf 16577650899) (lf 16577650899)) (node (lf 9224480056519836713138) (lf 9076861052532334362712) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 738675561106538518) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 7969930266636251168782) (lf 15101321431) (lf 15101321431)) (lf 141304358772929)) (node (node (lf 819750800968704134) (lf 7379508371979579588652) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1892553) (lf 1130511270958104632) (lf 1892553) (lf 1892553)) (node (lf 7047274535) (lf 7674728322658879438870) (lf 7047274535) (lf 7047274535)) (lf 3277113))) (node (node (node (lf 109962438189188) (lf 3539327) (lf 109962438189188) (lf 109962438189188)) (node (lf 1071961176664260774) (lf 85221547401228) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1826959) (lf 7231754255613330292744) (lf 1826959) (lf 1826959)) (node (lf 132507192090799) (lf 8560226100085774745656) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 810733704834072708) (lf 139650057355316) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 738675560569667598) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687688) (lf 6124985642184786214924) (lf 123159866687688) (lf 123159866687688)) (lf 69826975162455)) (node (node (lf 12819095703) (lf 9371765731446508404766) (lf 12819095703) (lf 12819095703)) (node (lf 12953559213) (lf 1098963531296833558) (lf 12953559213) (lf 12953559213)) (node (lf 17248821471) (lf 1153003977911222292) (lf 17248821471) (lf 17248821471)) (lf 3293443)) (node (node (lf 3825541157) (lf 9298239971626505338924) (lf 3825541157) (lf 3825541157)) (node (lf 48933703852041) (lf 1130517868833275972) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282160193960349040680) (lf 9076861016248450646038) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391821))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 57727112224777) (lf 8855247898978539700270) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564270277) (lf 1062957274601717828) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 6789149506826970382372) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 100066027552796) (lf 11476770955) (lf 11476770955)) (node (lf 3154485289) (lf 698139315229851656) (lf 3154485289) (lf 3154485289)) (node (lf 62127843418185) (lf 6124958618387998687240) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 8707836081472738623544) (lf 16175194287) (lf 16175194287))) (node (node (lf 98966516703364) (lf 1490998) (lf 98966516703364) (lf 98966516703364)) (node (lf 105015642742935) (lf 1130504671069667342) (lf 105015642742935) (lf 105015642742935)) (node (lf 778333) (lf 8559955859918876213260) (lf 778333) (lf 778333)) (lf 140204310421687)) (node (node (lf 15100797085) (lf 9298239963929923944478) (lf 15100797085) (lf 15100797085)) (node (lf 12684992669) (lf 140754333909014) (lf 12684992669) (lf 12684992669)) (node (lf 17248821469) (lf 7231871355800711905300) (lf 17248821469) (lf 17248821469)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468516) (lf 7379517383576880857140) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311039013001) (lf 1071971070926241872) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726059) (lf 8560226089090658467876) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049477) (lf 117658348077086) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 1044920334828765192) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353741) (lf 1153003977105915912) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194665) (lf 8707908145663846449220) (lf 7584194665) (lf 7584194665))) (node (node (lf 819742003734659206) (lf 1671244) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543145) (lf 1130538755930636302) (lf 4362543145) (lf 4362543145)) (node (lf 2056395) (lf 7969930265536739541004) (lf 2056395) (lf 2056395)) (lf 2056435)) (node (node (lf 99517145063557) (lf 7895990182247599030312) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 1130534359360454692) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 7969930269934786052116) (lf 1990891) (lf 1990891)) (lf 3375389))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (node (lf 7315234853) (lf 131953610063926) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162573) (lf 140751985139800) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 7969822193439333613606) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1215997190170861574) (lf 95669054717996) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 99517816152213) (lf 1130485979237498892) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262711205908) (lf 7674674271766769500168) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1153054011731837136) (lf 8781713142954398154832) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1261056277933637652) (lf 6420241642551826022428) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564861) (lf 1130522263658627092) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 1153003977508569102) (lf 15101304989) (lf 15101304989)) (lf 141304358953199)) (node (node (lf 10847144907794660253702) (lf 9298059825442386935848) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1613893) (lf 1062940781927301158) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 7969732112650693017622) (lf 15638241445) (lf 15638241445)) (lf 3227943))) (node (node (node (lf 4899020807) (lf 3375485) (lf 4899020807) (lf 4899020807)) (node (lf 3154436111) (lf 138551887888456) (lf 3154436111) (lf 3154436111)) (node (lf 8707800064226900869260) (lf 140754334613612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167084) (lf 8781713119864653971494) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161436819) (lf 117659421818926) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508519) (lf 1130533258238197772) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650839) (lf 8560262102494514708488) (lf 16577650839) (lf 16577650839)) (node (lf 139104664576181) (lf 9076861061328427384936) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537312397) (lf 9298239962830412316700) (lf 10537312397) (lf 10537312397)) (node (lf 4362575925) (lf 882790749182656534) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 8560262105793049591822) (lf 14967038111) (lf 14967038111)) (lf 1157564759124345056)) (node (node (lf 1384489) (lf 100067101294636) (lf 1384489) (lf 1384489)) (node (lf 1761415) (lf 1044936279022436408) (lf 1761415) (lf 1761415)) (node (lf 16577798375) (lf 7969930271034297679894) (lf 16577798375) (lf 16577798375)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 7896071250339426730030) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638077641) (lf 1098986071620747332) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388457) (lf 9076545771971115532324) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7453250302387237781643) (lf 131951865233436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583686697) (lf 738675560167014408) (lf 7583686697) (lf 7583686697)) (node (lf 1513271052884082760) (lf 8707502788712033533960) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203773452463) (lf 9076861034940148318264) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838725143) (lf 112163071557696) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651925158) (lf 1130517865209397262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 6789140486433576091660) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204310192311)) (node (node (lf 15033680028) (lf 6420241649148895789096) (lf 15033680028) (lf 15033680028)) (node (lf 1564735) (lf 1130504672546062372) (lf 1564735) (lf 1564735)) (node (lf 17248821457) (lf 7674674278363839266836) (lf 17248821457) (lf 17248821457)) (lf 3227913))) (node (node (node (lf 10000343173) (lf 3195235) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962452104) (lf 109963242962996) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1486246156249423882) (lf 1107999867945271376) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 1941613) (lf 9076734923155465437220) (lf 1941613) (lf 1941613))) (node (node (lf 774704907278172292) (lf 139648580960286) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308953267) (lf 1071941932593037320) (lf 16308953267) (lf 16308953267)) (node (lf 712787) (lf 7674584199774221926408) (lf 712787) (lf 712787)) (node (lf 141303419363565) (lf 1153051260133146692) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 963870386419851398) (lf 1753174) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115288719529) (lf 1130485979774369812) (lf 106115288719529) (lf 106115288719529)) (node (lf 794717) (lf 1153035863212032012) (lf 794717) (lf 794717)) (lf 14020088513050675216444)) (node (node (lf 125906229502117) (lf 7379508369780556333096) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 140748495478820) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 9076734914359372414996) (lf 7852597349) (lf 7852597349)) (lf 3522845))) (node (node (node (lf 2617434119) (lf 3244399) (lf 2617434119) (lf 2617434119)) (node (lf 130303739125925) (lf 112163071557696) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 1071984265065775208) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 7969876236634862157862) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222795) (lf 109962706092076) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 1130494775330652172) (lf 134702591025317) (lf 134702591025317)) (node (lf 12617996333166656897046) (lf 1153022668803866632) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7986913395) (lf 1153052360450097232) (lf 7986913395) (lf 7986913395))) (node (node (lf 237595) (lf 7895981168451274506268) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 1130533258775068692) (lf 2056381) (lf 2056381)) (node (lf 1135030266232406172) (lf 7674593210272011567118) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 9445881521099197104318)) (node (node (lf 96218610196615) (lf 138549740404776) (lf 96218610196615) (lf 96218610196615)) (node (lf 112713432342661) (lf 1098969578946330662) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 7231952421693516349462) (lf 16443547845) (lf 16443547845)) (lf 3178801))) (node (node (node (lf 110512261111943) (lf 3506557) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218744414351) (lf 9372026965513663807564) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712331) (lf 1130538762373087342) (lf 1712331) (lf 1712331)) (node (lf 9298240007367613317292) (lf 1153055656166457382) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 29139004465171) (lf 139649654702126) (lf 29139004465171) (lf 29139004465171)) (node (lf 93694038668630720082395158) (lf 1130537656284774412) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729175) (lf 8707908112678497615880) (lf 729175) (lf 729175)) (node (lf 138554908754100) (lf 9076897092324469669996) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 8117414155484147122316) (lf 8855211861385427648542) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 1130522263792844822) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 1153051256509267982) (lf 1843297) (lf 1843297)) (lf 1157564758318907584)) (node (node (lf 57727112241189) (lf 109962706092076) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852101) (lf 1071957876786708536) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958119) (lf 1153035863883120662) (lf 1958119) (lf 1958119)) (lf 3178821)))) (node (node (node (node (lf 80273610948740) (lf 3490135) (lf 80273610948740) (lf 80273610948740)) (node (lf 101716168335497) (lf 9371846805035894243374) (lf 101716168335497) (lf 101716168335497)) (node (lf 15638012041) (lf 140750642962500) (lf 15638012041) (lf 15638012041)) (node (lf 1080992019110461608) (lf 8560118002699601379364) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9887652997285959254020) (lf 92369580261406) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583834157) (lf 828747552714588168) (lf 7583834157) (lf 7583834157)) (node (lf 14027432137) (lf 7674512142180183867400) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 8560226106682844512324) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 139650862661696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 1130531059349127182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 7231952416195958210572) (lf 2056413) (lf 2056413)) (lf 1144050111280234678)) (node (node (lf 15033958556) (lf 7527046293573482151976) (lf 15033958556) (lf 15033958556)) (node (lf 8523358271) (lf 1130517866685792292) (lf 8523358271) (lf 8523358271)) (node (lf 942181) (lf 1153022669609173012) (lf 942181) (lf 942181)) (lf 3195149))) (node (node (node (lf 11074117765) (lf 3211625) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 131953475846196) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 1044953871208480856) (lf 1925323) (lf 1925323)) (node (lf 68727060930605) (lf 8781623046772594769956) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046286980775231620) (lf 100066832859176) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 1107970729612066824) (lf 31339638464533) (lf 31339638464533)) (node (lf 133055269986450) (lf 1153011673687425032) (lf 133055269986450) (lf 133055269986450)) (node (lf 141303419363537) (lf 8781623070961850581072) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5972877333) (lf 138554572243056) (lf 5972877333) (lf 5972877333)) (node (lf 101717040857256) (lf 1130494775867523092) (lf 101717040857256) (lf 101717040857256)) (node (lf 761933) (lf 1153040261258608652) (lf 761933) (lf 761933)) (lf 9445872513900345131228)) (node (node (lf 1026915284316102788) (lf 7896026211044618059816) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1581121) (lf 882796796832153638) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 1153040261795479572) (lf 7315693637) (lf 7315693637)) (lf 3490079))) (node (node (node (lf 1122439) (lf 3162487) (lf 1122439) (lf 1122439)) (node (lf 130304812884109) (lf 138551351017536) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 140753058881640) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091597) (lf 8560226090190170095654) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745353871) (lf 1409068) (lf 11745353871) (lf 11745353871)) (node (lf 6936804533563976614036) (lf 1130511268005314572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577667287) (lf 8707745983091911983112) (lf 16577667287) (lf 16577667287)) (node (lf 16577880275) (lf 9003056061838852423768) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302683) (lf 95667980976156) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 1107970730417373204) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 7674674275065304383502) (lf 8523604055) (lf 8523604055)) (lf 141304359002305)) (node (node (lf 100617059360903) (lf 7527055302971760164908) (lf 100617059360903) (lf 100617059360903)) (node (lf 125357748953220) (lf 140748629696550) (lf 125357748953220) (lf 125357748953220)) (node (lf 1892455) (lf 9002839852772854530070) (lf 1892455) (lf 1892455)) (lf 3391797))) (node (node (node (lf 900812293645844612) (lf 3408255) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131404458746023) (lf 138554572243056) (lf 131404458746023) (lf 131404458746023)) (node (lf 1958091) (lf 140753998405750) (lf 1958091) (lf 1958091)) (node (lf 69826438291503) (lf 8707746009480191049784) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3557007381) (lf 131953475846196) (lf 3557007381) (lf 3557007381)) (node (lf 101717107957927) (lf 698139315632504846) (lf 101717107957927) (lf 101717107957927)) (node (lf 729161) (lf 1153051256106614792) (lf 729161) (lf 729161)) (node (lf 2023543) (lf 1153056760509939822) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 98966650126366) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 1130533258909286422) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457315920) (lf 7231799298206673846292) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195139)) (node (node (lf 31338833174537) (lf 9371864818334892130348) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 140749837656120) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892519) (lf 1153040261929697302) (lf 1892519) (lf 1892519)) (lf 3342661)))) (node (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 117659421818926) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906181) (lf 1044949473161969744) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992018976014504) (lf 7969876235535350530084) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9887797121271134789636) (lf 100066161770526) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1369155863667130408) (lf 936833943771676680) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 16174948553) (lf 6051207670890045292552) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913489) (lf 8560262135479863541828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488007) (lf 138551887888456) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543159) (lf 1130534357884059662) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 1153022669072302092) (lf 1826971) (lf 1826971)) (lf 1024123)) (node (node (lf 10773348927599370608644) (lf 6641611585233067819048) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8523341871) (lf 1130531060825522212) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 8707745989688981749780) (lf 1925349) (lf 1925349)) (lf 3244303))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 105565330604086) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1071975468972752984) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016824881924623630630988) (lf 1153049058962374692) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9961448981879698046982) (lf 131952670539816) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93089501971846011145191444) (lf 698136016963354636) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7852466197) (lf 7969741112153366380552) (lf 7852466197) (lf 7852466197)) (node (lf 141303419314385) (lf 8707908152260916215888) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3825377289) (lf 139654889193596) (lf 3825377289) (lf 3825377289)) (node (lf 499763) (lf 1130511268542185492) (lf 499763) (lf 499763)) (node (lf 6241755165) (lf 7231790287708884205582) (lf 6241755165) (lf 6241755165)) (lf 9335178535360133824700)) (node (node (lf 30239724216359) (lf 105564391079976) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559225) (lf 972868789379727398) (lf 12953559225) (lf 12953559225)) (node (lf 6778560549) (lf 1153055654958497812) (lf 6778560549) (lf 6778560549)) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3342711) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674252) (lf 123158724870216) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 1099008061853302892) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 8560262118987189125158) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 100067235512366) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 1130522263121756172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134423) (lf 8560226073697495678984) (lf 14430134423) (lf 14430134423)) (node (lf 2007157) (lf 1153051261475323992) (lf 2007157) (lf 2007157))) (node (node (lf 10478020865789331144716) (lf 7527172387765978988572) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1400987) (lf 1130493676490096662) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 8560226076996030562318) (lf 1843423) (lf 1843423)) (lf 141304224686305)) (node (node (lf 1035927981531660455) (lf 7527082324569524437036) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1646727) (lf 936849887965347896) (lf 1646727) (lf 1646727)) (node (lf 7986864231) (lf 7969876227838769135638) (lf 7986864231) (lf 7986864231)) (lf 3359035))) (node (node (node (lf 1138699) (lf 92369446043676) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 698134917183275016) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1958031) (lf 7674476113383164837896) (lf 1958031) (lf 1958031)) (node (lf 16175194343) (lf 8707800052675719594040) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771907383428) (lf 109963377180726) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 1130493675953225742) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034163414) (lf 6789068428839538032652) (lf 15034163414) (lf 15034163414)) (lf 69826975162423)) (node (node (lf 14966579351) (lf 109961766567966) (lf 14966579351) (lf 14966579351)) (node (lf 16980123837) (lf 1130537656955863062) (lf 16980123837) (lf 16980123837)) (node (lf 123709890961617) (lf 7231862348601457147924) (lf 123709890961617) (lf 123709890961617)) (lf 3350935)) (node (node (lf 2751766537) (lf 9372026947921477763116) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874249) (lf 972885282054144068) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 1153051257046138902) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178833))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3375445) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3825541129) (lf 7379517380278345973806) (lf 3825541129) (lf 3825541129)) (node (lf 15638012101) (lf 1130533261996294212) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 7674593222366639472676) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624254603) (lf 105563585773596) (lf 13624254603) (lf 13624254603)) (node (lf 4362461229) (lf 1130484879457419272) (lf 4362461229) (lf 4362461229)) (node (lf 62128917192781) (lf 7674485120582419595272) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718443) (lf 8781623057767711047736) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 882790748645785614) (lf 135802505322663) (lf 135802505322663)) (node (lf 761939) (lf 9076464693983683182604) (lf 761939) (lf 761939)) (lf 135805995245751)) (node (node (lf 15101075615) (lf 9372026940224896368670) (lf 15101075615) (lf 15101075615)) (node (lf 16980091053) (lf 747687708499165220) (lf 16980091053) (lf 16980091053)) (node (lf 141302345441489) (lf 7674593213570546450452) (lf 141302345441489) (lf 141302345441489)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 1044928033423917192) (lf 100067638165556) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 1130534362313244752) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 8707800041680603316260) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093893) (lf 131951999451166) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 1130531058946473992) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353737) (lf 6125057697579801018376) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194641) (lf 9003056050843736145988) (lf 7584194641) (lf 7584194641))) (node (node (lf 963857191810515078) (lf 138552156323916) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11511056563710617616424) (lf 140747891392526) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1663131) (lf 8560226075896518934540) (lf 1663131) (lf 1663131)) (lf 2056427)) (node (node (lf 125906229469349) (lf 95668786282536) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 1130537657895387172) (lf 17114341567) (lf 17114341567)) (node (lf 133056612319460) (lf 8560226080294565445652) (lf 133056612319460) (lf 133056612319460)) (lf 3391773))) (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (node (lf 7315234829) (lf 138550679928886) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 140754334449752) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 8560118003799113007142) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961448981879698046982) (lf 98967589650476) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322573477) (lf 738675560435449868) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 7969822176946659196936) (lf 1761367) (lf 1761367)) (node (lf 1153054011731804368) (lf 9076861048134287851600) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1261056277933637640) (lf 6641602571436743295004) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1548467) (lf 1044920335634071572) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 7674584203072756809742) (lf 16980353229) (lf 16980353229)) (lf 9445881521099734106334)) (node (node (lf 10847144912192706764806) (lf 9371846801737359360040) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5167980613) (lf 1130533259983028262) (lf 5167980613) (lf 5167980613)) (node (lf 16443613413) (lf 8560027923010472411158) (lf 16443613413) (lf 16443613413)) (lf 3260711))) (node (node (node (lf 4899020805) (lf 3391869) (lf 4899020805) (lf 4899020805)) (node (lf 7449468967) (lf 139651399532616) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898132620) (lf 1099009161364930670) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 9076861025044543668262) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7748434236364146507923) (lf 131953073193006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 1071941932861472780) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 8707836055084459556872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461493) (lf 1153052362060709992) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14832345237) (lf 9372026939125384740892) (lf 14832345237) (lf 14832345237)) (node (lf 4362575917) (lf 1130511268676403222) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 8781623034677966864398) (lf 2089183) (lf 2089183)) (lf 1157564759124345024)) (node (node (lf 2751782949) (lf 105564659515436) (lf 2751782949) (lf 2751782949)) (node (lf 1892487) (lf 1130531062167699512) (lf 1892487) (lf 1892487)) (node (lf 1908967) (lf 8707800033984021921814) (lf 1908967) (lf 1908967)) (lf 3506497)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 101716168335525) (lf 7527172397661583638574) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399305) (lf 1130537660042870852) (lf 14027399305) (lf 14027399305)) (node (lf 128108474212521) (lf 1153012775078117412) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1155085) (lf 1277980) (lf 1155085) (lf 1155085)) (node (lf 7583834159) (lf 1130493675550572552) (lf 7583834159) (lf 7583834159)) (node (lf 1513271053890756684) (lf 8781289765007005958152) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16040911023) (lf 1153051259327840312) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838921751) (lf 131954281152576) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 972862741193359374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 7674584201973245181964) (lf 1827037) (lf 1827037)) (lf 135805189939383)) (node (node (lf 123158188507292) (lf 6641602578033813061672) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592311) (lf 882795697320525860) (lf 4362592311) (lf 4362592311)) (node (lf 9445746397716005191888) (lf 7969822183543728963604) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3228003) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 8855355988668131672116) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 1130538760359821392) (lf 1679563) (lf 1679563)) (node (lf 68726792478797) (lf 1153035864822644772) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918820095354028164) (lf 94569274638376) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16308920467) (lf 1130534357481406472) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 7969732104954111623176) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107217) (lf 1153052359644790852) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026205551422750854) (lf 1835104) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703145) (lf 738675560972320788) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321741) (lf 8560262104693537964044) (lf 6510321741) (lf 6510321741)) (lf 14020088513050138345532)) (node (node (lf 125905692565637) (lf 8855247895680004816936) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819226783) (lf 140754334023716) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 1153035863748902932) (lf 7047258181) (lf 7047258181)) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 8855401031261475225664) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 1130534363923857512) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 8560172046994641551398) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96217938911367) (lf 112161729380396) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 828747552983023628) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 7674728314962298044424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 1153055658985029712) (lf 16577896691) (lf 16577896691))) (node (node (lf 253979) (lf 8855211860285916020764) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 1071941933398343700) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 7969741115451901263886) (lf 6510338135) (lf 6510338135)) (lf 9408965512754617893054)) (node (node (lf 127005338443943) (lf 139649252048936) (lf 127005338443943) (lf 127005338443943)) (node (lf 125358017413317) (lf 1130537658029604902) (lf 125358017413317) (lf 125358017413317)) (node (lf 16443547813) (lf 7674674279463350894614) (lf 16443547813) (lf 16443547813)) (lf 3211569))) (node (node (node (lf 110512261111941) (lf 3539325) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403384971431) (lf 138552156323916) (lf 131403384971431) (lf 131403384971431)) (node (lf 1958097) (lf 140753461534830) (lf 1958097) (lf 1958097)) (node (lf 1957999) (lf 7674728341350577111096) (lf 1957999) (lf 1957999))) (node (node (lf 3557007381) (lf 100067638165556) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407855638) (lf 1107970729880502284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 1153049057083326472) (lf 6510288983) (lf 6510288983)) (node (lf 134706416615604) (lf 1153055660864077932) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1302559) (lf 94568603549726) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 1044920335768289302) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 1153052356020912142) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1157563658807279808)) (node (node (lf 3825541159) (lf 9371846803936382615596) (lf 3825541159) (lf 3825541159)) (node (lf 57729796874309) (lf 1130534360702631992) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 8781623039076013375510) (lf 16040911015) (lf 16040911015)) (lf 3195205)))) (node (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 7896125293534955274286) (lf 128105521160359) (lf 128105521160359)) (node (lf 119311039013061) (lf 140754334285892) (lf 119311039013061) (lf 119311039013061)) (node (lf 8855486620552901755048) (lf 8707691955289546227748) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887797112474035109892) (lf 94568603549726) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7583834153) (lf 1130504670667014152) (lf 7583834153) (lf 7583834153)) (node (lf 15101206733) (lf 7969660047360073564168) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946281) (lf 8707800059272789360708) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488019) (lf 112163608428616) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 1062934733740933134) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 7674674273965792755724) (lf 1810587) (lf 1810587)) (lf 1112522164304265398)) (node (node (lf 10773132750418941878276) (lf 8855211866882985787432) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4228309023) (lf 972867689868099620) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 7674728321559367811092) (lf 876647) (lf 876647)) (lf 3244301))) (node (node (node (lf 13221601413) (lf 3228009) (lf 13221601413) (lf 13221601413)) (node (lf 11745452171) (lf 9298239976024551850036) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 1130531064315183192) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 1153040262869221412) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828892453707908) (lf 105564391079976) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64325255864357) (lf 1130538755527983112) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973368901) (lf 6789149491433807593480) (lf 5973368901) (lf 5973368901)) (node (lf 141303419347177) (lf 9002983999846767853648) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825393673) (lf 139654083887216) (lf 3825393673) (lf 3825393673)) (node (lf 105565532897448) (lf 828747553519894548) (lf 105565532897448) (lf 105565532897448)) (node (lf 1024093) (lf 1153049057351761932) (lf 1024093) (lf 1024093)) (lf 9445872513900345131196)) (node (node (lf 1026919682362613892) (lf 100066832859176) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1441187619047702584) (lf 1130511269750145062) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 8707908119275567382548) (lf 7315693605) (lf 7315693605)) (lf 3178789))) (node (node (node (lf 10134610055) (lf 3228023) (lf 10134610055) (lf 10134610055)) (node (lf 846771849111306380) (lf 8855355999663247949896) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 140754334580840) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091565) (lf 8707800042780114944038) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 783713206178758790) (lf 138550008840236) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 936833944040112140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384919) (lf 9002893888271801679880) (lf 14564384919) (lf 14564384919)) (node (lf 16577880243) (lf 1153049062452035672) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 98966515908636) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 140747891441684) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 7969822180245194080270) (lf 6376054815) (lf 6376054815)) (lf 141304358904033)) (node (node (lf 127005875364007) (lf 8855220876281263800364) (lf 127005875364007) (lf 127005875364007)) (node (lf 125358017388676) (lf 140754334040102) (lf 125358017388676) (lf 125358017388676)) (node (lf 7449944167) (lf 9076626829067826954262) (lf 7449944167) (lf 7449944167)) (lf 3359031))) (node (node (node (lf 900812293645844612) (lf 3441023) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384938639) (lf 9372081028500401651824) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663119) (lf 140754334695542) (lf 1663119) (lf 1663119)) (node (lf 13503521126143666995246) (lf 1153029269094957112) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516339626131) (lf 1474612) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669491) (lf 698140415144149006) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288969) (lf 1153052355618258952) (lf 6510288969) (lf 6510288969)) (lf 69826975260759)) (node (node (lf 10551960982613777367054) (lf 7379517371482252951582) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8389107741) (lf 1071941933532561430) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401323098192) (lf 7674521155976508391444) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3219847)) (node (node (lf 57728185999399) (lf 8855401020266358947884) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 140754334187576) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 8707908120375079010326) (lf 1908841) (lf 1908841)) (lf 3539273)))) (node (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 131953073193006) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502109321) (lf 1130531063778312272) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925227) (lf 8560172045895129923620) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049483) (lf 105563719991326) (lf 95118293049483) (lf 95118293049483)) (node (lf 1369155863667114024) (lf 1130517864806744072) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 16175079633) (lf 6789077433839769534472) (lf 16175079633) (lf 16175079633)) (node (lf 7584211049) (lf 8707836088069808390212) (lf 7584211049) (lf 7584211049))) (node (node (lf 118208171532423) (lf 139651399532616) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655849) (lf 1098963530759962638) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 7674728317161321299980) (lf 1728715) (lf 1728715)) (lf 1040507)) (node (node (lf 99517413531813) (lf 6715398561528040243240) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 1062939682415673380) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 8781532965983954173972) (lf 1990885) (lf 1990885)) (lf 3277079))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020251173) (lf 7896107283534492270646) (lf 3020251173) (lf 3020251173)) (node (lf 42336231399437) (lf 1130534362850115672) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630956) (lf 9076861023945032040484) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1215988393071165446) (lf 1376296) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 101716973740197) (lf 698139315498287116) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852302357) (lf 8560036922513145774088) (lf 7852302357) (lf 7852302357)) (node (lf 9445818464107210014928) (lf 8781695128555888640080) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5972860937) (lf 6641584557038233780252) (lf 5972860937) (lf 5972860937)) (node (lf 1007677) (lf 936833944576983060) (lf 1007677) (lf 1007677)) (node (lf 8389369885) (lf 7674512145478718750734) (lf 8389369885) (lf 8389369885)) (lf 2089087)) (node (node (lf 30239724199943) (lf 7527172394363048755240) (lf 30239724199943) (lf 30239724199943)) (node (lf 17248559293) (lf 1130522264866586662) (lf 17248559293) (lf 17248559293)) (node (lf 15906709733) (lf 6125057705276382412822) (lf 15906709733) (lf 15906709733)) (lf 3326245))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 131954818023496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1130537662727225452) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 8781623047872106397734) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161191059) (lf 105564793733166) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 1044920335097200652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164759) (lf 8707800026287440527368) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329415221) (lf 1153052360986968152) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10478164980977407000588) (lf 8855355975473992138780) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056363) (lf 747682760361295894) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 8707800029585975410702) (lf 17114603743) (lf 17114603743)) (lf 141304224686273)) (node (node (lf 1035923583082487942) (lf 8855247897879028072492) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15503909065) (lf 1130517868027969592) (lf 15503909065) (lf 15503909065)) (node (lf 7449927719) (lf 8560172038198548529174) (lf 7449927719) (lf 7449927719)) (lf 3391803))) (node (node (node (lf 1006739467) (lf 94568469331996) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 1130480481410842632) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071978771065159822) (lf 7969624018563054534664) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507192058031) (lf 9002947957855609290808) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 98966516703378) (lf 112162400469046) (lf 98966516703378) (lf 98966516703378)) (node (lf 135802102669463) (lf 747682759824424974) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564376776) (lf 7231790286609372577804) (lf 14564376776) (lf 14564376776)) (lf 69826975031351)) (node (node (lf 12819095695) (lf 8855355976573503766558) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 1107970730551590934) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474265) (lf 7674584206371291693076) (lf 141302345474265) (lf 141302345474265)) (lf 3416479)) (node (node (lf 7046766629) (lf 138550008840236) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745161) (lf 1130522266879852612) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282128667113555558440) (lf 1153052356557783062) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p39037 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13546e18e2d008a42743c8878f0fc2207442887c92142381c2f082eb038d42862f3841107d2135471684d71b8604dc708821703be186c13186950d0a38a431085dd0ced426e01d909aa13f17a47d0509d80d6005c00f8e1b0b86426e20e83d4a13309940e250979f42425609c8dc2a127050c708509182ca00cc7df508f838a418e83187caa11b0024845c01101f942262c58502a10f04fc6bf508580be04dc6e1508380120044840c2cf020141fe004801120ed41f62c58e2ea0f7169434950798b5617fa83bc16501f9165e2cb907584ce0712839c66520e31694374506f8286388a7ecc4091fb141b623e8e28a0d7140c1ec84fca0d317347ed5067806605947ff506585d640fa831c7e1107a17ea830c01d0032343a160c033002602141608362a0bf05f4812505d903a1e3a82dc05100ed41662f8831380aa0fa2188c311069e0c4a82bc02b202941562e08618a0a71ba4154866ca0a31504281504f805e015403b504d82560034039504b84ca071405e90498f8a411e42c879ca08b135c1f45043801a002409250418012049a81fc5db009a071a81ec22105bf10a403c42db85be0d1c16d503b80c23cd23a3c5670d021d1a7a4c3b11e9140e620c85c30c2540de1b5836506ce278a096c02b00e2003c0584129825a00440945035806a06c2379c32514511bb606d80fa8cdb1bcc2cf86ec8cd319b42ce8668a06717440dc503186120bfc112502f810602b2816c5cd0dd540ae08b80e105ba0cca814c3ab075e078a813c3a90615409606d8126a047166c2ce8692a0431f8441e501f8b923c8280ec0210492066280dc0db02014066311866aa02f020c06b5015810602c2809c0db2023020c00a500f8e461c843b447198d9e1bba38ac7150b461c62806c5f303c5402e1d18f4ca01315041eb47d990be1f62803c5eb0e8a1c4a802c59f07ad400e2e883d6a00309641308233015d3ffe04180ae9ffb05640a980ae85830b0407d4ffb846600527fcc2e5038d214e42788529fef0a941b14ff586960d7412b4ff3807603f27f8c5ef0b4d3fbe3f487889fdb013c7e047b980d61ee47f5c8630f153fa641b87d190b21f427f3c5fd1fcb07147f1c7e91065200e40e88029fc321843e64fdf846209e27eecbf1056a2d4a405c85f10153f6e20f8fd980620f527ebc5a70e4a1b542944fd5883a184a433c5e30c291dfe433877f104215c27e9c5170a4e118a7e8c05100e51cae38e872a9f931c947e44fcf85860d8a7e6c5af07de0f227e5c7970f753f2636885289f8f0ad42d88fc5804a066a7e1c5af07e617fa7e0c2310112035a7dfc0db01f902de2b583b30e9902ce059800b016d3ef639185630e1a1d2a7ddc14f072e042c0b94fb986ea18ec3974fb7904a209c3f3473b8e460e9c2af875b0e9617ac1be85430e763ed631181049f67157c391875b1f630e9c3a64faf8a8e1cea082c7210e721cec36785c70b4d03fe07f800d020901ee01785cf059a086c0db407980f6002403c477780760f423bac0070eee1dd2226c087089a02c27d6c5730e863eae3d5881e9f53208c3d0c85f0f413e562c484d71f293e9e1d8874e9f4b170c1e74fa38b8a084c30b4fa185f6085c0f04f9f8d3e175c3004f9d8b6206627cdc4d507d13e66044826d01ad165638085950bfd3e5e0c9854503153e5620585009f270ab41b14f91881a3e3e2f383e89f1b0a941864f8982f23e2406b4f8b807604027c4c013024d3e1e2c581929ecb054c7b24f8581b604aa3a7c7230e9d1f6e42787da9f0700f400a4f818b363dfe1eb849507a93df62e4845b079d3dee2e4845b07ad3dce7b985fe9ef308c412b484990c221227bbc4dd0a513dd658e8b1b0a513dce7b688349ee3174401e83d28fe720743f94f6f82f2049400980d69edb218c3dc4f6b8d9e1c5a7b4c4d708160fa27b3c0dd06c51efe01c82d302011df63be87be811b05640464f658a520d340b64f638a8210bc24b84629ebf068400a4f5188e23d7a3d7cf510f5d3d86337827e8f0f1ebc3c3881f0ae53d7e237827e9ebb1c8c0f185ef0be61d3a7adc5f303c13d6607081249eaf036c0924f558d223d4e06a827e9ea321cc40f4f4f81aa3d36118827e9e973cb42b94f498e46159c348874c9e8f17d40f14f458a8212842314f4386f60f0a7a0c7f10f2f21643cb484390b2210a79fc6cf0dd13cf62a084629e77150c1c18f398e421cea79bc8630fdd3cd62fa81e09e6700042da86411e630f2442188590fe1203e439880e9e5f1e9c4104f2d9df6208240ac82710291e063c088129e571fcc40e87bc9e53151c2344f2786f63c5a3a4c7230e913c9600085af079217fc791c7ef10c620d2790c6230cc93c7e118827a9e3b17943094f1b8462197c0d182588c3b166c389461b8c36166c30e4f198aee21b24bbc39f12ed3c5e118825c9e2b10cc2944f138e420e1c330873c9e071c747814f059e0a0eda788c7e50f4f21a43d34f0f833e0dfc12b47d590d21f52786c4ad099d3c2e1528f0984620dfc1b14f07829a14fc0b04f059df61f92781c53f0e593c062e683d490571edc3f4c8610f811e163c287e88ee71dcc41585989dff0ec41d187669dfb036c00a4efb90d2219a3f1c7e31df321cc3d7487190f21ed641387b48f5721cc438478386fe09622bbc7830f5515d646a8093124914162bb85050ae93bde315835d0a51) (ReplayFast.packedGroup 6 0x426e2ed90fea10b021c29450838b5e175c83ec69f0bf941462f990b8a08b093c1b15021a0fa41aa712c6230e62198a42bd0210f2121363488fa6905b1a942fe4307860e0fac842882d195a01547128221221a35fc2f39050905b21340f88e25060e0fac4168dc300be411471183f51c36170c841482d905a213417588571c591386270909aa1531f2c2cc87e11061214602f9044905b0c1c71288510b86386c1fa8e2307d620b41f284fe905b0c1c71288510b86386c1fa8e230b7e389c2e08e2b0b52213402385e707d62e545c983e91f3615842688e2d0bc21b340e387c310c620b42cc90bd0c4214a423a8e2890a30c1c1f588511c460fd470d9083a152421a837c47b0a512146426804720de38b42f081c70f86218c416830707d638942f38613210a214402f8dc3026235fc84187ef1c56386c36685b922352146426804720de38b42f081c70f961f84428830707d638942f386130d2a2e545c983e90ac2134485e852908ee11d46a38e2904ca4402837c30707d638942f390cf1b86215e42b906ea19f017c27283e890af0c1c1f584d509fd213670390851c4a179c18383eb042e4154715806103c20bf471686cd05c2077c13183e9098e186c30c86950d0a16fc7148e270bba188433b884d10b2215c38050ad84ce42ea842ce11210a01548568e230282443c0168d7ea15b38948428055208a370c18383eb21da3842854c03b07a942167088cad210a433c7038e11195a38942f3830707d60fa426390a921b238ac8568e2d1f36388c1fa8e1b0446431a856c1f5008e178485650d9860e0fac71285e7219e170411186189f5b15447d650cf860e0fac7128061219e436410c90ef221a43e2877ce25060e0fac708904521dd447e12388d4a19f32b47128061219e3842880d1010ced44761da818aa2371664880ce2f0d621adc880484190c6210288cc42f0a51445e4308798a22b21644265113848e16d422390cca0a30c1c1f58e2520a21862888cfe10535443e18383eb00e544360168076a21719dc884c7cb0fc22142883c179024d440e13281c50f8a21643ce80c100fe440a882d0f31afd440e86d8d0ea13b00c403947dd90e61f741a143079c4a0c1c02d8d4700aa32b402f8dc300c2381c020906f0822179c0f88265213a1e3c40e87c921fe07042f085df05c238b471484d50e2a1c5c340859f0c2542862f390a09fb73f6c70d51019c52188471350ff83e2426287ec55d0b1d43ee3678710a0a3170c2e090511c3543ae0f28078a1d316fc31186ab0ccd0c1e7128307195a105487484151c2243ec8228e2321d601ca87dcdc31c221054876d0ed00e543e671190f79c3643d625d8d7ea1df43bc6e150f3805a01ca878d049018142b67fc86cd0e0242b43e550ef80ee43b601681331afd43ae01681411afd439e09a90e6a1d3088403c50e79afe43960168070a1c71854870c5a7047219ec13f50df805601c286ec1c5053a3f867f087c0a1b700ac03950d98bd2086421090c4a1af0b8c0e350b1806e42c286ac32f0315434e17f8336a1a310bc23f50a985ca0b8c8548e2ca19f04dc0a18dc3208a388a866c6210c81432e16780fea193059405750bf82ca062a822c5e7208942f62c08502a08b104482250b5880e0f52859c5bf006e101c858c45f07a5114622e84510a5142862e190bca137136c29450978ac214a2828c4bf1c5515e62bc85009f3717942088f9a9f43059401980ae8b2f072c38a43079c4a165c183909b060e07942d485e90c2a18641038e111f42370c8288e1b0b6a42847135051883a41ba183c591060e16a482890971c46179c8599092a1571b4c1b143079c0e011c85f430386060c1c1b150978bce104485a50518b52164471385b51c36431c8288e232156011c84b8e06a15742c43c7881d0f92425c8558e06a12f085c8495051880e0f547d28037085e414423345979c4a425c2cb50c3880e185a856c7e110b9425e84b90ad0bd2426a856c5bf03ca42b242ac86110a9425e84d90c31c46179c0a19096a18f179c20390c58b861862861c5e71c4e079420883e90c36415426a8e2b1c5a1b3486181df2135430e34a82630d0a38a431085dd0cee212c860c863105a166284dc1f11c0d41be09c8e228fdf170c84d45979c4a1fbc2f385971c5a41bc70890b31c0e011c2f090bfa1621e3c40e87c9215542ee714847d1a8d42ce2df90b2a16f011c7fcc5e11ff11c6631186668b2f42dc71185e70b7e42ec703804721621e443c787e1103a21443e481431c221c6470d84070c261a543558e290bbe165c1338676a17b101c30950bb8bce41bc708821721730bf40f0506fa0de42de2f384110b7e42d68508612a167085c856d0a10c29429e8388662a14b1b3c39886e8a1431adc71747ef9c4a389c8508e23214e381c02390a51c2242c43c7881d0f921e2c43187ef215a42d402385e707d242cc2729094a16b101c70d801f079212e425d8719088e38ac6bf8e2d1a1e0b3c17580332036370a859ce2d0bc242ae0e290ab04ce38a2858c06b002e007c70d8407215f170c1ea50ad808e1e3c40e87c9038e07042ef90ab1c511c6625c84bb0e3238ac1678d7ea15711f41328d46a15313946e150a79c4e428471185e7214e425e84b8e10a14f389c852d0a120dd428e3d387b09fd73fac3f74719897238ac2e08718a143179c20883e909ae)) (q (ReplayFast.packedGroup 6 0x17b41f44f99809609940e29049018938ee35486a11c753e262c585009edf16fc3094f6988863f327adc5ad0c053d1e2e483d29c731aa43538e389e27030482481c49e0708240f78e0a9def17bc0ef4e2d8bea0fa2715c0db205538a6025904a90e7015c8264869806644b2431c5db214920b62d5882c90c3176c7f2485b8bb6425242cc00d2009213e01e90029063015c7b7482f80ae3e22413c7271ded209602e9100903b010c84d48198d36444a40bc04721fd1c7638e8fb88e771cec7d947eb8b863f520b0c14d02c105d60a7817482c705340b1415d829a05720afc14d02bd05ce0a7817282e3053c0b847418e3e1d02396c71d0e591cbe38e872e8e871c7c3a147ad8fd61eb23d1c7eb0f451f8641388248fa71f843e947918fc21e423bdc81d0ef51de64348778868721a41a147fb90d21fea286c8730a191f5e43987d68fff213c42d47f990b21ffa3cac8630f291dc643087708b3320c42cc47df905e1662286c8170a191de640c850c885b1fe421643438fbe0d0a003c779000d1dc63b880068ef71dec0034e238e62171c8394e1b8b4a1992708c5b720391d1e39187469c0f1c847d74dc384063f1a6bfc7231f61351e02f8f689a1f17a47d14b9580b23e62073c15701cd1b6e39286da8e971c8c3a5474d8e461d320b6c15302d918ae393862a8e731c8439c47378e421cda39ac7210e6906060aa81808e7b1c8439e4b9386ee3c0a426c05d1eb520f62b3884c8f8317c4867479d80ba427a271c3ad1f7902de39180b6860f01847a342618a8e3c4a0b3c45707a504561ab83510619031e0bd8115018e3f8c70881670826388c0a08d7f00a20f642048e1b20be036c0168015086e2e4c5ca84b920d9059e0bd81151fc638442fa805117262e541f484d709ba138c71181411afe00b406d8015086e14a40b38fbe818f381c18381f3060e05ec06384091c36104c7118e070bb6045425d8fc31afe20cc06d88610f820c1c2ed817b022a01441ec8261024e071c0bc804b1a8d031e703817b018e384487583070bb605ec08a8051107a388c7ed84d707d241342f682e10f3a38a241ec83d2176386c25d8dc31afd20f60bd811500a2351c41e8e1b09764412063ce0702f604540288d0f20b20fa471685ed1c52031c6a38073001a441a41ec04b1c560c1c2ed8265107a423a687c11509ae388c0bd805100e600c401690f68f3b099c34f90630385031e18381f702f60454028804b04d63fe43e288590f3a01cc006802b024e343c0b780c69f0f164c33b4e2b82f60c1c2d685af1c563e1c70d506d9f7e38ac0b3900c9fc7085485c4f6b89ca17c417f8f6a9b87045406d817b005a41b23cfc5db1fc6071a130c17b0812386c2098e2307b20b840bd811500a204ac06d90f4822b05ec6e1811500a61e7c70881331afe098487950818566056c07f42618f3e38446e1813b1c46104c0bd425b84b60d2413050218a2611fa7c3c5cd1fb1389e34286c2907b05ec18386a51c4e17247ec479f82f61e7c7118115042a1f2e20980788f3f05ec08a821500a6439c6e141159b86381c81081151c4604d46bf8307009a07cc08a8e230bb63e1c6a38265038a1f2c3f0883d0f3e05ec18384091f86386a7c3c17b005a015418385db00e60fac2048e1b0b5e3e1a836c4b921013e1e852906c9c5f1a5c2fc479f860e07cc0bd804d00aa176c881411582f6013402a8307082644a471682eb03e640fc3e587c70fc2213c41e879f226a38bc88280d9022a05bc1e08f86a26b0c1c0f9817b08263f6c02a85db098e0fa42f68e2922671a7c2fd5021a042388c6e1813b1c2144c6018840900ed095612a8362a25f1a14363512d82ca03ec00980aca14b07cc852512b842a01e2894c41309aa4162893c6230cc544960b78192a24707940385081a10238aa063c07f018d42c62e490b09e170ea4785510181b64402890c2b30201446e029821520a1443e3f087ca905b0824416481383ee204a880c309025543e60168fd0a1df10cc23350ed85ea0d8a7edc17b060e16a42d78fda9fcb07cc7cf82671fc943662178466a17705ec01890ad809e01ca3c7c5eb0f1d4296133869f1fcd107e018841f20b542560fb8ff91fc73f8c2ff4f5b86123d6a849c2fd066d20264348808a10f17cc17e8f6aa01b3f242948cad81c612d242fc26b0389204e2ed90d68f330e0c1b1478f8e8a1c42164c05d06124032160c5c7214905ee6568307041643b41ff885f098e204c0bd90d90582381c2ed81391b86017c2728e2d0f1e04fc6bf82c905c23d5c0b781791a8e412c2cac00300d50b262ed81c70f961f8441e885d0b290b0685c909482f7204c65690ed10be0c1c1ff820b0bee2e545c9822700c204e46e184e505f638b47a385d904c604fc6bf80db1eae05bc0bd81791a8e010c3cc806b002e418400a816505820b243764799860e1e443c487e110c220f43cc8fc3017a386c03e803b0029217e1838cad21da0ffc105881310be436409c8dc32172381c2ed90870f961f8441e813f1afe036c7e185ff1c3616b471582cf1f15421e18385db0416071484d90ac90bf204c1838cad21da17dc11380610272370c17d8f85210d206e06680148f1f0c1c10587910f1e1f8440e883d0f923e7c84d90ba902732b484990ec8997132c286881310be206a876d0211c45436602380451c0e370c85cc2fb2075) (q (ReplayFast.packedGroup 6 0x38fc7728e670b62090c82d87b70f761fa43e88fb11ad611c476386a923120a6a7e2c5890a013c8e1e48f230bf921ce025919e804f38a48c38e6703de21cc7728429004e177c774805510a211f46fd8d6b009a0b8c13281c10f8a411c06090db22ed009e7e28026a0b7008412181989f8b38a47e28e3f0b7616f48d94fc590e63b948c38e6703de0c5c714821f20b637ec18882e3136d009e4398ee5230e399c0f78317236237ec18882e321ae1f0c7b680271c7e087c4db402790e63b948c38e6703de38a40138eab20d21fbc7768dbb05723f12013d1871cce07bc0148027033606646dd82b3048646d68828d38a36321cc77288511c51009e01382b50335416e214802f043e416a86bc04d21ad21ce8c38e6703de38a42ed8413232a46d42fd88330fd23ec48d88d6b009a11f46fd8ee909ae099c0e182e110e546d671485af0b5a46ce75590691dd946c62ed8fb1235707148c48d6aa33f01fc78951879c52104c8cf82111c7e461c15a8dbb2323014c8795187a30e3b94104919100a601ca8cfd19f00a644346dd91ab05720ad47768e3f005e46be2e781b6a357014c8c38ee5041201dc8c8c031005e3aac8c88e3ea30f467c0298e2918c631842148219230e17a48868e3f20aa36ec0fd8eed057626c28cfce292356467c7728429043217a482a519f9c5246ac8348eab0566014c1049191233e38fa8c8c5af0052066c7b69195106a180c2fd83ef0bae46428d5c053062e46ac16d90f3235b104c71451ab80a6467e017821100e13fa614d8fe90c0546761bf8f16a30f087c0178053235146162e281b4a0273db441a85fc9c533b6c7148031005a3aac25d8dba9c5338a476d91851ad6404c0f2913aa0270144039805107d6102420a840f1d563b9476386a90c0620d479b84bb1ed236ec8098d38a30b38a40288edb01723f441f58409082a103c7558ee51d8e16bc8c386a91cce3f8c74682090c0620d47b684bb1b76036c038821123094656354869f23234654763517780fe34e2714ce291a7200ac02a91771dca1054039517780aa45dc7148d39005646447338073230f0fac8c3519180aa37ec7148d3900563b6c8d58070a317115c76351779c5234e4015804f00e238a469c8dfb1db607948c88e3f233a467c733821504323b941f58083009e00ac204918b1d5646342eb8ee922fa09dc8bb519f87d6464471f81e5081210547558ee52316176c8c6519d9c5234e402790daa0b3178c82c518984ce46228c8c21b232138a66fd8edb1c5235ac8ce919ea34700bc039519f809e467a8d0c02f04b546767148d6b009e023c8ce8409082a103c7558ee51d8e11943548443124622ec36181f31dee399a8cecedb03ca0fac6fd91ab1cce04ec746821b044238fc7728021048616c42ed8f9d1eda20d42fe840f0d523b1a714cdfb1db601fc8d091a302de467402a90e503ca38a473391ab842a4642714ce290bb61054772519da33a37ea8d4c5e90b8a469e0f081df036e3c2c0da51a3a34201fc6fd8049234546962e881b6a347023c2048415081e3aac7728ec708ca008c2218f6911461fb4084c1090ee146866fd8edb00aa467e039802d233b04d46dd519b86a209728ccc5d10369465e20a8078a30f10242079186a32b11bc77451938fde3aaa8c8c13b1d19463e0178070936b0c5c18882e31369463601485b10bfa20d479b8f6d0792066421d823d20ad462e2078ec70d3a462623e8ee8a30f3b1c75581f3222635aa8c2ce3f224300a4890819aa227176c889518387d610142058eab1d8e1a747d7518185f60c1c8bc903a88d7176c0fc81c488cb1194289846aa2ff1964361517b8bea45e48bd81e2a2fb09dc2f781e29def09dc77b517b802a045c06b5179839603540944fb99f723da28bbc01501ae0aac8bac3ab061d45ce25986d701cd45c615980fe8fe3110c7b487f10ff21aa4246516f877a0ce2042c24f0c4a02128b6c3a1078545ae2b887791041164e2c99158a2d317248b3c45f07ad45963548602a2c70a9416a51618be6077a8afc16505b5457638087ff1071456e11c85a6a24b0a7406183b52249432621784372191031681491568187031400280c2a2b309a433b51578ad206028aac629010b021411d51539ed2110c8a151518782453e2b681929e8316d403f8023048e02647a083c8a29b176c0f98f12a29715b40c751498bc616fc3558614a28f0154038514588823f328a1d01d091945062178460a27f0eb41b1513d8ada063222ec45d07ad44ee0288070a273150c39a51378b92198a89ac5ab0d4617e2409c04d102544b6276892c8f1f1b543c751138b5e1aa42fe88330fd23ec2882c16501fd440e367878ea2031b5425a50ff8a82118287dc6850d8943de2d685fe9ed3008c7b450f587420f0c1a3830aa1d71a5424650e78b5e218a867c5690756060285dc21900f1001e00380c0a14b00c484fc5c307a53c4e1328f12a137089403c50958bca1862847c03120e70154039506d88fe10bc04380aea0bf0a9c07350598d62184a826c5e521f5412e15580e69e073c0c70a81f31c0941262c883c8800f411c003502b885e118a80ec7f90fe1180e30185910c01401635489c0a00720cc2fc4fe580aa3e3a7edc2af01cd3f562b581809f8f10cc0464fbd88860f227dccf231f5d3ece21b847e9f63012c13285db03893ebe2d785fc9f47) (ReplayFast.packedGroup 6 0x9c679820b002e007400c8e3f1a7217448f48ec70d5247ac8bdc40507a93bc60138cf31ad6010c8bd91c31de147ae8f58edaa38747d48f98d39006e470c8f68edb23fb10141e851eda3f2079434a91eba3da47aa8fdc5cd07ad470e8f98d3923ea079421d845723863b1a8f5c1e5004e33cc035801d028647ac71f51c3a3f21a542468803238547ce8fc869523e547e60b5802720fa33ca8f9c02719e600640f291f2a3ef16c482d51f583ca1a540138cf31d560fdc00f91f3a3da01aa8f8d06b08553bc60b58ee50d623bc28f7c243115d47b682e91c39076180a8bdc16b0d0a45ea8c1c7d1053545ee0b585ef00c2077a314c629047543c609b8e8ca0fb0ff4774c46f1d8d16762d2859d0ddd1fc62d885d70d3e404c82d47938032010c0354601827a3a32225c04720e905ae8e1816b20ba20ec2258ee90f263b942eb87f10c0113ee10790b882d713ec6fd844b02d634e477487931dca175c3f8802719e641f402080470086399c6b584711d8e1a747dc8eab22f23b6c0bc90f0a2f3135c2028e2ca1e3009c679813f028636ec74682fb1ead41f6225802719e605ac69c80190fe201aa27dc44b004e33cc0b58d3900321fc4022806b20ba20ec2258ee90f263b942eb87f123861802229c5d1007a0f52225c453089637ea229c16b1a721e4c772802719e60ff476383ff1db63ba46a385f508e2399c6b5804704d601fc87891aa88970fac3c98ee5004e33cc1fe8ec707fe3b6c1fb8eab18c631840988dbb0b121ddc27d844b08a6107a2c9c46d083f134c268852882d71e4c772802719e605ac1f583fd07ee3b1c7558037083d117621d83c882d71e4c772816b1c7e16c477485d70fe2164c22e905d107641f22c9c02719e601040228047008637ec7338d6b0f263b943f88ee902f2405c23886c30d3e22f448c83d922f1117622e87f1004e01ac679416b88ba1fc40138cf302d635ac021806b02d635ac77487931dca175c3f8878920ba212441d869f0b2617f20b5c035010605ac6dd845d1dd21e4c77284711d8e1a7402d85d70fe2009c67986c3117a24641ec813f1db6460c41d905d00d601140238dfb22f6399a8f5c20f1d1905ae0138cf3006a47ac6b5805b0106005406d8dfb008a11743f8806b0f1a1fe406f87931dca3ba46318c6108e241bc763816b0d3a123421d8ffea3d700d422e802719e6010c77487931dca175c3f8869f04d201ac3c6905d0fa220ec14d8faf0bfa08f475585ad20660b4c77651ab84d611aa22ec02719e6318c6308001002e000c00e801f003638fc7558dbb0ba247a422e8d6b1dd21e4c7728ec70d3a175c3f8802719e61b0c78988bd1232399c202820f235511762e8808300b63e0c06f845d20dd47a62018166a3cf059406d91e5859603ea8e1c7931dca1a7c77444198b8610640b351ad80763c020b3c03702cd1e4e0138cf30f2601140238dfb235a399a3c9c7932385476e121829a8f271e4c2388ec7004e33cc8c991db002e007400f8e3f1d56171485a5193804e33cc1fd83f123263b6a8edcee90f2611c476386a100b61fc40138cf300d61e2c3c4878d1e6e1fa43e887f923ca34e4041803323b6005406d8dfaa3cb479401c803b1c7e473c75551e5a3ca12328d4c2132351479621d84431d56170c83451db820e3ba43f890751cce1e4c2388ec70d42016c2f380830066476c0f181df002a084c155821702ca0c3c1a2835104b2123421d80b4a0df11dc83750758bbe41d28edc0331dd21e4c2388ec70d421fc4131829b047a21a60b2902e8f273ba40138cf31ad6010c13491b11d1a1e4c3f4911723b2399c2f48217018201f403f8d3900c240ec0ef82f904fe08c44348165006602b2434cd6b23623a340138cf31dd21e4c3f491d91cce1e748de4793a3623a348f0802719e6010c3f887890f261edc03588691a7201fc8e188691a720fac0138cf323b63aac1f883f51d8e3b6c8f1c5890a05476e8f085c30076477c1e98e3f0876090c04c486987d647840138cf3236636ec01991df1c7e21a475587ef1db60fec2e191da90d346cc6dd85bd03360664159823d10d147860138cf3002e007400d8e3f1b76477e10e85c523bb0b2c0db51db82ce3b1a8ecc5df102d474615b91d0a3af170430951b1804e33cc0a181372361475621d91d38b7a0f228e0c5df003247028e8c5bb0335473e2de8fbca39b0e840c551cb886218aa8e4c2a5061d471e01b90aea38b179c2039054a38746cc6dd51c184d646fe03591879fde07123f8c7f1230e3b940138cf303e2081c0fe8e671d1a38fc3ce8039237b10946fd51bb8846186a8dcc5e7236f104430c51b3804e33cc098813f236337ec4288edaa35b009c679879d10a246ae74681431db5467e0138cf3026e04c474682cb1b75461e013820b19e541a620383d29c5317d40ef47f1804e33cc3f881fd1c7d1fc60138cf31c523a343f881f11ccd38a6013820719e51fc60f2802719e6082c77285c50f3a06dc6fd82cb084b04c46dd40279c52009c02a841321b5107e22b83d0804f10940f280271d1a0854733841f1bf601341108ee50bb6086c71f8d390042090c7ce87b70fd242648d54429882601da212d1ad00f1107e69c8e2920d2107c755918707d610942148ec70fe23b928c4c7f90919461e69c906900f145de240844308ca2652834c0271d1a079410d8221042a)))) (q (q (ReplayFast.packedGroup 6 0x9fa937c64f0c86169a936c6e50dce169a935c5a30b361bba934c42f08c2499e2e691ad07aa4996053816c8a33147c28c84e6a4c705d43d7c7af0ae1498624c90d0a4bf0e941d9876c8e331abc38c525d87e20fbc677525b9d3633641fe8ea8a4b3072c13e52578b36168433586c2a4ab0e2439c44c5895a13b4262522b8a9648aa8dad05305a90a06348827d85020d4413e471d8a5e46d438e5253896a1b54188525183960c42927cfc90969492e3ab86838d06492a926c11504f5492e1d8874ca473150c91c52498be60772923c4b101cd49161be8f38a4871444273522780b2076a435d22710d54906338923f873e15643a1523d886e023291dc5cb0369479e07491e69a731d8439c8f390b8e34e433352398ec23ce283dc5a320f514ee29d872ea46f07340ea8334857b08fc15e523585f601747ab4e678dae399a7b0c0b91ec148ce2b38d7ea463172c0d9522f839609ea916c5cf0b961cf2915c3891e7148a629d871ca44f202c262522583aa409a911c6530c8e169a910c3950e8120561b886e10e59133e40a84cea43f067c15382d4a37b0e1c8de521d833e0b5290dc6710e85486615282d8a42f146423352158b920f52909c1d10615484628f8466a41f150c39c520d8fb21eca8dec5432379482e2f781dca41317ac08252078f561d0a406c7ad101946f63ae91bca40b095c901c5cb036d48063988258a3ff067c16b51f987c6169a8f3c6dd05b1478602c8014a3bf18cc3954efd8b3e3bf28dec6571e7146d643687e10add46ce02f8f56a3630e741cf8972a34f21c40ba519f8bd61c428cacfc90ddd464e0778160a3170b748bec35704b145c61a8825892cb18ec4b250c3874609fa85ac6ff0e81205640a8878a103173c0d9507d84ae3f9611a86629e0300ec7a34efd8b4a198a77bc03903613ba608386f5061d3b960e582789db716f482d4ec7882a3f92755c5c321853a3602b8efc8f331bbc37482a50f31399e06e82b09c7f01648be416b803a1ee48fb4027804e11f40b54dbb8bb616c46b5c6a90bf933ce2f186b10c290b462e8841702cd025e02c8ef6804f009c67982d11cce36ec04b81eb20fa00e471f40979dd2009c6798d6b00863b6c755801f00d61e243f482d11cce025c84c4dfb8566066a04bc0971dd2009c6798d6b00863b6c755801f00d61e2c7b68dbb05a2399c2c885db1dca45bc8cf8e3e9a73169437740979d1a37ec774802719e635ac0218edb1d56007c035878b0f2a36ec0ad81651a7201fc04b84431d8e11bc0b54dfb9dd2009c6798d6b00863b6c755801f00d61e2c7b68dbb1bf600e471f85bd22e2066a6fdc02719e636ec09b8fbf1bf53ba676d8eab02d6009c67983f11dd13bb608887749db736ec1688e67004e33cc6b5804300763bb469c907d1e023b6c3f78ee5210238fc00e90b500d60fac1fe918b0eed42d63c487e9103942066dd803b20fa3c0476d85d122f541f66dd82d11cce009c67981eb03ea07e471f8e8d23be3b92780ceed1a7236ec83e8ee508323b1c8c98f00a0fb009c67983ff1e033c047768d391b7600ec0138cf31ad6010c0358139028600746fd8e8d23ce38fa780c2d11cce009c6798d6b0f121fa485a881d1dc93bb685a8ee51b7600ec8ca8f011dda16b41688e67004e33cc0fc8d6b00fe0064021816b07aa0f442e8843b1c7e42043c5907d00d542060138cf300321e547b680972102066a8cac3eb05a2399c0138cf31ad642d477285db03f21e4c3c487e9102d42d66dd85c3007642d2778c035036936ee6dd91b31dca0b44733802719e607e400d8d6b008605ac7d887c920ba01ac098813f07fa37ec76d8ec70bda351a212c6b320710b460138cf305a23b948ca8e8d0f3a37ec21282d11dca4654746802719e645bc71f81fd1de145be01c91de9de30b4477291951d1a085c8f08ef1004e33cc6b5804322de1ef482e806b07d6186a8b7c16b1de20b4477291951d1a45bc77685bb23c2467e82d819b1a720acc882519585a246c477251218b7a44828b7c5c1042e219a878c213036d1b4e36982b08c03174401e91a685a346540138cf302d617bc1688dbb21e2318c30050f1804e33cc16891bc98c7017417d81e085a347e48ca802719e6082c6b5816b0bde010c6318c6121e2017406d81df03c209d4137830106c60b4471f801d0b6247fc035878b1eda44840cd8eab05663e2a168c03905a206c41c286eca1e347e48ca802719e635ac0218dfb21e245bc8cf8017003a007c71f91a51d55467e0138cf31ad6010c8fc8dfb21e245bc105806b0f163db48cf8e3f23ee46d28cfd1f9004e33cc6b58043232a37ec878916f02d617bc01c81b101fe04041c2801103be059478b516f9dda16b40138cf304160acc900878b1eda467c0cd916ea33f009c8cf8cf2a403009c679806b233f00748b7d19f1c7d43c66fd802719e645bc16790f0a2df35ac8ca91f31c7e47fc8b78100a3ff009c679820b006600ec69c8eab23ee0fdc3de91f5a0ba1e4a8f9c0390b9e0b4c0db516fa32a05ac2f78c6318c2004406e81df03c209d4137830f06c60b3c8b7519582d611bc8fc802719e635ac021820b232a3aac00f806b20ba20ec8b28ec6a3db24641ec892a8997153c25684caa32b009c6798d6b008646528f5c4051231470e01b83d0a32b47e40138cf30416470c035905d1076465430151c3a3f2) (ReplayFast.packedGroup 6 0x4a4456f8abf084e17a482a8847897e2baa0cec5b50c42054c4a58641107e211c424877d0cee06742ea85dd01ea078459b82fd16a93cce55692b5005a07fc0fd8b4f189a2fb43ce8b77207a04d461e484586ba02ec1319289069609744228f32a56b2ab40178ba29e67005c799869b256a29f4018802f15a64a1c56385b50536066495bcf6d0f9d4ad634d824705361f3c4208f6d10323844941d283007a00c45465283953200bc5c74f338a4e145c5738aad048e00c423492a9181121161ae8353017609ec13f82632512005c7999287108a16dc0cc87bb0fa20a6c34d86a725713cce1ae8353017609ec13f92890696097429381570a2e05647c18469007205640ab8f8304c6005c0aa8f33256a1a6c94192b7048e0a6c3e7884110322cec098813d257b2d945ec92bb85f6410a941c69b00d61e343e8829b048e4a0a95ac26315ce30241238447132a084c62686a507ee3fa2799c15902ae3e0c95a804502b2055c7c1815525763ccc09380451e6613ec95e84d7027a050c5a14f338d3618845618f3316c94af634d8621159e2f64799c247088e3cca95dc045169e2ddc09e84fb17d94ad600292b7256a30241f892b988e2309295bcad307e211c456b52b58d36091c14d87cf0f2a02644eac471252121169438ac717461a6c14d87cf108220645c7877b80761b2e597844b82ae055409e813117162d6c14cc2fb024902ee944834b06ba0974422928701761a6c14c86cb151a1dec2258fe1170d112e42282990d961dec2258a8d06960d7412e928901764a1c45785f503c6275410b92a117154ace2a99262a543050c09b8b9710a22d6a4eac017151a08b45cd82fb16b601144ea806b07ee04c45c7803b165d27562d5869b0c421e2c3c688410fa21904958844515f611c4063477b951a0794947820b03be17a45cd46cb8532211436581e5251e07f40ff81df0bd22a92365c44b05320d2c1ae825d2512211405d869b250e05640aa8e110f761f4495886cb01ae2a02365c44b06960d7412e9289108a02ec31092870d3616dc70887bb1086190422287d1256220643de815902aa0a6c14f82670d964acc9439289002e0d2c1ae825d02a600ec4ea8b3f0bea077c950894f01221dec1f584070fe230723bdc153129e27ac07580650ef54a8659f86c3042e2c9e09e8bdc93ab05640aa80d7076a054c0aa81910b1a2c9a365c15902aa035c57f444b85320d2c1ae825d2512211405d92870a2e14742938523104e005c5638a7d0b6e07f40cc87b70fd22754365844b15951b2e310869b158e16dc00b81fd03323db441a87b706960d649508adf0bd2085c56792b50ee61b2c2d385c10c1a2bac16b82b713bd4ad62ee8aef1f364a2a950c5d70bfa0fdc1ff8ad315b600ec8bc929d957e4a660988ac293ab0d2c1ae825d02b2055494e898c85330d2c1ae825d2512211405d928713aa2b1c14c81e503fe079c56f928115950a662db869b002e054c0aa81990f761f4494c8abd04d2447414c49d58a2e149c944803108d20d2c1ae825d108a02ec34d928702b2055495089d51c221eec42187d110324ac4959c0d7160d4ac6134829a93ab00c40ac8155171e111c4ea826901ae2bea950c03125424aa45c752a183ca00c40ff81e7119e111c6009281176902ee94385270a2e2b9c5d180bb25622ab401884691812111c4ca81ff03ce4a82958c0bb255f07f445752a3888e265205dc5b715ce149c28b81e51c221eec3de87970fe602ec018803b155a2d3c9518467184a4ab622288cea547055c0a98155027a04fc0988bed187a2ddc2c48125065a063a05dcae7002e149c0a9851702aa11a4604844713aa252c4b583c901762ab401680f1169d02ee293851d0a2e148c1f88099184a02ec2388f74908b4a241a5835d04ba149c0ab81530a2e05647c1802f007211a44228c0915ce2ab45a78447048e252c95181a5255703bc4ee52a3932a07c410592a197923134940c5e903bd211628b852702b2055c7c18469251200bc1a5835d04ba188434d8845254629f494081f125414a8e12392a32553111c46752a3848e2a649518bb503be17a4600820b115d4a8e13381f11319211634d8039005e05640ab8f83002e07940d292a3048e211454c8b3b25522ed47f0c2670bbe011c14d8fe103894aa60ac81571f06083c09e8bd8a54f0d4c1ac83eb07fa0ffc5fc8bfd060e38b42fa8d47254b13541874845848e054c22385b5103227544a589dd108a099c3f983c901ea2ccc542821307ee2d1a951c1e50d3618840178a7d25424a069408acaa543099c2ef8047253f442c0e2529d84d2035c55e5287a53a4a1c571529d8486091c5cf529ba53609a41328bc8a537149c28e85170a462bfc1338f74a53305640aa80d6a52f2ed41328b06a52b3fbc035529387260eda948d291088a1104569529195ae111c5fc528fa51e079c0fe8a90a51f2e1c0f88a8ca51b4a340ff81f3170d4a365cd81e71781404e0ff90131f394a2e0a18adaa513055c0ac8014a50f09145635285805e0052941c15902ae0054940c15902ae3e0c569802f007229f455f84bf15d6173c09e8acf041e06ca93fc10d02e118062fa80610c0106ce16681b2a4fb024c0b144f189e2246a93dc6450ca2169a313c7270c4e14a293cc533232549de25183cd085549d608c811f002949ce2a8871f029a14cc3bc5271846e)) (q (ReplayFast.packedGroup 6 0x5545bd523582a6055409c92c516f748d407f82cf16f54b1685c8b2aa587055c0a9803901f94b0695f8a7d152a4b040f281ff151a12ec25c8a8523e62ac2960d2c10baa17642ed8ab515220bf482881e3041e098c546824323ee3fa43de87f318e94b062d7815702a617fc25d8835150a3db425c8edb15622a34167803902054afe2d7815702a6082495f85ff097620d47b6814314fa2a1476d84b9151a2ac401c82d302054afe10485d7258220d495f81431c4b180c3548e24a58308240ab81591eda12ec0a18a7d150a3b6c546803900294afe0a18aac98eb176c2ec85d70b5e1a543548c75155a38962378a9c98eb007c25c83c9087631d4633846f185131d62e392bf18d6389463a52bf8b8e1b3c1608c6f17aa4ad63118ff0a557172494352a98bb217fa951c455079d4a860ab815301f94a462e48417250f11541e9495d81e225728e2c5a10cd5108e2df86b90846184a8bbc5bf20731aac309484785ca26aa359c41d0c31019622188ce800b00141a5835d04ba4a2481c8c0500ca2aa4017802d16964a1c28b852708d22b8c359846f1842110c5aa46b3800a4a240328aa9005a2d2c0178b9f250e40e46028ae3002e31648e28edb0d661eec3e8884718920fbc34f8c21256211c458b4847800a4a240328aa9005e2e7c1a5835d04ba40e46028ae3238a3b6c3dd8797002e4a1c0168b4b0d66211c6108471162e0f1c88e48478a2e149c2348443108e45da8e2c1e503fe465c62446b39db61ef425d87f31872473c8718c2080cb00149449039180a2b8c00b8065173e00e48e28c4904160fdc948847d18b21a7c2eb8fb90d654a4600292892072301400b8ae300ca2e7c01c91c518920fdc1058b170f261e2c82e8f3710763da4610908308de31628e2cb4b027e2bae0988aeb187101960fe8edb0f7a1fcc82e87b7222e01943c991cf0d662c5a032c3f100ca3084237847118b22c5c8ddc07f04d2030281cc03100762aa45a5813f187204c45b98cf382ae055426b812695d721445b946b388e2308205dc13f18710016944834b06ba0974293851701760014359824715d640e401884692376103c67951bb8a2e00c4016852708d21acc12391bb088e27a45aa8b4307da11bc59f51bb8062091c5fe846f252213d44f4503986960d7412e928901760014359846f2071447603f8098a073091c1a5835d04ba149c28b911c95d70d2c1ae825d251202ec00286b3048e149c28b903915d6447623392ad153940e635985270a2e00c4234903921c7054c0aa8f32a07300c41238cf29e83091c9544f338b1206325aac15301e2252a423c153129600b4017834b06b2088416a92aa8d67005c293851714fa00c4017802d08d22b4c9438ac716aa2b7c42386b319e74a444f946b38bc6109c35991d6908f2afc4238ad296ab07fc7ce87bd0fe645140cec46f15ad001605d80052512005c0ab815908de2b5c353819d1f062b4c94885b507e227568a183c8833b001456b86a72512005c0a98155250e2b1c2db81fd033a1eec3e8911d053d06769438199158d001605d846f000903ae22383f707910016002824701764a241a5835d04ba149c28b846713aa11149488c1d007a082c06391f70f6e11f4585804301d5001605d9289033a2bac293851708ce07f42db905b0f761e5c3db8247002e0d2c1ae825d000a03ae00b8153119e21fc2229291012200ec3b880eb167d00160028043013211140d94aeb88de02ea4eac24706960d7412e85270a2e119c467499b827e30620d9c47d1615067605d824725120d2c1ae825d0a4e055c28b8159033a06cc7c18039043a11a44f9844717b204f459d41b3848e0d2c1ae825d0366178c293851713361acc4f9903908d1266e293851708ce031c35389f10d622eb2422c3c9084b3fac03541b38bc6111c2228b8f084a031a0cec19d048e018c1a5835d04ba06cc94788ae8367091c05d928906960d7412e852702ae145c0ac8f8300721714234884513aa06cc39e899b03e22ed459984bf1799266e4ca899b252218cc359899693ab091c5d88bd903e24a8a422c247040e27520cec24701760d2c1ae825d0a4e055c28b8159033a081c42292a11f06171423489d5932a33cc2238c14908b084c950819d833a084c10b8b8a833b02ec2f1824706960d7412e8353012e077c42285c5033a169487148d1888e3d02422cb8b0f3a2d6c42286b3237604e45cb484586960d7412e85270a2e119c95680c6833b025c2f1815702b23e0c2e28ff1033a2c0c5ec84471e820fac30c419d86b2148c8288aea81770d2c1ae825d0a4e14741a985170a46209c05d827b108a07940ce81fd0416081c46883590a462b1c56f8acf0b8a17a48288b5491a3145c293928906ba0d4c05d827b108a06740fe88d108d209fc1a5825d13aa091c4674b558b4e2bae0d986da91a300f43bd419d908a07941ae8353017609ec28b851d0a4e148c413928906b2067446883c5250607fc0fd8aa5152a17a42e190510b4e471436d48d1833a29f4123834b06ba0974293851708d24aa454c419da51200bc943803106960d7412e8353017609ec4228f330a3a148c0ce928303fe07ec6008bd922361e7481e8c1116ca2ff427384c911a106761ae835301764a2401792870a2e149c0188469005a211413d8263002e0d2c12e819d25522b1a0cec69b03ca07fc0fd819d088e) (q (ReplayFast.packedGroup 6 0x55c0a9803923c947ae95d8b6ea0c3179c1ae834b20c2095c00286b90b7e055c0ac840d002a068430b511d8032007c5695061a0c2432e0a98155092e0632843d0872196232c144890ea1970a1c14788d2a10f2314473829511bd418600286b90b7e199c2d09005881a184a780c1fd040e2e2a712c3c3031d30b61e1818a98533f2c04c4ba9905607124aec01d00322b1a495c1fd1db51e5e23e8b128ef7079430a419d842618520b5c5e30c2504260ce846f000a06740b583eb02ae056426585c91f06042453e8a8d048600840ff91f70f761e5c23e8a81223a10f621d83ce82130d2c1ae815902ae05ac2658f8304ae06741f5815507fe082c1fe8c1915ae4184063824323ee11f47d187b71616135c44b807f008604245b4419d82d6055c0ac819d087a3e0c265c4cb07ee0ff45fc44cb953a0fbc54c443d833a05ac0a98155087a29f45568a8d153a1a7c12181ff23ee0fe43dd8aa10fa20a7c1da818f0b162ae221ec15702b20ffc10583f707fa2fe460c8ad7184a031c34f824323ee1eec3e8829b04ce2ee48bc801516d200ec0988b3e833b05ac1f58005033a132c1ff83f7087a2b6c56984551e0248d221ec77b087a30223bdc471041610f434f8b8f160e090c8fb92b72561132e0ce8a7d155a2a3434f824303fe47dc3dd87d1256211c4540443d8b924a8a0cec16b06ba0d4c0ce8a7d155a1a7c2388a8104fe09a421e81e503e638a4548443d91ce05640ab801502a61264458888111c606840d9c093118906760ac81571f060d741a9820b07ee2b4c60485d708e209fc583807f008609a478988b1176a083c953416b899606cc0ce843d02d61dec0ac81571f06257400a803904160d741a984711ea224ac3c4905d0fd220ec587840b17522c6c40e8bc90bea351c5bb4ba98d3e420c5088269160d2dde5a7813116ed2c3e61e908317f929ee0218045161e351c57b492b80321e4c0358b0f008a33cc57b44cb88de10f20b5c43d0366082c0ce877b099605ac5cb477b95b6082c265c46f1c4910f64ae81b3041606740a5877b14f62b6c56b86a9257e2b1c2d8801d21961e3482e87f9107617f42eb85d915ce2ea426a8fa3080a2b4c248848d0a5a10f4265892a8ef7149c28b815902ae1dec7c18463000a172c0d9895d0416067400a8c2d0c46199c33181a1200a4b1c3c58f37259622f43548bf9186212fc3988c28a00b17dc60c842b200930b6293851702b2055c3bd8f8308c606cc4ae819d0bee30b4354908717fa10ac2218a56a10f06740d9877b185a1aa496a4c2d82b2055c7c18c19184a2fe434f92cc8ef706cc0ce877b259205aa3bdc1b312ba082c0ce85f702ae05645cb80c70d5230b45d185d71f722e3c20289c1002a1dec1134c2d818e1aa40ce8b970366257410592c70f163cdc7b491eb171d25760d9819d210e4b142fb852702ae054c28b8159185a30640b58b971f0600545fe8463085600e4221895d168505ae105816b0fe2010c61e847d161d30b6002819d0366421c96285f702a605549648c2d0d8e4b5c2c58cf3031e2d6c1e0813717154b5e8438005036606749628c2d0d2a4b560ab81591f06005401c92cd25a72cec968ccf302622d92967c5a50cd54b3610592cd106a3cdc9658f69026233cc5b452cda106454c6124c2d8d2a4b24105815702b2188c35685ed258e1e2c82e8f3710762eb42e58f832596169c60a8f691f5e12fc2ec8c290d9e30b2965c15702b23e0c00a8039167e3da459d52c780321e4c035804519e64b1a964c20b02d61fc4021804519e62ddc963c47d15ed4b161058adb257e2b1c00e90cb20ba20ec34a92c18416180a865c06b008a432a95fc15702b2005401c9235957e04c4865ccf31585421e00286af0d2a06cc105819d02ae05648438adb187a175c3f88b971f062ff47d7883b20ba1e4c2388b0ea10f00143578e2588e2102c1ae834b06a60d6413f88b911c24a6c2fa81e31c5a351c26a830f041e0cb412b890b050e23320d9c19d1542438c0d94c7584d223820d9cc75155a1a7c0d98a9914fa454c54e4c75800a2ae435681b3153229f4293851708de2a7423186a90886248a5bdc1ff23ed06ce53e800506ba055c1a581591f06095c546824303fe1fc4556862303661ab455c471989aa421a0d9c5c902ae05643338455153a1aa44f583cd002906760ab815916f6067453e8a991f062a340ff91f70fe23db4556883502b2055c7c18a8d03fe38920cec20b033a2b4c0d986031f3e1aa4604829988de2fe20d9c019041620d441d8f6d20ba47dc0358b8f028604e40238bd916ca13ec5da419d841600141ae81570696054c0ac8f8304ae06cc56385b1003a067441a8f6d03360acc09c813f15862afc01d86ec833b180c7cf86a9033a2b9a0d9c1b302b2055c7c185c904160a6482e883b0c063e7c3548ba3018e115438c42998032055c0aa806b028604e40238b8b16b60a645c341b3841647dc3f887bd1eda417441a81b30c052ea61058aef175205ac3f8804318d611f45914b7b800a4b041058b7b0f16417479b883b0c0631d47e14b7ba582082c95f8b7b1e6e20d4301908303671aa48658ad7184a1e4c0d950cb88de11c4573879316352dee105801f078a12ec25c8b7b159e1e4c7b48b0308e22f725bdc06b16f6011c0a98bcd21962cca5bdc13902ae056491a820f16f600fc00a4b7b82a6) (ReplayFast.packedGroup 6 0x1a840a18bec81db149c8308517047e118c0028a7d153a2ab454c86a1088603b4491424184ae19a20a5c52720c2145c11f8463000a052c53e8a9d155a2a64350844301da295a0a5d0610a3a055404880050696054c1a985170296084c687903b0d6e1f340bbc58f1c49052e830851d0a4e11fc05c81550122145c11f846302ae0d740a5834b02a60d4c12b8f011172090408388510f821d3c30f812503961b2c121894912d227a44f7853d0e3e46c42ac8177133610fc3d884430ef212dc60c499b97b2050c5fe46cb9716050c5cb461fa5162b3a120c8cd04820c665618137159d09061218b8b026e2d6a11fc0050b7e05640ab8091002a4184293835d069614741ac8f83080e00ec12b8e2d08fe187c18c823f04820b544cd89db04861b2a4edc1531292276c0778b779686050c59b499b957e04f456742418a3a148c10b90b9212a139a11fc15902ae005401d84071f0617d428e83531f361d3c11f82170d6508fe0aa80b902960d2c0a9835905aa1f344508889119a23cc48f88fd06de0a8c38f839f0ab205d43d88343047e09045634319a0c20014048834b06ba05640ab8f8304ae187c00a803b06322b5c55f83fb15b6214494c431982b2055c00a803b06322cfc4cd8a1990a204c45b4431982b2055c00a803b07f60c641838e291413085c3e68b43128b04f45f047cd86a60d647cd8851061d0c664a2840702b2055c00a803b1f0616fc2fa86a10632090c5d687978d6e184a18cc5bf11a61adc18c88af03fa1acc5cb431986960d4c1ac821703960b541e188c9118e232c18c8bf48c3f05640ab801500763e0c1e285f514fa2a7455692830d42090c30f80ed1d55187e542834b06b2085c54a82d5056a277c076c6b715710246830835d02ae0d4c0ac8797012229f454e8a911fde187c076827b155a099c2ef86a114123e0c546802104860a6c3e787cd1eda21247c3819894132a4454e8a7d0a4e0d4c28b835908c62a641f6844315423e6c4288ab5062a2a241758a0881db187c1f590610f2e179c0768b771fa5187e83080910f2e179c29381570a2e056450c90eb1f0600542318a99007203b454284110c3d43ae002879714321aac31190610b7e149c1ae834b0a2e095c40b84630ccd28667f780911522418454e8a7d0f2e0d740ab834b06a6056413d8aad04ce1a8450c8f83080e095c546824313a5286654e8a7d0a4e145c2318a990886268c507861114313fbe0488a910f2e00142df815702b207940f7928f152a3e0c8b791b917632a64542861f89762a82048c0050f2e16fc04881e503e2081c9478bb122de46e4599843d827e2ef2048d0610f2e00142df852706ba055c1a5851702b202445658047087a187c231911d00d61e243f4907521d62b9a30fc43d01222b2c023815702b23e0c5bb895d15ce01ac7f79074887b02448308ad70f2e0fc41fd8ad315b61fbc428929c812341843cb85e70122187c21e8bb907f62ef43f78851166604c45af443da0c202443cb85e70c3e2ddc00285bf087a30941fd894496ef1e5c40b8004928b30f43f7885116ed10f6023834b06ba05640ab8f8304ae0fac00c906102a60d4c0aa866f04ce177c83a827b0f861f147b687f9128a1a8486e83b5031e15b421e848e928b05640ab8f8302a6031c1218197128a4a24077803b167d187e1f59061000a149c28b846301da47bc91a804704ce41d43e187c51eda1f4430f8b2707e224ac0634b2797f22e3c35091da8c3f011c83a87c5222a1f442ef826707d616fc0ab834b0a2e056400a8039254e1a5435b86770536187c11e866b0e72415410e8b2707e23052593cb27167d4a9e1f58f6ea46b2ee41f88bb4a3df30941f88c0881db00142df835d02ae0d2c0ac86230d56199c30b8f5f04ad02468308797000a16fc293835d02ae0d2c28b81590122118c07690eb8c461aac3338257002a06848a440ed8032179c0ab815901da005401c91ef008e01ac3c4878d0fd21fe483a8c2518122d3c22184bf0976319c61e841121d6475a8f7c0ed02b2055c00a8039239f2ccc098813f16be21445de40ed803203b45dc8bb5170e3b6c8ddcf2b239d03b600c804700d61e2c3c48f6d0fd241d45d18edb1811024683087970bce00141ae8157069605647c1840704ae205c048804701d902460ac81571f0616fc04880ed97722f245c386a1048627ac35b8bd481230064035878d0ff21e243f4878b1eda05640ab8f8302a641d45d18243032e252400a803b169e184c07686950eea02442468c24902f1aac8504797a0c204241ae81570696056456f8aa5183a2f040f8879718023e0c12b8b9b044e47ba3cbd1bb189a011c0f8801908860fc4035878b0f123cdc3f483c90b22205c3cb51bb808e07c400c815702b21a8413390750f8a1f243e8905d053601ac12183f117363e0c6005061821211bc8308adf154a48d4626815702b2005401d803918022e6c0fe8edb0f6e445c8dd8471162546ee02191baa46b04248308adf08de31341ae815706960d4c0ac847104fe2c4c13492351f06095c5cd92a38486231291ac10920c22a941ae846f06a611c413f923515be2c4c6268b4702ae056495392a31782005401f820f256304f45f252a380fe010c95152a782124184552835d08de0d4c238827f246a2b7c589807f189a010c7148bc12547177c789523583ca07c47148bc0a3ef))))) (q (q (q (ReplayFast.packedGroup 6 0x4d454249c9a30a27224e8c95d01220184548826506a602e41ae827914fa00241a5825d1552461412389c9a51e26324aec09100c22a44132835301720d7413c8a7d0696257412e8aa9048e23124aec95d0172149c28e89c90d561ae423f49c981220f744ae85bf0bce184a4cbc2eb13a125760f2809100c22a4453e807f00822a942ed8f128a1b10fc28644a7847a129a3bdc15302aa063230bc5bf0c2d129e121923b151908fe0ab8153003625748f28abe8207016c5404091820602443bd8005083608fc293835d0696054c1a9851702aa062c0c684a71e8a16341e1821b065e095c4cb499b805216f44e48eda92d311c457a477b8206432c081800506960d74048877b005e095c11f815306a6145c0aa818b031a16341e1832f12d2265e69c866892d3127c08149498bb621ca490c04b1e251dee039809088371724018841b250d08fe048810302a605540c6849b00f1040e0488005047e040c3bd8921183a08648a449218122055c0ac92850ef62b5c490809113de2fe4293851708c60d741a5815304ae266c06381ff251226544a483c713252486048823f0ef60d740ab834b02b208541088257133600540638bdd06960d640168b3f05aa0ad4463477b8a4e145c048823f13de118c1ae81570696054c1ac81590ef6265c10c82150422095c00a802d00de0b544b48a2b07de248459d887f01de231a515cc0117360196121806493933cac1e4499793921aa4002823f0a4e145c04889ef08c6040c2f7914903be1dec1ae81570696056400a802f04ae265c8a9802f02a6248456189491325265e35483ef0d0a24845618996939300142938517012227bc231810322921dec1ae8157069605646008443002a00bc016825717362d1c1218b548ef7040c002877b1392452456f49c9847e040c3bd85ef03be098c048815702b24a144f78ad307de1aa40ab8159002a2b1c0ff89ef15a600a42d789c920a22bbc2ec8faf106a20dc7b687d103360a7415983b5067127260168abf158e0d2c1ac8acf05aa0ad4459477b812208fc4f78ad3020600141a5815306a60d640aa8219042a084456f8acf158e1aa41f79289005a01bc55f82d5056a28ac0c586ad0785040e048823f13de055c0a989c90ef6079410a8211188a2c9c5638adf15ce2b4c56780290b620fbc84188351eda066c6e182b3157e00b40814b27812208fc4f789c90ef607941088c4506960d7412b85270a2e118c10889ef0a4e055c0a9851d02b2055400a806f12d211fc06b8263164e01941f78b7e988b2b5c5fc8c25183a031c76d85d70d3e16bc4f8cf6d106a17ea3bdc9c9012208fc0ab81590ef627c456b8c25183a1a7c714801504c600bc06381ff17c32dec5c5d1830f7527c6048815702b24a14048823f13921dec293851713de118c1ae834b04ae4a2400b802d1c52098c4f88065164f30045c78c0915862c9c95b8b7a93e32b7c56983ef13e12b0e60081ff171d1dee3bd899b13de248456183ef15be2dfe1218b9a958727bc490815702b2005400b802d13e2090c2218b9b1c76450c7e649f182a62b1c56f8ae7157e16f40ff9083097620d456d8f6d0826066c07a89409393024411f8219232d266e56b8243018d24864908ad28f2f1adc30a423f8ef20d2c1ae879704ae08fc04880051392266c94d89f115862d6c5bd87bd0fe627bc7b4929696b72c4c1328bc095872e1c1328afa93e316fc8748fd91fa5266e11f89c906a60d7413c834b0f2e095c04880050a4e145c4f78463133627c44628243171e0fbc5cd49f18a4e14744ed49ef82ae05640188014933727241ae834b0f2e095c04880050a4e055c0a9851d0a2e0564231801513364a344edd0e908fd27261ae834b0f2e095c11f8091000a149c0ab851d0a2e05645658abd158e079c23f80150062118c56989c921d2444c56f49c98a4e145c2318ad321d20fbc56f499b929225a648b8889012623324a4c06f125721f445d8093115d24861218b8e8f2f02443bdc15702b24a1211fc23f0ef30d741a9815902aa035c30fc47d04f512de0189214847f2ee456b809106ba055c1a5835302b209e45858265002a00bc12b92a3018d05ae15b898e821316fc355816a81db17a430a4091821202440768aa5047e05640ab801500762d1c0988b6f22f204fc61a423f821241840768c1d154a2b7c0ac81570122005400b8c01047e2e6c01c8b47096e04c45b744b782b2055c00a801715be307411f8b9b00722d1c27d92b0847f0fc48dd892a81db0244830800506ba0d2c2df80ed0c461aac8a4821304ae199c8508fd281db00142df809120c2149c28e85170a4608fc23180ed042e42e48dc905109ce3e3c25b861f183204e45b4461f87d6187c6048bfd18222d9435084c923da1adc60a461f8c3e2b6c365c4431249187e30f813916fd187e1f5892508862b9c56186a1099247b435b8af0896f147429184e70a4e145c2318a7d153a2a645448aa1156a110c264892081db00142df80910bea03b41f58797047e03b48308ab9182a0fc4618414b82962ff41f88c1882970fd41fd8bf881db00140a5841101da12dc35b8bf50286311225bc0ed0296104430f80ed0296104483084b717ba050c60c44b7a0c203b40a584110a4e145c11f8463012217d44cd80050b7e0d741a58443096e30f43bd86a11392084c12b8b97048627c225bc44314d2) (ReplayFast.packedGroup 6 0x55c0ac8ae3163e10ec22f8b4b164601ac3c587891e6e1fa47e68bb5103a005402d823e9697026458d8b1f15c602ec5a58b2300d52d2e002845f087602ec3c5905d1e6e20ec7e68dbb17692c8e0ab81590082005258fcffd01312c6e04c8063000a005c00f801d00362b8c8b48adf971e2cec2e58aa904a606e4165822a95af03cc0cd4acb847a02d222cc45908be2fe211fc15302b22c1c57d845f04a602d2082cacb047e0412565c51d06a60d6429186db0e621d2a55ec43b13df16bc1e4423f8c461d1435686928133024403180bb00c2026411388be817b100c95540998122016c030805f00820024031800513de08ac04c846f0f2602ec05e823f16362c4c57f90e7160d08fe11f878920ba1fa441d895d103a4764626495d97822f248418bb48f27100c5aa40bd800a0fac5aa80bd07ee2d948fb813116750266031809100c227bc115805f001202641f58063000a02f490a84ca817b2dbc8fb8b4a8133016c02f8061008202ec04c8adf16de2c4c5e08b5b0179026605d80090082018402f805b0ee2149c28e809908fd1dc65858b6915ae2ee411f801900fe1dc204cc0050c46172c2f685a700b6017c030804101761aa404c8aff15ee2af42ed801900d61e2482e87e9107641942fe8b230b5a1b3c58f409980c2010400480bb047e1e2c3c48f370f2a1fa47d88acb003201fc7b48bb5000a172c004815302aa257404c843b07ba3dc211fc06b0f2608fa5b9cf4b0e5d2d5622a8f7093df024402d8061017627bc5ad8b5507ba22e25aad29b07fa11bc5dc8265161527be1a9809100b60d740308279116102ee00281e502ee02ec4f78b5515522dfa5aac20b03fa2e6a05dc177017607940818aa5155207fc5464b4b82622d1a0bbc1e502ee17942df861516960d2c0a9835302aa1adc6164b4b82ee17940f285bf16962aa40488009036e14741a99149212a1e5c515874d06520f8438a41778bce2d2c0f28aa9012200248c285bf036e0d642918b5502ee0b3436d85a70c8e18520bbc3530a3a07942df834b02a6145c0aa86150d721adc0bb4b5583ca16fc8db4aa9806a2aa25a5c0bb03ca4a3c2f48b4b0f2e2ae25a5c0bb251e07940fe85e9175a1e5e2df8796962f149c28e8f9108fd2bae58b8aeb15492c5e58b8bc103d62e6a58bc1f9040a2e1a575ca9103da2a32554c5cb04a606d220cc4591ff902ee05d81118056002404840bb80aa448a002c111184210645548419022230842058c3901762d2c09c8b7300be424400240bb8222308420c840b01752aa62078aa888331064575841900aa2aa420c800902624a845a54aeb80be2dca05ec0190f2601fc05e87888833001420c8c49022230845758c050b5e11bc62c9289002e00ac01a8aa9173e0fdc1028b17079210ec4ce4b17822230845758c051e6e20d4841482b90560662575c03708ae3ff24cec35d0696054c0ac80af016600d412c4419800a10645548b551a711066002841915d62f140f8811118420d740ab834b06a60d640ac847108de179c58b8c59050609ac00a8035006641545cf8b4b18ba0b7415d899c95d710640888c2106ba0d4c2f48f5103bd10660028e25169604446108419180a12ec5754e2586ba055c1a581530066389412c819f01f538960a98159015934e6015807496ab0d741a5815302b2087c0488259005602b2571c15702b2018400a47b98b7a00a43dc819882232d540888ae309020d741a58c6184b22fa629381530a2e056405980ad006e11825aac11115c6120429381570a2e056401a8c6100822d547148bc502222b8c01a84810a4e054c28b815900aa016c02f8aa9162e2dcc69c8c0508c2007c05a823d04ca07c4889806b18921e243c685c50bce1fa43e881c105360b8c34a8be9043a185269cc05f16e6016c58b8055155201045aa8e29178a0d741a98d3904f209940f889a1080a04e461c4d39962e2dcc5aa8e29178a0444571803503ca34e4624813717d2099440e86a90f8a1f243e8905d053601ac11e801b20660b2c5a54d3996e62c5c5e2835d06a60d64203821d04f22fa4185826505c6281a5aacd3915520ff41f883fb16aa31246028c3916e61fbc7124d3980aa34e271dc035251138a60308d389c4b04c45a54d3982222b8c0ac80350902145c293815718c33e0c2308ffc8223044458b808f00b60012622c1eb00d504460888aa9011e01540024111811e04445bfc061012104465e281f1011e044424085270a2e119c1f583fd07e231247d28c04822301fc0218bc502222dcc00c87930ee31e2413280bc82232f1400c804302222d543c9878b0f123cdc5bf87e9038e0b843b84b7f8b22176c2f08c4918c21f042038fbd18092d561fe83fb1892214461c477182ae055402f8124822307c45e240bda22e1fa40e080bd02221dc2593c26511c52bbe2ac817495cf40741e44ad38b5607e42fe4acf984a41d45dc4ac78a7e0ddc3974ac38fc60eda55fc3f707fe2ff253ec0611c5115d62ba888e9457054c0aa818a93df07c41058bc093a3149c28e847e939309944c644a784ce444483a41038122129c081495d847a43540dc44a794fa0244020807f00c22a44253914d1549129e048806100be0d4c05c835d04f22a44132895d14562a2453e80090696274425385bf139227bc12b4a2b95122a441a98359152a0c2c0f782e3133d27be8dc916f1542)) (q (ReplayFast.packedGroup 6 0xa40bd4319805216f40cc40ef82a605640568659015d026604c80050a4e1474077809100b6101c23f8099063200142df85e707d61ae430940ef81de2b8c1a9841980b61de21a9c31907d6001404c85e70b7e40e4293851d08fe001407784188633001404c85bf06321ae42f39004863303bc0ac8157002a0c6404c8005216603bc57180bb02a60564020805f00b6101c94d83531552094c10e80b50876148c00f806b0f161e2479b87e9079210942c88a19038a2f52291cb65026e2f62212c01f079216442dc81c51799101e2f385bf0d560f743094353880e0d4c5fc8acf003e4a52203c15302b22e8c604801d0f7201ac11e878b016a3cdc8ea435382a605643508353047a02d421d840720ea46243e24407970e2ed400e842523a50d4e2538b870f722ed218cc0050132149c28e8091080e016c18c8ff513b50c6605d80ef0122148c2038041000a02642df835d06a62b8c02f805b20d209e488e806b0f16205c18c835906a60c2c0aa8617176a2d7c57f844300fe228c77688fe8c2f1dc409b8b650c2e2bda40bc005043a45244e8477197b22c0c30bc443164d148e0208ae300be016c5b48771026e2f72203cfd3012203bc002809906ba0d4c2038ae300b609e447088172535101e7e98407013111660a9815904a602b214cc213155105ee1e48f2b033104162f3800901220d741a98105029711f413c40ef8012024404c80050a4e14742f380ef0376112c0a5841122ee1de423f414b808e179c01a8033006e005c00480050176052c0bd8299165e01ac3dc878b0f1208f479b87e923a641d421d90e9169d0a6601b814b008e00d400b80bb000a01ac3c587891e6e1fa483a829909760f245cb8c3d08761ee411e90e8853300d405d80050b2216f40e28ba304c604162df834b0a2e188c35585a70d26041433180a90cc903be04c85e7001200141ae83530532116407786b9081a11bc7a88617060e085c3e6894500120244019896918ea2d3a077c00501320024048808f006600d414c845901de148c40e8945827e251250cc6b71c45282607980f11105207605d8153042e03c443e452381320024048829908b200140478033006a03bc2f38b4302862cdc10b879716ad03be2f380090b7e149c1a5851d06a60d647cd841122ee10f43a7847f05aa02e4077415d856a0b9c51240ef82aa054c48f8889114223cc2ac839f06de05d43d887a701de057222cc0990012024401991ce8897179c2df86b920090a6604c85e70012024401b800505320fd4225923508462ef2225c3f5013200241f585e7012200cc01b800506ba0d4c22586b91ea2185c504830688970fc40a58a19167d10f610b91b8853300240488033006e05ee59d813f25a22ff204cc063000a02640bd83eb21620a641fb84cb157e29ec004803325a50a660bd8099000a0fac8588c0107e2307420c83f5186a00240198b47026233cc5b7417b82f6112c5e0804701320a64600801f017600140a9815908b2002402d843d162601ac5cd878b0f12094c79b87e9016a426421d904888b305ec04c815702b211645cd845d806a005222cc099089605ec5e080bb008e0a64600801f00d61e2c7b685bd087a066c01980f3168d112e0bd809902aa2b8c0198b47027a112c5f2804523d5112e0bd8099053230045718035173616f40198b4700c2007c05d806b0f163db4225443d853230042de801f0176054c0ac806b0f721e2c11e8f3708ba02d214cc005047f172401b916682f70264031800502a6056411f8299002e007c00e801b15c6116456f80b512ba094c0bd4299847e026421e852315ea2b8c01b82988a47026421e80bb0a462b8c01b8033006a302434f8b068a47026411f843d0a4602ec002815702b220747c1895d018e30945dc85b10e3120765da8779008e2074035495d8b9247a240ed29b12b9148e002845900123ff221ec23f013202ec0028523087a0024020805b083220745dc443d8a4608fc21e8af588de2ee402380bb08de11f440ecb0b252a207221ec5230b5e0f1411f80bb087929ee20c8004887b1de494d843d008601ac4aec78920ba1fa441d846b12b910f657f843d0e33011c431452381322b8c01a80330b5e08fc05d8b1f0a462cfc841846f169d148e05d8099047e148c3c58f6d00c22b8c01a85af0895148e5718033006a16bc58f85f500d6010c09f852308fa420c21e4523808629ec585443d8a4e147428b852325723dd211fc09901762c6c11f8037006600d421e86a915ea11f458385af163e420c7d78b4f0bb204f46358bed210612fc25d8c670e322c3a58fc00902aa20d441d8f6d20ba01ac022844b16564aec6798b7688972b5c2254b0782aa2e3c59d85b11812175c2fe88351eda370c09892bc95eb1aa401b8035006602ec0028af5171e2cec58385b1008601ac3c5905d1eda20ec0cd85fd057617642eb8c0d18222c7c6044af5806a00cc35480bb15ea2bee41a860295eb16bc05d8f6d164620ec82e806b00862bec56b8af4964702ec3014b1f8c461b3c2e38ff0887b026411f803300122c6c05d8b1f00d6011c0228b3316be33cc21e4b1f813208fc01a8033006e02ec82e883b163e2c8c82e883b017600145da895d16661aa431185ed097e3ebc5e685d90b8e2f4436785a6964702ec82e883b1b752c7e5c78b870b5e1aa42ed85fc847f2c6c04c80bb000a) (q (ReplayFast.packedGroup 6 0x3fd2150c2a10fb9206e069881a9727055c1538f08819f14fc1bb8b9302c1032606780c8a14f1c3418750a587020a9c07b82d922e61ba284cc0f924c92e4e78c8b92a12b128c8bf4be586fe092c5f2506980ba077a830c6e905b1412607b80f9002940e629b84c4a0670d5c13d50278c460962162c37f06ae0b1412b5005896a14a27fac0cb00293fbe1648f5d00b2185a71fce3f1eba01740c04fd585b20b5c96183629fa70d5c1a4835d1e253ef61ab834905ad032606480149f730aa436d4fb185ae0b6401c81b49f5b0ec47a74fa7886a18aa7c8c2a700293e1e2a4816c98931c2c6244f75839a033c13e4f4b84f63bb413f4433886210cc11d4f458766064a795c7231f4e14a42f886d509b61c5a5f4c5170a4e2fa42334f13a2b60d8a786d1550476022c2334f01806a4612776c05903c13b9601980b09d573f0480b8f0e9c5f0a9c07b82c105b938b615483629c53167c2cd87169c4b0aa416e4bf997f20b726ddc8430f7534e61b182350b4d31661bf8c5895872b0c7dd4cf3806e0f5a63ac013025531ae027861698cf022411d4c5d8356096a62cc259057e0d8a626c56b07661d3a624c7050b4d30f611a91ca98731e141db4c2d892a4362612c38501560972610c38501563c5a608c3ab06c5303611a862a9813044c2ab81728a7718cc29d4c05834e08b2600c23715092ff633d86c097f30d5c12f4bed858a097a5f2c16505a92f7633c867d0b4d2f66152917497ab12743634bd1817212045e6c56108fd2f261bf81ad178b08c412c467b8cf619fc2d34bc18e3e3eb2556c55d15592b4e2ed8ad2977b0fbc7dc4bb987de444a5dac04b23812bfe2e68afe97630e7490d4a898a9e2a22212c5d708492eb62d692a8820716ec0814ba38aae49fa359c5c30d652e7e1b7919297370dfc8ff47f183fe1fc25cbc03321912e3e02b9106970f011c8d54b7f80964262597c373165d2c7e2ac8b1e96170e645854b078aba2c1a558c55d156127461bb89d092d315044b444cb80aa132a5bbc02923a5205629b881496df00ec8bd4b698b8a43c25b2c05f22f12d7e0f98fb096b709a4310867695ef15a457b45238b96148a225c5cd08952d3e01e919896970df491c4b478a964952210c42121492d0e0308e2c967f00f48194b3b8e42054c1c4873d0cb6192429484af0b4d2cde1cf8ef90f56156458f81730dea041c273468d87621a340e78f1e966714bc2438572965f14f493e4b2b9ee242c412b4b278b1a12a20bac55910ca3be43d58175164709a491f4b1f873e1d0258dc3770a7e1e9c77d816123ce2e4a589c53701e20ddc0b04b0f8396409a585c55521692c1e217849708fd2c0e2a084a50b1d2bfe1e7854924cd2bde1d780d503012bd62f884db07d12b7e2a8857095b70a9c50c4ad7839e19fc78f4acf8a9e14cc2b84abf95ba2b6c2944ab58242433a558c541092e163a556c49f153311fc289858e952b155c08681729523154c38f85731f5a207c3378ef9201602e40ba4977873225da546c5711f561d02544c4eb1e192a161d48ee4950315ac1d9874a94f71a0405b4a2586ae0d1c0cf8258943309ec13f808323c1276e1bf917d05ad274629f816292d310bc24b846692bb058c3d6886f0e5d251624f858e8ef31de423f48e18076485240ec6611c0d205e3c381748f13126486c477980b6405a3b8c0f71ff51ae60cf822c8c2f0ecc7ea4523806a094c0dc451d889e116c2944341841e4142179c5c725690bc6179834105e111ae023846a8997103c69c44599eda4482225c03b07ad10962d58e2e8847170c7ec440780a23e121a9c10d021e25e214cc4d50e2905ee2e390a682231cc4082c5870ec9040e15d819a81df0b8c3cf4099813203bc088829902060014859840706a605ec08292a117610416293851d020a11fa14cc0ef01320444550817b153a2a941fc86a9080e2a0408180bb000a054c0ac829915c62a4413291131f622a643e2845f0fa202d411e829a85332a8414c810282f7108c04c811101de2a84081800515c625740bd4423813204442038a8101de2a840028a9100962a44081895d08de2a64556842308962a92211c5af07e6218a203c05b0ef20d4e088809901de2a840818ae3053300dc0bdc033153212ec542411182220154944415d82ae0052097c5bd02f503be077805508260d4a077c099017600140a9810301de0fac2058411080a2a745528a990d5216bc0978ae3002e00cc01a8a85151a12fc55885c702ba20d484185fd155a17643118ff10d9e2ad20aecf371eda3f3418c843b047a02ca097c4051532104455285af08162a7435483eb1522176c8898faf150220cc3f4847d00b62a442ed83eb02ae0554556886304ce01340e183d915120b840974109861e0c1a077c15d0132040c00290b101de2a9487184ca81df040c2df85e7021203bc30941098bce16fc0818009021200cc2118a8510a22a24293851d08fe1de421e81331529057604c8103000a0d2c1ac8407154a16fc4288a89084a016c7cd8779156a2b8c21e829900662a543e68a8d150a0b540ae4425a1c6149c28e810908fd101e04c80050206438c54e90b1153202ec2fb86a9080e16bc0048425106a420c2fe8aad0bb23e8c26a8ab4880f026408180bb000a2b8c20344259eda16bc00b8033006a2a1456b8a8c880f03bc22c822713810d4e86d809082f7) (ReplayFast.packedGroup 6 0x4e2e2f385a6a713151c32a8788a5d7151c32a842f25d54e1e3a88a7aa64f1b3c9358712a4a31a4413d524d83962a1413e87b586ae4c9a314c3a903960cb431487b510f22c7c91f86f50cde4932314c32d073e156457781730172041c3148a84a06705c40839251161e1d14819462986ae2c3a138c2710c514e160e5811524a205e4542537f8b964dfa9c1c259006a4e062e281b6a6ff00bc0db537d8eb23d229bdcef90f563ba41ab8f60a6f3171412d519386de14e48c9537795ee213499f537587464dd27b0c39f1ec14dd6118937498130e5c6045375a52a1a4478f537384624c861d79320a6e31e9c0b051a5807a46929b7c5c10dd54db61d183c2a6d700340088070a35f00d48d7536983fe07f46645367806a00cc16a4f55875e3d52635cc6b045147b69ad91ed01614d961ec84a89fa70ebc7a9933f039e3f4a9b1c38309821cf29b0cfbf265d4d7e16c803905ad4d760b28ef0a6b7003c00480b0a6b31d547a453578a8e10bc61683d51e514d562ac839f02e52bbe1cf8aeea6a74cbc01782d4a6a313d452e534f876e1f8c37e534d9eda1e6a9a5c56b01aa2bdc2178691107a11fc24a87c0a69308dc0508fc6a68f02c40b653458b8a170416d533f81aa4cfa9a1c0f7248d4d0633780b904f94cfe342827ca67b40ec13e533b8b4a168438b5225823a489299cc5c70cc94cde43d8742a64f1d149935335846e48f2999c1d5244a015c13e531b90364c6a998c5630e9d483690682eca34f48fc1cf8559234d4cbe16a92fd03694cb61c081531c5a09ec0e785a6a657172c3325329839e09f2993c26f06194c96344868f0b4d4c8e08e811700294c8606a8af7263f4c5c02e8278a63b0d5c13f531b84fa49c40ea801485d30e642ac8b1f05d205ca716c7251c594c66019803505b54c5e13f82790bde0782314c0890c514c561d9856b0e9e139430b52098a9648ac9048623016d4c4e30b8e2b07b24be2988cc6b00e542662a4838121314c3e3088bd4a61b439486f816c8c3b1b3c30e86e8a14f0ecc09090a6a61712c42944fef870203e47f753098f661e840a2530785b24bf4982cfc90dd14c0e3ac8192a60311fc21a91f8a5ff155437f8b0b09da12b408784ce9de34bf477882d49dd315641cf8ef90f563ba297ec2d50b9e0b6297dc4350cd54be602f812aa5bb10bc24c847f0cf24b728f0c3ab23c14bde1528c108a173be45d144c185ae172c7d8444989ea0f1c260850b08914bd6112822d00a6078a219c43306c54bce24c86c8a5e3037c07e52ef8a8e195439e52ed802603f2092c05702494bae86c8461006e40ba974c56503014b9e0c683a507854036217900ca5cb17c438952338eaa4ac491952e38be61c4a970c3a70eb20f0a96cc3a725b14b7e65b8ca7040632fa96ec49908fe19f42d3927b25b7173423052d98eb242d293ec5e324f93c4678883b6a5631a1c95852d78a724b4296ad01700123ffa969c53906d24b460788160a59b013c0298278858f0d5c1638258a5970dfc12d82d302d948265409209016d4b26129816ca58f09fc95a8278a58b45c41e145178e420dfc62c82590a2e0b3439e50458e420dfc2a58b4724560b3c161904502d94a1e1bf82bf250d4b0e07884c4a57f0dfc0d591d4a57b0dfc0d591f6a5771d541e1508ba1ca00b484552b98bde1a4a95bc5670e9a1d2c3438c48a5631a2c93652ab86fe1b9c32e873683b7003c0ed51138dea041c88952a78ebe195c36052a3813e0232950c207041607c47234f0786ee3c1a94ed2231f4f3e9c2d35111873e1564888923ea5370aa4389529999de07fc65a52978e4a1c9c2d352958d2220f42f98f4a90e30e7c438528f998207cc677528d854a0c2a635c05118d54a2e0988b5892bb0ddc29f895ca51304d464d5287849a0d8a942cff522ad4a0e54b8209154d49561bf9254a4ff181c2d3527d8bca1d3a933cfc1202e0972932c35704ad49560d685c105ad219e027923500e11d2630a88670bca1d2291cc5e50e2548d600580d68227155c1cf8b0b0226444290dc7d70f4915de43685771625485e1bf81ab01f20b52909ce8b1bea04dc67551eb814a47aa8ffc7d905e147de0158256a3df015c7e04871846209e478f80b90cde21c457749db835a276a8f6c00d025547ae1bf8165013e3e4416a51e78e4a169a8f2c02d05b521c6438923ea3c3047490951db84623d4a8ecc3af1e112f263298bc89ea70ebc7a951d5814a095a801c561075a1c348bc46fd8ab23eea37cc6f90dfa1dcc80151d38012076a8e7c0ab0a9243628e0c38f063a0eda8ddc10f0dfe0bc28d8c56b076638fa8d5c2a701b60b528ccc35705b9460e1b5872ca2f71c343a751798d021d3a8bbc2310706195c39e82cd04b13d4e3428f52987319bc61c51698a8e45a28bac19f04b545a62178469185a114a8b3c2391f4d453621a86870c55448e41e8f4b0be609ea7f7c1a505a938fe7f78e3f1899448639882daa23b431c23250b58d0242d2703c6551c0d30e605c9260975301345d4487b987221ea56dc34f06ae2b6a889cb1f222321c40b94ee9963e3ba40b950eb8ad21a14875510788a643c6288851f08d143ae06a92609ec348fc7b08aeea1d3111c73750e78a1e485a7d6c6911f59438e1a782d4a1ab1c9c11a8362a19719bc05c90c98ac249827c3c0ab1f0d42d62b3874ca1671b745cd4ff581a2)))) (q (q (ReplayFast.packedGroup 6 0x4254322845f02da03dc52183bb0b4e206c9884a438326035446541698a160f641ed805b08f611dc24e82c10ada1adc30590c7148605a2606cc0d197a079c6574c0d83fa07c47044a438ebe1adc1c0815303060f041dd8a431f824faa521c381230a229407b9049103602249888fa6914b4cbc82982da82d30e043b4889d0a961cf407b816d24da30340b4450b8ada41ac84c80f90702127428586c30856213c67985c902da152c45283c1236a0b6a452c0f90702426424e850b0d8610ac679816d0a960b042b687688a1715b4160847708f60f641c0800d0d6e142c44ec1530ed21e1c2a5924f0e79142e1ec800d171e13cc30586b701f20e041ed80b905821d7c0c183c1077614b406b91670b4e0aa4717830f113a154c9598571073e0e5c40f850b14852276452889d115a15541cc86ff15191e1e0a98769201e152c29441718aa61e1c0b8542d890624928e2c1a5007d02d69b380b49813166c8e247af8aa61ebc0b848e591ba3024472542b8a6214cc2978960a853225c148889ea60b14c4297892694b713bc27b8a5a81af002c00480d69a730dfc69c511da23a1b0a981d30505ad43a68748e7c9c8b3a0c6638e4503f24c0aa13c19f0cd550963d38b2ea6ef18449bb842b060e213c195822ca3170dfc8c554238b920f3a679c5c919e550867e482d8a83f0eb43829020a83b111c4f4541b8aa61ebc0b9541998921d3a89fc723054a44fa96fc17901cd07d60fa941b283207b410292dea83707d410681f725bd506665481f91c0907d60fa941903d2080496f54199c8e07ac66441f59c2a382c0fa8cb09177120c45d5417a82e50640f682051979506665781f91c11505e7188ce503d63972a0ac4f71385504e2e686e897f30dfc01b803b17f150462eb85fca6274c4c44f540f842a13f4215540d86ae0d2416e540b87d2168c25a540980b617c4048940507d1106620c906ea80f400412d825900664662a02c4db20dd500e02b805925190b061608759280315b40ca48e391c60a1c46753e78a62460a8f5c09f27fe092c8f548cba7ce232a9ffc38102a64ff67c88362a7f70f642784f75a4c20e0423f8513086e05b498c80b093230c1c11548cb91be232c7ba89909cbf09a41328e5ea6334d9c98c90530b8e170436153f38b46166c37453ed8cb212648e753eb9c5a4a729f4c899113e0a2c44a53778c22089c427842aa6873bec9145313912e0a1c44c53118702054c2d28c671c594c0e7228e871a3239e47418e710bbe2ef2931d22911553dd614288b69c7f05b400a851101cd0b062b682c1260538a62a9839324c50d0685284f31aae3a1c6638e45008607c425342c186823dd49bb82c10ea238a43408c4d0702185c2728e3f01ee4be2852c911116b0c9418e88b49c7f38bc15392f89c5f0b6436790609c530d047ba937705821a04626875102f24d0c71490a51fe90b062b383b31f5a38fc3408c4d07021d6419b819f1c5e185c9f482272622127498982c10d854fa630887c09c5f067c1c083b30d0231343ac85671c5e089c93e86b727e6289436a8ff501ee1b3c71580e69c5f0e043408c4d2622088424e86c31c5e3fd29bbcf7506820e04391815307661a046268751054a1c149f6836301a24ddc3b89060a6ef0d047d6875906564bf648888e921a70a2c45f4f7586821a04626838101f206ac052825706ae0b74160825a86830e043918681189a1d649f480d515ee4bf427293ed1c520d0434080d515ee31341d98723267e4ddc13f88251fa60d5c36782d886832bdc8698fd3267e3dd415486cf0682209416e52fd8d024fa457b8c4d0ea24fac152870505fe4bf29f6c681189a159c9f653e7a7ce23a29a1cff5054e4d0a9f9c3811fea03dc9f953e9a7ee4fa29fcc36706d6235a9fbc8e927eb0a1c46a53f38ea21a0430686b70b4e1ba421a91990c554fc63088fa4a7df24e4492922911a94fb630b9323086e11fc24e87c0a5fb0e0407c9061a5fa41829f5caf70d023134006800909ca04aa9f4c759122131d60078c74a7cf0a1c14588aea357067c8d548cb850a232a9f2c10d26122a529f1c1df06210c0e5ca8302a7c30cb419782b082d305a42309014a46b013c91a8072a7bf173c37853dd8b9606e29edc5bf044947560d091d4a4130e2490453d985fe0cca9ebc02b1ffd48c6009801101ad420684092310e694f562e386f09f0f0e147c353d380ba3d629e8c1ed19b94dee1d4937aa79f49ac39c53cd8072095a9e5c12115ed42a685481c2a7930dac3974a578882295a9e3c4af0a514f162b28153250a059425880e706b614a29e1c5f11fad4f0632c8c24a77f166c2e592f4a6cb4d945e653bd814a05b2889c3a903960e7c2ac8b0f22260c32790cf210c464e5a40ec38710394ece0d093b2a7770e1c1b153b98b9a1bba93fc60d24fd4ede2e5866285df0c6c17753b5806603ea9d9c0a904ad4ec636c84b105614d3e1cf934ea0430ab4186450f8a1e40829d7c1cb07523c7a99bc395266d4eb62078072a75712cc36d53a98e4a0abc1b153a7802600340574f619df21eac7b053a58462035454244738d9211cc36053a38f4e464a9d0c3710a754e7e8c98f1910294e761908f11173d4e6e1d2833507854e3e24e938ea7330684054825aa72f166c349539585560c3a9c9c6550e694e46251938f8c221b228bdc3ad22f54e361d0832d0785) (q (ReplayFast.packedGroup 6 0x346623b88be91a31e1c2b4816924c211fc3618513086a4c1c1d2818301663f542b4926101661b0c8ab8851218e0fac27988bf1a32081c6738cd118fe23446444d199aae39c468c88d11d094c1e2f382c10ada493c3b452f78cf219f4967c547249d1e1e1e09401070215b416081830ed2152c39e87870cfa19e4936478782d215a49308381058215b40c187690a961cf416782cd02da4d6c96786c3093a4bf42b4846d0f0e22741f192f6a5fb004c00680b0a5ef0fa455a84dd066e031411352cf8d7a11fc21a85e7249d4a0e0f381fd197549de1bf94068a2f0dfc28b926d25dd145e1bf884f04b240041a8803b0a2d479e8f38768a3d7152c39e416988fa05a28f3c54b23cd462e49c88d5260e24ea88ec3fd0fe1222e43f888b11264c1c4484eab87ee3a4a399c15525ed1066941820704162f9a0b4c41902d215b43998eab093219648e7875f07760f040c6849922fe0dfc06a80cb01a205e488e819f0c1a088c93b8306a23b45fc2f3865906fe447430c93191f224952755c471231615b40c6877b0e660f041dd875f08320dfc02d8fc11c5a3aac95f80cd17921ba42854eab8ada1ccc20c837f231605a41e0805b0a0619149338eab0d6e13cc8ddc47711763ac466d8e9307ee270a8c5c4190e661d7c1e083bb076a05a406a80cb01a2060c0bc847106fe1a5460491eb0d72462c8dd91b5282947ae35b825b035a45d42f38618a37715b428193eb1d6a336c6f28e5303e2013413392ce98134c640574a5b806e0f52399c56d0326034406580d50ada05a420c82c10ed2195c807837f032a05fc0bc854b0e7a302482482c7014a47ac7fa8317059a039c2588a5b0e66120435e8505103e1f5c97e8227065606ec49d892d237624129fed42911294fc62e5866a925324a4241891e9c7f0e048248f911c7d4f1666d8de5026e39e2996c62d0131498e2fa927aa317489c8b091c89c8b09141218d28917722ec45c4c09870606540c9854b0196290e824816c912f498c44b441988e21062322cf71079e1ddc2e682da88ef11dc103820919c911de663820b1d05106623b81690ada1dec5218195031a0de43af83bb01aa03440bc918b1c8a106460486b70c8a08ac63385f51c5a49ea604c6c308ca181c306845324ee078c1114419a31605e406880cb01aa153460486b70c0e183493b81e3044606947fa8f91083130260bc80d101aa1b0c115822d1812078c0d382a5061e19ac3939408a4ef0a94946830f04263cfc16b4e4588ee290c2b6819506f21d7c8c5818d01aa15a41dd877b02d2140c93b84f11c89462e98c902e9c8b10bc53e8695223a1adc328864518ce38b493d86e907c61304802845b1c8a22fc104918aa4ef4f147eac4f11fa9405609b8de49fab15b428193eb1cf2336c69282071255290e0b484f108ee290c2b6816905823f5484c842f0a9249dc361822b0caa1944322921500b21da481583bb0306405c5ca932c9fab11dc52183810ada3f543af854b0326035406580d1209205b480a81a51fde08b411182a50c0e078a7eaca43070215b43bd847705821da41dd818327e21adc6049071045608b402c8b95034a069c33587271faa4ff415280cd03c54fc62b6847707024f1452181690a061b0c9f893eb1d2634947a08eb2a6231f041864a4388ee05a445284f1148522961c09099085e152493b86c30caa194490a88a502ca40aa521c56d08ee05a428182c126221d7c521531187021a542b6876907764f1498886b71812508c83884c106ae0a947a58eed27d639147298eb504ce07bc4d350718b8e41c433553c5a6324052988d3eb1cf23acc66d8d25040e091c4574cf3932e18647d885a30dd1265e2e085c505ad11de238847691c7238c486447799e60cbc2b6819505821da41c1854b03260344807877b02fe032c824816d01aa4c440bc832b02d2140c23b873307c6501418393c524de069484c84f327d63ae40638eb51ca63acc6f2824504ce265a9f5d42d123533ce1e08cf2a60f154438e530383e2082c72e52cf8bbe437293bc6b7215e1182679c56d14851cce2a5815300b63e3c83786c32816037c0068cf282d30b042b6849d02d21844399819f0d8608b432b832f0ed11cce0b48611093a1b0c31680990ada0f6c3998379065e08ac93b864524f64a84716826d18cd4a861d083a3060d49de197822d109e47c2399c56d058212740b486110d8611dc23d83d90e661da432791f08e6718b404c81a5045a089c197940f0ed200ec1c187330e62401416e4bf9807a2fe2163c37f058d493e1c191e7a4da1cf2546c551151922960da88a4a36b4a848c581f3041232da8c5d2a1197e07bc66451858a8e118228bc1ab0a2e08d4936918aa00b0a9c80250538b3e4b3a327c64f0caa0f5a0b4c16907b20f6c02d847b08ee12742b68195031a1dec1bc875f07820eec065817920d613cc82986c3085617248c28f7b1f220f5c84a927b1f9213028c2c00d24ee00ec01e854d200a0b52829c0d514fa41ac06583d907b6016c23d8477093a1adc30590c720a63e4494284190a2a15349fe8465205e092c413cc0d117d106623d8477260e037c20c882723cd414e0069319223a1534802930700724c0a802c35b05524012679c54b0cae195480a816c82d315b483581688a170e047c8904905b105a6285838107b612742b681690d8610ac7bd85c907ae) (ReplayFast.packedGroup 6 0x4e126d8c3af1e9d044635d8110977307cc5dc4103804a040a6b3c36f24f1355e06693349a9f0abc9d54d198d12459a681c35d013218b41a5825c99e700740634a91873e2a4259dc54b167533962a49268936b041c4da4b738a622dca62ec38120923e4416e4c0983fe079c72a4bf982ae4ea24edc5c113b505d61c881748f0f15443c3857097cb135c4524b1b99a20fbc6724b179cbe353c1338d6691cb15b483548d18aa2154c456452b9e3248a228bc3931529077e3d389d1011e0dfc12e8357163505a64728898817f15b483580be823b146c292847e817f05a428b80bf0d7a04740ef86b52016234205fc0bf0a2e077c29586850782234635c93068a57145c0ef83c1017e1ae40b4900b260d02fe28b80bf02d215b435886b70a1e179c0c983c10776234458b818d02a605942954b17a2ea096c0d686188a570dfc9a2816d086a14ac5f28e2c91a315b405f851702d21ac428785e703260eec1e0837f0d6e0f641ee860b162e10d42958e2d031a08cc90b8be52596142a452c05f07d1209e0078009015920062fa85a687a700dc1e947fd87fa246a28bc5170d6a1ab408e80bf058215b40c681930ebe1ff441384f31001209e1c0842f0a9249a4230878908a6457a400d3eb231624923fec11d017e15b40c6838103260eec3bd85170cf21a1435a86b10d5a10ac27984770ffa152478683cb1c5a2f723fed377117d145e2798517093202fc2b681930ebe120428288211df64fba3e9cbcd07d1145e0ef875f06f20ed428b8169023a02fc34a856d031a0eec36187d30ffa08ac6028b430ac22f3493092fa8ffb0474452864523751f4e2b6818d08ee143c15983eb07ba10ac2e4823f02da03e482483d724e210ec45f822b060e0b843e9848d1ab63ad413488e88fa711dc40087db064e20143e987fd222e355c74382692249145e0b485e70d6e143c08e80bf0ada06340c983810ebe0eec28b88270c1a14ac468816505b23dd4934856126b63e3a468d0d927d6340a413c3810bce04746798619054a171481d88268a2f15b40c683810bce143c1ec83dd0c16184428b903b0a563ec49ae816d05a6209a295c35705523e9a28bc381054a3ec49ae8f3f02da40941874205840a07ac72a41df817e453a08ed151017f15b483581df0d62145c0b486850cfa047405f45178a2e077c05f86ad0cf219f434286b10cde05a4160856d07821da497b924f24da1444295854b24ee22740d6819f17ba3ee43e09157071a13c44c888c327d62f0228bc1df0d6215b41608169017e1ab433e86790d6a10ac28b8685023b1ae408e8fd48a2f0dfc1e0876923ce145a327c84922b1144e5fc83d0886b169c11a929c86830dfc16592c883bf15b40ef850302d20d043af83a5078202fc0c181df22ae402c44e84350d723f5221ac05f06fe15a493086bd0d6e3e3c23f8119086e00546048c5c8683500405f856d05821da42a5865711164b2c16381690ad2403c21a864f0d720dfc0ef823d0d2a2f947a98733113a0d0221ac6570d7a179c23f8513086a493a327c0bf0ada0b043b481df02d2193c35e88d1280126469818ce503e632f2468c65706fe152c4459177059a4b2c44e8259013e02941138351066e4c8c8ab464f817e15a42b682c10ed205a423f84350cae144c44586570d86179c93641df8ada41ac2b682c102d202fc2b49261093a0f6c23f8513086a10dc32783c10306402c3af83dd28560dfc9bb8c0909e6077c45f91b50d6e09741ab888f127615442b88821163624e2327c7690cae493a164c59b07d102fe2b6906b11a215b40b480bf0c9e1ab42b486bb08fe10d493086b705921d7c3358c051d090b262b682c102d202fc32786ad0ad21aec23f851f0ed21cc416485f500c2031493787c11f710b2646880bf0d5a1adc11582c891a305a42b483c1017e1ab42b682c10c9e1aec23f8437086a149428986b70ed21cc4a0083830ad249844688f5304fa2bdc1ab84fb00c2412416e48d1913a08ec3998337044e0b2c0d293468c9f1ab42b486bb08fe10d493086b707b647c42e4866b0e620e0c327884f00763894937488b87061cf23c3d207103d11361a7834505ad047690581df075604748ab40bf8f0e05a416080bf0902126424e86bd11a208ac22683790ebe060c44e8f5306ae13cc28288210f4e222c46a8b1b165e249a226c8d10f0e02fc0b482c10ada1134a00489d860e2ad45a1444d8ed20e0c80786bd045a069460284990ad2152c39e86e505a63f4c0b6899125fa113455a889c91a302fc3c3849d0d7a15b428184f31a310b262b681950ada0b043b4838302d2152c4658f5304fa2bdc1ab823700ba41249ae816c817f1e1c2b4816f02aa05a416086950ada23440f293190d621a1433e8679045608b460281a505920ed41bc875f074a455c0c1805d1f7e078c1528ab505b2418427e84f30e4a1b44716932322aa01f421b8529168615341f5843b017e1234681cd25223e3aca05fc7fd100a445c3e9829f017e340c09e8ce7048e31fa681cdb1048e340a05fcd57198e010c05f42c98ed249b4927851100c23fc406282c91f714c663c388d10ad205540b482c10ada498423f86c30a2610d421b85e70c2218342d3924f0ed20de41d28e2d20d6060c11d8c0904fa084c27893eb018e3494759824911a923463c388d10d621a14983ca7d1fab46d445f4e8589e2))) (q (ReplayFast.packedGroup 6 0x47413285ed25ee169c60185cb189645042208a1a8b2b011c2378471189e2c542ef90750f92248482e8594941748e410e81bf154e2f0c02381e51416300c1f883f5183e30dc2378c4f04ce41d43e2904708e22c54060807f15c23ccc7ca8b709e67030c0b781311692059479953ef8d36129a168c2d1252209729d5c143186d4ea609e8b48a71717149c2c7270e4a4e2a9bbc47d155d4d1e393852506c2146c28a93c318254cd60a1813d168942de83190b6a633179c11540eb803216ac0755309888e0f22983c13716e94c0e023885a960317b497b8b00a5f72ffc61f92c98bda4bda5c0c46f155d03be02387270e4a1c8c97b85a70b524b2496580ef0e36135497d40ef81de2e0297dc7250a361c8c290871309cd4b2e09b8b70a5931c9439192c918a6300c38d83f509aa30da964c7250e460ffc1fb8c1317fe135438d52c588a62a6a94ec5ab0d2e17ea91cc1bf0456179c0df822b0b8a4a5a5f9c7210e46162c3b24b258e4a1c8c91c4b2196422ffc1f78c1a96430fcc1fc8bfa960311bc5fd44078e421c8c3b3840714a727e450f828714a52be6252900f0d81282e1f58452940f106c62f44078d3e31c20dfc055037e0fac8d141bf8436084410f81e506aa0d6c50587e9037e2f9c5e1840716e22be4894841318a60c345038be495f306fc10f81e514161fa410d8be704222f0c2038b710e4a1c8c57c8b1504ca012c5bf81c11ff217541708b2518a52be610f8211043606fc96281e514161fa45f38bc30e4e14941b0851b0a2a11f462785df04ce070c57c82e52786314a57cd2cb1805101e02682e320ea07049648c4e837f282c3f4821b03ca06fc20385db16be2c0457c804d21ae41d4582847d17dd2be65b18af916da2c845c087270a4a0d8428d85150be24f0c97b85cf16ce12e45be4b0196be176c5808b6315f244a45c08b2185ca070c133847d16f12c062ed90d720ca44a45f94407837e08445b0821b176600bc20380552539101e09d8bbe837f06fc2ea85db164106fe0f28a0b0fd21c9439181bf080e2d7c0e281c704c60b8458085f1164b139438d4b0185c2086c580883116092c060f28a0b0fd23fe44188b24880f084410d802f06aa0d6c580830d1642101c59a92fb176e10247e852fb80a212ec5df929d882601ca203c051080e0f7c0394b21842200bc393872525ee169c5db85cf034e2f3c25f901b16692c06393852506c2146c28a85f122524f0c97b8bbf0b9e2c820dfc1e50422282c3f487270a4a1c941b0851b0a2a1c8c0df85f1225213949e192f70e36173c1708b01177e2c865db84b9179d2c065af81c304c620bc5888b0909722c8230fc4d90e2106fe1ad83550422086c186835f0c3e4bec0f282110436282c94e88370fa21fa401781bf16022d7c59282e516092c065d98b011776103c7e84b0183ca1aa418e829c837f06fc58052fb86b60d54108821b061a079450587e90e4e0d7c39292fb04f223745808b5f04ce2c742f692f70b4e2c242e5846f1e4a2c642208b0c96031c9c3928b0104d22f2c2f692f70b4e2edc2e5846f1e4a2f1c2208bbaa5f70d6c1aa821104360c341af861f8c3e20c2505c833043608440f2929d14154bde39387250ba2169a505c21f0422086c393852506c2146c28a92c51806282c62993c322524b2e2e78c37215312e46284a0b843e084410d92c518062f0c5f381e50e4e1c941aa835b0dea1784172830d140e169c2d485cb0b9e312c62884bf0d9a2d245058c4f21524b26132847d162942a65e182e50bc201540f281c30f8e1ffc38084c71f46101c2098b71027630da505c2670c4242a2503cbc305ca0d7c1aa85ed04f6313c1338a0707be104c5058c37099205045b8840716914b165e18be70e4e0d7c292872506c2146c1aa851506b6174420493c30b4e314c18685ed05ca09ec6278267140d4a7601787270a4a1c941b0851b0a2a3d6c2e893c30b4e17542f6929d105a180c7cf86a918b602f46134f5b8e4e0d7c1aa87231eb62ecc5ed85db21063ebc5f786950d5217b43498f5117bd3d6e39387251eb6169c2ea85ed258a3e7c60552c58b5e17fa87bcc5b2106301a7adc5cb0b9e43dc2ed8bc7179e1a947ad50f7905a43dc62f529d97e64aa42d586030d522fac20d8bde95cf16bc2d68c0e892711042da8ae709253e9e1be8fa680eb014c10a8074a50f086c03c4fe7848a0662688c04b03e609947f34b73848a34422bec57d083d249e243863316e5248e49389350c76248a493c6370c6a249a940c5e30bde089a93cc5db0bfd1a6634c8621049219027f3c5db1fcd49de3388bc0a4d30dd431a8b72a4c30ea4a0c522181e23c1c905cf2f22a1481e0858fbb06364c228d7c2cd235d47c6028910ca3cf479c67581411935479e0a1813d1b6946ee15a82b71b79462e09d8ca4a2ab00648aa4c45803a31128bbc13f1b29459e023915583e201aa798c44700463cc440c515189d62b3a892c053221921ee43d9220a23f24642418922889b0de422683c2922f122448b4ecf818e3b3c15b8e80a22f0dec96250a386a20f0a7e9c37d0e6d3ec6085839728353e9e3b087389eeb15140b641739e0e428c0b94f53973e428c54a4adb85524c9456d4f4f86fa1d7c7034f0d8c0e1b0a324c64923953a1e3aa84e290d72054370886a9d0b01649404e5f873a2a321a0c153250e14541a04e25865a) (q (ReplayFast.packedGroup 6 0x40ec9528b4280370d7c1aa835b037e006c109820f01d60fac2fa8b4325ee069c0d48aa707e20fd460f8109186d06a61f58b430bea0d7c1aa835b07ee0fcc1f78aa302122a7a0d3c3eb168617d41af835506b62a6c60183fd07fe2fec5ff81099ea22f9426a810881d7006c2c881a70352173c2e585f50f2a0bfc31e820f03ca20b450985ff108a03aa2ffc01b0426083c31e82ff0b22173c3ca85f50352069c41692cb17cd03ae2ff80eb260d17fe5b180450bfe420c2378bee81d703ac09b8b7c943b11bc63440eb8c0620d479b84bf01d604dc59691051589284e5ef813716d520b64168c2b2036275625f8b40905b351c41648458d4a1a7c2378c5a905b20b45f884b917c520b680d93348f2b1e5417f863d0036083c5fd8bdb0bea04dc0a18b671a8e2ffa3e4c47116111e563e4801a85ff006c17f85cf0b210bfe31e801b041e084c0f282ff0f2a17d42c892f70b5206a40d3882d108a1a8c2fe88351e6e20045ed813716cd21166018b71003e1104022884492431a8c2fe88351e6e200459e813116cd20b680d882d17b62fc425f8b38905b1a9c4908803107620b49d44921891a110409e8b3c9003007c8a2479580361e543e4c5d10b211e5631e801b041e1e542e581a9034e2fac6038c5f097e04dc5a6901b16e91e5600d85918e4e1c9440042ff8c7a006c10782130e4e1c942ea92f70b220bfc3ca8c4a85ff006c109820f0c7a175497b859105fe1c9c39285d900fa1e562e585a680fb2fac0138c5f097204dc61d807d16e91646353859105ff2f6c60185d9182604dc5b384e505fd16462c8801f0882275231ec01b042606fc0f287270a4a1c9428a8aa70bea4bdc2d38a9b0b52172c2e781a3034e2aac55986a50c0620d4419884110921e54557846f153e118422087c90c7a1b8451847c98e4229bc370863113b91e565538aab0d4a2a6c29285150e4219bc2eb86210f2a2a7c3618461088228bc3708a6a8f2b11c48ac8a828f271c9c390932b0cc6094c21d8a7f004627ba2ffc01f10764174035407d89b201f217fc7250e4617cc184871a80fb1c9439185f30e21006e0df81e52472248400d8a9300fa2edc07dc3f705fe2efc3788bcf082e2f4c5d6883b20ba03ea20bc7250e46105a17fc7250e4212ec59a82cb09724f7c5e740fb803e12fc59a80390596040406d8b61008a01aa03ec1bf00362a4c91c8921043a07941af834d06aa174497b85ed04f62f2c34f807d17761e4c20191e91ee2097459f832f15f2294a03ed2f70bda2f2c34f851b0ba21454393852506c24f0c5e983fd00fa2efc3788405179e3dc45d6843b012b462441b407d87fa4bdc2f68bcb007a3e7c41a8795027204fc5b08b3501b6017c16580fb1f062cfc0ad816500fa08f456680190129006e0f281bf1242176c00d92390bfe20cc3f48b5f15061f2437882ff1546284c1f583f32589284e5598aa314264bdc25c8a9a94270b8450f8ab706be0d542f6827b155e287413383df1425287e392872325c90bfe49081bf003648e40f285db0bfe20cc3f48b5f15061f2417f8ab720ca2a2c26b847d143b0d7c1aa872304f62abc1338a230dfe28723e4c1c304ce4dda17fc7c905c20bfc81f8a8a8f931c8c14c45ff803606fc2ff8a9b0ba224842ed81e50e4e1c843e490790c062aac34a86a90cc6115454f47c9803606fc2ff8a9b247224842ed81e507d61f242fd85ad0de22aca50dca9f07f22a8a3e4c6a90d4a2a7c5aa8aaa8bff06fc00d89210bb607942d785ff0bf60fbc34f8b81153d105e2f882d189aa1c4200dc01b0fd220cc3e4905d1242176c91c81e50e4a1c8416884171436174416692f71ad63ccc1fe91649437105c3788ae71435105e20b86f115ce176c93c85fb07fe0fdc34f92fa882f100c22942d180361fa441987c920ba24842ed9239043a07943789047007a4bdc8aa8d6b05a2105c948832f1ee2287c35285fa943f0d7c1aa846f04f6316c57c869f04ce287a8aac0470b5616b47998c5f07fa455420290b115d935ae96483fd1ad54b262f69133184d411e91c86f100361fa441987c920ba24840f28ae7080e286e50d83fd07ee2fea50dc5db0bfa286c3548bfa9437011c00f806a880f102c8f1401b808e248491c821d03ca006c1f583fd07fe0fdc50d9047034a067c19790dd080e41d47ca4407808e101c86ecb5f20ea3e02203cf7108d6098c948846f15f2101a823cb5f20ea3e041688f9588de302a168c2d1167d3e06613847d16190b4601e835f069a0b42799c5ab0b5a317c3c98c2a943741d497d401ba4721bc450d804703ca248400d907516be302c23e8b089437248400d8a1b1076417400f916694372b9c0f292788de31c943908f32859b0b34378401b808e24842ed923903ca41d450d92c9184e1aa47c082cd059631a45a885ad0036215e2fe885722cd3e0602390750ba21c9c29283610a3614547c093c318d93e06023907516be2c74392872120ca2de402d8f8115d2455482e883b175a4f7c6344f81808e148c0418c5b1f062b4c06d883b16a2417400d806a9e670b349ef4a1ba5ee00f47c04a0b8782403a490ca0b247208740df8aa71786011c0f28595183e248450d847d189d286e39087230bbe099c83a86a121ba1f141da87f9092215b43b48c56924348e410e81e5037e2a9c5e18a0b0b2a307c393835f0e4a0d5428a8279162a) (ReplayFast.packedGroup 6 0x2c046054023808206bc01181a91701008e02081af0046042400d80eb0de211bc63480ef0d2a1dac63840ef803e16ac390872301de2f2c2ed81f9008e2b4c25c8835106630fc79b87e90816105c4f781c7138a271c636862f0df103be81d82e105fa31b42ec86cd0bf212e44198c3f10aa102c38084c7168503ae02081af004616ac212846f081617dc084801b06aa0d6c5f7820d03ee351c075830b16f22f2c4d982e701dd109602081af08de30fc0a18bee83ef17d42f88bcb260631b2020c1af008206a60178055081e06a2020c1af0bae008c34b85ab0212006c1af835500822a6c10585fd10661fa40fb81a7176d07de133846a808306bc01185ab0212006c798842503ee29fc8d78ab3003612fc543863d09722a8c205804083ef042434b801b041607da251c2cb1ded10962fb8419003604240d780230d2e07de45e849d117106c67f591668047042400d87270e4a4e2c0d88c0318962aa42e58ae10b22169c0118bc30baa17b4627826706c207dc553436183e2011c8df41b188de006c1af83550362069c00d81f304162a4c0fbc40f209d06c61b081f70212006c39387210362316c9958af9094622e20d8c109210620d479b84cb003610940da81b10b36173c62f84bf09722d3461d82cb0816351c5f5930700811096084801b069a145401c8035084a2d340b6840b01e22502265c109003648ec57c801715790d86084801b06be0d546038c0b0b9616445db827b04ce21844d08047081e2a6a0fbc1090e4e14941b0851b0a2a07dc87b90830b9616449e18f5b18da1bc45d68c6883ef20cc3f481f718b6172c2c88bcb16be11c458e41f7906a3cdc2d7810900361a7c0fb89c10816103c21285cb14621e4c21d801f0791109600d8c3b097612e42cc41f790661fa40fb82d180360b361af8355034d07de00d835f069a0d5413d81f70d7609745e384cb04ce11ac55541f78212006c5eb826708d626842078aba835f042400d872706be149439283610a360d5428a87210e4606fc5fd938b183e0b440d78c230b96198c9118591278617542f68bbb04f630bc61381f304ce420c4d489a110660f7c3f489a50dfe070a0d7c2d1047a2fec9c58c1f0b5e042400d87270a4a0d8428d85150c5a07dc61582cd17be06bc61386210d2e175c21288351066210431f86c304121dcc36686df185e26bc0d693c2835f4e2c60f86a505a21c9439385ed0b4e06bc0d6938b183e0b345ef820903ee30ac5fd81090036180c41984bf168220b42ed85d9177630bc030884d16d604dc8728a9e905b30ac5fd84bf168220b45628ae6905b2f7c60f8c2b17f616bc3908c2f0d9a20b481d8bbb10b60b943b98f250c5e26e2416c35506b6406c18742cda716307c0fb8c2b17f616bc084801b059a2eec81d806109f60b8417e8b6b185e1b342ec882d184e025c58686a5009217e4419883b10aa417438084c709923e8c60d8413153e007c105806a905b176436685af0c4210948608834859b07dc61582d117f606fc16681af13aa4e2c60f85af0212006c56088351e6e20b456c86a51a22419c5864ac1a4f207e48a38a9e859b006c31e89d483ef4e2c60f8bfb0212006c39385250e4a0d8428d85150e42173c8f985912786169c5a085d50bda309c34b82cd185e2eec2d7835506b62f7c18681f705ca42dc4d984bb153e104c60d42d1837e0b4456c8af91582308a57cc7270e424fc2560cf4117f50b465fd801b006a40d40da85cf18560b4416589d48c6318cc31a89f285a34e2c60f801b006a06d42e78c2b0b362aa46118bfb0b5e06fc084872115822be44e687250e4618c41688c2e8c632eb436685d9106618c44ca862f0ee518c6318877295f330ac5fd8ae78972306a562c7250e460b42560c20917bd29ae39387210d56198a518c7270e424eda509d0671611267e61d8aa9157d211600d8c5f15522bb2416c02326111f265a68aa9158117ce39287230be60bf4389476b8e421c8c1e0858d0ed51e560c480b28c7b00e48ee41058e421c8c0824599969a47cc62f41c984ce2682088c5870e421c8c08841bf8036149428a846315521182088c6bd0ec904261f58109039206fa084c10927160fac08884531805044608483eb07fa0ffc088820b08a616622ffc6210d2e19022ccc01b17f62ffc2cc8c0f0bfe2edc81d8b4305c211bc26384d51816304c2eb91330d9a45722ffc5db08de302c89988330fd22e1c3e4459980361c9c29283610a360d5428a835b0b9e1bc42c893c3268e0c345ed82ff176d044608483eb0e4616ac2298bfb17fe2b9c6038111182d0bfe17289b6837f04241f592c482131c9439381bf0b4e17b42ea859102120fbc1fb85af07d6072454f8a93155e11c4541869f03e6418c5af41c98036413a0dfc10907de0fcc1fb83eb003601048278a9e8083173c2e585af08e206fc020805f00c201545458a9315462aac5598a830bb611bc557862104d6072420b8ab683931b341758599221e07220dfc5cf037e00bc01c8ab3097e2a1a0dfc1a9154606a40df849f0a0506fe39087230b121d9455d41a9803601da084c01b2716042455383eb209d04261fa83f107d6006c60f8c37021206a40df428384ce267a0dfcb71082e314c81d8bc305d60d7c1aa846f08e2313c1418b1504d601a44cf41a9882e006c1af835506b60c540d3cf5114f9042626b8fc481d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f0463b830d0bc20b947af8225136d3d7e39387251f1e179c26387010d9a31cc2e085a6884b006c5d781fb0f8231dc2f0842516fe31c423e8b289eb7166c3884f5383ca006c5d781fd03ce2aec8928bd69e83305c632801b175e0d7c292834d0a2a2bcc12f846904925072799c3210fc5057e078815e9e5f097412c80831ebd3c961188a8507520d8c587809900ae18b4783cd6b04b13c161d393309e070d5c1a482d497c307fc1218be09def19a42e484629c8f26c419089bc881703cc2054e05847e4ee439e4d7f8b964ad26b5ce3b0121351e00690409a6334c46a38d25088234826a3c445088e3a4a698ceb31a62110c74f4d11862e4dea4d1c365134532fe71482690f0d31b60fe8aae982715ac5c04b7587422dd25e9c3291f192f3e2a88bb097830e7493b4a31874e28c25d9c3a31e3d2e063aa8d7e96f30dcc96b4b75865247225b8c3c104592dae78181fb03fe079c7234b6780362e645c884b9174d2d861228c6496bf1dfc3974b55803609140634ad386be2b4a5a6d283018d2d0629b84ad01e621aa59ac1fd03ce07fc65f4b2d9c0a07c4654493f86f224fa58cce3d03e6383a580c39917812be642d8d6695cf16bc01481ff1e452b4e00d8258958b0e7c3c34ac1a4ba496a0b1c373048e058a426c4b910992af600d835f069a0962518c37d2575285e09e8d788a770dac29d47e38a2e1f8c9494917a23e121c48b4a0f89de0434a0d4a0b9f6e0eda4f7c2c121692756a128820938f0ed4a0049c58caa48aa4dcc0f3240d26ce1cd8f528e330ca438c49af87720d8a4d4d0e3078526961c386570e6d268e19083b6933f1d7c32b92449337195c5e24941871205b249fc32922d924865128b9a90c70dac8e04861965e216e797850490af0e743c34853872a2a322b7cfab0add213625d8dbc908b150c2af87530b1d20b60ff81e71cb9202e1d18fde900316dc7f347c9848a0c62060d34d01811ea61d6924c8f27090c69846e390a61b8a3c6c5630a511c661bc92e08df33ea40a245778aee2b1a378c37f033e466478745998b323c1a36fc2a506fe4872295c52b165d1a76410863f8f4e2c4a177c2a305dd18062c58e9a8bf31ea440584c28b770e541db45999e322b1a2cac6dd01d2033a265c08f12b90be617c90ec8947188c312827e88534bb47d0442585ca099c0e1440b81e224fa168c04307fa01aa14ec5b10bf907de1ba86350a621cba0dfc443133506c62dd82431716416a0d7c4550b8e0f3a0d4c623272e198a084c5431f4d03ee12281fb033103be01e801b15c61802075c3771e0a2b1a03ec1f304122eca020c58b1415008e02381f127dd006e00d92f707b6114c00dc0eb0b2216a403e938b0082008c084801b1806007c22083c90d4e450a00dc07d0082008c084801b10023cdc41a86a32581006e011807d0d4603ac00d8a7d04c60104084834d06b6082c0778bdb1fd208f41238ad5026e00d481a8ef102ca4d845b340ef80460104105807d0d4603ac2c885a9003629f4131903b021213ec17e8c130bb23fa4490823d094503ae03e938b0082008c08480eb0d4616ac0778bb71a22011c584886308fa302a077c02300fa0424020938b01d61a8c4008f37106a2b4c10580fb1eb503ae6018bc3003e16d422081b1079101f69c58041004604240758c071896007c2d7807d178e02560fc85db0d52215a03ec0eb0e4a1c9c0778c5b0bda169c2e78c5f0082301c00f938b1896008c084801b14fa025c131809516321aa4021806b0f1a41743e8883b053a2eb41da8027212601f2077c0eb2716312c0118481003619bc34e80950d8622f2075c0eb271601040118481037e042400d87251552172c5188af9244616442f680ef08862b845748acd0b5e1c62077c5cb0b224e2c0208109180606a45db804710c103ae0118481037e006c1af835501d6301c0d485cb0cde164404a827b176e099c4d140eba71601040118481037e0424392801f01d6312c2e58a3115f2488c2c885d50bda2f0c627826706c103ae020801f00c64e2c011848101d610ac0df81090b5e3f3479b8835012a03bc51881f70d2a5042077c5af012a04240779279178d03be04a81090b22173c62f8bad082e009a075c023090206fc084801b137e02569c58041004612040df8725041607c46258bc314622be42fa922280834e2c0118481037e006c020809501d62aac54d8aa90b9628c40fb8a7f0b221a542eb81af152503ae07781a901d607dc61d87250e4e316c2f685a70b9e083625c8c5e83ef008c24081bf00361c9c3928aa90b9628c42c885a70d2a17542f68ae9179606be0f98bbc83531c9c3928c071816172c0d3c5ed0b4d03be0118481037e042434e80ef180e172c57c8591047a2edc0f982671fd103be2eb80230d3a042400d85af01d617e441a8f371ed203bc25d84b9108a47cc3e440ef8036149428d85150a42267a075c055005e006c21440958082008c24081bf0212006c393835f0e4a0d546258c03154e2aa42e58ae10b22169c2218bc30bda313c13d8267141e104c1ef8c3709da285a020c01b0082008c24081bf0212006c5538a9b0d4611040758095226903ae55385db0bb22a4c55b806120a210644e54041805e451a011c1af004601049c581a9154d01069c58023035e042400d835f06aa01040d38595178501069c581f105a22f0a011c0410046) (ReplayFast.packedGroup 6 0x11660f381fd1525115e35e876a88ab006c5d2824518b5109635b820187821d9a0f6c0291eda1b840cd41c58e4a1c8406cc5c70dd1009600d8baf004a03640ff8c5681b300947a98b5903ca179c82a8c73084a12fc60b40258402071462380d9004a315c2f388510fde1acc5c28b59044204c455d402581b207b463b801b175e16c42ec845916b200947b6883508aa30cc35485fa88ab036400d8baf0b6211645ac80251eda20d43dd884303da31dc2378c710f16115c22a8af28f17176400d8baf0b621c9c39085fb253a1a5489b8c6488ab006c5d785b10876115463282490bfd116600d8baf0b6203640e28c470a4a14545b785c90eee319421d845915e6119c1248e110f76210c2ff846f18e1116606c877708b2115c61983fd15761bb602a90da88b3006c5d785b101b2071462381ed18ee149428a84590dda2e143c5802516b22dbc2e4877708ce41fc86d8165157603fc00e8dfa8f171edc7b687e9106a41945d68bd718e61dd62e68590804b006c5d780250e4a1c840cd8103056640b463946ed838a311c30fc4d709fd116630f8abb08b22e1494580d903da31dc8d68c730eee2eb4238845710762ca48fa8af288b303640e28c4717ca2d94237859b17ae11c4638816716522ed457940d9838a311c8f184591576036400d8baf182e16f401481c5188e1bb462b8851170a011403587b90f16091479b8c65079210ec0e28c470402179c39387210b7e184c21e8a6b0cd61a545eb8c71047a129a376c459157630cc06c801b175e305c2de8029038a311c0f68c770bb202543548faf17ae20ec5a1905d09ae01ac0228b8488b3036460b805508b2315c30f8c3300362ebc0df90db15e5187e02a801b175e11bc86d8c710fe22bca06ccc1700362ebc30f8c5707ee0fbc55d8c3300aa11bc63890db15e603642fa8bd70d3e1b061338be081b301540e28c470402436c57981ed18ee006c5d7802917ca11c45c28b29009243cc5ac80d900fe1dd43e1906522562f5a30fcc17038a311c22c8abb07e2478c61944598bce305c10080550442443482a8b59097e31ca0e2c1ed18ee146c1aa835b0a4213a40e28c1708b22e1427384c916862f5c18a82eb147e0fcc1fa8c571d8e2aea22cc1ed18ee071422c8c570bce1c9c39285a7182e170425c8c7288b3006c5d78c1704021c9439085d907e612e425d8fc318e62d6441a82cf01b6116401993d51e8107160f681c50bea179c62b86ed0d820ffc30f46c183da07142fa85e70dda017c5eb86c10c3f187c55d46ed98ee2f5c274851b06aa0d6c2908b8509ce0c5426482eb1481071627481ed18ee006c5d7851b0a42109462b85b1038a4aa441987e90dda2e14273906516862f5a376c1ed18ee109462b801b175e16c40e292a9106a3db402f861f157600747ce86c117ae16442e48b608d83006c5d78c7718ae16c495488351eda00740cd82b310661fa42ec8201008e04fc0e38b5905c200ec3768f5703060cca30fc05f213907160f68c77084a315c2ec84e90402146c29083ff07f22aec619805508de106c23883e918e2319459484e7253a3f8c4198bd70fd209ac02581c4884b1c9c392861e83db105c3e08b8503da315c21286c1188e08044e1822102722aea360c7c1170a105c6238f53026a2d62212c1ed18ae105c62385f1084a1c9c39280550d8110960f68c57082e311c2f887270e4a1094360cabb07ea305c30fc5c30b4d109610081ed18ae105c62385f10442431c82a910d109a305a0f6c7c1170a080420b8c4700362ebc2128abb22362f5c0f685db009a187c1fc83f31866305c237841b08e231c46328b290c421a5c135929e8c3f1f045c28201084a2aec88d8bd7009a006c5d781ed0b621e7c1708a1e884b1f045c284170272311a100cbf7084a2aec10087c10c3d080663b87c70d82109400d8201045a40ea100cbf700362ebc55d820117ae08a417f47c797ee109455d87c70286311a3e3c6c10f8e2c9463b47c797ee26d4360801b069a0d6c3ff82d7144e0b941738bd7170a17a45f246c18d8217d42128abb17ee04dc0a18b8517ca311a360c35506b60c343e0830a8c3f04dc5c2442580aa2fdc21286c1136a1f1c00d8baf03f60d341ad87ff05ae187c10c89b08c3f1c941aa872306b60c3418585e50c3d1ffe39287210ffd26d600d8baf0e4a1c8415982b726de31ca3e3c6c100362ebc5fb81fb0e4a1c843e387ff8b821ba23e3cb2518ee2fdc00d834d06b60b5c4d8821917ae0b9451346c1884a44a463b801b175e2fdc0fd835506b61b045eb8225061a0bfa360c42518ae31dc5fb835f06aa0d6c2fa8be5170a0c3c17383071ea230cc354912f148910961a683550786006c1af8c47084a2f5c3e387ff0d822fdc2908b430a36139c2c8801b175e07ec1a6835b043217044cb91f1237626c23ffc42517ae16441af83550ffe08642df91610c363d4487d47ff884a2f5c3e38c47069a0d541e1801b06be1b0662b83f907e630cc60b846f1ea2106c63886c118ca096434d8a528f8f311c5fb87c70b2216a400d8baf17ee07ec3e087ff0432270a3ffcbf718ee006c5d781fb18ae4aa441a8f6d16f6370c579909116b11f1e09d8b84884b10941aa835b03760c2c50f8b850376311c00d8baf17ee07ec28d852118ee139c2648f8f044a26d2212c1bb00362ebc5fb81fb06aa0d6c21287c70ffe)) (q (ReplayFast.packedGroup 6 0x1dcc0d88045004a01ac020801b173a07f455381e503ce2f0c8928b49180612ec61b406b83620114601801b173a16f40148417004a1c9c3928721008230dc035866b08762ddc3fa877d03360acc37590a880d706c461b85c72151011620b802500361c9c3908045018e2fec2de81ff00d6309c2eb869f00ea040c8418ae7106a10ec33585c7039230aa081c01b018e07fc0358c270d3e175c5fd83f7153e01540818b7b21b62b62081c01b018e16f44f840758036031c0ff8bfb00520d7c1a6823d04ae3e747b6883521060fdc3768a9e80d72fec00d80c70e4e1c8439186ad00d62a7c1fb8103047a19a479093390876098c6158b770fda3cdc3f4883508d601d2081c3f70d5a006c06380290e4e1c84391812f1f3a10ec3db8f6d0352198c3f4883504c6171c2358c2b00eb2eb43e3406b8dda006c1af8525069a14543908074808b105c012801b06be14941a685150e42040c022806b0d5a1bb403ac463048101ae1f7801b00d62e940ff81ed005601d40398bcb009e2ee458e406b80d607140208b6680d7175c1f786a90e4e1c840ff81bf15ce0a7421d88351eda0c6411e866b0b8e01ac8c6811c80d716bc22a4045804a105c08183ef0b5e1aa400d872706be14941a685150e42011423182570cd619a42e386ad00d6082c0f685d721062ef441a8ac908ab1f4c57641ed80362e940df8ae880d701ac5574045804a06c420b810307de16bc354801b0e4a1c8422a8045151e07fc0358aaf0d5a0bcc5308ab303da2bea035c01b151e07fc2d787270e42175c8418ae7106a10ec7b68319047a19ac2e381c91565011601281b1082e040c22a83ef0d52006c00f820b0f161ffc3568ba5210620ec82e85f50b2201ac2e38b67008a2f945ae47ff87de24623c5c025036211541f786a912321aa4105801f07de16bc39387210d5a1e2c2eb908315ce20d441d843b1eda417418c819b00d608f407980450cd6171c292851b08fe020c3e98b5316fa00cc74647d38e4207223c5c5250e4a146c2c8926308fe171c63484bf20ce2d4222ac3ef0036089c22a8b8903fe22e222ac3ef0b5e1aa400d835f06aa07cc4e086ad04f626841338ba5155e00a404a410380362e442d8845504862b540818bb70dda2a6c2dac3fd003a0252081c01b172211541218ad5020616d454d410380362e440ff86a90b22171c607801b172200741fe8603106a20dc41d8f6d0ff24174081848d05a22cf421d8a1288ab006c5c881ff0d52115454d83fd003a3e747b68afa88ab0d7c1a6801b08aa17ce37682568b6b00ac03a445580362e440ff86a90b6a2a6c22a835f06aa27ac4c986ad042a302c5db827b04ce274a2dac01b17220ff400e89eb1f3a1ab47b68c0b106a175c14e44178362009400d835f069a096420b8b91180e09144f68c0308ab010459044178362115428a852508c2006c1af834d04b21e2c2da85d90bb6105c3e3844113d209145d585f317111f1e61785f31775105e1f78b21082e30ba3c5c02500360d7c1a6825903622e7460f8245088227a43b9c3ed008230da2dac5b50a2a1494230801b06be0d3412c86a50ee60fbc1fb80c716aa2a7c01481ff1f3a01543db87bb0fd2210c3c5844715b2415c0158b0d00ee2dfc10a8bba8f172d544ca90cd042a3e045bf8bba8ee7006c3c585dd8d4a16d401482452025115600d872118462e8462586a9005216f40ff83ef08aa17747d788351eda066c159866c8bbb17642ed80270be62f1a22acc4b00361c9c39285d318be11542ea85a688ab006c5d085bd0e423ebc41a81c983da29920d8c02500361c9c1af85250e4a0d3428a81b10bd2085c2d3861b0f2e41542e186b10d7a096423081c908aa17743b98c5f008212e461d477380361dcc3c5c0c7088229623b9c245132627a40fe8441088e2a7c82b8ad88bbb006c5c88c0708af09144f644558a2a1494230801b08ae2fec5c88c07048a177482b8455088a2b522eec01b17224abc54d44578a2a149423087250e4e169c2d485f308ae308c6158c2f0d9a309c00d80c70c4217743b9883f0f6e20643e48ad903fa415c54f445787e20fb422b80791555115e220845500822a8a22ac01b20ae27cc1228425848e2b220e4c0250362085c30d86bd0d6204720d8c0250e4e0d7c1aa87230392115c0d841c98bce11f435882790d2506c62f38041084a1e5c82a835f06aa09ec2f386190b52006c1a682590c361a5428a8525218e11840e480550fa602e482b81b108aa031c7c0878b1775115600d87c7174a2f2c62d84551816079c22089948f8f1f1c3c58b668f8f2f1c5db8acd07da3cc23c5c1e704ce269a0d8c01b187e2e645df8c4115ba079c13381b083930d7c1aa827b00360d3412c878b0f8e07243ff8c1b07e22a8a3ffc3f507da2a7a0e4c7ff16ce091422c81c9178d1ffe4c9845916cd1f1e00d835f069a09645d28c6d155e30fc613845507f6264a212c04100360d7c1a683550e421c8c110842504f609643e38aaf187e309c62d845507f61a9c3cf89ea8f8f006c3ff87c717322efc551876b18751ffe00d80c71776308c12282670d361ffa3e3c01b0d421f1c5498a8f1556099c12287ff8f3e275a3e3c1e500360fec3e38bc71742099c2ef8047230e31123e3c6a10a4a14549c285c30c1a118452b878a8f3f18349c2478b80362edc6038a9b1722302c3b5c2450045) (q (ReplayFast.packedGroup 6 0x8a67ca8b20835f03ec1fc8111020a16440b38c2b0b9a2c820b3c01b06be17d42eb80530bee0d5423882cd1ea2079497a889d253a20d441c88410fb643cc0b385ab0c5a2c9c21d85ff21b6040a0b3c01b06b60d3416a82e103ca127c0c983b5064e0a0c09740fb80362e6462085b10eea2c845ff859108de00a423885c7187e2c4461d85d70d2e18848ac884b1eda03ea088c3ff07ee31043ba8bfe820b2a8c55983f30eea2a6a03ec06b0bee006400d835f069a0d6c03e829d04520a7c02181110572041417e8a8f15462acc1f98a9b0b9a46b40d7816705aa2a1c5558a7f04be0aea17ec01b06be14941a6851b0a2a0d6c29083ff07ee2e646208bff0b9a46b40d7816705aa2d1461d825f157e0aee15a8249131d0ae65f183ff152d044654983ff177d041600d835b069a1b7416b85f7045201f41aa8105151e0adc08887c106162a2c17189aa820b006c1ad834d0dba0b5c03e83ff173200740f691d1020a1edc3e087e910262db214fc01900d601f42fb801b053a08a44e1429d8032006c03585f721350a0e390866c848304ec5ae420d83da0fe414e41ed97c60adc620410586b60d541868be3177e0414621416b82d607b44ee863313bd07b631d8635145d05ae51989e30c6e28da088cab700362a3c54b835506b62a4c186810583d2211a04ac03b215d01ae0358019004a006c393835f0a4a1c941a685150e4204140f6936f041a04445f986b704b249fc120809502d604bc3f784610506031c14ecbdf056e30aa141c28313860fc45ed82b7181d0a0e00d8b9117420fc422089be82d7006c1af834d04b226b44c7807507e205ac12290c7172105ae8638c06812b090400d8a97151e02540b58ab28483006c1208a9703f62a3a120c01b03fa081c5c6420d8e421c94012801903da4dbc00d835f0a4a0d3428a8723270a170c2df8259041a18343b387650b1a062423080ff016604bc08189e0841b1c8439281ed26de4e142e185bf0c361af434a820d0a2a1494230801b171a2a3c5cc80c717222e8410383fb1176007c249420d841a0a0c1208ab3181e0fc4615428397c62f6c1fa8a96848307ec15b88b2841b006c1af834d04b2115c61d820d180d07b61a6835b132e4e120e4c7270e4216fc33141c5863a4d3a097c01b025e2e345d382b9166104be7ee82b705762ce2082c06b2176009400c810506aa0d6c988835f0a4a146c1aa87210e4604bc3b286b10d7a09ec418847e825f1c843918fd12086061c03c879f0ecd0416012908900320d541ad8105164a42ec18541058a42146c2738ec680d70064012801b069a0d6c0358105044a014c09781c505aa436c5a4801b173a0d7c292834d0a3614542908ae104ae3d9412180f1128d0716035801b020a4644112412f80d6006c082822500a62e745f382b521e62d22082c07900d7006c5ce8be703f60d341ad8aa7045a007403582d718a20adc8e889ad0f6e1fa4082812f18060fc41668c1e825f006c5ce8045131e0914121812e820b2a9c00d8b9d17ce07ec5e180471ff20714629406b803608b45538b9d17ce07ec0828c1f00d622e2082c01b045a2a9c1aa835b020a0b340e2830c820b006c1168aa717ce40ec0e28bc318a60b9400d822d154e2e745f381fb06be0d540dd81050d6a313c13d8282820b2f9c08293aa80d70fc40358c02838b2f9c3e092ca825f2b848588c4a80330064097802483631a7c3528c3f18b60fcc20d8c0a8353006c0ff820b151d04be1e0858d201d01ae39287212825010e50d83fd07fe306a020d3430fc900660218019213a015400cc0430362009400d801900d602540208b9d048a312a04ac01b151e09145554041804a06c4021801900d601d4354801b07fa04bc5d085b1003a02545e389190bea2d0c030851b0a420104361412f80ea0ff410586a900ea1c8430188370ff2123431d8a6480eb2d54611406b8032006c03a812f018e308c54f81ff0b620074352806b1f3904be03a804500321aa4097847d0d86234a097c0750036011400c812f151e07fc0e28b430bea01840d441c59506006c1af8355044e09e44e48a92835307140f181a914f907163548e2713f106a628d852105fa0bec196900f0b16139a097c6a90036146c29083fd0416264c4f582270d8601845a185f500831a140f1804105fa0bec273407580ea006400d8b9d183e312c55386a70b6e07f400e81990f761f443fc829f076a470c21d848f0ada403a03ac019008a149428a8467020601d460f8c4b255a2b8203ac0190206011403a81a9025e29fa0d4c3fd119904be08185150a4a119c46683fd255a2aaa081c01b020610945d04103848a090c57240758036031c6118a9f15b216dc0ff86a516f601ae3db8f6d0fd220d403587c70bb217ea035c04721b90066022801b0e4e1c9439085c92162199433586950d5a498c113806b0032031c56c8c270d822eea00cc35f06aa09ec03a81f3003101d600d8a9317122f2c88e8acc8033006c2ed807502062a3c5d28ac907fa099c00c8360820716c412185b514fd01d64c9898d07fa099c557406b80362e745538ae1189e2f0c59a82431fc1011600d835f069a095c8588ad2808706c400d8725082e01145ce8c1f180601ac11e8075154e0fc40fe87b90086011c58a8bc308fa17d462792230d42246203ac35f069a006c2f9406b836201146018c1f004a) (ReplayFast.packedGroup 6 0x32846e7813d1aed040e0818c95026e3632081c13302623312035c103019e0e8c1bc83c3058a01ac129912080d70e8c1bc82c5020601ac7858f0904621e0c51282c70e7a00d4130854b05e50b1608183a300d63c2411882c50f0606b401a8ada85e73ffc0079316858b033c081825305b6171c1d1823106f238b4374410380d63c2c1d18f0904620de478782570356040c7c880cd262d0826330876482070de41188257074646742e58e2d264a402c02c8bb2819f08c403583790746033c1628d0306c5036602d806104f1033e1d1806b00662e4c83b40b5816a033c10482071961033e05a8e15041632a205ac1fb26d101ae1bc835b0e421c9400d82d700d60364569406b86f20d6c00d82d70e4a1c84374872706b60de400d82d70e420e8c1e1806b0ec64ce42c6858b030e062416a80e90dba00641af85250a36145439185210b9a265c215846108aa01bc05a822503963efc081861d09ce28044b78f61100e0bcc06789fe85e7254c81c894c80d70de41ad801b05aa0b5c393835f0a4a1c9428a87210e460e8c1e1841902ca01ac059827f04f23fc417985cd08c21ad43b2441986f21c8439183a307861d941bc835b00360b5416b87250e4211ac01686e9132e171c20c822d08ad11ae1d1837906b6006c16a801905ae1c9428d872108d6004407b80db031a1ba40c089970b8e040c24782770d86124c2078c04892701c420c8998891f08945b5899888d70de41ad801b05ae1c94390846b0dd11236064827e88d70e8c1bc835b00360b5c1af8525132e171c081846b259a0054066808c88d7006c20c822d1331115e0818998816b02d49b392ec88ab0064390872317e61d942c6908b0855003e0078009015d112611c8648884b14d4224441b8b823cfa20bc69120150f26277857086c306c43a543278026004428542fd8e121c0c2d342cd885e0e242a5866104c202ac6168aff1e510aee3308c2085731544296877f10290a7e1ca89a2853b08c413c8f171afe095a141c231013e033491e42518abe1d6c1d3874a849b126c87e424187061ce2114c55f0a861d2c0d8874c841b3c4496b41eb8d161a1c2d341c7803a07ac023882b038d080e126825106c507b68e886cd0f6e215438041bf83e241d20d8c5eb1f6a3ce20d3c623034d06be2968570823b156408e412f8f4a21940974167879a029c231412f93a22b1c047862d12d104761cf8ef90f562bbc3a180b90cde2c1a088c4ad0a9e1332082c717227e1c4207dc037047e0f5c2e6873c80fb0de44d440758a6215445af406b806621a2012c1792469006601290890031011629b886a808700c41e84019808a006403e85910b9a010c00d835b069a0b5c0358a2d025e00ec2908b430a36406c273406b8032011403e85910b9a006c1ad834d05ae01ac0218a2d0f8216442e68061025e00ec03a80fb16fa0adc5b140fb827604e40398a9680eb006c1208b8c80d7006c5cc8019008a010c03e834d06b616442e682d703da28b2022c04300fa01ac00c801b008a2e645f18bff0406164403a8835210630fc2379165183501d600d8b9900522f8c10185b11eda0c640cd81ed0b8e091461d4045808601f403580190036011403a869f0d522e9423780c680eb006c5c68209172201842c88603106a20cc79b884900ea005c00f8073151d01d600d8b9116ce171c5d09145018e11bc2388ba515fa175c5ad404580fa010c0358019004a1c9c391804517b607fc03a810501f61a5434f92b917dd03ee5ed8111023a2fbc07d87f115a104765ed801b06be14941a685150d6a1ab45ef8beb04b21184122844113d103ee0ff8bef01f6175c35d85dd17d504460ff87270e464ae45088bef04d2175c3f88b05231a2b42082c1ff06be0d547a88bdf0d5206fc56880fb0d0a246207dcbef023a175c8c640758bee006c03a4045808601ac2fb80190036080c0228075845a270a022c06b040601f42c885a900860064012801b06be0d343908723008a01d401480fb03361ef47b687f3106a0f247e186030876175c34a81050b8e09644f687670eca1e54081410598d21aa42378c2a81f701ac1018043003201f42c885f7008a01d4012801b05660a0c2e980fb0c06297c41a86ad0d763db4634811d1db6175c8c68aec81f71c8439186950d521d942c68c2a80eb006c1af834d181e171c15d824504b227b2022c01b069a0d6c36e82b705ae28b2021c07d00d617dc00c802500360d7c1a6835506b603ec36e82d7020a010c590846f0b2211c42e986bb008a0ffc1f98a9b172208a458482b71ea206c41348a04808b2c84237810501f616b400d8b9917fe30fc10183f70052175c55191d11eda20d40d885fa8087009400c806b00fa03ec36e801b06b60d3416b8043173207b42c885c91876011412289e080870fe41ff80fb0dba006c1ad834d05ae16442e48043022201d4063820d008a2782088c06108de427455740438b22172403083ff0086427455540438bae0fe41ff810500361a5c310811100862a3c238820315064a74327883282231a5c33785910b92041407d86dd00360d6c1a682d70bee059c0228075018e1b0c10689de820b2f8c15c83f300aa42745ed40fb81f62f8c5f883f30b2217345ed40fb8222041407d83f907e60a740d7829f0b220aee2e685c7180d0a7e6158a07181d0a761f983f90b2208a42e68a1d1855)))) (q (q (ReplayFast.packedGroup 6 0xe140a9823107521f7c2e7876d168e48ac360c65d0ddd173e32b86c1107e173c3774a6594de0f1c5324ad380aa4eb2568cb47107e195c3b64acd864213cc3bf4ac9a44621ac21a456f8a5e229c2438bcf09e615ba563c925090e24ca561c25704b616fc7f24a379fea047c93a8ffb146d248e4918e0e95830cbc9734abf9e06480416d4abb833e3c3c12d87311f792ade008800902012ace0988d94933704cc6fa40dd82a608c44cd80dd0ee92abe0598d2c81c3038413c4aab885e3f2496e4a3f8caa20fc4e2838902a6151c24c8789085e15a48a08fc90b9a28fc7024aa38ffe169a54fcd5700292a6e36a8cac9527197432585a68ee30cac0cf82a50ee21cca547c1550656067c152913f0ee33c0c8f092170ee12a2e1d4922e90ef47fc43b4a878b3e386a541c5290db212d2341c7590d0529fe391842f107a159c880852894f714c42b98f2d245129ae1e6803e90871a1424f86c50c8e1b1a29bc53727911f7e3928f92836f00e40db46418c82210c3ef4a1394260f52530c1351dad297e4b492151ec5191e31680990b7e0dec409823120162ecc32382170bd23bb42d3872505f129661cb810b01e205ca52bc49b0855294e1d68757216929062c685891d4528fe7ec80be84ff08c41c283af02aa2f2471692bf0cf609fc24680f717260a9c29092de946f10dc95141059c5a04121b8c371124d28ce18e8ac2943f072c50f4a2f83960cb450fc7a9017240ca03ec19f1e1e059403e445da446117250ec54b133d286e2a38261085e198429486d121e243642e68f7f1427003425a4a0b86f644fc1948c49035a3ef2070c0e1141528463aa92088ea31d449044a0b80ba04aa503c6570ad205541308547271210bc24c91851f921734054843507b60f523eec75b1e910ba61cf871f029e3be43d582e90fb928160c487648f4b0a94195911282c714fc3d2886502c62b1a500c3e9002212d24eac9d5166527e61b491c093e31c345ba49ed8b9a0f3a4f5c32900d51d3e9af93228e0b0eb4382874e93d312bc7dc49e3810e00523a5c5670e95277e2aa933693bb159493a81808cd719ac30b49d18a322f324e4c9db0c29029e1c489d115fe27242da40a18142029c00a41b18e8a06c24edc5c10b7e20fa4e9cf4f0325274601d91ad242a20fa4e4c23f107d112e2a5844a8e971d2c3a786810edd270e258811901ee417a3cac56706c1112e2b3879481f70e242a580fb0b6a00ec22583d70b9220fa4e0c7531e9126fe3b0881c936b0f94039412f823a04ba3fbc42f0a8205542ae8af701aa2c1c34788a509ba1e8e00c85288a7b1e8c3fb44578a7a115a2f9c7570be648ac2e3864305fa1d1a164c3d1079e002416449ad88de3aba114c3b1045117e629c80f10bf24b4a408c8110999203640692d69357151412649a986d64a4a230c54108c1269e3198ac693430de47fb42eb85d6071a4cdc165279a0402416c56722f1146e416851a932b03240c0486d854a0cac7f791e10029117611883470556096422e8f168e9b3be43d5874c8a13195c3a8922a85df2e7c90d82ee808b13cc40a804510da14244c9c7e1035d0c6e18d831d1451263e02d8f8e931b07a47fc4429806610a242dcb1309e6216a1b0c3a706fa151c1b0496f83e207f470649539cc20bac6fa494d80724e020e0c265009607024a3c1ff1ee607fc0cd45fb8b6207fc2fd41b5840606d24a2d0ab0e7125062a39392924707f466041fb83e232d20f7c1ef03f6329a467c2c114f5066603f81989177496c5608ec307ee338a45cc1010b6921ae0d18bc490d30734069827c90ab151c39e484d8d8e188c3644049860a0c041b14007809201fc003484b8e6205ea423c2ab248d06fe03081be908320041228b8a907f0e248f547358b8216fc39a4699801a002409542f585f60bd407345b7888a16dc7088dbb0d3120e69058d669067363c0988cc68f6b0eb43da44eb87524c6a088c4eb0221080e00d820282cf15240b3482b86ca3cca0afc53902bd20660aa91d8837f006c8d44047808e06fa409c37b26d90c9e0068326900f0e845e947ff8c9a30f23fac01b17111fce00d8a8e8fe3006c5ce47ed87024d723edcc7523d91f4e2b093008fa30ec494a4513a846144a21acbdd08690d661ac90048f8f16fc9df47bd82a641123ddc5bf13b51ee61d692b68f3f158c3cac37d074e0d863aa836117011e2e130866101563e1c8f9825a8f0708c49e0477f941615c2114c75304511df62d58d6f04ca39aa3bac72127751dce1d883628e9b2c8c5774199804230a40cc47178bc23e62388c1e703fe398a375cb2d03ce07f465b46c1870e266a35ec7351e720e0c37746bb8ce2444235ac531141d19ae23e8c4c8cd3490c2c740d986560362332c75714f5193e2af924a841b0da4106464995de4d0491f45ff99d637d40988db48be71d4c5a341af89e606ba2eec3d9096917661c08f748ba704047ba45b58a9625022d5c26904ce354228dce0903e638c228ac3ef1e45124e70b82431a35123e0ad818a88d715744a24455872a115440a44618942163a22bc36f273911564378785134510667e8831086bf1db479c42f3868a0c2a163c3a9046209fc0a9838506c60aac156829d058b027c052801484a7068411140d983963e32067c923119e234c31988d680d701ac68183a304620de41ac80cf05aa036471d41038206) (q (ReplayFast.packedGroup 6 0x277421b8ae897af16fc9bc4bd38ac645ea5e3c179178d2f2e257851c978f035c1bd883123de015c4d09267202e48125e1cab523a627725dfc1a123ed2ef6387831086170684015825704b60d5c853830b0eca074c32e8baa9717013c039802b060e0f8c5c84adb9a9e10d245cc3d9164e1dec56d80d71172063256dc01902422b6c3b285470cc24e645704b2787b22e2a55dc1210aca0eec1bd800d03422dc411186090c1e2eac79787df15264ad48bd876491732e2c0c19231177a1d945938abb11712ef62b0847d22f52eee0d080d716e2088c0c185e90c261eec07f8102976f00ac00481a11eba096c9ed8b3c976b048c08d4b8d801206845c68b710bd2088a5d7c00b04a6410a2e6c6612732098455a83bb173a06347c38abb0b3a096c93585cd03462e9a5d2c00903422e925d6cb5917152eae1ab8235061e2e9e38385a6974b2dc4111860903c5094e12989dc957f067c55f4b8b860e2e2a5cec0a917392e86188830f042645f2129d1b104a52e7605180ab16892e6601589b4908f0f64039411b956a063416281650236211a5c8c1a116c63dbc12d4b8d83c628f25c5d31914792e263e386230cc61d543494a3d845628f41114b818456088c2e2905896fb089c94081e285fb0dec12d82570cbe0d5c17e8add03d63c122a6c54d015e3ff48424b77a6420632513cf27144e09625b7d38304b92db68f38ccd22ee3a2a559cab31bb12d9e9e5937296cb29f48da4b63834208925b0c23106f648147934b5f97f2169a5aecab503192d6e0bc818c96b30f0404f4b5584623de414e8fc703422fe400a44a38946198a5a9cb511d7a1a7c7624b518d361a9475f4b4982ae3d9a5a2c18d0776277259ed07d04b52cce0cf8fbd1e1d2cc600790da835306a45534b2d99d607c47304439846a005421c808c83e732ec0f98cdc9653168c3e94b2787ca405a31ec257164618f2592d23101ae0402591c25d0b96095a2e6c1010b9a4e52586c56107b22c3400c8362964314849d88362811b0054162808c936b0f644da4b1da1aa169a58ac11b1ff60122586d3b109ce0f947ac4aff87fe0fcc6674af3956e3d5a34ec69d035d1d1630e881a8b9b048c08d85088a270f3c2e6851285fb1d1417e497b872a0e3c4bd4aed878a119217ec7ff05f92b6e386866a95ab114c12d4ad1a20e096a360c3870a2212bc39c86c11e7128f62e28612946f18343614a27806a3ffa4f4d193111d239677c87ab15de30e491f48e180623d1a41fc56d107d1dce23a841e8e13224c47d939f12791c0e1b583691121192e7fa85088c3b055c985409f813e5002284c61d01460052234c23504b90b0639182310ee503463258f86813f15b40c9809f01a214241d989ef036324e457e88f6813f15b404f819281f304cc745409f8ada41ac04f80d10c2e13cc391866b01f2054c26d83d920de152c470416d84ba096c01c8ffa813f23941ec816d09e603442b681b120060b0438187092446064c06d83b3013e2b6c23442c18d0231343a38f5705822ada0d8c56d032613942b683b3189a04843a581b1059a0ccc18d84a9122e39e20b6c4e502d923862b6876f107f12a448b8eba82db15b40b6854b01a23d143a5416d870a23840b648178aa6205a325c549015610bc23145cf855e491a2cec64b0b3a20fa0d8c54b070a4ac4345883f152606c44f44469946e4a1218dc5cf063628f207cc3b302a615240558f8701f211a22e7c31b0642289a07cc9c321322bcc94240d1927613cc2b68193122214b456f88290f0a214c37a856d01f22b44576926b0b9e2bfc4828ab502422b54068833927c52bfe1ca831b076e0d9447b4aed922214b41ca87870ada03e456886e50dce19bc6d888e90ce224cc1f18434902b218c48443e1902a226a07cc0f907c215b49828aed156a064a576c4f3127615442b888290f0a24444a9c93910c624120d5c9390dc223da07cc4f315da0f8498280b909e6254c2b683d90a0605e402d89c3058a2bfc00580f903552bfe98280b909e63fd44a94aed857201124a9c8d10ae2207c77c88a91c522bbc48a48e1813e064a022c8fb01e6011215cc939057223da022c93d008a23ea436c35717d91da6152831487c30b342b683e10325193632f864d0b4d1876576801487c32c3430e8ab50aca3e1c055909901ee2bcc4ca8181060e0d441c68fc720920f84278852d0ada1da449d85031ad22a343c38e6112a609ac46e461d8ada064c30e8b0c8f7f1344837461d9f0e15b40c9909901ee3fd212fc66104c21efc12f446388c6238423341ab83560e140b685111386159427383d907c62bfc01f807910da4a6c1c2816d0a2216d427383e50c3a38fc0d582dc962336bc6f681331d012bfe1c28aff0a252ba608f92751ff6023204fc09f15d12c367c380ab0a92054c2344b09827239e24cac3af13292c167458dd90272333257ec0f300892bee1ec801888d3159421783d9003214a425784b11f1611a432f864d23f12bce08f817924ea2bb67fd8fc695d3029493a46d384621b4a573c02d0b692b960808015013e16d2570cae11fe92b562a5872102a62b54570c4b120dd2b7625786da95b700e412d4ad987b2245a56acad10a961c840a98ff515aa1db4915865d0dde12bc8374ad58cae02940d0825a8da70e148ea45cf84620ebc0a98ad10b9e1dd4369811915ed29be91e80148b9f) (ReplayFast.packedGroup 6 0x13e0278103073e0e6c476430d865206c2185c56d0a0620fa17ec9031f62229a129cc09018d01260248933051a23a20edc03107ad074655a81db1785012602488be83470e7446e41718ce2215a08cc90909e63ec2081c817009d01261ec80490206207404f856d036201f61bd807d1581040e2b684f1122e12a402485031d75015e1628165248d013e4538899178222b2024c3d900ae012404f856d0206013c06b90ad065a22e2027c37b07420cb40bc88b9009e0c2c039410380ae2eb404f83c11715015e1ec8049013e15b402b8103065a074c08c85cd0ec9046655a877b173a063421785490f1a12bc3268ad082070c1c02b4059926a22ac920893c80af15b404f804916b2015c02c802f20e5016611283e323ae09843b291d7173a0bf202bc3e31479012604f837b0ada046412983a1065a0744024805703a601645ca9267202e2fbc6b58b230fbe4ad45498bd30ec9015e91880d700ae013c7f6901716463c3c0c688a315ca1d9202bca19044608ac0d1819f0c12228c2d3876508d2167496a40498232074404f837b04a60cb41d0856d0952245c00c805700b22e545f78d6b009226841088b250205015e0e8809f06f6094c19683a1023215b402b804f1fda0c3480b8b230e1e1c34234876480af245c08c81d12462035c05c809f04a60cb42b682230456068c0cf8f1d11460c44468810700ae2d6c2968ae5008a05c42b741d187b20742186c11506222efc7e841d1861a027c1bd8253065a0e842b6841903a607441088693108e436c21c8b3c908f436c12d865d0ec91a4e186841904a6027c08c87550e1a074404f837b065a0e84349830f06ae2efc03946938ada0c04039818d242e06c220cc56d09520c3404f8253065a0e8442381a3005e28643e986930e1e106250cc70720411a4e129809f065a15b442381a311460c341bd86930c4608d412e83e521b5228e2b0917b283e07aa423c56109520dec1968225108e28643878f1d23ae228a50cc11506222ed412b4847874249f4423430d87b20c3221cc25704b60d5c5d5873115260c2456e430d8ada12a4129830d03a6027c1bd84391a1e475c4238613114716fc81187650a1e1cf2423c37b065a0e843aa870d0c262b0c2df8bb5174110e600c856d04a60c340e881d3013e0dec19683a102322dc40d181a11ad62c545d58be106c6169c155843903190c3604f8253065a088c11581a303420f641864469908e1c1c2d38a9308d1211e810811517b50c3604f83a10ada3c74186811506220aac5da812314dd15be44c856f1145094e18383d904a5182e7b88b2b04b115364ed861284a715b41298b5902320f941f1818d00e602945c842eb8eaa06c20c0c5e105d5046608c860b0a9a027c0c08121065a15b41ec84f30a0612a448b93c48c170604090809f065a04641d2815506f615b4004830b157612a448b8bba8303046404f8b590302094c2a6c04f108d094e5ac8b26830328640378b8a823f06843b291b1176e088a08cc09f0ada047c2b28183156a0f042a68b45074a060408c815506f6094c3aa877515d210dc9b2907b08522afc158454d86f62efc50c4253874a15940c0818307822ad40aa837b0eca1c8c1b18253168a2ba421b93650d162e245128b210a99094e5df8bae823f027c1d285650302047c08c83c1156a0dec2b68ffb04a61d543054a19974a2e32305c1a1060e2d8c111802b04b62f5c0d08b630446182c03784a91652184a129c5650302046408f8ffb04662ad43b28bb704a5191e10581f11cc50d0640983a304620dec5e48beb06824afc33d8f791432191c5c986c7093a006256bd00b0cfe0e8c118837b15ae046c911833517cf2af462c4b55841607f471e4ad78fbe38b419a480b95ae08c410781cd1ef22f141628bf9244518f67c380ab0c7917be9d985ef01aa06347c380ab1ef2006c5a4881a8bdf0cbc1bd823127663c6c1d1900b10162d542f7820f17f22f9c2d34bf186f608c45f083a306c60be45f88bb316464c920bdc0d3019a204c1d1823117d60d0495f817b18b92fc60c680a5058a4ffc1558334978f0dec11883a316421c842a5906e8c0b1c84915854b178d0bde32c939080fb0cbc851807c855b0dec1d283c32736127436386c51d0a16fc30282f7055a488a17bc7070e1e0bda5d4cecd1bda34b47618e5b018e2dec2eb826717512f1e4a28a928c17188c2f186ab0d25025e1d080972292182c55e8bdd178e1c1c156c2ad06292fbe7e0901704ad2fb66d78ded0262338a5f5cabd06f631641e14be7846a409a5f0c3a10fbd2d7e1ec80788e6f49ac39b445d84623c6c9d981cf16be206a14ec1d508ba35ac1b1411b87460dec805880b053a075408d42c7901607541634bbd83ae2ef2513c23106f6289a5aac80b246e142258ec3a304620dec8058b9d0302047c5aa931684130e8c1048abd04622f841bd83d916392f861048f2701520dec11882591a320e8c0ab8d6b1432206c342868f10161d949679236963b0d8c62c8b1c84131964104499d8c5a267206ec77b031a0f6414183c100d60e8c118837b00320d8c06e87650d0a402c5d980d308ba2c762818b1c88bb0ab40eb845c81bb01ac1bd83a3046200641b180dd0a0616d40528b1d0556206c16281d510152c7658686d707c61c4a17bc2f716392f7e38688068f1b1c8c3c64bdb95260972574d1570232))) (q (ReplayFast.packedGroup 6 0xc3689e881f1df2154c7dd830d12761d7c2a59245103e15b48358644861b013c4108efb103e01143a68737061a4dea430c8d110c1228e2978861114615442438986914715cc2a8898a8233006c08c48a1a452291a379ca3b24522782191ce4706461bca438c81f1df23eec522486d8aa6218629784f30ae1211e2b18682908718dc4b2479f8c7629da38ec7a716f11abe08589068a33152c3cf42b995de4d5458f923f0172041c37a866f26ca41ac28c404f924a1abc56c86af0572013c96c83d91251013e418804f12720dd431d93fb00e91abe421871d008a013c15c86af11d5210e38e804513b11c7615c804f0e3a011441886af107f0a2449a46af94f6154c45481830d5d20c602288d4902f24d491488d28ff7288491489d88f33141441087a70f311c7638e82b9009e1fea38ec4f305724b64022804f11a2235438e89388ff7060c02286ae8f332cbc38e88908e9b24e491488c88e6f24f491488d88d5f235449c852b111d120e3a6826904ce35320d9c3a703651096319863712e106ce5ef832923921a2c834404f89e60ae4027875f07b21cdc297856d0366120c0228929119a15442b8881f10421e9c5978889030648ac45085030c8906ce15c804f0ebe0f640d98425245615b42818ebb0d5e3b7c13484711ad110961ec856d0a060ae439b804f03660114059875f0a5e15b475d8d35031a1e641ce878708e22ad46b4826b060e39820d9c505104220243fd881f0572013c3af83d90e6e15b40d98183168e1b74915862d0a0603ec75188310c8a109450a46458ac22cdc1f184af24dd06ce15c804f0ebe0f642b68045036602cc2818d34809f13cc02783d9122e15b425487370a06191407d8e93102e0f1c531404f87b2245c28288210f4e15b425480450e6e14bc15c8503102e239c1ce878704d2202c0c1804e90630f1c4b9464587b215b4281873705723aec1e0881714c6259c57c83c70c8a28e240bcebb102e3acc4188eb50d3e3ac42df83e30c2520c604f8eb2902f1a9434d8eb11d6a408c82c46458c8a3a4a405c88d165e234a3dec89311b213cc43041b3836622023ccc893012623623b8c289126d1d3672c82651ac11cde15c875507b24b64279830a8c7b0e1431e408d9ff6023238bc3850ee11c261bf8a8e836b172c0da46f9878202d204fd07b013d1b063538b508d27194c51b46258ec6210a2f7c37f10d917361bf921e8b570e844d0459d89da2d022b7c30127a514561c9897a89e30114496448d8812423a239c231150906fe57181be81b30ea406c44698b5e145220cc3af09190f862ae8a988117022c11d43a587220e54476437186420d943bf4341870649b439c42b9857223a2175c7e70fc213cc28242b9922201149fa42ad8b4a18943cc429d84e21cca104c08f02bd07464fe86331405046e08d9072837341242da41b1a68a18520bdc1b9007200d42da411b80562b9a06ec5612329027e81181a680fb08948d1822a808b027c02280dd06f60e8c1e182310ada01f40bd938d023505ee2b6809f008a0dec1d180dd078601f4118837b02f618f45bb417b874608c41bd85ee823718f45b3818c80fb027c02280dd0ada0dec1d183c300fa046c9c6877b15ae476c0bd411b808a037403e809f0ada1dec1bd83a3078608c434291db176606344058f4b0b460d0419a407d813e011406e856d00fa1dec1d1837b04621f7c08d83c3271a4f2c0bdc0cd01a62bec5f8407d813e011406e856d0ef60dec1d183c300fa03540c681b10f7a05ea0d8c09f008a03742b680d5031a02e47a4877b06f60e8c1e18231066a1b4c5e3881b260a24ec5fc88a910e20e7c97192b309d22c3203ec0dd008a3d2404f856d0ef60dec1d1823120161a3c0e8807d17d638b49908a930361074606e80451e92027c1bd8231074615b43bd900b0d1e07440c6860503634c140d8893a83a3027c1bd804501ba0e8c1e18f49062e060c57b852d020e24ec2798a090aa21be42b8411984620a7206ec09f023201143ac856d23b603720d8c045013e402c33793fb158a22a20d1c099133a340a08cc09f008a08c42b681a300d60ca41979375264208242968ac703a204620d1c09f008a15b40d181b101b9074654888a8836313cc0d18561013e01142b6818301aa4f2c6d88b1d0a5a24ec3378ac70a0a2c0441088ef274622120d1c2eb013d025e7d88908808b06c41b8809f008a24fc27981a30a5a23a408c88a9012e0c1c9598787017216aa0d1c09f03620e942b6804500fa24fc0e884f3009322fc1ec8048812f0e640d140498a0601e4596404586e2027c024856d012e063450e84f30a5a234402284690ae2207c4108efb0e9a0f8204bc56d03620dc404f804906f6060c27982b90cae269439b8097055a4e345ae905508fa4a9a156c56d013e01241bd81b1030603fc2798a0906e20ae432b89a5012e140c360856502de4e6c99381e51b66139c18388311b121c5c6a0409786f60e941e181830ef64e3c19a812116ba0ab404b847285730ae438441d1a44e07420d8c41916be06c405f8048823304644564439805e10e2234c8eb15fa236a1f0c3e1115506c6024809f0ebe06c220cc049013e1d7c1e081b1033e02fc20c805307b201cc21cc02d1e064af220cc09f0ebe06c405f84190d6e2e648ba4419878208940cf81b086e3027c96c8048820724cc49c837111ed) (q (ReplayFast.packedGroup 6 0x13bc2b8881f1042203c3d38809028a28443aa8c1315021bd41258a89020e043c30b829d110905160c181150ebe13bc2a792d90a5e15c44108efb0f4e202c243879910fe0e3c46b411f822a040c010804f0ada1d7c277811f0eaa13f40a2812906a637d20a2c755127d047e29784ef0a9e15c44108efb112e04541bc92d90a5e13bc2a7857110423bec40f8ef9141e0cec0678817064e1cbc12e88d70652047c14988c0823f0e9c50f936c820709fc4888115009e24b4225854f25b2040a010c18f03a6244408a804f0042060c297892d09de153c2b8881f1df2047c0b4806b065e4dd208fc5bb1151008608a913d1f5a013c08a92d9227a055449684ef074e0dfc159856d2362047c3aa8c1325562b0454085eb246607ac7e98105061613f43a486d70406093c1f58e611dae34d47708e370b5a176c0108946823f013c08a92d9227a14bc49684ef0a9e15c441187a110423bec40f87d706fe15b4119810f023e2b04540829b0dea0c7c0de82f0823f24b4119810f236215ac1d3837f028a0cbc0cf811f200208943e3927d0cc62e2499d8c4c828b15ac1d3829b063e05140a380e900c60f048da927d03610a6e46088bd134e21f2119c885120e269c48141bd837a23a20e9c911031e04540e9875f04660b1c0c184ef0a5e4df414d82fc858f054c118837b074e1d5451883350d1a181214dc52f0a9e13bc2b888211df6097444d93a111550976277854f0a5e283c7d8833b124e241a119c1151f5a44f20e9c04f04ba24b429781830535063e08a87230ada0b1c15281d313d63c2c40c8153031d074e16381150e4614bc027823303a624b446f85bb113e1c5c45b833f051a243a0e9c233058e045402781d30a5e13bc2a785711042207c4ad88090f4e092a0e9c2a506fe0eb44ac8a0d067e293c20c8a512296055486a843f051a26ec5cd926d0e16074c7c6443f86560a344dd4419890e216a19fc3ad13dd08ce163837f022a0ca43af92e1067e08cc36e8183089614bc277854f0ae2208477d8327114e477c4554233875a1c8c1bf82a502a60d8c11990d50652485c505850b16ea01747c6433f822a0b1c3af833f0eaa4aac3dc433f86520dfc08a82a50a5e13bc2a7857110424b8477d833f110222444468633051a1cac859887c867f14bc277854f0ae2208440487a70496207a193c54f0a5e283c2dd833b11d6249c47342c7822a14bc027832704fe244439182c7125a02e42a784ef0ae2207c77c8ba310d9097608a804f04ba24b2193c27f122214bc0c1804f125a0a6e45485bb11d109fe08a852f009e24b42a784ef0ae220843d3825d110e2e7c478425d89de15b412e87550f790976297854f09de15c44108efb0f4e097444188f9134e4b6447a425d9ace223a125c14d095a4b5c0af80f1067d077e1da914e822b24ec45c843f0a5e04543af84ef10a61bfc482852f09de214c37a88d5050e0a4447480d9117d045621f852f009e045449684ef10a605b637f8904822b045445c843f009e24b4297874d0e4205b40a98f0b115223a438b90d282db14bc2778adf10421e9c969888e822b154421f852f009e05b408a892d09de214c37f89070e6e240a08ac43f117214bc027892d138e24e42778adf10423bec42986f50e9a0e542a881df022905b645c843f072a1544297804f125a13bc4298adf0dfe208477d816d120e0dac9f3872f0efe1b743168317124222d20b6c92d0a5e13bc42986fb0dee1d3434a816d04ba0454455827f11d5045615284ef15be208477d83950f0e19bc42986f50e9a0dfc2a8836b27ce1dfc36e8317064a04545cd832726be0b5c12588b10832225212ec52f15be208477d88530dea0e542a8893903bf098c152837f076a0dac9f3872f0efe1b743168317022a2e6c16b8abd04961ccc9f4416d8a5e2b7c41083950aa205b449c852f15be20841ca855106d61dfc192829a82db0a9414589391df60dac9f3872f0efe1b7431683171736077c43e411586fe0dac9f3872f0efe1b74316831724320c9c12e816d06a2045402e91c885373bec11e852f06d61cbc14d862f0c7243043e748b9887e14bc027892d09de2b7c4148785053e23da438c2a506563fbc9918b0e8a1b2d24080443f922210fc49d433f89860cfc286443f90e210fa267c6ff099d228e5228bcf11b921c6027892d0a5e1d34436c183115110fe3af852f0aa213bc2b88821111e20243d384ef0a5e12b4078815f24e610fc2614861a0162ecc51381d715251ef627e80ff141236d23afc04f12591d361cf8a0e8b770e6c507457389121412175c39314650ae679681f6809f249415c804f05d61a4406a9314871f269c46942eb8f7a1d7c022852f0e9a15cc46c890906ce0e3c18e82eb076d15ce2a8857310521e1446a83670b7620c618e89048ebf1d7c3dec3d927d51d7e3af82b9030624423afc04511aa1ef429785510ae620843d38b2f111d1d3615c93cb009d1cde1b589268d070cbc9b6467f8cfe4ca228ccd190b4d0c364b6863b13090ae645482b9009e15b418681930ac61a0c563430d857215b40c985530a5e15cc40f8ef91f76158c022804f0d060c3441889d514f61cdc28c8e8711091cde1d889070526138c51788c0861b208477d88711d0e205a15cc30d057221b445142b991520c3440f893b1df21eac2b682b8861b2184454856d061a064a322d0e526a5) (ReplayFast.packedGroup 6 0xd5c07040c9925a0acc02280c921d6013a064c75f019224b2088c11116f22352064c2b3008a03240a2837306ea0b4c2b684f307b2140c03c861b02c33aec67587fd1dad05161b980c903060acc022837705a613c424084f30a0a058441087a711aa0a4c0a241618a0a20843d3852d02c2250a1bbc37306eb0acc022856d26961d921b9c2b3008a03542a387210aca0acc02283af02aa4ba42178f7686c34b3c32d85a685d30acc06a804485a70de4341416181e2250c0b0837313310ac611b8fc681930acc022856d125a013c0ca83af13864264064934913b908262cf859b0e35077e50b8ca2808b0114474807503bd07de39185672231077e277854f11520e6c0868a950b761ecc28380978f021332022c0451259016632886c8808b0ac40ef88e900ea01640224081a4f61e2202cc04f1e9e23a41cd85530ada4b642b0842f0ef614b49fd941b0ae2041c40f882107b223943d38019127a025c5898b75112615242704045a7f614b4040856d031a07dc02785490ef601141cd85530ae2506c40f810707b21eac00c805904120ddc04b822f06ea0ba445141f789e614b402787210ada06342a4877b010201141cd8553283615c4083881f04121eac04b924112650206022804f0ada0634040856306c201142a982d30a6213cc2b888211df60ddc0fb893286ef3ec446442d389e614b41cd86af28350ac603a88a8851312648a0425f9e9e00820b9c141027605ca0d9c78721964aca040c15306f20e9c15280810652152484c89f10e1a2f4c09181b30d0e1a2c3c683d9095e01cc2d38997180908261bc83a1054a2dd404084e083bf01d48a7415f86f64e3203ac07511d1053636c82b080eb01d447b413d830628a2081cab3027a04dc6bd40a5994a33340998c9a80eb040c03a80a5030615ac0108361127213c4910888e820701d4052810303061d54467814d126a0a2446b414d919e053446a410380ea0294467818306f215ac05b8a810d0e057c1948103009e0d8446a883f029b0534447415f80ea02941bc83b3078505361b9893305a64b5a081c5eb076605540814145926a2c4c44640a580ea097c02288cf0ada0654010856b07661c8c0aa842f014a15247c3874b0a5203dc880407580ea05144888183111d02fe2a881af103e1eac05f4111911a22440fb887e817f2f3c4b140818a4a10ca03ac02100ea044404084f3017e24b42798533159e20843d3814d06e64b420a6c11109e62b3c41087a70ad2055439088d90412286a05fc92d159e20843d38b13127902062178569087614cc0a681550e3e15441ce80bf03be1ca4390854709e614a43c38e5f0ae212ac3398671104245ac3d3880906ee1bdc078815f098a130c04085b90dc610b21bbc4f113ed077e1ce85510a6624b427787870ae219c441087a7162629d205fc5510a6613cc05f4111808a04443b888d882230114299839d022213cc3c3867111a504462a8853327f602fe21f857080eb056c05f81450832112c4968075244212642998a0309de454432c88210f4e202425680f102be130c0478aec817f15a40aa8a07017d01d61ce8695087614cc496811106ee13bc56787871cbe01d441086730cea1bdc1e44111925a14cc2778acf1cbe207c37a880f14aa077c0888329020e2f62225c92d09e62b3c21fc71d1041106649d81550ad2056c02280bf0aa21a7449c43c99df61cb42d986408613154434e42d39e3207da167c4f70ae505160a288e884bf233c84340a5814a152c1c1872102aa1984130881d01563e1c3c583090dca1b9c92f80f70bde0b3c16987170ad634e412f91b124fa31ac7fd40bf8a8e0e0c703938925de02fc555802b205d05164e393f500424fb40a241df83be291a1d6c9930fcd0e3e07b85cc85430a8477442bd85461c7c37e82bd0f610d0e1a1835f86be2bfc127435f87da0fe41fd8cd286872c6c66d433f80be049a19dc1311b510cd62f585a6864f10d45ee8f0c85e70d1c17942bd86da1f5415e8342863f0ca415289970c2a03b42f2880686170434888430987060d7a0bdc3890a9648b40bd42a986ae0aa496342fd8e62130211ac23522990bc62f1854c858f0cac49042c3931e11fa14ec6530d910a6e0cf8f0f1666165478142818dca49ba13fc1091696171c3b0837d0a861c841d182311026068c3ba894503120b0c5499325176621840e782b1001a4e9c5b0425d870e19742e0873c849f3a5475883f519b9092e73b8d1d08863a02119c4fd1be9089697e935b024d077e277855107321bfc0de85071519074e296874c837b2c2c08784ce80430084492418f8d0a13aa08fc349078504561478934820b153c1e44021820a00841da8115009e063c08f9387037a421c57b883d01aa0a0418488250fb616d20dec115031e3eb408f9387004206c64748145851e24ca08fc021076a04542b6811f028a1dbc7a49086828b047c01083b5022a063c1d9856d0e9614bc027892d09de153c2b888290f0a208477d88cf206e470437989a307221fec99f8af7061222840a2411f804204540c7852f009e041449684ef0a9e15c441487851f5a047c474418f83be00820b4c32b2519051e9999048828b27fc43189e4823f254c1c889a3051622fc38488f6820b271c0104103820a09c411d8c750c2d02960058009014a06e2010c9110206008408a87230a5e0de408f875f0a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x4144968afd07b2045a082c9390a62041415c88d486ef0dd44548553127249a446a4375a5b224ca181c23106f60e9c3918567082e20f434880d317661ffc22e87d124c20c0c32f8f0686df0dbc3ca802086df0d8402288f686c32bf449c435f870a3c5a0fcd417099232746e381f91b7d0d5e3428bd483a307445554329904e436a028c051024d0bf672e8e4d07ee32f202cc60d00b1063637f818c837b15540de42d98a724b0a169c4e906bd0aa62799350808b0acc022414d81ca0532091c12317510a4e1c88cbe852307945b2427982aa2b8204ec7211435026e392894480070274001809a8473391406340f586de14b407a823884e309c41238b7284e31e4c71942398aa60dd42b8423783fe07f466e42338c6a29c20ecc0a1153d074624c92ea8127024c46440dd8b8e03720dcd15b0c55063643b8b0a82fb152c91586430681051e0e889f481931e94482406b85222352024c0c90ada064c02482b3008a0084064856d00d60f0403582d3063e0632024c049004104462b689d28093044427981470a62012415980450372154c2b8881f02fa0ca49bd8719127505f60a381b900920acc02280c902fa14c47d8856d14921d64423892d025207620bec5310aa615c440f87ab1df20e8c3a6817d1ec106e606488a8828f01240a381b90aa60acc02281af06521c647a7881f26f629e20ecc10d046506e629684f31e9e3ec4523417d95de192449680b904de43220a3c0491e9e03244c4411789122472088c56d0192064a024c04900410366237827c80930acc02280491e92012406482b3008a15b40c9818d0ef60f041bc8a312132045c08883b1054a1ea489f81cb01b205a411b8e8d1c5d04462b680c9031a15240248193078228c41bc877b056601140888567085e20f40fb8a7f06b2037c71741118ada03240c685490ef6012415980450ac6044208bc56d0192063484c819306f20f043bd80490566011408b82a5227e4cbc11b87b5028d045e2b680c9031a15243bd8049056601142b38111885e1a447954049819215b40c98111127e15b43b28049022e044419482a5019213cc27e82b3008a0e8c1bc818d0ef642642d5823702fa072c06c8169020e06e405c940304e2142c398904d05b2260c29687ae83730acc02281cb074605a406c856d0ef616ac11b80c9031a0ca413e910300be142a0bed0990a8e0bf49b187ed0dce4d5a088c04909e615b427e80c9025204446fa814586a624b2088c56d0192063484c83c10ef61d9408b82b3008a0e8c0be8111019215b4024892d02fa063484c83c10eca045c159804507460de40dc80cd01a6038428582390e6249b40a283db00e5051605c856d09e606340a28ce50902141440f8ef9174622a20dcd099056601149a4827d0d1e1a24936850b00aa0f745c0417d8ada1d942a380c9056601141d18379031a0f0484c81b9207605f20dcc0cd01a60a4a0bec27d04f21a3c344835702f904460e681cf03724d24070850b047249b2024c2b3008a0de4064856d009206342a49099085e0334069811120923e4439087250e4e006c00c82dd092a4ce496d86e883730e8c1bc8b9504ee073c716844906c104462b0842f0e89012608882b3008a0b4c49f84f320760acc022811105a615b402441238e222c62088c2b3008a15b40648111031a4d2484c832f0246142c0e6827d00aa0f645c041238ada1d9415980450dce1b9409190c304fa073c8ad41238ada1d9437382b3008a1b9499241118ada1d94159804507460de408888550cb60aa41e084c0822315b43b28117056601141d1837901921b9c3728111054a0ca40c6877b26921fb478981b902462ef2088c3c10ada1d9437286e7056601141d180c9031a42641bb8111264a430c13e81d922b50dde2b687650dce032415980450746063484c8731263e0d5c3f6935686eb4dc441043738a22484218fc2310c790ba65aa92988207191c94740a5820602920d2c1a523c905f617e924e82234c5c1ab82370fda38fa064c02101920acc875804481c342649ff40c98566011406a82b3008a0ba408880c9180221c2064c02101c2032426384f30ada13f4159804502222bdc0be8c4702aa1524217852901c64be2174c2e90566011457b811101c2032426382b3008a15b427e84f30042060c84c934922764c8c67583371d16081c45f4111a8020acc02280d500420acc02283af01c20de41e18155022208c45f3865f1c5a4b1a088c31f0192153c279852d0ae220843d38efb02210c7e01082b3008a2bdc1bc81550e4203842a387390192131c0be900c81c3038401042d985b21a6c34f8ed085b33b643528ed2852706e47c887ec81c30acc022856d01c24d2c3b640e18566011457b817901c1045e39187210ec90386159804515ee045c15980450192131c070832f06f20a9471281cb150a09f411b91030e9d038606484c70566011408b832f030601ac1bc83af0d3231d47df80ad01c24d2c16c8e2305aa15b48b48764828b073c304822a822f0f04159804515ee0acc022806b05260de40a282a50306045c9b0936726be388c2328ff3169e458a0a2c2b3008a0324263806b06f20ebc0c1814485270f04159804515ee032427984810a0a208440482b3008a01ac26384f30ada13f41bc83af03060514152831f244a4d84322847726be21f436e852d2585051634c936101c3) (ReplayFast.packedGroup 6 0x25dc47e818d12fa4d543d987d905da0a8c516418d865e25f40d98a4a8257247c47e888907320832013c2fb060e0084272883c80430bec27d8307004220f47b58f49107a017417d8f8502523d541e0940d27b10086010855d1fc61e745a1842b05f613ec02e829f004e1c842a1858f078204ac09486990666038c1c180bf23f638aa013c05d053e3f8c3ce8b43085600840c684fb05f624b40eb8201049a2ac42a2812b0d324e9c804825b0412033c0278026840300847f1879d168610ac0c6820083af3f8c3ce8b430856063417d83070bea01742e48591025604a48c080e3205202fc251418d96860bec183879d06ae389c3ae85c905f60c1c85c8129230243ac8ed9053075d008617d81bb062e24b408381d7031a00821d7c3af0cfe4382185c69b0615121e24389cc8917167c7ad44898fea07c43f941fb9246079c0fd44878dc226c205fc541085e02fa23bc5e724ad11ce2ef885e88bb436c8d040018bc20002225c6c7210d112633680ff141206ac6de40f99bea03e46da443f8a26421a219c433087e370409c8ca8887f04ec0a18c9c886737147098137195d10b62168433027605046bd4433933636d2216ce8b084b365409a8dd8883320c44884417870a4ef21fec3af1aae27721e4c295126501061b38041076d0eb619586de873b37e467781311b710e6e6e78b0919890e461c8839b19120ff46b2439b87f60fe46454391990e35741ff8d5a840b031c10293d119750dde319857685bb0b74152833684bb150c12e437587ca0f7427f437181c6049a1b6ce751cfa110c68d4365883e502a1a3c39510f50d0e2588100867b1d6c27142418a86090218ec4710c2e1f042378c4c861b4c8c9ca801486171a9c7654309a8462b5204fc42f092e157404f4303883e12d204fc09f08fd0bf62a0914083bf0bf40ef81430282324217ecc9f1ba204fc6b9423384323a120a3c14705fa18dc11942fd8f3e29b216ac94b0c6a2582169c42512d618d44c042cf861a25fa150c94f1086257a14fc0911ad60d741a580990c5a3182149c35b00360b52146c5c30b921b22145c3b31059097e3608b530d421aa4771424f9c1607c465841ed868e4992000c2e50d9a07b4380800110ba443c4c6402180422402123c021092108be010848a83ff008449741fd804229ca0ebc0211261074e0108a5c836715641c9831d021607147dd833d241906be0ff81fd154d0676239847d275d06565028766832703540c541838b7e449a0b8cdc903e2327a0b6c28d0516243a0a7c5c5033904f61a2919a8233124c12282471a19045e1a182d3022e093c1f88e9c822f0ff47554115870a3fec1628256820b1adc5b740f5822a23aa06ec0810d0a034c434933c817f1574294404f82da24ea024c6ff12f101163ae89c48043012407a802106120372010c4f301ea0374027913d02aa008429985510ae2207c40780bf008a2bdc082892d07b2006426e81110a8e23e2082c0210aa202fc02288f915ee041c2b4842f02aa1c842a385290956133207ac0bf009e255a06ec0f5017f13cc29681170aa215c402788210f4e27a2027c021008a013c87584f3017e011402783af01ba012408288fb11ea0e5429687870cde035414a8f4d118d02fe02780dd009204f2027c0bf01ba01242b6889b0326012408280dd11f60e7c12f8375009d02fe05f85310e52037402481050042234447d889b11ea0e7c3a684f30f0e13c449692b30cde0c0c2178bd0822310bc84b40f5820a23ea06ec0dd022e15440a7407582a61a1403a40dd95fa24440c180bf822e01240108939115214b43a680dc81030e140a982830d0a08c41d487df1e3e075c08c922304b1013e022868502a624b402780758ac243240698080808b01140b880f50aa202fc03a8111110105c6022818301ea154405f807511be053e1d6829e81eb02fc0a740818a9210bc57d861d07c614a405084af010102fe08b8551008a01d405f80f50306097c2968195125a05c46b387a710424fec2b84195808a03d40c180bf04be01d441c817195fa224207ad401017e008408b839d0aa2011403a8a3f09e606542968370817f045c2a8804500ea03d40c180bf0223359c3d38821035d03d608b839d0aa2011403a852d09e603d40b8890e81eb0d94566404581ea04440228afd12e903d607a81110042453c7a789888223044407a802103a60e7c117892d073e14b427981b2845f14b450741d3820a24f40228afd11f50446010811101eb041446880f5114e22644568bb1132621e207ac04901e9037649681530a8e1c84217856107b20f8c1f285290c3a029c59d80a101ba43c20a7c105144503d64748553022e03d447a8bb10ce221e488887e1021a24b41ec82cf11e503d608b802103a603d4296830b15fa24d207ac4f1125a0ddc469836d045e14b421785470e421c7c1cd8553029e13cc0d780f51372215c9598293103e2234522826b121e0f640a983e307422464053841f0236153415082fd065a29f21bbc52d061705c49fd892c83a7074c08b42b98ce20c2a08bc93b020b041415c811700e90dd635a88f886df0e141628f1686c31a441d89122860723e493488c6832b2bf44894105820a15b40ca802105720d840828751059a4d2c84342b9a29e0416082804911ed0416082836f022f4d2c010410586de4d64082836f06060082082c37506ee)) (q (ReplayFast.packedGroup 6 0xc241678e9e85b7031c6798029199d0b5619582da83a30db417681d085430a844a8863705a908ce7598be51bcd05a60b48ea31d760c24675416982d23a6c1678cd882d306fc1a08ce281c3080421581ff08620ed40c585850b02160c0908ab5018611f438787072796038420d81690d8a488c9fb4169854a186c1958b9b210d03860ff8431076a16142c085830856062c1d58121156a4f2c0b4847d022e3df4070416988fa01e4856832b02d210e4119844a886307fc2c2843103fe150421f8fa501de1604751443f88b2110421881ff01de16040ff85410856062c55a847d0d8e4f2c21f8ea288b3160c0ff4441888207fa218c1ff086211062c2893e886307fc2a081bb149901064e589cd139e266402089bc885715140ff429b89960a6a206c4590911100e9968be8816f11f405b440182ca05f21ffc7bf131d0346068818a87f303bc1fc43f588be0fd21fecd2518fa0af469343fb99de0c3466c43f9837633421fbcf79068a3d321fac6b7022d0a0668f8d27061a3492104c281041107b6015802f03d90fce2ae8fa320d90fc64db86ff139d09ae31082750bbe09ac88543ef80aa437a0c6c16503190fb67e6901d045d0fae034807907d60fb4667844519a90fb6221844719bd0fae034807907d631f42208c7a87d701e40348c8087af035c3e943c7969e43fc5548f3c8137219c20983e081173f24045809a877f249446a863b12710eee0df8cc6866b1b3c19a43af8aae043440784cc87473a9c0df8ed482db22dc0b688de84a7146c12981e9037e393c0f38e1e87370fac2fe424787d6091a1b9c3eb0c0508be1f5822e869b100448d434187ea246a18ec3f712350c361f9891a86130fc448d42d387de246a167c3fb12350af61ff891a83d30fe448d400183d20002158c3ab061904ae022812a85270fbc8a94277a3860c2213ac04b08e509be206831c83071aac0c1414f8bd2053a131c2010681097e26f8a9a84830d341494209848207fa0efc201111506fe1f6891a832f08241cd40ef89ea246a05fc23106f60e8c1b1408385a60b3a01ec083007a17440ff80bf160e0f5a070c6c304be24ca05fc1ff0aba174401e900915c6114c20284030b1e038404185f500c2213c07785a7017e4ae43ad819703ed02fe2fa85d101de169c42781ff0aba00f4804801b15c6114c20284030b1e038404180610ec602fc0cbc4b30a120c82077c1ff0aba174401e900915c6114c20280ef041e3f642d286270bba037c071817c81c3020c00d803d0ba203841eb8ae300c2117c15881ff002a157428e84b3034e2c1a070c1ff0ba200f41eb855d0ba200f4804801b15c6114c20284030b1e06fc07780830396077c13a826f00c203841ec9325017e1b64259819725f226540c540e1803630949a480e1167d077e20183d704be077a044cdd31d0604e466440838106174401e801b15c609dc044826d109e472c2fa85a71036035625980cb817e07fa044c08304e6213c00d803d15c617442fa845b01aa41bc40d84b301ca098c7898b3f06f20e040c5408388a60f6400d803d15c617440df80ef08a6083c4278083057a41bc23d847d060e02e420184051fb201840ff858f06e6004c04480cb096a1b643828197127622a44748911234e0a1c33888d5212a24ca1b9c01501be05f2180c37321ce119c2738431174d0af6201854108b611f415e4083909e006c01e8ae308a6100c0df808301c611f40bd80bf08b60af6361825f03f9020e01e8ae3060e0af4180884f0036114c2018061002a02240418b3f0b560c8646a88e9060b0a1c48840838106080c17dd0ef05e315040ff417d82fa0eba15ec273060a0c1a131c4b308fa2a8a0efc6c3160e07f20bec2fb03bd05ee071906e82a316043df40f388fa1b1a032c7bf07d1001e2a1858b0e6a16243908189071206149158b4701f610442f3811b09fe0bc430990550cae17cc0be817b000e05943df8411123601949fb88f1121a0f1c0798da280cb214413e843d0149001e20884ff1eea03a43df8067000e0544131843d00ca49644888515120a23dc49d88a9057a2352131c27d04c5001e033800700ca085c131d3f70efa237a033c911064223da032c24b11c5001e208891b10a2098c13e9259087a0c6c032806707760fc468b8d55000e373a1ddcd151aa6001c6e64065998a32a4661806518f10bc635582f0875f077c41981350272324a104c2090286405208bc1170856246a1cccde50d4237ba1c8c48512350e0e2c593ce85f704cc09d8137192d0bb622290e8854722ec48d428d82520292104ccdb02763282100c54303fd078e14683d683c3013c49641d78ca249ec94b93c683a72f2c93d406980d2246a0e8c36d1a2a110468b41bb878e246a0d9c3811485065e1dd83bf06c506369d393b482df10bc24b855d0d2220f423f80d315e904ae8de84a50caa2fa43ae89410a8615740e840c38ab619a2013c895116620ac45b402180420f640134041872a0102013c1ff1fc61e74013802109ba045c17d80c320862b8c1e88019017d030e7f1879d004e008408b82fb00ba17d40f0820f03ca078c131816f01aa061c3fb839102560ff406180170f363db4a118e2712660ccc27a82b304e2065c71c80c682571fdc8e1402783a6063401381871215009e17d8027030a0c5c095418d820e06ec17d802700ba17d40f08a67062e) (q (ReplayFast.packedGroup 6 0x49ac9074245848a249216dc3a90462052e0a5827a856f3d8c0ff42078462481478b4189831207fa000c61b0002184a0f7c6eb040e07ba15acb6b26fe46d214ec60d05390aa68d2894d022d0a86217856103ad09d67c78009213d09be90193810d9109a636981cd002909762a1875d0b1d09664b481f7092e10bc7b18a5f150e3bdc0b7901f07ae284a124c4ad09da17e2122c391126508e67608e99061a3ada0f3c2cf037e32ac0f38cb8838307040a3421784e234c44f941fd8386077c520831d1dad077e15e83411d51070e1fd8cea83830b3c0df8cd6832306440e08c1d057a2a720e0c2cf03d22a920c8c4411541056e0ad8191038207fa0c8c55914b224120adc191126607fc3b1815b127e11220e0c187115106461bb892482db06ec492416ba11a43ca049c0931109020e11d8c671f65019e2228a68809b1c8c2b58528804706140ff401d82da0a5c499400182d6183c00c8067010617142e185bf0b8207940008ead1dde390401491d10f6e1fa400e84711ad90076756800503ca11bc2368eeb04ea39a410c8b4319ea0d040c08edc8003019c306808302d616fc2e0860f0b86171401181e508e211bc00082191686013466c8e211ab23abc00e826906150136236846f0032013434d8cf718de0d0476f81818afa07fa026c1fd092e0602000c1e5044609f43be8ec7098e077c0008e0f1cda39ac15b82450d36275c4908a348003013400085df04ea06440e187c105ca35c2000cef31c8635bc00081c11dea0b8c3e08dfe809b1f0c3e28f6d222a1f240268e4283bf39446ac8eaf009a442413a41918bbe09d486b8d4482d7183c306801900ce020c01185c50b8616fc73b8e8f17ea38640f287c90f6e21240b58219199a0d04745846f08da2d0c748857d0d3607f20b5ce4b009a11bc74840678106008c2258e810b8a008c22580830b823b3c2e18e9b0b7e3b2430681ff05fa44e40638067032205ac10b915f1a59019e30685c10b7e17142258023010607fc2e182fd03be019a10bc191155d077e89c844d222e3b24767816a810707fc2c6808280cf106403382a524a9020e04181ff0eb618340ef893311aa0a5448841df8b8216fc2258023010607fc3ad845b0f7606ac0338e7e810707fc04180230896170c2df860f0b1a39f474b858b1d6604ec0a083411bce36a487c8cde8107183c84481ff0b1a171422580c703be170430785c3010607fc2df82fd042e03bc75b82b71d26299401188f70f7618c210bc5bf0b8607fc17e85c50896031c2e089db04ba02cc10b8e930322349210bc0b30aea34ac25c8d1e83bf008c22585bf0b82183430781df0eca1db41be826f055239e20efc0230896170c2e0858d1cfe39bc25c8e788323111c0c6c24913e5020e011844b0b8616fc306860f03fa020c2c681fd05fa39bc0c0c1bb14d105ce7378e79068233120a3c4731d31020e30681fd0046112c2e285c30b7e17040c0818d146a077c49087670b1a061c0c482fd010602cc1508a69028e0e7c2ac82391a6205cc4fd418d8c1a17042df85c30b8a112c0fe82b30b1a031c17e82b7056a29a474c8dab088e063469541818b1607f2023c34522e1008e0118181008e085c2df846f032209a41328e648323011c238821708de09f447440238046011c30791e28047011c30681910046060412c8047042e08842e281e5198232d43e487b70fd209d42378cf6804709642e2860f068238dc30782590682085c7308047048a008c133c46f1dbd060612c804708e218343078267068206040c88d688303183c306804705b6099c10b885108e217142d481910b1214046a58d511a8a135412281811ae10b6e23885bf032235b2133c259008e11c410b82210b8a16fc0f28c85190632343e487b7109211bc0268c8e84b3011c2e185bf0c1a0644756860d0b86011c0c889330d3626b20c8c3c10b1a1dbc0c8876c809b1a6c31082670bbe19da023c047009a112c11085c310a209646678d970262376a12cc047009a13a422585bf0c1e166c12c82db04670cec11942db8896085c023885104b201342e280c70b82183c2d4824509fe135416d84bf08f50b6e6c38d77030236b212cc047009a112c11085c119c212fc64a40478b8a112c11085c305b6031c10b85bf0b82183c2cf81e5019e11cc02384b919b5011e06783411ca63acc40087b70fd2011c75a847d1ab607045bf82e10bc23ae48038168819f03bc749404d8c1e42f42e185bf2282183c0a48019019e01320a4c4d30af1033e2e285bf0b8218341a5835d01321cf412c80ce809b171422582210b860b6c0638217062e16fc30785a903ca0ffc242847f090610dc18c885102923a5c667804d1bb50c6672b8e5906171a6c420414990a205246f38ca10ed6106a0a4c4e901d217dc185834d0a7a0522185c04d1abe3b1402385df0f8621cc7b68d29063200cc0b28aca809b0134122884127de06041858ecd09aa3e22242c77309fd09be42a84a8832309bc4ed8190836306c4488447b826237aa239cce106823ada22dc7532271112e225860d126511660df830919ea162c673444b8c1e0e4449281ff0902170c2df82fc85bb0b7419c444198321ff461a443f888210fc18482d3199111067378cc5063a39ea21fccc30ffa39ca218cccd1cee0c24740441b9bd20c246f0436d86da3a7c15e8ea486db0c741a08ed085db) (ReplayFast.packedGroup 6 0x7fa1a7ca5303fd011602281fe869b11ac0ff427f84fe07fa1a5c62503fd04be09781fe868b27040ff43438c0207fa19dca4103fd0cc633281fe86371f740ff430b8fee07fa17ac5d903fd0b8632781fe84a309440ff424d849a07fa16dc3e103fd047608e81fe858321140ff4109821207fa157cf7503fd0aae58381fe85332ab40ff428d960607fa13ecab103fd09ce4b481fe84d32d2c0ff4229a37a07fa111d00903fd084639d81fe840f156c0ff41eb89f207fa0eac55d03fd073e3ae81fe839b1d5c0ff41cb8abe07fa0dbc76303fd06563b081fe830f1d6c0ff4185830e07fa0a7c4a103fd053624f81fe8297125c0ff41438b1e07fa082c58d03fd04062c281fe81cf16040ff40a58afe07fa02ec57b03fd015e1678ed080a712cc0f5404f83fe42b4015848d1ec5009e0ff854502a608c41c28189004e013c029930d00ae3dd41628f3507520aac1b1852105ea0c8c0ff8b39152e04fc5f1858b17ed015e0ff804f031206141c28231217e095c01c820680a72adc0ff802700a601740c4804f03aa0cc41c281851eea029406c404f83fe009c0e580570c9e039c14c81ff004e07340e58057009e039c32792e3020a1b4c08081ff004e07340e5818500ae013c073864f070a4b8c08287830da6062442c849f136a42fc08b8b691ef104160ff83851eea0b14272917281cf07fc0278057237a009c0e681cb0da6061407381050286073c1c28ac8828707fc1c28f7502860b12082c1ff0ab63d5c17040e783fe015c8de8027039a1b4c1c2814b0cda353c16285d2809f07fc02b864f004e072c0c48385030a04140738f79041e04a4496831b009d039e0ff802700ae04140c281cb025207340c48385058a0534073833301b1039e0e58129039e08445e2922309660abc85f80e6829b07fc8de81430297073c9118bc5042621ac0ff867b17fa161c361414389660abc33686da820b07fc327859681b342fc0be408d893607fa02bc1ff004e073c0e681cb0da606241c28231030a054c18d8333020a053402b851f0a420d8c139808d0962038c259871b0285015e0ff81850312041401381cb039e0734369814b053207fc0138105039606140c486d3039a073c0a581ff020a009c0e587150ab606240a68333039a1b4c1c2854509ca06dc0ca858f0ece015c06c8f79029e045a0cacad30631052e0ff8333063606540948f5709ae06dc0a58ad30b1a2db20dbc03d091a4284116414b87b2052a0cac1ff0a8a054c0a1855b09ce13e40398019000214a4116842f0b26213c21f414d83fe041401381cb03120ccc18d81cf039a0e141188185069e0d6c0a6856f032a2d241418268832b07fc3698385030a3dd47c382c5055e1c4c0a1855b09ce162427c81b7029701cc000843e8287013c4964105804e072c1c281530e460ec4160814d0d220c2c7a6402783fe0b6c0c48333051a052c0c2802716da2bcc0a14027832a0b6c0c4833302960e141188027020a3f52013c1ff05b60624199828d0296009c1c2818502a61d9c160822302fa399c41e422380be3d620cac2db03120ccc146814b004e08c411582290c22088c5b681c70329088e16d81890666052c369828d0446406c18c422383fe0b6c0c48333029608ac11486110446006c369828d030a151413e81430b1e156c094427d804e0e141188eff0a1908a60ff82db03120ccc0a5822b06360a3401383850462061413e833b06862e0413d8eff0d6e08a21a1cccd1d160b3c740433b83fe06240a5828d05b60ccc13e818523660c660ff858d028509f60ff818505b60a340a58189066605f411185450036054c5b68b8104fa05ec0924143a4262c140a1918a861707fc2a2815320dd0b8e47d882b122904e62ff81392512329209cc13f027235ea170c34309cd0a360ff858903fe052c16d8189070a08c40c2831b06660b8c7c3858b05c207fc2c5833309f20a32171c1ff05b60624199831b004e061417184f9125a19b409481ab06a63752171c1ff05b60624199831b02960e14118854503fa0b8c0558c2508c6113c21842e384620b863058430845342fc78b41fd8b1607fa052c58b0149052e0a587cb0296104c3699072836f08fc4278bc48297052c0db86d3136907d66cd8ddf026a3a720a5c1ff04620b6c0db86d30506009c1c281850a8a054c0948055091a052c039801506aa0f6c0fa827d20de12cc06f8229125a0d4c0fe422990d614620fec92d27aa13b46ee8df1097e35e20fac1ff0aba15143698ad30b1e08c40a586851dfd071e1d89250836f07fc16d802703120e14118854500f24c341b0824d01ba1d9a013c02705b6036208dc9ab03fd036606c83d9023503660ff818906660c6c1c28229030a24b4044c1290e2a013a013c2bb01f607fc06c82db03120ccc18d83850452061411e8545004e17542cd85e70be20f7c115892d02520e0c0be81b7011207d421983f10b62375c6658e49021e071a013c1ff01b20b6c0c48333070a08a48de81850a8a009c0fe89c90da60a0c12683dd07b20054094871508023c5c54987311a9d013e02783531bad07f60ff802714ae0362013c0d905b606241998411045607fc0c480d909f224b416d8411066606148da802681b307fc16d818906660c6c15d91bd01f607f42a6843f08e203620fec1ff01f60ccc18d83850bce0b8421f858d03f90b860ff858b03fe)))) (q (q (ReplayFast.packedGroup 6 0x1840a582f1016a44c486f902a807b00f418c407583aa0bc40a1818b00ea029c3b3400f83aa003c2088352801f06140c480b3001e4e9c96a834b06f6068c13f8fc1144e204c0e481831dfa02fc5d993e105f240ea04dc2db01360f6491880d7171e03f40be420f8b96083c9508f4320310d2e0c480b306964b52164c2c9022d0cd62e383348633015c55482b6846f2bd40089100818f08dc06342538bce000206fc0df25e23fcc01982b6832f4bc40654105820a05f40cb8777063205ca0cbc10502fa052c0cb8173059e07a401d90af199104162468351037e094c09a8dcf020a3762129c351061a06fc03c81e500aa436c8798d8d1b2233f4237821908e2364c6c182531a750d466e681351b160d3e02a90f2823f0d4408f433181de06ec73881371bb904fe25884fe8233096c08c813e839737cc0fe8e0282e30cc41d882e1069e0f4c92492d9066e429434081cd039607ac0a28129093a026c0b888be87a71a040e6930e868f0bc421793c283974b640e681cb093a050c215833103150c9e276815c85033e5c0a141b9a4f606e2024c55500920d1a138c25b04e105fe0bf828080fb01f419343bb836e1b1a1c1c00f07d23e3c2cd83d3022e4f5c015838284e309c446a43b1839a1d1a104c20907610e7e17880c106cb147490a82d5001a00241b2439d86ca032a1bfc0c105910db666c87fd1d510d5621781d50585013e02a8fa3009e0aaa1a4cded05a637e218ac24910f906060c0893a85db081c0f5814285ab113ca1141999e9e267c059418d917e0c944884181911e056c49c413f83a227ca03fc445031901ee02a87731f45001603d8005020a33d2002c005020a01ea002c00500f60d042038edc80f7001403d81fd19ea001403d830903fa3b2203dc3c5073e01ec1a08cde80af0bc40a59140800b001403f8199030204fc0a5827305fa00dc11990af00ad08ce0a582fd085e0bc420f80c0827f01fc09f81819896301c2e19384827f066403f823305aa0b24002846d03021ddc7d28ed1027e36da16ac233020a3ab2119c19904663a5c17681fd1d5908ce164819900fe0f8c1198be50eee3e946db81311bed08ce7d2805780ae3af20ccc07f19aa33b42e183cf0b86296c139407f80fe33540cc8ce703d2337c1198cf1029627b2119c19919ce07a466f814b0332339c3bb84bd193106660fe8cf480ff1ff403f82d504660b24002819884671ff415e800509a208cc2038c23019508ce3bb83cf0b36101c11942d58ffa0af475981051db9099626880ca8333101c61180c184e6032c01b83d50b3e166c500407f8ffa17dc1b684071d2d00c601891fc809701e40f2848d00aa01cc86d802f0332086415b82d51a7e361c6cb8d01018e01fc132804b01823b6a16ac24505aa05b467f42d58d2a249422284431b3a36146be8d3d0d56012c12184a71b3d06666c08da71a86366c0cc8d0484d7179c0a5827d085e1e5c863835484a7177c43942398bce053400041f586721da419b41ed872a03aa0ccc5bd048606620efcd9919a204c46ee41c385420bf20d2ced71d460b4c75d407d80161b1a03dce9f073e3aca03bcd491c6a38241358e3280cb070c0ef8ed7063a3a8a031c06317da1ff41ce405d80b60192012c96f166a32ca005c3bb020a07f41f0805500ba002c39885c7020207f43168019048a43cc03980790d5a1ba4336907101de4af420b83ad01321b44118830720de2c5c012405d81de002c39883bb00ba040408281fd003206943568c190b8e508c9f986e91e7e19b483881170da23f2402a906f086e0fa44e8807700f63f8c12990db00f901de1bf843900ee46ac00a41a59096002a0ccc443033101f61408eb11ab62524729400b87be002c2cd81fd077604142e4811700aa0fa42e5859f020218b400c81cd039e1ab4329809921b643cc0d2906f07ae137403e81e9037e07d203ec07d124a235422182431c39069608b90f300f208e40d282d50355069608b90db00e61c4c1eb89d12086008c2ba817f81de01f669082d31a5d00964aa85771441002e1ef81cf077604140fe800b07c2238402a807900e608540d281ab0471002e0fe810502020eec1ef81b7039e1ab41f088e100aa00640bf807900e6436c879807d0016009401181b3082e0abc199905306922a2c91a87d2804b0f8402a807900fa43cc86d862d0132062c99f81ed280a009419041ed8fa62ad41f8905282ff04140fe823900aa073c1f4847721b601e487986f103550096012923500e6436c0f6817f00f243cc03e831507e31bc419943df877604140fe83df07c3508c08b43df848a0eec08281fd07bd0f5e0398239005a0f5a1efc05521e6123411c83d781de369425f8e928777179c35b8000819f06ec06741b98b4e19ec0dc42fb969e213c05182fa874711940ae421784b6085a0aecd311249044610383a302ba04420f3cb4d03ce30321d1c2f102b23c5211cc239074607a41698ea0838308ac01e822c82e705cc0e083090775070666182cf1ce1051e0a381c119d20c2475043c78d4224ca12ec03b1ef507fe12e81fe84b309640ff42fd85fa07fa1d8cf3b03fd0e7e22c81fe87230f1c0ff409b813607fa1c1c3f303fd0d864df81fe82df05bc0ff415182a207fa003c00703fd04ae09581fe86bb3cf40ff4355a1fe07fa1a9c46103fd030e06181fe867b0cf40ff409f813e) (q (ReplayFast.packedGroup 6 0xb0a032c031003e3e94098814904a61fbc00c8b5701da018e12982f10d56471c86c404386120db4021804f8eee018a021c03109fe315400c8264806300c4019c1690066010c0278ec3059e33ba027c2bd03d2338a021c16902c200ce019820702860bc47d2403384fa09d2018c23900ca04e401d80ef00ca053476b8933017a001434b8266803f007c6f6814b003e37b4046801f1bda031c0188df9061a0af46f18043194900c600f8ded0062109c04a801f080e37b2018c01f1bda101c00f8ded011a32946fa8341027d007e00f8de3009e038c018801f1bc610242028df9027200c400f8de3080a0294126804f006609746858dfd0d46019a052c031003e378c2048ca5080a120434a8139007600cc1058d0b06e620dc3fc81d5045e050c2228f7b1bf900c6027801f1bc602946fc87fd03d232940188df4814b013c00f80e31bc5013e052804f003e378c5c18b850bce108c65282cf1bea1fac07e86ab046503f605285e7003e378c0278b851706108c65282cf1bea05243f5848101db0bc41b286c4814b013c00f8de31bf21ff48478ca4809f007c6f1840504f9007e07680a505e2007c1e2848117060c2465285e7009e070c00040ed803e104413e80a5803e046420a8119037e03f46fa401f803e1aa46fc401f89020d246fc80a5087603b4652801f07d903b6052827d0902104c1a440a581da37e424086a90149030e08d93d6814b37d449986c70d9244b46fa80c3014a12e470041418d520a4a08cc0ed194a0c246fa824d0d96342c21584bb085235ea071c0ed090207540a184210b86038c11140ed81da046465287fd061237e409fcfa51bc5046607680fd890200c46f183492252380c02a807921b640f410c8d0b1bb20c446e5844305ca23fa076c413080a378c2088df90d5216bc652801f0416091c40288030f2220ec168839b1a8a175c23e8dfe81c700ec09c403380662e0c5c28165032e10a2063c4071be902566fa809500f22b4c246802d1bc635ec1868df9044205046ec40959bea32941a082bd1bc637e404a8138816b070408b40b1901a0b62052c6230669018623c8fd6807b02d40f785e903ca038c53e80c700c240ec1d4803d014a10447cd88510f9a0064187805d263900f607181ef03ca02d453e903b0752033406390c700c2073c0db86b7007a02c407681931e9903b60f280b5218e07bc01e80ed064a29344ad8a550a56279a076c0b3023102c604080b0819b033493840b18856008c0588323054a1fb40d940b182e604641ec80b11a8e1002071c1ef03ca1a1453e40c783de075405a85e903ca29f436285bf02ee4a5c8db903b069a07fc16d842b04da064c2d58448817706dc146407583ca0ce415a405b83fa1b1a012c14d07750076063801d00120f741ea80c7003a016c15581e501da431c00483dd004a029c1f3807507ca00f42e88aeb0181029e2e481a6804b167c1ea401d814e079406390c701fa0f6449683cb07b601d40a5829f019602ec25985a701c6101401e80ed236a0f0409f842f166a00748ad81c7264a09ec3ff83a907221c6c0fc80248177052c06381e5218e03f401e80ed027e0f3400a815908be0bec05d893282b3031c05381e5218e03f41e68015007a03b48da83c11aae05643258ffb0c7a062a00ec1e5003905660f288ca827f031c05381e503aa431c07e83db00ea0f341e580ed007a052c21782f1036e0a7c8da80cb066e04fc7e486d51a9e063c0ac86591195056605381b703ca075406390c701fa00f407691b5066e0f3421782f102960a7c1ed83cb027e3f2403a80cb0daa353c0c7801521b2028c465413f829649ec5ee86c281fb0064063814b085e0754178829f01fa107c1cf40fd829600f40f280c701da264459a80fd027e0b3c2298cb0827f39540f881f281fb26440f4820b03e503b602a9130818f052c17881e520560fbc06380a7029607f408b40c783ca179c07640bb840a2cd4354824e814f052c178827d014e05640ab80bb0c5a436402b803706ea0052053c27d03ca0dd401e842f05e2029c0639131080a10341ce40c784fa07941ba803d02960bc4815831921be07ea056c3bd135d029e13e803d03ca4dac20680cb027e1044081403d8296018414f85f5015a00f403ad2970796006201ec0ad03ca29f481d85f5085e032c03a83cb079a00f40dc84b3031d00f60be81e514fa029c2fa8c6315ee00f418f818a807b079403a83d9125a29f40a5803d0bea029c0768061015a44c406383cd079605f4828883d18c62bdc065903b14fa0ea42fa80610316076400984b322b64ffc9fe82e3021a0f1c8884075829603f40be81e500c202b42fa80a714fa414441e8c6315ee01d45a1417d83ca018405691310bea03b401e814b03aa0bc414f80fd0df2050a07ec1e500c202b489885f501da10bc178840501fa107c5a140ad83ca0bc40a580610bea03b4815817d00ae18b405d842f015a164420f8b43082600f40fe82e882fb437c08b40ad80ae197c2e3859f02960bc481581e5014e018401e817d00260034056818918ba0ce20bec1e500ae18b405d814b05e240ac2fa80ed00c210bc86f80fd0606032a07ec1af0352082c3f840ed84d646e435985bf00ad029e0f280a7218e079405385f502960bc402b902b0b7e46dc2df919702960754178814307ea03b205fc0e301ca0c3a053c1e5007a) (ReplayFast.packedGroup 6 0x24b40d5866d09da3a22020c075000e1a1401e8025031500f60ea814d03fe001c170803d031202ec0c0403d80ea062c03a81d5029a0a0435b805b008e020c0ff800705c2022401e833701020104035891081131a140ea814d01a60374868935a807b01d4023842b02a607540a682810d6e001c34290df007a2af4040836f267a05ec06c403d808e0534780803d117d020e03a80070d0a0c5c19190a5054a0ea499980cd031641241c080811de1011e03a80070d0a355c0418317064642941529333008d020e03a81d5029a0a0435b800701060d7c00382e100ea07540a682810d6e09cc0ff80830082431c49280071aae05340e883eb06720f740074083831601d60ea814d03fe001c1708023030a43ac8ed8911111e063449d8939077e07b202dd0c700ad014600381b70d0a05348bf86c3022e002c1ee818b0506009c11f800e808f062c007c42b0365001e0038185031a001c00780231222223c1d2820c8077055404680ca801f05340b881cd051601e4019802d09b213fa003c14d03aa020c00382f1085e19649f6828921b21de400792f3036e062a007c67d0d62431420e827c800f003c003803b0d0206240c0403b917e29f401d81fd00a207ec023803b014a17148db4047807607f40288a7d020622fa01dc00f029a01440ea82810d62020c08b8277001e053402881d505021ac423a8a7d01061ab455e81a3014a0f641ee88bf05220ce47cb818b0a521e3c01d837103e900ee023813d235e06b456d82c4801f00ec0b8800f07b224b402d8337214a022202dc03b001e29f402d83d907ba01d449684ed162e23a203ac08303160e145158f97029a01449188fc1105e405c12b807500360aa4165925320dd016e04a814d00b50256208803a801f00ec041814d0776068c208814d036e1b14041837b0776062414c800f07ba035c7e0809b04ae0ee413782bf036900ee0528083029a00ec04a81b70d8a194c30c4095812a053401d8a7d014a020c003805103aa0a0430c90c5001617142e0825b03ce051c0c590bf090e0e1416e9344812b053401d8051000321440fe8000807700ec30f802e807700940418051029a045c1e8814d0076035c2878094814b01440a683db0bce0f8c27f82c8812b105c0c540838106022e00e88be8107232c0c492d9000e2354474828510fa23040ad88c2800f01441148083000e232c1008229039e0824840814d02560624134810906fa0f0c01e819901fe49bc36783a11256102c68381dd19f60bfc67e400783aa05340ff812b0cfa001c2f383ba800f073c0a68006810707540a681ff0256073c11480950116168c2cd85a101060294003c18b0d8e28ac00340a58402073c35e862d0e4204241be83b901323f3c377408b839e08a410081d504120ce4134810906fa0ee43168643011502560e782290402075433c867d04c60ce4134810906fa0ee4316808ba4de02640454075855e0bd419c82f280a301e4209805100ea06dc014407580f212341ee90df056e05348728a7d082a0f64496818b064e22fc17a807480a34dac03c83d900a102360428521242a0302042c00d0012502a03dc2f107c60f94325864d0152119a039c5250a4e147c22892fd006e278a034c45d00e5019601b901080c701bc036801480bb0c1c950832d061d014e39280d4809f0bc402981f68097021412a404389ae00b2018ccc31b1604c46e640039db6090c7e58002805f07f40164029805a046c016840f082a1024014802f1dae3a8c75d842d03aa0d4c2148030805300a4017c02f225900a60168409082a103c75d8ea31dae010c0f282150436398471b86a90282176c5dc80291a6a11a46b4843b0185010e01684151dae1024751840f1d76015486f8031828234d2017c3d9005b012c01780430062007c0279287005a101c237805521b6018c02e8d35026a3422031ca611b71017602e8b7b1eda20d40318eaf061a3b7a031c5d70d3e17ea02ece21061a38da027c02f0062013c016c02d15a5013e017801f080e03e409d8424809700bc203803100f20884027801f009603e2027c031005a2b4c017404b82760412017c031069e00c403c802f0442010c00f804f01f201e411085f70032015476390db053e0adc0a8804b124a04cc125402f806201e40218019003e015403990f321b600bc02781a501ce01746188b1100f60854091405d8086007c018805521e6013c0d280e7003201741698c1500f61b1c354893280bb010c00f803100aa43cc02781a501ce006462a807b1dce1b1c1e3404f826a368c0df8dae80871234018c031080e00060188019000217dc0218ce315720b4c66c804f01ce13fca1187730d7e0912027cab900b9010e2fb8019063a1ff474d8c310086013a02ec0190087099427f4001808633bc2f3804319de00047d2816d19b10006018804319de000455c801900ba052403340438062010c76180650fde2fb202ec2f10bce018c0a4805d21a1019601882530d2a179c0a48c310032007c0338069026e2fb421880e700ba12146b1847f1d9a10dc36285bf087a396c2ef8fe110e608f47728d2c808700c400f804300ca179c0a482530612305400c806700d204c409b8da3086245bc0738e2100ba121423f8d591d5e10dc04680050b6e2e5c691408d8d2a16fc21e8e511fc2177c439823d1dca348a033c5e705e20bf421786ab0542))) (q (ReplayFast.packedGroup 6 0xd401c801f007600f449f818a807b075400181710562433c24580608077000c03980010f8e509c97a401f80720004195801e8073000c06a8029005e01cc003867d006a0374008800d002618b404c80cd001605c400080ff0cda00e48cf8bdd2446172c11d803b0a42039401e92f5017e0ac48e6403d815a062c1c58c11066500ee00180d500e6001c014802f01fe19f401a866d00722f7400580dd02e2000482587c700760cca01cd1731a9d00d605e926f01fe12cc7ed4029801600a401a8033125a008c0c4805b262500d600f8031005202cc00080030072018c01a8001219e062c196811f247900e600f8031000601cc00380d5000200e4867818b065a4e3487a822d06fa083a014c01f0002057c017800300e6001c014818a803f002c496801f021e241201dc185001100e6001803580e603ca018c00100b2000c039800701aa069c029800301ba000402c800300e6001c2f6800b08fa005c202841301aa24b4069862d013219bc06680e702e200c42178375056e00840508039044e08ac18b803527ba0cbc46a891106ce277c49d403980ba03140c5403381ba000a018c1d50bd610bc7eb402f8046002c4968083003d00860ea835b1505005e0018021029a01cc06a8007014e005a010c1d5004205340ff800306a601cc00080d5000e414c0af8281005311f4867402183aa167c0a6800306a601cc0038685007a005e014811680170f64001400983c20142002c6ed056d000e010800309fe0014040827c800b07540a6800309fe07fc010898f014a0c4c45280890706002a001c1d50012008405280a9252e022400081e5029a1a5401d80ef000602cc59881a3086a12bc0178033036e1adc08086b10316001483785291b6210dc44e8925015e2c5c0dd8017006a210470e402f807602240018b31029a0102001c0ef00120084044800103ca00c40b5821f005e135c01c8db51d4638dc69a80f10376000a01cc14d0d6e0412017c021006203bc004814d005e00a435b83a2806300ec01080a50112053401880ff017a00e401f800b008307f4019400b924a03bc00480210002002c1fc821d066100fe01080a5011200c407f80bd00760f9404880a9252e054401f906f069a12bc35b8435008100fe0a68101006500e601080a5011200c407f80bd00760f9404880ef01524a5c26e84d71f7e036c01c800b02f20494070906e801709c40058183053100c601d80ef001200840a6803109ae00cc35b815c806300ec1f280910012008405280a9252e022400080551f3605440218925007e47140dd821d042606845048311006235d46d08cff05ce024a02ac0ef02da077a021c03b07ca02440778009004202940549297029a24940dd81df01ce107c3b984370fa6173c00a403b83aa0024010814d07ca0a7c033400983aa0084052814d1f4a42bc8e382f10012026c1f4842f0186100c0eb402180420224246803b056e015c32c83288077008402a806903fa010c01d406981de02240108b31091a05340bf81a5001601a42ba403b804212340448001029a13fc376805506260adc0bf8fa30b46166c03e8574804302240a68019021600cc0db81fd0316008401d82c8804302240a68033036e062c51581fd0202042c00c83e300422bdc03b889d060e11f413c803700fe1724060407f83aa05341e781d3020501de0858453044e0002010c1d50112053401981b7031628ac0fe81010216114c00c800103ca1a5426e817902421e8c06580f905aa11d41e883cf23860084199800501de005c2d480cf056601dc0cd87b70fd2023403f8cf91a5e344c63f8b871a6502360a6857507f900ce04680328217053408b81fd054502260ea814d0112073c04681fe820b119410b410385e20c02079c14d01e503f61008e0480bb017453e40f9845a0002076c2f1022102161e68084809f055c02740e3829a0a7202cc14d00b10376039835681b3136c11b404d82aa013206bc2f103ed03569c7800081a70bdc00040cf829a1a4a066c14d109903260a78166818f052c8e740c382964362060c14d0d85014e0ab8052817b073c10440bb86c209fa054c60d000102963038000813719649cc8000812b0d0c06740898116022449d81d5085605340e68143011b187c016408b804622a2044c1890002156404489250a6a022c4748911127211541b58175050e4f248c188f705d6235431686dd058e2412045c5590002244449c845506d6022a044c5590312000404488e90f06244449c845527f2022e47b82eb019102260c493ed060a2352041c10d115102060a686b106a901e635c800080eb017c81240738c220002038c5550f4e2042035c16501bd016e086801e80a305140948715125a13b40e5403d8002076c01e884f00122df2023c905021622a201ec14d03c50096215815309163f5a007cafb0f7d001e0a686c6800305340038685001e0004363400f83fa003a000c00f029a0b7c2088000801f022c01e80070d0a07540a6800f004a04b49ad92fd022e0194039847e804b01d40ea814d000e1a1401282811c4e002c1ee90df00a1003e03a81d5029a001c342803d004a0a0400782311c4e002c1ee8051231e01c495e83f7004e064a007c00700ea07540a68685007a009414081ff001e01e40058041877e0012007c041000e355c0ea814d0d0a00f401281ff07ba0f6400783390646) (q (ReplayFast.packedGroup 6 0x40018007042224e40c4888f124a0ddc4994007922200160008005076a001c49d83450361001e0008933001e00040028003124a002c07d800d125a0f6412281bb01de001a006c001001624cc01188a902a6001439092ff1056043448288f70d763c2c474400b8002223c0028387072a1c841da8003124a115c10688f7062e063420c82a51e4a06c2002c0011266000c492800b25a61eb4437853b0f4e1f9414a89f9052e001446b400b801600044998003124a224429d886f0f0a1c0c14b829523820a3c43e8951110a0674440400b8002000c492893300160034011893906d614ec432886f0f0a22a40ba81c5135223a46888904801724e400583930115002e000872302a60ed44998011052a0a5c46a800b0361004600089330006249429d886f0f0a0dac1da8419076d00360008003124a24cc49e853b10de1e1414b8295051e230c46c88ed033a2052005c19d1e16009c43e400786760252002c0f5120e067446040038016001c00183b5000a003402b83cb079a00440638235031607540aa8013009e0d1c626401387ba192a006c001000624cc007800d00060ed4003800b000a10bc39182f107b20f741ed864d00a6004c00a815507664d2c026864b0042012c10180df14d5005600183b5000e002c00283d907ba0f6c32680530316004e4968003076a001c005800505e210bc3918153004603240558f87070a00842768ffb056e03a47c58363227e0e34454841927c9003600183b5000e002c00283dd07b6102415b802b001a004600888d4801b028c3268053002900160068013096e0012009c00102960b041788253022e0644858921501ae021426e80d9095e0f8c335864d04b10036000814b0e46015c13991c7006e00340c880d706fe05bc25883e500ca1424843400d8dda09ca005c001001624cc0078002801700341ec801300060ed4005401383aa003400183b505e20554217814b07b20c2c3d184af096201ec1904011800224cc14a8002801b000c496800d095a00444568013002e224c16680c7127a18b427683af10ca14da00bc00d00060ed44968011091d004e000800312660a5446c40118002000c499802311260da412480b1078a1b7415b8057011e18b44ae893d04c2003a006c001000624cc006800f852a2352006c001000e09f400183b50ece0754178800d00460554217801d125a000c39082610cc20e1c04e80cb09da3f2402b806b095603f41e28315037a0eb4482400d9152000c1da818b0002000c499811d052a2194496800d001e0b34063862d013e02e48d386710a6e23aa007c00112660ae4462400d800224b40018933052a044c00e800d115e232441587a5118d0036000800704fa000c1da82bb0ecd001e21782f1000e006427f800d02aa107a006c00100060ed4003800b07922352005c14b01a1001e0f5892d000e22a42ab8003095a13a40868517012e1eca003c1eb125a10bc17881fd000e013405b8a8104be185a003c93b0002000c1da84ad003a13a449981bd052a235445f800103624e94482400380062444005833d125a0614454821112720624447853f0636001c47489b311ed002e000801d117e24ec4998185031222a44478629025e23a449c867104d2469c05c809e8007000c488893b030a06244478211127214fc12886f5120a22a4023839705de23dc003c379030e0e9c00e88bf065e0f0a001c9110e7e061400480030002052c2178185008e22a439f800905e224cc1ec83e5222219bc14f8bcd001e03bc1cc4003a0860f641f284dd003203b2000c001000605c449d4001802e007c0088003000200a40368025209210dc0ea800d005e002c00f80110052009400b816501ee004c1c08007125a06dc51581fd0202073c0a6835d06b20b5c00d8529096a414c193400d805e005c0088029003e00940b28013000e002c49681fd029a0adc0068326805f00440148409000500a600381fd000601cc000814d0169009600b801f002200941c082af00060004031808703aa090400381b714560404294800b06b2508425a402587020abc0098007039e4bf4153805320c1004e00180730002067c03c806f00da0e3c08a4011803e008c00b801100260dac005892d00020c5c19587e30091007e0088395002e004c00180730002223c00f866f004a2354060862d01d60c5c14d40258026223c00381b7031600441b5800b125a0e542aa80170002058c3d58b0b0e82241437a84ed06560eac8e484ad25ae041c038401f8026223c008800b125a0e542aa87430c7e21d200bc013001624b42ce88f68027001c0e789388023001c0db8910801b001c0e79070800f00cc0088007029a000c21582ed0046003411480450712089400940078022001c00b81890641005e0068023029a000c21582ed070a004e03a82ae800f004c006801100460534001842b05da04a40c48073000242fc11283ad01aa001c336852300be40c40938d4f0002038c5ee401383aa00340a68003002210ac176882f0286075401181530856000c0b8814d085e434455583db0cf2009419f84051a9e49ec02b4011911e0044078800301aa18b42cc8938802304ac11480b3029a15d469682290166000c00081e50d2a00441b988370ff2091a008c00300e634da006c02f0052004400680130062000c06a862d013201cc0668007002e039c00580dd0cfa) (ReplayFast.packedGroup 2 0x144888003030a0624003873f030222a444780070e7e002c00083d900110006000888f0016042413481950e42001c49983a1001e02ec47486bb021a0032007c0010b8e000c05985750cce2bc4156400d87b224b2005c001000e06540018925126600b408393550d761ec43d38b2f11aa02ec47440079276)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39037 : (runProg 6 (evenMask 217) (s39037,get4 s39037 0) p39037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h60 h64 h72 h76 h80 h99 h103 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u42 := (R (R (R (R (R Z4886 u8 8) u60 60) u72 72) u106 106) u124 124)
  have good : Claims4 f s39037 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1003,(R (R Z5507 u60 60) u124 124),Z1003,Z1003⟩,⟨(R Z1843 u35 35),Z6546,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R Z2653 u60 60),(R Z7396 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4754 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1199 u88 88),Z5958,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2030,Z6726,Z2030,Z2030⟩,⟨(R u103 Z2821 103),(R Z7711 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4844 u8 8) u72 72),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1400,Z6120,Z1400,Z1400⟩,⟨(R (R Z2293 u76 76) u124 124),Z6909,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R Z3023 u60 60)⟩,⟨⟨Z776,Z5283,Z776,Z776⟩,⟨(R u93 Z1532 93),Z6288,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2474 80),Z7209,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1035,(R (R Z5584 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1860,Z6610,Z1860,Z1860⟩,⟨(R u49 Z2682 49),(R Z7530 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z282,(R (R Z4774 u8 8) u72 72),Z282,Z282⟩,⟨Z1254,Z6002,Z1254,Z1254⟩,⟨Z2067,Z6771,Z2067,Z2067⟩,⟨(R u24 Z2850 24),Z7751,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z557,(R (R Z4870 u8 8) u72 72),Z557,Z557⟩,⟨(R u12 Z1425 12),Z6160,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2323 109),Z6994,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z921,Z5330,Z921,Z921⟩,⟨(R u93 Z1580 93),Z6384,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z7255,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3434⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨(R u24 Z1098 24),(R (R Z5695 u60 60) u124 124),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1936,Z6644,Z1936,Z1936⟩,⟨Z2757,(R Z7560 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4797 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1336,Z6036,Z1336,Z1336⟩,⟨(R u42 Z2157 42),(R Z6817 u64 64),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R Z2888 u88 88),Z7805,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u12 Z581 12),Z5078,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1473 29),Z6204,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z7046,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z957 u17 17),Z5378,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u80 Z1651 80),Z6426,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2550 113),Z7309,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3866,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1147 u88 88),Z5784,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1971,Z6682,Z1971,Z1971⟩,⟨Z2780,(R Z7617 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4816 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,Z6080,Z1360,Z1360⟩,⟨(R u99 Z2232 99),Z6860,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u42 Z2965 42),(R Z7831 u64 64),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R Z694 u16 16),Z5163,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1498 93),Z6244,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7148,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3306⟩,⟨⟨(R Z986 u81 81),(R (R Z5440 u60 60) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u99 Z1800 99),Z6506,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2590 49),Z7358,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1007 24),Z5523,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u99 Z1848 99),Z6554,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2664,Z7494,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4758 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1205 24),Z5966,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2047,Z6741,Z2047,Z2047⟩,⟨(R u103 Z2829 103),Z7715,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4848 u8 8) u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1406,Z6132,Z1406,Z1406⟩,⟨(R u45 Z2302 45),(R Z6916 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3042⟩,⟨⟨(R u80 Z819 80),(R (R Z5310 u60 60) u124 124),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1536 93),Z6352,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2479 80),Z7220,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1039,(R (R Z5605 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1864,Z6618,Z1864,Z1864⟩,⟨(R u113 Z2720 113),Z7542,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),Z292,Z292⟩,⟨(R u93 Z1287 93),Z6010,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2082 u72 72),Z6795,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u24 Z2859 24),(R Z7758 u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4875 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1440,(R Z6168 u64 64),Z1440,Z1440⟩,⟨(R u109 Z2328 109),Z7011,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3158⟩,⟨⟨Z925,Z5339,Z925,Z925⟩,⟨(R u93 Z1590 93),Z6394,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z7267,Z2522,Z2522⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,(R (R Z5706 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1945,Z6654,Z1945,Z1945⟩,⟨Z2768,Z7586,Z2768,Z2768⟩⟩,⟨⟨Z340,(R (R Z4801 u8 8) u72 72),Z340,Z340⟩,⟨Z1345,Z6048,Z1345,Z1345⟩,⟨Z2199,Z6833,Z2199,Z2199⟩,⟨(R Z2892 u88 88),(R Z7811 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5092,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1486 93),Z6212,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),Z7088,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3259⟩,⟨⟨(R Z962 u17 17),Z5386,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1735 u33 33),Z6434,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2554 113),Z7321,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3875,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 Z1158 24),(R (R Z5811 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1975,Z6692,Z1975,Z1975⟩,⟨Z2784,(R Z7626 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z459,(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),Z459,Z459⟩,⟨Z1376,Z6088,Z1376,Z1376⟩,⟨Z2242,Z6866,Z2242,Z2242⟩,⟨(R (R Z2993 u106 106) u124 124),Z7844,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u80 Z712 80),Z5212,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1503 29),Z6262,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7157 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z3313 u124 124)⟩,⟨⟨Z991,Z5464,Z991,Z991⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6514,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2605 113),Z7373,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,Z5547,Z1018,Z1018⟩,⟨(R u99 Z1852 99),Z6562,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2673,Z7514,Z2673,Z2673⟩⟩,⟨⟨Z256,(R (R Z4766 u8 8) u72 72),Z256,Z256⟩,⟨(R u24 Z1212 24),Z5978,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6748,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u103 Z2833 103),(R Z7729 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z524,(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),Z524,Z524⟩,⟨Z1410,Z6144,Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z6952,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5316,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1555 29),Z6364,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z7242,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),(R Z6626 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,Z7546,Z2743,Z2743⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4785 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1304 u81 81),Z6018,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2122 109),Z6800,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,Z7797,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4897 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1460 u76 76),Z6180,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2332 45),Z7017,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3195⟩,⟨⟨(R Z930 u81 81),(R (R Z5349 u60 60) u124 124),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1594 93),Z6406,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),Z7273,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1139,Z5741,Z1139,Z1139⟩,⟨Z1957,Z6664,Z1957,Z1957⟩,⟨Z2772,(R Z7596 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4807 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1350,Z6060,Z1350,Z1350⟩,⟨(R u99 Z2217 99),Z6841,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u113 Z2927 113),Z7818,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5099 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1490 93),Z6220,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R Z7106 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3292⟩,⟨⟨Z970,Z5419,Z970,Z970⟩,⟨(R (R Z1760 u97 97) u106 106),Z6442,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2558 113),Z7346,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3880,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1190,Z5816,Z1190,Z1190⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z6700 u64 64),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2796,Z7690,Z2796,Z2796⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R (R Z4827 u8 8) u72 72),(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨Z1384,(R Z6098 u64 64),Z1384,Z1384⟩,⟨(R u42 Z2253 42),Z6875,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z2997 u106 106),(R Z7848 u64 64),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z746 u16 16),Z5220,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1507 29),Z6272,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7172 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3317⟩,⟨⟨(R u24 Z995 24),Z5477,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1831,Z6524,Z1831,Z1831⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7380,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,Z5555,Z1025,Z1025⟩,⟨Z1856,Z6602,Z1856,Z1856⟩,⟨(R Z2678 u124 124),(R Z7521 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4770 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u24 Z1223 24),Z5990,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u103 Z2059 103),Z6759,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2843,Z7745,Z2843,Z2843⟩⟩,⟨⟨Z551,(R (R Z4864 u8 8) u72 72),Z551,Z551⟩,⟨Z1414,Z6152,Z1414,Z1414⟩,⟨(R u109 Z2319 109),Z6985,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z906 u17 17),(R (R Z5324 u60 60) u124 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1566 29),Z6376,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7250,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3797,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),Z5649,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z6634,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2751,Z7552,Z2751,Z2751⟩⟩,⟨⟨Z300,(R (R Z4789 u8 8) u72 72),Z300,Z300⟩,⟨Z1323,(R Z6026 u64 64),Z1323,Z1323⟩,⟨(R u42 Z2150 42),Z6808,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2878,Z7801,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z574 12),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R Z1465 u76 76) u124 124),Z6192,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 (R u42 Z2336 42) 45),Z7029,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,Z3207⟩,⟨⟨(R Z934 u81 81),Z5361,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u80 Z1638 80),Z6418,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2530 49),(R Z7282 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),(R (R Z5758 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1966,Z6674,Z1966,Z1966⟩,⟨Z2776,Z7608,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4812 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,Z6072,Z1356,Z1356⟩,⟨Z2225,(R Z6847 u64 64),Z2225,Z2225⟩,⟨(R u113 Z2939 113),Z7823,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5142,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R Z6232 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),(R Z7136 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3299⟩,⟨⟨Z981,(R (R Z5428 u60 60) u124 124),Z981,Z981⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6494,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2577 49),(R Z7352 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3885,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1195 u88 88),(R (R Z5872 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2019 103),Z6720,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2816 103),Z7705,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z502,(R (R Z4836 u8 8) u72 72),Z502,Z502⟩,⟨Z1391,Z6108,Z1391,Z1391⟩,⟨Z2273,Z6894,Z2273,Z2273⟩,Z3012⟩,⟨⟨(R u80 Z755 80),(R (R Z5255 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1527 93),Z6280,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2468 80),Z7181,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3321⟩,⟨⟨Z999,(R (R Z5503 u60 60) u124 124),Z999,Z999⟩,⟨Z1835,Z6538,Z1835,Z1835⟩,⟨(R Z2649 u60 60),(R Z7387 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3694,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1004,Z5508,Z1004,Z1004⟩,⟨(R u99 Z1845 99),Z6548,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2654 u60 60),(R Z7397 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4755 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,Z5960,Z1200,Z1200⟩,⟨Z2041,Z6734,Z2041,Z2041⟩,⟨Z2822,Z7712,Z2822,Z2822⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4845 u8 8) u72 72),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1401,Z6126,Z1401,Z1401⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6910,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3037⟩,⟨⟨(R u80 Z806 80),(R (R Z5307 u60 60) u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1533 93),(R Z6290 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2476 80),Z7216,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1036 u88 88),(R (R Z5585 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1861,Z6612,Z1861,Z1861⟩,⟨(R u113 Z2708 113),Z7539,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z283,(R (R Z4775 u8 8) u72 72),Z283,Z283⟩,⟨(R u29 Z1255 29),Z6004,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2068,Z6772,Z2068,Z2068⟩,⟨Z2852,(R Z7753 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z558,(R (R Z4872 u8 8) u72 72),Z558,Z558⟩,⟨(R u12 Z1427 12),Z6162,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2324 109),(R Z7000 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z922,Z5331,Z922,Z922⟩,⟨(R u93 Z1581 93),Z6386,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),(R Z7256 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1107 24),Z5697,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1937,Z6648,Z1937,Z1937⟩,⟨Z2762,(R Z7563 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4798 u8 8) u72 72),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1337,Z6038,Z1337,Z1337⟩,⟨(R u42 Z2158 42),Z6829,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R Z2889 u88 88),(R Z7807 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z5085 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1483 29),Z6206,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),Z7047,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z958 u17 17),(R (R Z5379 u60 60) u124 124),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R Z1654 u88 88),Z6428,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2551 113),Z7312,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3500⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1148,Z5785,Z1148,Z1148⟩,⟨Z1972,Z6684,Z1972,Z1972⟩,⟨Z2781,(R Z7622 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4817 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,Z6082,Z1368,Z1368⟩,⟨(R u99 Z2233 99),(R Z6862 u64 64),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R Z2968 u60 60),Z7833,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5187 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1499 93),Z6252,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),(R Z7151 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3310⟩,⟨⟨(R Z988 u81 81),Z5441,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6508,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2602 113),(R Z7361 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1008 24),Z5526,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u99 Z1849 99),Z6556,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2666,Z7495,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4759 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1206 24),Z5968,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2051 u39 39),Z6742,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2830 103),(R Z7717 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4849 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1407,Z6138,Z1407,Z1407⟩,⟨(R u45 Z2306 45),(R Z6931 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3043⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5311 u60 60) u124 124),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1552,Z6358,Z1552,Z1552⟩,⟨(R u80 Z2480 80),Z7238,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1040 u88 88),Z5613,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1870,Z6620,Z1870,Z1870⟩,⟨Z2731,Z7543,Z2731,Z2731⟩⟩,⟨⟨Z293,(R (R Z4782 u8 8) u72 72),Z293,Z293⟩,⟨(R u93 Z1292 93),Z6012,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z6796,Z2083,Z2083⟩,⟨Z2867,Z7761,Z2867,Z2867⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4890 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1441,Z6170,Z1441,Z1441⟩,⟨Z2329,Z7013,Z2329,Z2329⟩,(R Z3179 u64 64)⟩,⟨⟨Z926,Z5340,Z926,Z926⟩,⟨(R u93 Z1591 93),Z6396,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),Z7269,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3820,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1127,(R (R Z5714 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1951,Z6656,Z1951,Z1951⟩,⟨Z2769,(R Z7587 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4802 u8 8) u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1347,Z6050,Z1347,Z1347⟩,⟨(R Z2210 u35 35),Z6837,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2893,Z7813,Z2893,Z2893⟩⟩,⟨⟨Z618,Z5093,Z618,Z618⟩,⟨(R u93 Z1487 93),Z6214,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2365 109),(R Z7094 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3260⟩,⟨⟨Z967,(R (R Z5387 u60 60) u124 124),Z967,Z967⟩,⟨Z1750,Z6436,Z1750,Z1750⟩,⟨(R u113 Z2555 113),(R Z7331 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3506⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3876,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1167,Z5812,Z1167,Z1167⟩,⟨Z1976,Z6694,Z1976,Z1976⟩,⟨Z2785,(R Z7629 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4824 u8 8) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1380,Z6090,Z1380,Z1380⟩,⟨(R u42 Z2243 42),(R Z6868 u64 64),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z2994 u124 124),(R Z7845 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z715,Z5213,Z715,Z715⟩,⟨(R u29 Z1504 29),Z6264,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2424 109),Z7165,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3314⟩,⟨⟨Z992,Z5469,Z992,Z992⟩,⟨Z1818,Z6516,Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z7374,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,(R (R Z5548 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u99 Z1853 99),Z6564,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2675 u124 124),Z7515,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z267,(R (R Z4767 u8 8) u72 72),Z267,Z267⟩,⟨(R u24 Z1214 24),Z5980,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2056 u8 8),Z6753,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2835,Z7741,Z2835,Z2835⟩⟩,⟨⟨Z531,(R (R Z4857 u8 8) u72 72),Z531,Z531⟩,⟨Z1411,Z6146,Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z6964,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5317,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1556 29),Z6370,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2491 49),Z7244,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z5623,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R Z6628 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,Z7547,Z2748,Z2748⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4786 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1307,Z6020,Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z6804,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2872,Z7798,Z2872,Z2872⟩⟩,⟨⟨(R u12 Z568 12),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6182,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2333 45),Z7018,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3198⟩,⟨⟨(R Z931 u81 81),Z5353,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1595 93),Z6408,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2527 49),Z7276,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,(R (R Z5747 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1961,Z6668,Z1961,Z1961⟩,⟨Z2773,Z7605,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4809 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1353,Z6062,Z1353,Z1353⟩,⟨(R u99 Z2220 99),Z6842,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u113 Z2928 113),Z7819,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5100,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),Z6224,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z7118,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3293⟩,⟨⟨Z971,Z5421,Z971,Z971⟩,⟨(R Z1761 u97 97),Z6444,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2574,Z7347,Z2574,Z2574⟩,Z3551⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3881,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1191,(R (R Z5863 u60 60) u124 124),Z1191,Z1191⟩,⟨(R u103 Z2013 103),(R Z6708 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2802,Z7691,Z2802,Z2802⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R Z4828 u8 8) u72 72),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨Z1385,(R Z6100 u64 64),Z1385,Z1385⟩,⟨(R u42 (R u12 Z2255 12) 42),Z6876,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7850 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z747 u16 16),Z5225,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),Z6274,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7177,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3318⟩,⟨⟨(R u24 Z996 24),(R (R Z5478 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1832,Z6528,Z1832,Z1832⟩,⟨(R u113 Z2616 113),Z7381,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3737,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1029,(R (R Z5556 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1857,Z6604,Z1857,Z1857⟩,⟨(R Z2679 u124 124),Z7523,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4771 u8 8) u72 72),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5992,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u103 Z2061 103),(R Z6763 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u24 Z2844 24),(R Z7747 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z554,(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),Z554,Z554⟩,⟨(R u12 Z1416 12),Z6154,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2320 109),Z6987,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3051⟩,⟨⟨(R Z907 u17 17),Z5325,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1567 29),Z6378,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z7251,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u81 81),(R (R Z5650 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1924,Z6636,Z1924,Z1924⟩,⟨Z2754,Z7553,Z2754,Z2754⟩⟩,⟨⟨Z314,(R (R Z4790 u8 8) u72 72),Z314,Z314⟩,⟨Z1327,(R Z6028 u64 64),Z1327,Z1327⟩,⟨(R u42 Z2151 42),Z6810,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2880,(R Z7802 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u12 Z575 12),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1468 29),Z6194,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),Z7042,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3208⟩,⟨⟨Z936,Z5367,Z936,Z936⟩,⟨(R u80 Z1642 80),Z6420,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2531 49),Z7285,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3855,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1144 u88 88),(R (R Z5776 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,Z6676,Z1967,Z1967⟩,⟨Z2777,(R Z7611 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4813 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,Z6074,Z1357,Z1357⟩,⟨(R u99 Z2229 99),Z6856,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2942,Z7825,Z2942,Z2942⟩⟩,⟨⟨Z671,(R (R Z5145 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1495 93),Z6238,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z7145,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3300⟩,⟨⟨(R Z983 u81 81),Z5433,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6496,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2579 49),Z7354,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3585⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3886,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1196 u88 88),Z5879,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6721,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2817,Z7706,Z2817,Z2817⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4837 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1394,Z6114,Z1394,Z1394⟩,⟨(R (R Z2290 u76 76) u106 106),Z6904,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3016⟩,⟨⟨(R u80 Z756 80),Z5257,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1528 93),Z6282,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2471 80),(R Z7187 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3325⟩,⟨⟨(R u24 Z1000 24),Z5504,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1836,Z6540,Z1836,Z1836⟩,⟨(R Z2650 u60 60),Z7390,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1005,Z5517,Z1005,Z1005⟩,⟨(R u99 Z1846 99),Z6550,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2660,Z7490,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4756 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1202 24),Z5962,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2042,Z6735,Z2042,Z2042⟩,⟨(R u103 Z2823 103),Z7713,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1403,Z6128,Z1403,Z1403⟩,⟨(R u45 Z2297 45),Z6911,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3038⟩,⟨⟨(R u80 Z807 80),Z5308,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1534 93),(R Z6292 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2477 80),Z7217,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1037 u88 88),Z5588,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1862,Z6614,Z1862,Z1862⟩,⟨(R u113 Z2714 113),Z7540,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z290,(R (R Z4778 u8 8) u72 72),Z290,Z290⟩,⟨(R u93 Z1281 93),Z6006,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2070,(R Z6778 u64 64),Z2070,Z2070⟩,⟨(R u24 Z2853 24),Z7754,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1430 12),Z6164,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2325 109),Z7009,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z923,Z5334,Z923,Z923⟩,⟨(R u93 Z1582 93),Z6388,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),Z7265,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1108 24),(R (R Z5702 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1940,(R Z6650 u64 64),Z1940,Z1940⟩,⟨Z2763,Z7581,Z2763,Z2763⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4799 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1341,Z6040,Z1341,Z1341⟩,⟨(R u42 Z2159 42),Z6831,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R Z2890 u88 88),Z7808,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5088,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1484 93),Z6208,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R Z7067 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3242⟩,⟨⟨(R Z959 u17 17),Z5380,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1712,Z6430,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z7313,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3873,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u24 Z1154 24),(R (R Z5786 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1973,(R Z6688 u64 64),Z1973,Z1973⟩,⟨Z2782,Z7623,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4820 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,Z6084,Z1369,Z1369⟩,⟨(R u99 Z2235 99),Z6863,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2979,Z7835,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z708 80),Z5188,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1501 29),Z6254,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z7152,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3311 u124 124)⟩,⟨⟨Z989,(R (R Z5451 u60 60) u124 124),Z989,Z989⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6510,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2603 113),Z7370,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,Z5536,Z1009,Z1009⟩,⟨(R u99 Z1850 99),Z6558,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2667,Z7499,Z2667,Z2667⟩⟩,⟨⟨Z244,(R (R Z4764 u8 8) u72 72),Z244,Z244⟩,⟨(R u24 Z1208 24),Z5974,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6743,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2831,Z7725,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4850 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1408,Z6140,Z1408,Z1408⟩,⟨(R u45 Z2312 45),Z6948,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3044⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5313,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1553,Z6360,Z1553,Z1553⟩,⟨(R u80 Z2481 80),Z7240,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1041 u88 88),(R (R Z5614 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1894 u33 33) u39 39),Z6622,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2734,Z7544,Z2734,Z2734⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4783 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1293 93),Z6014,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6798,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2868,(R Z7762 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1444,Z6172,Z1444,Z1444⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z7015 u64 64),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z927,Z5342,Z927,Z927⟩,⟨(R u93 Z1592 93),(R Z6398 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),Z7270,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3821,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1128,(R (R Z5722 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1954,Z6658,Z1954,Z1954⟩,⟨Z2770,Z7590,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4803 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1348,Z6052,Z1348,Z1348⟩,⟨(R Z2211 u35 35),(R Z6838 u64 64),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u49 Z2895 49),(R Z7814 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5096,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),Z6216,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2381 u106 106),Z7099,(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3261⟩,⟨⟨Z968,(R (R Z5415 u60 60) u124 124),Z968,Z968⟩,⟨Z1751,Z6438,Z1751,Z1751⟩,⟨(R u113 Z2556 113),Z7343,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3545⟩⟩,⟨⟨⟨Z177,Z3878,Z177,Z177⟩,⟨Z1186,Z5813,Z1186,Z1186⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6696,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2786,(R Z7631 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z465,(R (R Z4825 u8 8) u72 72),Z465,Z465⟩,⟨Z1381,Z6092,Z1381,Z1381⟩,⟨(R u42 (R u12 Z2246 12) 42),Z6869,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7846,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z722,Z5218,Z722,Z722⟩,⟨(R u29 Z1505 29),Z6268,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z7166 u64 64),Z2435,Z2435⟩,(R Z3315 u124 124)⟩,⟨⟨Z993,(R (R Z5470 u60 60) u124 124),Z993,Z993⟩,⟨Z1829,Z6518,Z1829,Z1829⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z7376 u64 64),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3722,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1023,Z5550,Z1023,Z1023⟩,⟨(R u99 Z1854 99),(R Z6566 u64 64),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2676 u124 124),Z7516,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4768 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u24 Z1216 24),Z5986,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u103 Z2057 103),Z6756,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2840,Z7742,Z2840,Z2840⟩⟩,⟨⟨Z538,(R (R Z4858 u8 8) u72 72),Z538,Z538⟩,⟨Z1412,Z6148,Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z6982,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5318,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1557 29),Z6372,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2492 49),(R Z7247 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6630,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2749,Z7548,Z2749,Z2749⟩⟩,⟨⟨Z298,(R (R Z4787 u8 8) u72 72),Z298,Z298⟩,⟨Z1321,Z6022,Z1321,Z1321⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6805 u64 64),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2874,Z7799,Z2874,Z2874⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4899 u8 8) u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1463 u76 76) u124 124),Z6184,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R Z7021 u64 64),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,Z3205⟩,⟨⟨(R Z932 u81 81),Z5357,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1606,Z6410,Z1606,Z1606⟩,⟨(R u49 Z2528 49),(R Z7277 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3850,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1141,(R (R Z5750 u60 60) u124 124),Z1141,Z1141⟩,⟨Z1962,(R Z6670 u64 64),Z1962,Z1962⟩,⟨Z2774,Z7606,Z2774,Z2774⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1354,Z6064,Z1354,Z1354⟩,⟨(R u99 Z2223 99),Z6843,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u113 Z2933 113),Z7820,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5112 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),Z6226,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z7120,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3294⟩,⟨⟨Z979,Z5422,Z979,Z979⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z6446 u64 64),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2575,Z7350,Z2575,Z2575⟩,Z3564⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3882,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1192,(R (R Z5869 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z6710 u64 64),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2805,Z7692,Z2805,Z2805⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4834 u8 8) u72 72),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1388,Z6102,Z1388,Z1388⟩,⟨(R u42 (R u12 Z2257 12) 42),(R Z6877 u64 64),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z2999,(R Z7851 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5244 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),Z6276,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7178,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3319⟩,⟨⟨Z997,Z5480,Z997,Z997⟩,⟨Z1833,(R Z6530 u64 64),Z1833,Z1833⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7382 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,(R (R Z5574 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1858,Z6606,Z1858,Z1858⟩,⟨(R Z2680 u124 124),Z7524,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4772 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5998,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u103 Z2062 103),Z6765,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2846,Z7748,Z2846,Z2846⟩⟩,⟨⟨Z555,(R (R Z4866 u8 8) u72 72),Z555,Z555⟩,⟨(R u12 Z1419 12),Z6156,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2321 109),(R Z6991 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z908 u17 17),Z5327,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1568 29),Z6380,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),Z7252,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R (R Z5660 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1925,Z6638,Z1925,Z1925⟩,⟨Z2755,(R Z7556 u64 64),Z2755,Z2755⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4795 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1328,Z6030,Z1328,Z1328⟩,⟨(R u42 Z2152 42),Z6811,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z2883,Z7803,Z2883,Z2883⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4903 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1469 29),Z6196,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2338 45),Z7043,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3209⟩,⟨⟨Z941,(R (R Z5370 u60 60) u124 124),Z941,Z941⟩,⟨(R u80 Z1644 80),Z6422,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2532 49),(R Z7291 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3857,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),(R (R Z5780 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1968,Z6678,Z1968,Z1968⟩,⟨Z2778,Z7612,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4814 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,Z6076,Z1358,Z1358⟩,⟨(R u99 Z2230 99),Z6857,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2946,(R Z7826 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z692 u16 16),Z5148,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1496 93),Z6240,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7146,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3304⟩,⟨⟨(R Z984 u81 81),Z5434,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6502,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2586 49),Z7355,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3589⟩⟩,⟨⟨⟨Z194,(R (R Z4752 u8 8) u72 72),Z194,Z194⟩,⟨(R Z1197 u88 88),Z5954,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6723,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u103 Z2819 103),Z7707,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4839 u8 8) u72 72),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1395,Z6116,Z1395,Z1395⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6906,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3017⟩,⟨⟨(R u80 Z757 80),(R (R Z5274 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1530 93),Z6284,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2472,Z7205,Z2472,Z2472⟩,Z3328⟩,⟨⟨(R u24 Z1001 24),Z5505,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1837,Z6542,Z1837,Z1837⟩,⟨Z2651,(R Z7391 u64 64),Z2651,Z2651⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3707,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u24 Z1006 24),Z5522,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u99 Z1847 99),Z6552,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2661,Z7493,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4757 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1203 24),Z5964,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2044,Z6740,Z2044,Z2044⟩,⟨(R u103 Z2827 103),Z7714,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z512,(R (R Z4847 u8 8) u72 72),Z512,Z512⟩,⟨Z1404,Z6130,Z1404,Z1404⟩,⟨(R u45 Z2298 45),Z6915,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3041⟩,⟨⟨(R u80 Z813 80),Z5309,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1535 93),Z6350,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2478,Z7219,Z2478,Z2478⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1038 u88 88),(R (R Z5595 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1863,Z6616,Z1863,Z1863⟩,⟨(R u113 Z2719 113),Z7541,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z291,(R (R Z4780 u8 8) u72 72),Z291,Z291⟩,⟨(R u93 Z1286 93),Z6008,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2073,Z6793,Z2073,Z2073⟩,⟨(R u24 Z2856 24),Z7756,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4874 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1435 u60 60),(R Z6166 u64 64),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2326 109),Z7010,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z924,(R (R Z5337 u60 60) u124 124),Z924,Z924⟩,⟨(R u93 Z1583 93),Z6392,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7266,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1111 24),(R (R Z5705 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1943,(R Z6652 u64 64),Z1943,Z1943⟩,⟨Z2764,Z7582,Z2764,Z2764⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4800 u8 8) u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1342,Z6046,Z1342,Z1342⟩,⟨Z2189,Z6832,Z2189,Z2189⟩,⟨(R Z2891 u88 88),Z7810,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5089,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1485 93),Z6210,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z7087,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3258⟩,⟨⟨(R Z960 u17 17),Z5381,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u42 Z1723 42),Z6432,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2553 113),Z7314,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3874,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u24 Z1155 24),(R (R Z5787 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1974,Z6690,Z1974,Z1974⟩,⟨Z2783,Z7625,Z2783,Z2783⟩⟩,⟨⟨Z455,(R (R Z4822 u8 8) u72 72),Z455,Z455⟩,⟨Z1370,Z6086,Z1370,Z1370⟩,⟨Z2238,Z6864,Z2238,Z2238⟩,⟨Z2990,(R Z7839 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z710 80),Z5189,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1502 29),Z6256,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7154,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u24 Z990 24),(R (R Z5461 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6512,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7372,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1017,Z5542,Z1017,Z1017⟩,⟨(R u99 Z1851 99),Z6560,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2670,(R Z7500 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z247,(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),Z247,Z247⟩,⟨(R u24 Z1210 24),Z5976,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6744,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u103 Z2832 103),(R Z7726 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4855 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1409,Z6142,Z1409,Z1409⟩,⟨(R u109 Z2313 109),Z6951,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3045⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5314,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1554 29),Z6362,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2482,Z7241,Z2482,Z2482⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3769,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z5621,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6624,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2742,(R Z7545 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4784 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1299 93),Z6016,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z6799,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2869,(R Z7765 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z564,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),Z564,Z564⟩,⟨Z1450,Z6178,Z1450,Z1450⟩,⟨(R u45 Z2331 45),Z7016,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z928,Z5348,Z928,Z928⟩,⟨(R u93 Z1593 93),(R Z6400 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),(R Z7271 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,Z5739,Z1131,Z1131⟩,⟨Z1956,Z6660,Z1956,Z1956⟩,⟨Z2771,Z7591,Z2771,Z2771⟩⟩,⟨⟨Z343,(R (R Z4804 u8 8) u72 72),Z343,Z343⟩,⟨Z1349,Z6058,Z1349,Z1349⟩,⟨Z2212,Z6840,Z2212,Z2212⟩,⟨(R u113 Z2921 113),(R Z7816 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5098,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),Z6218,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z7100,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3263⟩,⟨⟨Z969,(R (R Z5416 u60 60) u124 124),Z969,Z969⟩,⟨(R (R Z1759 u97 97) u106 106),Z6440,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2557 113),Z7345,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3546⟩⟩,⟨⟨⟨Z183,Z3879,Z183,Z183⟩,⟨Z1187,(R (R Z5814 u60 60) u124 124),Z1187,Z1187⟩,⟨(R u103 (R u99 Z2009 99) 103),(R Z6698 u64 64),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2787,Z7689,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4826 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1383,Z6094,Z1383,Z1383⟩,⟨(R u12 Z2249 12),(R Z6873 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7847 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z724,(R (R Z5219 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1506 29),Z6270,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2456 u64 64),(R Z7169 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u24 Z994 24),Z5472,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1830,Z6520,Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z7379,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨Z1024,Z5553,Z1024,Z1024⟩,⟨Z1855,(R Z6568 u64 64),Z1855,Z1855⟩,⟨Z2677,Z7517,Z2677,Z2677⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4769 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u24 Z1219 24),Z5988,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u103 Z2058 103),Z6757,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2841,Z7743,Z2841,Z2841⟩⟩,⟨⟨Z550,(R (R Z4859 u8 8) u72 72),Z550,Z550⟩,⟨Z1413,Z6150,Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z6984,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z904 u17 17),Z5323,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1565 29),Z6374,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2495 49),Z7249,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),Z5648,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6632,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,(R Z7551 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4788 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1322,Z6024,Z1322,Z1322⟩,⟨(R u42 Z2138 42),Z6807,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2877,Z7800,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4900 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6190,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z7026 u64 64),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,Z3206⟩,⟨⟨(R Z933 u81 81),(R (R Z5360 u60 60) u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6412,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),Z7278,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3853,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),Z5757,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1963,(R Z6672 u64 64),Z1963,Z1963⟩,⟨Z2775,Z7607,Z2775,Z2775⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4811 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1355,Z6070,Z1355,Z1355⟩,⟨(R u99 Z2224 99),Z6845,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u113 Z2934 113),(R Z7822 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5124 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R Z6230 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z7121,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3298⟩,⟨⟨Z980,Z5427,Z980,Z980⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z6448 u64 64),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u49 Z2576 49),Z7351,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3572⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3883,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1193,Z5871,Z1193,Z1193⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z6712 u64 64),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R Z2810 u39 39),(R Z7696 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z491,(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),Z491,Z491⟩,⟨Z1390,Z6106,Z1390,Z1390⟩,⟨(R u12 Z2260 12),(R Z6880 u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3011⟩,⟨⟨(R Z749 u16 16),Z5248,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u29 Z1510 29),Z6278,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7180,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3320⟩,⟨⟨Z998,Z5495,Z998,Z998⟩,⟨Z1834,(R Z6532 u64 64),Z1834,Z1834⟩,⟨Z2628,Z7383,Z2628,Z2628⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,(R (R Z5581 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1859,Z6608,Z1859,Z1859⟩,⟨Z2681,Z7525,Z2681,Z2681⟩⟩,⟨⟨Z281,(R (R Z4773 u8 8) u72 72),Z281,Z281⟩,⟨(R u24 (R Z1227 u8 8) 24),Z6000,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u103 Z2064 103),Z6768,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u24 Z2847 24),Z7749,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z556,(R (R Z4867 u8 8) u72 72),Z556,Z556⟩,⟨(R u12 Z1421 12),Z6158,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2322 109),Z6993,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z920,Z5328,Z920,Z920⟩,⟨(R u29 Z1569 29),Z6382,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),Z7253,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3427⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,⟨(R u24 Z1096 24),Z5666,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1931,Z6640,Z1931,Z1931⟩,⟨Z2756,Z7559,Z2756,Z2756⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R (R (R Z4796 u8 8) u60 60) u72 72) u124 124),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1335,Z6034,Z1335,Z1335⟩,⟨(R u42 Z2156 42),Z6812,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2887,Z7804,Z2887,Z2887⟩⟩,⟨⟨(R u12 Z580 12),Z5075,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1472 29),Z6202,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2339 45),Z7045,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3211⟩,⟨⟨Z953,Z5373,Z953,Z953⟩,⟨(R u80 Z1648 80),Z6424,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2549 113),Z7307,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3861,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1146,(R (R Z5783 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1969,Z6680,Z1969,Z1969⟩,⟨Z2779,Z7614,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4815 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1359,Z6078,Z1359,Z1359⟩,⟨Z2231,Z6858,Z2231,Z2231⟩,⟨Z2953,(R Z7829 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R Z693 u16 16),Z5161,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1497 93),Z6242,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),Z7147,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3305⟩,⟨⟨(R Z985 u81 81),Z5439,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u99 Z1799 99),Z6504,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2588 49),Z7356,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4753 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),Z5956,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2027 103),Z6724,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2820,Z7709,Z2820,Z2820⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4840 u8 8) u72 72),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1396,Z6118,Z1396,Z1396⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6907,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3018⟩,⟨⟨(R u80 Z758 80),Z5281,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),Z6286,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2473,Z7207,Z2473,Z2473⟩,Z3331⟩,⟨⟨(R u24 Z1002 24),(R (R Z5506 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1838,Z6544,Z1838,Z1838⟩,⟨(R Z2652 u60 60),(R Z7394 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39037 ok39037)
