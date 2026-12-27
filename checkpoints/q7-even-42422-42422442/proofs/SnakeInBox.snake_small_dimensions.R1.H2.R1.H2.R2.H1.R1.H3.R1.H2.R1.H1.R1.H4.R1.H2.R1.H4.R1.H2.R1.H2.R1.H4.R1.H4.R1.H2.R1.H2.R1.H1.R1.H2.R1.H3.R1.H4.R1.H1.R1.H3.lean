import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s30258 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 8781587017975575740452) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 1135023662652096579) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516139) (lf 94565516820524) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 134156257550444) (lf 1810643) (lf 1810643))) (node (node (lf 4899151881) (lf 3309923) (lf 1108015263993659462) (lf 4899151881)) (node (lf 26940786663461) (lf 9298059816646293913624) (lf 26940786663461) (lf 26940786663461)) (node (lf 565315) (lf 7379562420672666271798) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 134155988959240) (lf 1892547) (lf 1892547))) (node (node (lf 5435940873) (lf 878294296917508126) (lf 5435940873) (lf 5435940873)) (node (lf 1433647) (lf 9298077833243826683932) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747592) (lf 1008918474234003532) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307900154029) (lf 6493992582353198022670) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84023517546408279848181766) (lf 1008905279020490804) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1387141674136125460) (lf 7527046293573482151976) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 14295916691) (lf 127553751908372) (lf 14295916691) (lf 14295916691)) (node (lf 16577847487) (lf 891802890870751264) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1089541) (lf 3391797) (lf 1044943976341749798) (lf 1089541)) (node (lf 2214830105) (lf 5829873772398985314328) (lf 2214830105) (lf 2214830105)) (node (lf 4362575917) (lf 864786791201767470) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 7231763262812585050120) (lf 6241820701) (lf 6241820701))) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160357) (lf 1008889886931681304) (lf 128105521160357) (lf 128105521160357)) (node (lf 112713432342661) (lf 1008906379606097974) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 127552744325132) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389090458612383756) (lf 1008893184392585246) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 105015240155279) (lf 6420241643651337650206) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114897932) (lf 9298167937122211463254) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 1098975075631497230) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026205551489900678) (lf 105558351306816) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424759956) (lf 8265006128515753967656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 107760394469408) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3187075) (lf 936845484885409824) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 1098987172541284400) (lf 11074117765)) (node (lf 29140078338053) (lf 711652311524687896) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980091053) (lf 9298113871936450363438) (lf 16980091053) (lf 16980091053)) (node (lf 6510338127) (lf 747672307484590088) (lf 6510338127) (lf 6510338127))) (node (node (lf 95118293049477) (lf 1008889885857439768) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234443) (lf 9297915703657241051164) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 9298113881832055013440) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 1098975075497279500) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465157) (lf 900827139132686376) (lf 29139004465157) (lf 29139004465157)) (node (lf 3288719401) (lf 8264961087021922041886) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132620) (lf 1062934733338279944) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1108019665060905138) (lf 134150350962708) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 101165338640532) (lf 963880284506996808) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717107859607) (lf 1008898683024703528) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 891803996086911014) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3408145) (lf 1062957271447273504) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 129757942841452) (lf 4765048839)) (node (lf 1368103) (lf 783709905562746904) (lf 1368103) (lf 1368103)) (node (lf 1564855) (lf 9298059832039456702516) (lf 1564855) (lf 1564855)) (node (lf 123709958095056) (lf 7674638242969750470664) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5301985295) (lf 918841536836894748) (lf 5301985295) (lf 5301985295)) (node (lf 130304007577771) (lf 9297969746852769595420) (lf 130304007577771) (lf 130304007577771)) (node (lf 4899512329) (lf 954873079682203720) (lf 4899512329) (lf 4899512329)) (node (lf 15906726059) (lf 6051207674188580175886) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525670533) (lf 1008913530458210348) (lf 117108525670533) (lf 117108525670533)) (node (lf 105564995961004) (lf 9298077834343338311710) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436465225) (lf 698140415144149006) (lf 5436465225) (lf 5436465225)) (node (lf 16577781975) (lf 135249996808214) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280084) (lf 116553870327875) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115288719529) (lf 819749697698054188) (lf 106115288719529) (lf 106115288719529)) (node (lf 696345) (lf 129754721378412) (lf 696345) (lf 696345)) (node (lf 3473693) (lf 828753601907441700) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 134155989188644) (lf 1335429)) (node (lf 999886538786652302) (lf 117655261069379) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564861) (lf 9298113870836938735660) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 6493884492663606050824) (lf 1827019) (lf 1827019))) (node (node (lf 92919001325701) (lf 3309935) (lf 16510779624) (lf 92919001325701)) (node (lf 1333091880732508168) (lf 918817894384107544) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1614019) (lf 8265042165009354391606) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 639588115048153100) (lf 1925283) (lf 1925283))) (node (node (lf 2214699017) (lf 864777994370547742) (lf 2214699017) (lf 2214699017)) (node (lf 61026049777679) (lf 8265096193911231774748) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 1135023662652096590) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 7674584203072756809742) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615985504407) (lf 1008913531129298998) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025331) (lf 774711502401011752) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 891797948437413910) (lf 1744981) (lf 1744981)) (node (lf 15973728446) (lf 134151424737312) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 135255500832806) (lf 4630585349)) (node (lf 4362346521) (lf 7526974227183351070744) (lf 4362346521) (lf 4362346521)) (node (lf 8389107765) (lf 7822320302841473335342) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 8781289765007005958152) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624270987) (lf 878288798956634136) (lf 13624270987) (lf 13624270987)) (node (lf 128104984289417) (lf 7084261378811794538524) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377247941) (lf 900825486107148352) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 135249325719564) (lf 16443547813) (lf 16443547813))) (node (node (lf 82814444134824463330082835) (lf 107212987826206) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131403384971407) (lf 9297933719155262193694) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 698136016694919176) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211025) (lf 1044942875219492878) (lf 7584211025) (lf 7584211025))) (node (node (lf 18143619768329) (lf 1008911880586788928) (lf 18143619768329) (lf 18143619768329)) (node (lf 30239992635415) (lf 8265042157312772997160) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839052823) (lf 129752774836256) (lf 5839052823) (lf 5839052823)) (node (lf 3318163) (lf 135251741769760) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 1062977067220303920) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 7822176175558769311768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 1008901981559586862) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 127552475889672) (lf 6375989279) (lf 6375989279))) (node (node (lf 918820095354028164) (lf 107212585173016) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8633859947400709554314) (lf 8264916049926136627228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035937878814244998) (lf 1008911877164236864) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 134152767766540) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321931657363) (lf 1008898686447255592) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695672361) (lf 7822284265248361283614) (lf 62125695672361) (lf 62125695672361)) (node (lf 61028331806791) (lf 698136016963354636) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664461525) (lf 7674638249566820237332) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 237595) (lf 1135017070347386952) (lf 237595) (lf 237595)) (node (lf 135801968418967) (lf 7527055302971760164908) (lf 135801968418967) (lf 135801968418967)) (node (lf 712789) (lf 1071947981182058534) (lf 712789) (lf 712789)) (node (lf 3522833) (lf 127556636950560) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3375445) (lf 1044943978355015748) (lf 13355786375)) (node (lf 88858040197222780681601030) (lf 9297969744653746339864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581121) (lf 954862082686828596) (lf 1581121) (lf 1581121)) (node (lf 15101313232) (lf 1107982274483585032) (lf 15101313232) (lf 15101313232))) (node (node (lf 783713206178758790) (lf 963859940924637212) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318390243469) (lf 7527136358968959959068) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514274869385) (lf 9298122893429356281928) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071986469458493610) (lf 747675606019473422) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7822230220957885309074) (lf 1135001675037114412) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691421747) (lf 1134993975838097438) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 792718756098211854) (lf 6510223437) (lf 6510223437)) (node (lf 1024123) (lf 1044926383081701398) (lf 1024123) (lf 1024123))) (node (node (lf 121506572181645) (lf 10939662414) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288703129) (lf 9298023798844391161900) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691792315561036808216) (lf 1062957274601717828) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3408159) (lf 7674638258362913259556) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 7674638259462424887334) (lf 1335431)) (node (lf 18144022470681) (lf 123156241973344) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564851) (lf 1008900882047959084) (lf 1564851) (lf 1564851)) (node (lf 999920077649821850) (lf 8707493781512778776584) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 756688309476966532) (lf 3252619) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318121824393) (lf 1134990677303214104) (lf 97318121824393) (lf 97318121824393)) (node (lf 1613893) (lf 918834387058524214) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 666609712812425228) (lf 1876069) (lf 1876069))) (node (node (lf 5436088333) (lf 918823944785068062) (lf 5436088333) (lf 5436088333)) (node (lf 91277957943850287122169870) (lf 963856089681149980) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 123152819290190) (lf 1679437) (lf 1679437)) (node (lf 1135037413930401964) (lf 1107975677816373262) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118209782161559) (lf 1135007172595253302) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447573) (lf 8264925063722461151272) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 1071941933532561430) (lf 117112149942421) (lf 117112149942421)) (node (lf 1024065) (lf 891803990382395424) (lf 1024065) (lf 1024065)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 936849889374634032) (lf 2483200005)) (node (lf 319523) (lf 9297861658262689251352) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 918829989012013102) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 6051198663690790535176) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143932939) (lf 864780748853870616) (lf 42333143932939) (lf 42333143932939)) (node (lf 8560081976655523119240) (lf 8264852999531353325596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670170696942895236) (lf 918839884616663104) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 1098968478427414540) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013723795) (lf 774711505823563816) (lf 12013723795) (lf 12013723795)) (node (lf 8781442908838841073806) (lf 8264925058224903012382) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 747682759421771784) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510795824) (lf 134155989008398) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677893641) (lf 105560633008192) (lf 1677893641) (lf 1677893641)) (node (lf 1396146124410372118) (lf 1008898681950814248) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 118211661586583) (lf 792723704772952100) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 15570763808) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 891820490707484740) (lf 1543577607)) (node (lf 99517145063557) (lf 7822194189957278826520) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309023) (lf 8264961099116549947444) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 7674584199774221926408) (lf 1827031) (lf 1827031))) (node (node (lf 918828892453707908) (lf 878288799225069596) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 59926672416781) (lf 8264925057125391384604) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453701) (lf 918844282663174216) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542568) (lf 8707800028486463782924) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117108525670547) (lf 783720904101576748) (lf 117108525670547) (lf 117108525670547)) (node (lf 7583703081) (lf 9298023791147809767454) (lf 7583703081) (lf 7583703081)) (node (lf 100949364581849158054887438) (lf 738675560435449868) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1135041812513980628) (lf 1044942875622146068) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1286299) (lf 954875284275494988) (lf 1286299) (lf 1286299)) (node (lf 9076653869361651925158) (lf 783720900679024684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272537) (lf 891809493645049904) (lf 6510272537) (lf 6510272537)) (node (lf 3277077) (lf 135253889515552) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 8781587035567761784900) (lf 11208417415)) (node (lf 127005338443943) (lf 7379562404179991855128) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115691389105) (lf 8265096207105371308084) (lf 106115691389105) (lf 106115691389105)) (node (lf 106994141370981130044981282) (lf 7674728314962298044424) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95668115988614) (lf 1008913529384468508) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304812884133) (lf 864776897878818844) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 1008918473160114252) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930605) (lf 891790796242812942) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 1008913530592428078) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 9298113863140357341214) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 936833944174329870) (lf 123709085556937) (lf 123709085556937)) (node (lf 14020088513050138345532) (lf 135252279476246) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 990895282651873420) (lf 138546787237955) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864792845495992488) (lf 9298059827641410191404) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761883) (lf 1062958374113345606) (lf 761883) (lf 761883)) (node (lf 3522847) (lf 936849888569327652) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597579) (lf 3440943) (lf 127555698212902) (lf 1597579)) (node (lf 35736342749209) (lf 1135030259721961539) (lf 35736342749209) (lf 35736342749209)) (node (lf 1400987) (lf 8264952088618760306734) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 6051171642093026263048) (lf 8389402717) (lf 8389402717))) (node (node (lf 900812294652502150) (lf 3391869) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128104447402121) (lf 9298113859841822457880) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 954863184077553718) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 747674506507845644) (lf 15906709733) (lf 15906709733))) (node (node (lf 5436219401) (lf 107212987547678) (lf 5436219401) (lf 5436219401)) (node (lf 131403519221931) (lf 1134992876326748188) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114947140) (lf 963886876006727764) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 61030076637231) (lf 828759097989267470) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 6715326495144419672198) (lf 918839888039215168) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702591025301) (lf 8264961092519480180776) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206549) (lf 96767425511456) (lf 134705007206549) (lf 134705007206549)) (node (lf 925761) (lf 135251070599200) (lf 925761) (lf 925761)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 1098986073029640240) (lf 10000343173)) (node (lf 1400995) (lf 7379409281792660979736) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 95665028448302) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 1098959682065825800) (lf 14832738461) (lf 14832738461))) (node (node (lf 5167751181) (lf 918817891968114712) (lf 5167751181) (lf 5167751181)) (node (lf 1400875) (lf 7084306414808068325404) (lf 1400875) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 1135012667535769664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577798375) (lf 7231916387398939181068) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465171) (lf 878300894658461736) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 7822230222052832739358) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 882780302010253320) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662547) (lf 792714901499150356) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462613) (lf 1135014321366990912) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 9298113868637915480104) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951430) (lf 127554355945508) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293449) (lf 16510287904) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 127556637884486) (lf 2617368583)) (node (lf 8412526040113757855906) (lf 9297933715856727310360) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 864790092018352180) (lf 12953575583) (lf 12953575583)) (node (lf 794717) (lf 1098969577670623240) (lf 794717) (lf 794717))) (node (node (lf 2080497671) (lf 864780749122306076) (lf 2080497671) (lf 2080497671)) (node (lf 90673421238059478307651596) (lf 7527082315773431414812) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453641) (lf 1008916274136858696) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108407095464) (lf 1108015260101345292) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 99516071190661) (lf 918841537910636588) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783081) (lf 900806794409476126) (lf 106114751783081) (lf 106114751783081)) (node (lf 1712209) (lf 936833944040112140) (lf 1712209) (lf 1712209)) (node (lf 9298262528114529304756) (lf 747680004065984534) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1286173) (lf 112157702848579) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 8264952087519248678956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510256201) (lf 1071953478740197424) (lf 6510256201) (lf 6510256201)) (node (lf 3424537) (lf 135255768793120) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1677795335) (lf 3318163) (lf 1099009164116344900) (lf 1677795335)) (node (lf 8486285992611741450374) (lf 9298023787849274884120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115624304824) (lf 9298122882434240004148) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 1044943974328483848) (lf 1876163) (lf 1876163))) (node (node (lf 3288457229) (lf 1134996726765027356) (lf 3288457229) (lf 3288457229)) (node (lf 8707655931444491223180) (lf 9298059818845317169180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476249747652) (lf 954875278705459276) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 110016382146554406048989228) (lf 1071934784021987342) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 30238650327059) (lf 1135002774548742190) (lf 30238650327059) (lf 30238650327059)) (node (lf 1482805) (lf 9298167906335885885470) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 85222083526676) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104597278908) (lf 747687700647411744) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 86440483642843358226989070) (lf 1008922871206674499) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 864792845361676440) (lf 8265060173910305767468) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1007699) (lf 1071971070926241872) (lf 1007699) (lf 1007699)) (node (lf 3309861) (lf 7674737337554715590692) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 1106053) (lf 3375401) (lf 1098992669294198820) (lf 1106053)) (node (lf 105014031999119) (lf 1135023667417153620) (lf 105014031999119) (lf 105014031999119)) (node (lf 1007679) (lf 1135001672419491884) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 135255769178220) (lf 1810635) (lf 1810635))) (node (node (lf 4899282953) (lf 3244397) (lf 1108015264664748112) (lf 4899282953)) (node (lf 22542605918217) (lf 918817892102406168) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 8265006136212335362102) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 135255500587016) (lf 1892515) (lf 1892515))) (node (node (lf 3288604687) (lf 774708756708950046) (lf 3288604687) (lf 3288604687)) (node (lf 26941189316623) (lf 1008892084881047580) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044949476249731208) (lf 9298167931624653324364) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127590605) (lf 828752500919402510) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 87421443301523) (lf 1008913530995081268) (lf 87421443301523) (lf 87421443301523)) (node (lf 1387141674136010772) (lf 774711500119310376) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 16309215443) (lf 1062934734143586324) (lf 16309215443) (lf 16309215443)) (node (lf 16510730462) (lf 936838887815544864) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 872488965) (lf 3424565) (lf 1044949473899970598) (lf 872488965)) (node (lf 35736342732825) (lf 6198808653873847435288) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362575901) (lf 7822284274044454305838) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 7674485120582419595272) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 128104447385737) (lf 9298167903037351002136) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377215173) (lf 9298167919530025418806) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 1062926485121400844) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090458612383752) (lf 1008913529518686238) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 131403519221903) (lf 7527046288075924013086) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 1135024762163953750) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407344877742) (lf 1107982274886238222) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551422750854) (lf 107215269249088) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002839869819446395028) (lf 864783494948585512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 108862053597216) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 127555160375328) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 1107994371796025392) (lf 13221601413)) (node (lf 55528894341157) (lf 9297870665461944008728) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091037) (lf 8265105211006091182126) (lf 16980091037) (lf 16980091037)) (node (lf 6510338079) (lf 792708304429383688) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552835717) (lf 1008889885857701912) (lf 112711552835717) (lf 112711552835717)) (node (lf 15772000427) (lf 7084324429206577840156) (lf 15772000427) (lf 15772000427)) (node (lf 127008023044231) (lf 8265105220901695832128) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911015) (lf 936849886958714892) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801187861) (lf 918826693899681832) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477615) (lf 819742001116659742) (lf 4362477615) (lf 4362477615)) (node (lf 8707854107422429315212) (lf 1071941932593037320) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664576213) (lf 135249862590484) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 828746454143238280) (lf 1008916274136809539) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669479) (lf 9298167911833444024360) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 936839992360697894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440913) (lf 134153572483104) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3408207) (lf 16376463544) (lf 9597689991)) (node (lf 30239724216359) (lf 9297942723055982067736) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819226783) (lf 8265060178308352278580) (lf 12819226783) (lf 12819226783)) (node (lf 123709958095056) (lf 1044931879700398088) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 43433863667727) (lf 89620667285532) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739125925) (lf 8264961085922410414108) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436416009) (lf 9298113886230101524552) (lf 5436416009) (lf 5436416009)) (node (lf 16040943819) (lf 828744804337893390) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136348821) (lf 94568939651116) (lf 117110136348821) (lf 117110136348821)) (node (lf 105564995961000) (lf 963857187447881758) (lf 105564995961000) (lf 105564995961000)) (node (lf 6510223439) (lf 85221680873486) (lf 6510223439) (lf 6510223439)) (node (lf 16577781943) (lf 7231862349700968775702) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280076) (lf 117660831105102) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115288719513) (lf 7896071249239915102252) (lf 106115288719513) (lf 106115288719513)) (node (lf 794697) (lf 891820488761327684) (lf 794697) (lf 794697)) (node (lf 3490077) (lf 7674593222366639472676) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 135255500816420) (lf 1597573)) (node (lf 999903581552459926) (lf 117660831318102) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548467) (lf 8265105209906579554348) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 828739306377019400) (lf 1826971) (lf 1826971))) (node (node (lf 110511187370117) (lf 3457393) (lf 1108016366055440492) (lf 110511187370117)) (node (lf 1333091880732491784) (lf 9298077831044803428376) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1630403) (lf 900819988549009462) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 6051171644292049518604) (lf 1990851) (lf 1990851))) (node (node (lf 3288440841) (lf 878307491057238046) (lf 3288440841) (lf 3288440841)) (node (lf 91276186993368266130636814) (lf 954848890426392604) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 1008923970718318670) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598604) (lf 1044925283033186318) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 118208171548823) (lf 100066497790006) (lf 118208171548823) (lf 118208171548823)) (node (lf 99517816152213) (lf 9297933724652820332584) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704818709) (lf 936833944711200790) (lf 5704818709) (lf 5704818709)) (node (lf 135255903944894) (lf 135250936365088) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1409392645) (lf 3473719) (lf 1108015261846175782) (lf 1409392645)) (node (lf 6509830169) (lf 7895909108658213191704) (lf 6509830169) (lf 6509830169)) (node (lf 4094009373) (lf 900815590502498350) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 1098956383530893320) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624500363) (lf 756694357796782104) (lf 13624500363) (lf 13624500363)) (node (lf 128105521160329) (lf 7379409283991684235292) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670172896167502018) (lf 9298059838636526469184) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 828752500785184780) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 1134996726899245086) (lf 10134659219) (lf 10134659219)) (node (lf 131403384938639) (lf 7084333437505344225310) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 698140414741495816) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584210993) (lf 1044943974731137038) (lf 7584210993) (lf 7584210993))) (node (node (lf 2214797335) (lf 1008911876090257472) (lf 2214797335) (lf 2214797335)) (node (lf 11437260579116744491030) (lf 9298059825442386935848) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 47834326425623) (lf 16375832608) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326211) (lf 107764488110112) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 1071984266475061296) (lf 7231862348606289805445)) (node (lf 99517413531813) (lf 8264898033328603856920) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 9298167915131978907694) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 1062924286098145288) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828891447050372) (lf 1134990677303123992) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1417261) (lf 774704905331245084) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 9298167925027583557696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608430249) (lf 1044942875085275148) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516071190675) (lf 1008913530189774888) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477613) (lf 7896071241543333707806) (lf 4362477613) (lf 4362477613)) (node (lf 44535523106831) (lf 698139315498287116) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664461493) (lf 891813891221798932) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 253979) (lf 112155421147203) (lf 253979) (lf 253979)) (node (lf 135802505322663) (lf 783720898397323308) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839167513) (lf 135251071557670) (lf 5839167513) (lf 5839167513)) (node (lf 3358995) (lf 134153706717216) (lf 3358995) (lf 3358995)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 1098987173883461700) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 8264961083723387158552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575921) (lf 1008905279020580916) (lf 4362575921) (lf 4362575921)) (node (lf 15101296848) (lf 936849886690279432) (lf 15101296848) (lf 15101296848))) (node (node (lf 86871016292486) (lf 1008892084880695324) (lf 86871016292486) (lf 86871016292486)) (node (lf 130304007577765) (lf 864776895597117468) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 1008916275210747976) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 792711602964267022) (lf 1941613) (lf 1941613))) (node (node (lf 7822230218758660702340) (lf 864786796906020910) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691405331) (lf 7896161313535881281566) (lf 3691405331) (lf 3691405331)) (node (lf 7583965261) (lf 792711607997562894) (lf 7583965261) (lf 7583965261)) (node (lf 1007731) (lf 1107982275423109142) (lf 1007731) (lf 1007731))) (node (node (lf 846763051944411276) (lf 7516831811) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101716973658265) (lf 7822320301741961707564) (lf 101716973658265) (lf 101716973658265)) (node (lf 778333) (lf 1071964473856475204) (lf 778333) (lf 778333)) (node (lf 3440927) (lf 1044931881579446308) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3506477) (lf 1044931881713664038) (lf 1597575)) (node (lf 2214846493) (lf 123152819290179) (lf 2214846493) (lf 2214846493)) (node (lf 1564843) (lf 9298167914032467279916) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1098955284019249160) (lf 1810525) (lf 1810525))) (node (node (lf 900803497552822404) (lf 3449251) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 128104984289447) (lf 7896161310237346398232) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412161093) (lf 1008906378532208694) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 8707529812508821061644) (lf 7315693637) (lf 7315693637))) (node (node (lf 5436219405) (lf 918821190502998046) (lf 5436219405) (lf 5436219405)) (node (lf 91277957943850287122137102) (lf 9298122869240100470812) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928820162629) (lf 1135030259721961550) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413527748780) (lf 6494001589552452780046) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118208171532435) (lf 1135007169977540662) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702859493557) (lf 783718701655769128) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470319253) (lf 90170355646496) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389533793) (lf 936839987327189024) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 127555698294832) (lf 4630683653)) (node (lf 352291) (lf 6198817661073102192664) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 9298077843139431333934) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 6124985639985762959368) (lf 16980353237) (lf 16980353237))) (node (node (lf 42334217674763) (lf 900809545872900120) (lf 42334217674763) (lf 42334217674763)) (node (lf 8560118005452542083208) (lf 711654510547943452) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670172895966150788) (lf 9298077853035035983936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 6494001588452941152268) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161207443) (lf 783718705078321192) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651726) (lf 783713204097630238) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629957) (lf 792718755695558664) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 1108015260235563022) (lf 1990771) (lf 1990771))) (node (node (lf 2214797321) (lf 107215269527616) (lf 2214797321) (lf 2214797321)) (node (lf 1396149973036613654) (lf 92366493564968) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 135804116164759) (lf 101166076878884) (lf 135804116164759) (lf 135804116164759)) (node (lf 3547567) (lf 129754720993312) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 936856486981271620) (lf 2617319431)) (node (lf 99517413499013) (lf 7895981166252251250712) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 819754095744565300) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 1044925282630533128) (lf 14967038111) (lf 14967038111))) (node (node (lf 1171471) (lf 756694358065217564) (lf 1171471) (lf 1171471)) (node (lf 59926403915789) (lf 783712104586002460) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899528773) (lf 9298077857433082495048) (lf 4899528773) (lf 4899528773)) (node (lf 1049465172316979368) (lf 1062977064804384780) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 86321931657349) (lf 810742501865848876) (lf 86321931657349) (lf 86321931657349)) (node (lf 7583834161) (lf 7527172388865490616350) (lf 7583834161) (lf 7583834161)) (node (lf 100949364644900102929465358) (lf 792718755963994124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135041812513980596) (lf 1044943975133790228) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1302683) (lf 963882476215304259) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651925142) (lf 9297942734051098345516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 712777) (lf 936845489918836784) (lf 712777) (lf 712777)) (node (lf 3293461) (lf 16376463392) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 1098992671441682500) (lf 13355901063)) (node (lf 127005875314855) (lf 7822284261949826400280) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557171377) (lf 954862084565925940) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892581) (lf 1044942874816839688) (lf 1892581) (lf 1892581))) (node (node (lf 783713206178758790) (lf 89620667564060) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130303739076749) (lf 9298023790048298139676) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 112157702864972) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722466349) (lf 936826793187606542) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 30238650343447) (lf 95668451278894) (lf 30238650343447) (lf 30238650343447)) (node (lf 16308936883) (lf 963857189192777758) (lf 16308936883) (lf 16308936883)) (node (lf 14027423944) (lf 127553751859214) (lf 14027423944) (lf 14027423944)) (node (lf 139104664527037) (lf 1044942875756363798) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414155484147122316) (lf 138551552344142) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864792845495992472) (lf 918828887218683948) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778315) (lf 1071965573368102982) (lf 778315) (lf 778315)) (node (lf 3178789) (lf 127555698196516) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335443) (lf 3457327) (lf 1062950678270148646) (lf 1335443)) (node (lf 4362346527) (lf 138549404860528) (lf 4362346527) (lf 4362346527)) (node (lf 855787295240175770) (lf 810743597954924590) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321693) (lf 6124958618387998687240) (lf 6510321693) (lf 6510321693))) (node (node (lf 900812294652502148) (lf 3416479) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 97318121808009) (lf 8265105198911463276568) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115943859833552900) (lf 9298113876334496874550) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 792710503452639244) (lf 16443580645) (lf 16443580645))) (node (node (lf 5436219425) (lf 954849988058832926) (lf 5436219425) (lf 5436219425)) (node (lf 105015240155303) (lf 7084306415907579953182) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 1008922872280514644) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503521126143666995246) (lf 7674638246268285353998) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7895918115861830975622) (lf 918839882200670272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 7527136365566029725736) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 96765278027808) (lf 134704470204565) (lf 134704470204565)) (node (lf 794689) (lf 101166881308704) (lf 794689) (lf 794689)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 1107993272284381232) (lf 11074084997)) (node (lf 1466531) (lf 7526983234382605828120) (lf 1466531) (lf 1466531)) (node (lf 12685058205) (lf 1135002771931119662) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 675614713043927048) (lf 16980353181) (lf 16980353181))) (node (node (lf 42334217805837) (lf 954846689523949592) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154485291) (lf 7527028272577902870556) (lf 3154485291) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 7896161332227578953792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 7305703363693911605260) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004497941) (lf 878301994170105896) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622125) (lf 8264952079822667284510) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 891797947497889800) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662515) (lf 101165002129428) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462601) (lf 954873077803057219) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669491) (lf 8265105207707556298792) (lf 135802102669491) (lf 135802102669491)) (node (lf 999917328870719638) (lf 1062939682415673380) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326217) (lf 891820483057057824) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 135253219278918) (lf 4764852231)) (node (lf 8412490009117514285188) (lf 783709903281045528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581247) (lf 9298023803242437673012) (lf 1581247) (lf 1581247)) (node (lf 794705) (lf 828759097586614280) (lf 794705) (lf 794705))) (node (node (lf 3154239495) (lf 864776894858919964) (lf 3154239495) (lf 3154239495)) (node (lf 90673421238059478307602444) (lf 7822230220953321111580) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 4899528713) (lf 109958679609416) (lf 4899528713) (lf 4899528713)) (node (lf 7449976939) (lf 666610812324053006) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235077) (lf 94568939372588) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751766697) (lf 9298059819944828796958) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412365) (lf 127553751842828) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041811574325428) (lf 792716001010778134) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 18143888187405) (lf 112163273179212) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288719541) (lf 810742498443296812) (lf 106115288719541) (lf 106115288719541)) (node (lf 794709) (lf 135251742646320) (lf 794709) (lf 794709)) (node (lf 3375389) (lf 135255903027232) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2751537159) (lf 3514795) (lf 1044949476047454278) (lf 2751537159)) (node (lf 8486322021408760414342) (lf 7896107267041817853976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115624304816) (lf 1008905280094470196) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876131) (lf 1098987169856929800) (lf 1876131) (lf 1876131))) (node (node (lf 5435940877) (lf 1134992876326379548) (lf 5435940877) (lf 5435940877)) (node (lf 8707709976289488486540) (lf 7896125283639350624284) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936859236700815496) (lf 9298113888429124780108) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110016824868412175078228012) (lf 134149948309518) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 47832447049751) (lf 864790095440904244) (lf 47832447049751) (lf 47832447049751)) (node (lf 29140480991253) (lf 1134993975838375966) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 747682760227078164) (lf 5839167571) (lf 5839167571)) (node (lf 139104060407996) (lf 792723697592205344) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 86441664234464075638292494) (lf 1008922877850550356) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516157) (lf 918828889500385324) (lf 516157) (lf 516157)) (node (lf 679963) (lf 129757942603884) (lf 679963) (lf 679963)) (node (lf 3162407) (lf 1044943976207532068) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1138821) (lf 3408169) (lf 1107999868548939812) (lf 1138821)) (node (lf 122606218043535) (lf 1008923970718318659) (lf 122606218043535) (lf 122606218043535)) (node (lf 417835) (lf 8265096202707324796972) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 5239505895649074839560) (lf 1810587) (lf 1810587))) (node (node (lf 79791760605869319544422404) (lf 3244399) (lf 1071986469256413292) (lf 79791760605869319544422404)) (node (lf 26940786663433) (lf 7896125281440327368728) (lf 26940786663433) (lf 26940786663433)) (node (lf 614467) (lf 864791191529979958) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1099008060578168840) (lf 1990891) (lf 1990891))) (node (node (lf 5436088335) (lf 783715955963707422) (lf 5436088335) (lf 5436088335)) (node (lf 61026184060967) (lf 85769423798300) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663051) (lf 1135019264605814860) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 7231862345302922264590) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615582834835) (lf 963877534855512118) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740197) (lf 7895981175048344272936) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 85222217744406) (lf 16309182611) (lf 16309182611)) (node (lf 16510730430) (lf 127554354970656) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1409359877) (lf 3473717) (lf 8781587019075087368230) (lf 1409359877)) (node (lf 4362346525) (lf 6346382606463792283672) (lf 4362346525) (lf 4362346525)) (node (lf 4094074925) (lf 8265006131814288850990) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 1044913188002447368) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624254603) (lf 734172511369134104) (lf 13624254603) (lf 13624254603)) (node (lf 101716705222793) (lf 1134990677303492632) (lf 101716705222793) (lf 101716705222793)) (node (lf 117111478853765) (lf 1135007169977909302) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 1071933684510359564) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389090458612367368) (lf 89620801781790) (lf 10035389090458612367368) (lf 10035389090458612367368)) (node (lf 96218744414351) (lf 8264916051025648255006) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 1135030259722092640) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211053) (lf 936849887092932622) (lf 7584211053) (lf 7584211053))) (node (node (lf 1253401) (lf 954870336271843392) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 7822320299542938452008) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653250196) (lf 114359611818016) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3219847) (lf 1062946276330831904) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 1044949474571059248) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 7084306412609045069848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808193998979228) (lf 963865985285799982) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6376054863) (lf 101164196823048) (lf 6376054863) (lf 6376054863))) (node (node (lf 112711552966797) (lf 1008913529116033048) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452171) (lf 7527046286976412385308) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575462789314) (lf 963875880890449984) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 127555697999884) (lf 16577781959) (lf 16577781959))) (node (node (lf 83417800140907063963435012) (lf 107213658636328) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7583703087) (lf 7379562407478526738462) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898083468) (lf 134150821576712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664576181) (lf 7231862348601457147924) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101165338640520) (lf 109964249923656) (lf 101165338640520) (lf 101165338640520)) (node (lf 135802102669463) (lf 1134999473396514856) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272597) (lf 127554490163238) (lf 6510272597) (lf 6510272597)) (node (lf 3457297) (lf 135253084110880) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 135255769415788) (lf 10134560903)) (node (lf 30239724199943) (lf 8264952076524132401176) (lf 30239724199943) (lf 30239724199943)) (node (lf 1564847) (lf 918833287546896436) (lf 1564847) (lf 1564847)) (node (lf 15101313244) (lf 8707655911099364409352) (lf 15101313244) (lf 15101313244))) (node (node (lf 96217938911371) (lf 85767142006812) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739125901) (lf 819740901605031964) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614661) (lf 8265105225299742343240) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 1107967981234864142) (lf 16040943787) (lf 16040943787))) (node (node (lf 6641530511650192507012) (lf 94565516730412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105564995944616) (lf 1008893184392675358) (lf 105564995944616) (lf 105564995944616)) (node (lf 7583965263) (lf 738675560569667598) (lf 7583965263) (lf 7583965263)) (node (lf 16577650871) (lf 7674584207470803320854) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663780156267462668) (lf 123151745400899) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717107875993) (lf 8265006130714777223212) (lf 101717107875993) (lf 101717107875993)) (node (lf 794649) (lf 936856485035114564) (lf 794649) (lf 794649)) (node (lf 3522845) (lf 1098969579549671460) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 1108015261711958052) (lf 1138823)) (node (lf 999903581552459918) (lf 1135024762163740739) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548459) (lf 963864885774172204) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 7674476113383164837896) (lf 1728667) (lf 1728667))) (node (node (lf 110512261111941) (lf 3482023) (lf 135256306712684) (lf 110512261111941)) (node (lf 128104447402149) (lf 1008889885857792024) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 9298059833138968330294) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 828740406157099020) (lf 1990819) (lf 1990819))) (node (node (lf 5435924489) (lf 900809546275553310) (lf 5435924489) (lf 5435924489)) (node (lf 91277957943850287122169894) (lf 9298113862040845713436) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772246155) (lf 117655261069390) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930598572) (lf 8781388847497343172622) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 100615582834823) (lf 100063074869302) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702322573461) (lf 7084333443002902364200) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544200348022960848916) (lf 127553751924758) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1024113) (lf 792724797103849504) (lf 1024113) (lf 1024113)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 882806693846089776) (lf 2483134469)) (node (lf 6510092321) (lf 8264843990133075312664) (lf 6510092321) (lf 6510092321)) (node (lf 8389107757) (lf 9298059828740921819182) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 5534689829625983565832) (lf 16980386013) (lf 16980386013))) (node (node (lf 7453250302387237781643) (lf 878294296514854936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6789194545579406164104) (lf 711654508266242076) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7822338331541218279556) (lf 918839882334961728) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 7674584201973245181964) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013707411) (lf 1134993975838007326) (lf 12013707411) (lf 12013707411)) (node (lf 7010555477762724118670) (lf 783713201815928862) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 85221278220296) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194641) (lf 8781587005880947834894) (lf 7584194641) (lf 7584194641))) (node (node (lf 1677910025) (lf 1008913531800387648) (lf 1677910025) (lf 1677910025)) (node (lf 1396149973036711974) (lf 8265060171711282511912) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 12617996332616565440534) (lf 16510050336) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3449251) (lf 108863999754272) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1099008063262523440) (lf 1105927)) (node (lf 95119098552453) (lf 756688307798474776) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592287) (lf 1135002771931398190) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 134149545656328) (lf 1843423) (lf 1843423))) (node (node (lf 918828892453707914) (lf 1135014318682636312) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 26941055082509) (lf 9297933718055750565916) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575395639430) (lf 1135012667536048192) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108474212521) (lf 1044943974596919308) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117108257235091) (lf 107213658914856) (lf 117108257235091) (lf 117108257235091)) (node (lf 7583703085) (lf 8265006123018195828766) (lf 7583703085) (lf 7583703085)) (node (lf 61028197523471) (lf 698140415009931276) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664330421) (lf 127555698065428) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 221203) (lf 112163272900684) (lf 221203) (lf 221203)) (node (lf 135801968320663) (lf 7895990184446622285868) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272585) (lf 101166882185264) (lf 6510272585) (lf 6510272585)) (node (lf 3178773) (lf 135253218344992) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 1044949475913236548) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 819738702581776408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362477601) (lf 98963563331636) (lf 4362477601) (lf 4362477601)) (node (lf 876647) (lf 127555697967112) (lf 876647) (lf 876647))) (node (node (lf 95667109314694) (lf 1008895937198424092) (lf 95667109314694) (lf 95667109314694)) (node (lf 103915728511117) (lf 7822284264148849655836) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614601) (lf 9298167929425630068808) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792478765) (lf 101164599476238) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7822230220957683957892) (lf 95668451000366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7717969971) (lf 8265096195010743402526) (lf 7717969971) (lf 7717969971)) (node (lf 7583965257) (lf 101165472792590) (lf 7583965257) (lf 7583965257)) (node (lf 1007723) (lf 882806692101259286) (lf 1007723) (lf 1007723))) (node (node (lf 990878240020267148) (lf 13087146062) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288604825) (lf 8265042159511796252716) (lf 106115288604825) (lf 106115288604825)) (node (lf 761931) (lf 936857584546742342) (lf 761931) (lf 761931)) (node (lf 3473695) (lf 1098975077107892260) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 1098975077242109990) (lf 1204363)) (node (lf 53328528793629) (lf 123158389456992) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564827) (lf 1135001672419770412) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 1107962483273990152) (lf 6510321749) (lf 6510321749))) (node (node (lf 900812293645844612) (lf 3187075) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716168335497) (lf 8265096191712208519192) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926090784102505085681668) (lf 100063074959414) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 1098959682334261260) (lf 7315693605) (lf 7315693605))) (node (node (lf 3288604681) (lf 918841536971112478) (lf 3288604681) (lf 3288604681)) (node (lf 97318524510375) (lf 1008892085954936860) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 138546787516494) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 7674593210272011567118) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532423) (lf 1135014320695902262) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973625493) (lf 7822230227550390878248) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 91269867290656) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389533761) (lf 127554489204768) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 7305793455477668479024) (lf 4630814725)) (node (lf 1351843) (lf 6420178589958019465240) (lf 1351843) (lf 1351843)) (node (lf 12953559197) (lf 963865983540903982) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 828743704423596040) (lf 14832803997) (lf 14832803997))) (node (node (lf 3020136461) (lf 900827138058944536) (lf 3020136461) (lf 3020136461)) (node (lf 8560118009301034123400) (lf 9297870667660967264284) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630279) (lf 1008911876090347584) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1044926382410612748) (lf 6912794663) (lf 6912794663))) (node (node (lf 7748434236364146507923) (lf 878297596123529256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 9297942726354516951070) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 101165472743432) (lf 121509793800333) (lf 121509793800333)) (node (lf 1666398940054569010) (lf 675621310113693716) (lf 1666398940054569010) (lf 1666398940054569010))) (node (node (lf 10330320810210796666888) (lf 1135012670153392192) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11437260579116744491030) (lf 8265096200508301541416) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804653068487) (lf 882795697320525860) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 130854232637472) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 127556503666756) (lf 4764803079)) (node (lf 125906229502117) (lf 8264916047727113371672) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 864790089736650804) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 1098968478158979080) (lf 1826975) (lf 1826975))) (node (node (lf 2080497675) (lf 774708756574732316) (lf 2080497675) (lf 2080497675)) (node (lf 90671650296583557193433100) (lf 9297942725255005323292) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 40136939708425) (lf 954873077803106376) (lf 40136939708425) (lf 40136939708425)) (node (lf 1049465172316979368) (lf 134155988992012) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516339658901) (lf 864785697394393132) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526761) (lf 7822320294045380313118) (lf 97318524526761) (lf 97318524526761)) (node (lf 100949364644900102929432590) (lf 101165472776204) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135041812513849524) (lf 1108015260638216212) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1269907) (lf 963882483530252364) (lf 1269907) (lf 1269907)) (node (lf 9076626847213796245654) (lf 7084360466799689891884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839069209) (lf 127555161251888) (lf 5839069209) (lf 5839069209)) (node (lf 3162391) (lf 16510681120) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 1062977068562481220) (lf 13356032135)) (node (lf 6715398561535624495238) (lf 8265006119719660945432) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 869299194305118384) (lf 9298113875234985246772) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925349) (lf 1098986070345285640) (lf 1925349) (lf 1925349))) (node (node (lf 1006739465) (lf 85769423708188) (lf 1006739465) (lf 1006739465)) (node (lf 6936768500368374268044) (lf 8265042150715703230492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595131529) (lf 1135019264605536332) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429613) (lf 127552878542862) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 47830836387863) (lf 95665028358190) (lf 47830836387863) (lf 47830836387863)) (node (lf 16308953267) (lf 9298122870339612098590) (lf 16308953267) (lf 16308953267)) (node (lf 15034097868) (lf 1062934733740933134) (lf 15034097868) (lf 15034097868)) (node (lf 139104597410012) (lf 1044943975268007958) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1302559) (lf 963886874261880899) (lf 1302559) (lf 1302559)) (node (lf 833265998702641304) (lf 7822338316140471222316) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1007711) (lf 127557308735568) (lf 1007711) (lf 1007711)) (node (lf 3195173) (lf 1062950678135930916) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597587) (lf 3506479) (lf 7674728331454972461094) (lf 1597587)) (node (lf 6509830175) (lf 138546787516483) (lf 6509830175) (lf 6509830175)) (node (lf 1548349) (lf 8264961095818015064110) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 6493893499862860808200) (lf 6241820749) (lf 6241820749))) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 128104984289445) (lf 963853890657894424) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747322053) (lf 963870383332311094) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 101164465258508) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035244966473235529736) (lf 963877533244899358) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 97318524477583) (lf 8264898036627138740254) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827885064449117683724) (lf 1135023662652325972) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110620845065368920025317422) (lf 1044931880103051278) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7896026205551489900690) (lf 918841539252813888) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 6936804533563976614036) (lf 864783492666884136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364932) (lf 12349300768) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7584096321) (lf 882802288551657504) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 7674737344151785357360) (lf 13221568645)) (node (lf 1351717) (lf 711652309242986520) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 8265096203806836424750) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 1044917586049024008) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049483) (lf 963853888912908312) (lf 95118293049483) (lf 95118293049483)) (node (lf 3020251147) (lf 8264898035527627112476) (lf 3020251147) (lf 3020251147)) (node (lf 98531217821732469624815622) (lf 8265096213702441074752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 7674638245168773726220) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190542357) (lf 864783498371137576) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719405) (lf 810734801861902366) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 936833943771676680) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880275) (lf 127553281196052) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 954873085252239432) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091735) (lf 963862686750916648) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553951382) (lf 792724804284579878) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3358987) (lf 936856480001851424) (lf 3358987) (lf 3358987)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 127557308973136) (lf 2617434119)) (node (lf 8412526037914533249156) (lf 7895990173451506008088) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292335) (lf 8265042163909842763828) (lf 12819292335) (lf 12819292335)) (node (lf 6510223393) (lf 7231916385199915925512) (lf 6510223393) (lf 6510223393))) (node (node (lf 3154370575) (lf 878307490923020316) (lf 3154370575) (lf 3154370575)) (node (lf 97318390292645) (lf 8264952078723155656732) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416069) (lf 1135017065582280776) (lf 5436416069) (lf 5436416069)) (node (lf 16040960235) (lf 6051198666989325418510) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 954870334929666092) (lf 117110136316053) (lf 117110136316053)) (node (lf 864788446912544936) (lf 8265060166213724373022) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 62127843434573) (lf 1062934733606715404) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880279) (lf 101165136347158) (lf 16577880279) (lf 16577880279))) (node (node (lf 85835946946058649289785356) (lf 1135019264605519939) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 101717107974313) (lf 9297969755648862617644) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510256153) (lf 114361558589520) (lf 6510256153) (lf 6510256153)) (node (lf 3391773) (lf 16510779424) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4899020807) (lf 3162467) (lf 1098992671575900230) (lf 4899020807)) (node (lf 8486322024707295297670) (lf 8265042148516679974936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115624272048) (lf 9298167918430513791028) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925351) (lf 1044949471886704648) (lf 1925351) (lf 1925351))) (node (node (lf 2214715401) (lf 1135014318951071772) (lf 2214715401) (lf 2214715401)) (node (lf 8707709974640019669132) (lf 8265060165114212745244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 963882477960216652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639757) (lf 135249459937294) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84023517438318590189256710) (lf 1008905279020367907) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363464594523139899412) (lf 6420241649148895789096) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14430150867) (lf 792718756500865044) (lf 14430150867) (lf 14430150867)) (node (lf 1139544861982818492) (lf 101166075904032) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 86441664369572614550798358) (lf 116555749425219) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499755) (lf 9298077842039919706156) (lf 499755) (lf 499755)) (node (lf 104576584825608356753915930) (lf 16376463515) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211559) (lf 1044949473765752868) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1204357) (lf 3424553) (lf 1062977066414997540) (lf 1204357)) (node (lf 855771350710796430) (lf 1008923977362178134) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178124558540946620442) (lf 954857686519414828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 630578716770140168) (lf 1827027) (lf 1827027))) (node (node (lf 110511187370119) (lf 3285391) (lf 135255769809004) (lf 110511187370119)) (node (lf 26940786647049) (lf 8265060162915189489688) (lf 26940786647049) (lf 26940786647049)) (node (lf 680003) (lf 9298023804341949300790) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1108015259832909832) (lf 1925315) (lf 1925315))) (node (node (lf 5436219407) (lf 864780749256523806) (lf 5436219407) (lf 5436219407)) (node (lf 61026184060943) (lf 1134992876326469660) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302231115) (lf 116555749425230) (lf 5302231115) (lf 5302231115)) (node (lf 130307497500845) (lf 7305649321597894688782) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118207768879251) (lf 1008906378532118582) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740181) (lf 8264916056523206393896) (lf 101716973740181) (lf 101716973740181)) (node (lf 8929188018558074372242) (lf 747682760361295894) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16510599358) (lf 1062939679260966944) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 134155989205030) (lf 2483101701)) (node (lf 6509830173) (lf 7084252369413516525592) (lf 6509830173) (lf 6509830173)) (node (lf 4094074909) (lf 864786793483468846) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 8707502788712033533960) (lf 8389369885) (lf 8389369885))) (node (node (lf 11476787339) (lf 878287699444989976) (lf 11476787339) (lf 11476787339)) (node (lf 128105521225897) (lf 6198817663272125448220) (lf 128105521225897) (lf 128105521225897)) (node (lf 125907571875973) (lf 8265042170506912530496) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547845) (lf 134149814091788) (lf 16443547845) (lf 16443547845))) (node (node (lf 1543675923) (lf 86868935335966) (lf 1543675923) (lf 1543675923)) (node (lf 131403384971431) (lf 774706004842872862) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 698134917183275016) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946257) (lf 7674728318260832927758) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677910037) (lf 963877535526600768) (lf 1677910037) (lf 1677910037)) (node (lf 1499191) (lf 7896107275837910876200) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 15570526240) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 134152230141984) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 8781587024572645507120) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 7379454317788934766616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 9298122879135705120814) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 936823494652723208) (lf 6376054815) (lf 6376054815))) (node (node (lf 774704907278172292) (lf 89620399128600) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15772016811) (lf 7895981168451274506268) (lf 15772016811) (lf 15772016811)) (node (lf 963880284776317062) (lf 9298122889031309770816) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 1062950676525318156) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980732527781374738436) (lf 963877533915988008) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703017) (lf 864777995108745246) (lf 3288703017) (lf 3288703017)) (node (lf 61028331806795) (lf 135250333204488) (lf 61028331806795) (lf 61028331806795)) (node (lf 134706483601589) (lf 7674584206371291693076) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101165338624136) (lf 1135017065582231619) (lf 101165338624136) (lf 101165338624136)) (node (lf 135801968418983) (lf 7084333445201925619756) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839167561) (lf 1062940781927301158) (lf 5839167561) (lf 5839167561)) (node (lf 3490065) (lf 936857579513495584) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 7674737355146901635140) (lf 11208302727)) (node (lf 56628540203047) (lf 810731503327019032) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564831) (lf 9298077846437966217268) (lf 1564831) (lf 1564831)) (node (lf 123709958095056) (lf 1098975075228844040) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 96217938911367) (lf 954870333855924252) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915728511141) (lf 7379562406379015110684) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147973) (lf 963880278936961096) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 738668406630514702) (lf 15772246187) (lf 15772246187))) (node (node (lf 7822122132367603810436) (lf 107213927350316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 86868935426078) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 747682759824424974) (lf 5436448841) (lf 5436448841)) (node (lf 1112522164304265398) (lf 1044925283570057238) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 103914386137229) (lf 123158389325902) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288703145) (lf 864785693971841068) (lf 106115288703145) (lf 106115288703145)) (node (lf 598041) (lf 127556503429188) (lf 598041) (lf 598041)) (node (lf 3359007) (lf 828759099465662500) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3440941) (lf 828759099599880230) (lf 1204359)) (node (lf 8191210140077751713934) (lf 1135024766928781398) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548443) (lf 9298122878036193493036) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1044912088490803208) (lf 1663131) (lf 1663131))) (node (node (lf 110512261243017) (lf 3424627) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222823) (lf 83570400542744) (lf 101716705222823) (lf 101716705222823)) (node (lf 1728707) (lf 8265060179407863906358) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 8707502790911056789516) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3288604685) (lf 900827138461597726) (lf 3288604685) (lf 3288604685)) (node (lf 91277957880799342247591950) (lf 8265105201110486532124) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1053954476615417994) (lf 1135024762163740750) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1067481769849749676) (lf 1098968478561632270) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118207768879239) (lf 107214598438966) (lf 118207768879239) (lf 118207768879239)) (node (lf 103916265447589) (lf 7895990182247599030312) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 1062934734277804054) (lf 134704470319301) (lf 134704470319301)) (node (lf 1024097) (lf 101166210138144) (lf 1024097) (lf 1024097)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 891813893100847152) (lf 4630618117)) (node (lf 303139) (lf 702645112269930520) (lf 303139) (lf 303139)) (node (lf 8389107741) (lf 8265060175009817395246) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 666607513789169672) (lf 15101304989) (lf 15101304989))) (node (node (lf 1155085) (lf 774708756306296856) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034123428) (lf 7822131141761518780444) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412634141899923931268) (lf 8265060184905422045248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1044925282898968588) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 1135014319085289502) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 7895990176750040891422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 738675560167014408) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194609) (lf 1098992667817803790) (lf 7584194609) (lf 7584194609))) (node (node (lf 2214797333) (lf 105564055928896) (lf 2214797333) (lf 2214797333)) (node (lf 1396149973036711958) (lf 9298077839840896450600) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 135804116164807) (lf 747687708499165220) (lf 135804116164807) (lf 135804116164807)) (node (lf 3482023) (lf 114361557975072) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 1108015262517264432) (lf 1006706695)) (node (lf 125905692598437) (lf 9297915701458217795608) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309039) (lf 7822239241346715402292) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 135249057284104) (lf 15101321375) (lf 15101321375))) (node (node (lf 7527046286980775231620) (lf 734173611149213724) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926672416805) (lf 783712102304301084) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 8265060189303468556360) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 1044949472155140108) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516339626131) (lf 1134999476013858856) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362477609) (lf 864777997390446622) (lf 4362477609) (lf 4362477609)) (node (lf 100948774286038799349235726) (lf 85221546655756) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 134705544077493) (lf 134152767832084) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 221195) (lf 954875276826345539) (lf 221195) (lf 221195)) (node (lf 7010591510958326464662) (lf 8264925065921484406828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794711) (lf 882802294390292528) (lf 794711) (lf 794711)) (node (lf 3195157) (lf 127557308121120) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3277145) (lf 8707800059272789360708) (lf 13355835527)) (node (lf 100617059377319) (lf 9297978751853001097240) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806208975238779502624) (lf 1135006070466002996) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 843843) (lf 1062950676256882696) (lf 843843) (lf 843843))) (node (node (lf 95668115988618) (lf 1008892084880957468) (lf 95668115988618) (lf 95668115988618)) (node (lf 130304007577741) (lf 8265006121918684200988) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147913) (lf 1135017065582559304) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 882783596853854222) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7822230220957885309060) (lf 107214061289518) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282405043) (lf 954849989938020382) (lf 12282405043) (lf 12282405043)) (node (lf 7584096337) (lf 882790748645785614) (lf 7584096337) (lf 7584096337)) (node (lf 2072701) (lf 936849887629803542) (lf 2072701) (lf 2072701))) (node (node (lf 990895282651873428) (lf 138549404860494) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7084382990303170461848) (lf 900814490990870572) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1007709) (lf 127556637646918) (lf 1007709) (lf 1007709)) (node (lf 3490079) (lf 891813892295540772) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335435) (lf 3408175) (lf 936849888703545382) (lf 1335435)) (node (lf 2214846489) (lf 1135030262339436640) (lf 2214846489) (lf 2214846489)) (node (lf 1466539) (lf 7084360467899201519662) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 639585916024897544) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160359) (lf 954846691403137048) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681079912863791333380) (lf 1135007169977630774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 738667307118886924) (lf 6778560549) (lf 6778560549))) (node (node (lf 5436088329) (lf 89620801503262) (lf 5436088329) (lf 5436088329)) (node (lf 97318524510351) (lf 9298167905236374257692) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 8265105231896812109908) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856700463) (lf 1044926382544830478) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782210711) (lf 900827140743299136) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702591025317) (lf 8264952085320225423400) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 96760244731931) (lf 121510330671253) (lf 121510330671253)) (node (lf 925793) (lf 134151558971424) (lf 925793) (lf 925793)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 1044942877501194288) (lf 9463472261)) (node (lf 1368227) (lf 7084261376612771282968) (lf 1368227) (lf 1368227)) (node (lf 16980123837) (lf 1008901980485697582) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 1044916486537379848) (lf 16980353229) (lf 16980353229))) (node (node (lf 5167620109) (lf 918823944382414872) (lf 5167620109) (lf 5167620109)) (node (lf 8560118009301034107016) (lf 6346436651858344083484) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 47834058006599) (lf 105560633098304) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 828759097855049740) (lf 16040927463) (lf 16040927463))) (node (node (lf 1220629) (lf 810740302842593320) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 7379508364282998194206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 882790748243132424) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 738671705165398036) (lf 16577896691) (lf 16577896691))) (node (node (lf 84122774184073) (lf 1135012667535679552) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957927) (lf 954855487496159272) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 936838892849070116) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 16376070176) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 3375437) (lf 936857586492899398) (lf 1543626759)) (node (lf 6641602578041397330052) (lf 774702706307989528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 8265006135112823734324) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 1044926382142177288) (lf 1843297) (lf 1843297))) (node (node (lf 3154239499) (lf 783715955829489692) (lf 3154239499) (lf 3154239499)) (node (lf 90673421184014633310388236) (lf 7084360458003596869660) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436416071) (lf 963880277192065096) (lf 5436416071) (lf 5436416071)) (node (lf 128108541313192) (lf 1099008060846604300) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 117108525703317) (lf 864785690951942188) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 8265042151815214858270) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644899552838074382) (lf 882790748511567884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1103514964915290292) (lf 738672804677025814) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269899) (lf 112161125695564) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651826838) (lf 7527082324569524437036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 712729) (lf 1062946279485440048) (lf 712729) (lf 712729)) (node (lf 3277079) (lf 134156257165344) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3539291) (lf 1108015263859441732) (lf 1122313)) (node (lf 8486322024707362447522) (lf 864774698855563288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 869299194305118384) (lf 963869283820683316) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 7674737322161552801800) (lf 1990885) (lf 1990885))) (node (node (lf 2214715405) (lf 107212853608476) (lf 2214715405) (lf 2214715405)) (node (lf 8707709976289488486564) (lf 900805694897848348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035209) (lf 8265096220299510841420) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 1062927584633028622) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447000599) (lf 107214061568046) (lf 47832447000599) (lf 47832447000599)) (node (lf 8929043885775664726162) (lf 1008893185466564638) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15034097864) (lf 1071941932995690510) (lf 15034097864) (lf 15034097864)) (node (lf 139104597409980) (lf 1108015260772433942) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 18144022421519) (lf 963886881576763476) (lf 18144022421519) (lf 18144022421519)) (node (lf 864792845495894168) (lf 7896125292435443646508) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 680011) (lf 1062963871671484496) (lf 680011) (lf 680011)) (node (lf 3227941) (lf 7674728330355460833316) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 1098986072358551590) (lf 7158066364012550996100)) (node (lf 53330676293663) (lf 138551552344176) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362575925) (lf 819750797209681966) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 828740405888663560) (lf 8389369941) (lf 8389369941))) (node (node (lf 80396297311661228071944203) (lf 3506557) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 101716168319113) (lf 9298122867041077215256) (lf 101716168319113) (lf 101716168319113)) (node (lf 125907840344261) (lf 9298122883533751631926) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 936825693675978764) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389081661311385608) (lf 1008895937332641822) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 131403519221927) (lf 9297915704756752678942) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 1008923971792142422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 8781442890692871716878) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026202252887867526) (lf 105564055650368) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759972) (lf 7822284270745919422504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990909030104334484) (lf 107762541953056) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3162371) (lf 891809487940616224) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 1044943977012838448) (lf 10000375941)) (node (lf 29140078370853) (lf 8264852997332330070040) (lf 29140078370853) (lf 29140078370853)) (node (lf 12684992669) (lf 954858786031042606) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 738665108095631368) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479093899) (lf 963877532842246168) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745468587) (lf 756690506821730332) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821735768159698950) (lf 954868681635692608) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577847527) (lf 8707655913298387664908) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801155093) (lf 900812295390167080) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688749) (lf 7379517371482252951582) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 127553751810056) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880243) (lf 1062930883167911956) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122707067016) (lf 963880277192015939) (lf 84122707067016) (lf 84122707067016)) (node (lf 135802505339063) (lf 9298122875837170237480) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108003719927611542) (lf 882796796832153638) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375377) (lf 127556502716448) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764917767) (lf 3539277) (lf 1062963873617641552) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 8264925054926368129048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 900818889037381684) (lf 12819292319) (lf 12819292319)) (node (lf 794657) (lf 7305703361494888349704) (lf 794657) (lf 794657))) (node (node (lf 5301854223) (lf 918820090991370268) (lf 5301854223) (lf 5301854223)) (node (lf 97318390292621) (lf 810733702350274588) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 8265096218100487585864) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 675618011578810382) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339626117) (lf 1008900885470511148) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318457409704) (lf 918821192918990878) (lf 97318457409704) (lf 97318457409704)) (node (lf 5436465229) (lf 698139315632504846) (lf 5436465229) (lf 5436465229)) (node (lf 16577880247) (lf 134150485180438) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127537679366701088780) (lf 1135019269370642508) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 101717107974297) (lf 8264961094718503436332) (lf 101717107974297) (lf 101717107974297)) (node (lf 696393) (lf 15570763931) (lf 696393) (lf 696393)) (node (lf 3440925) (lf 6494001601647080685604) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2751668233) (lf 3195235) (lf 1062977068696698950) (lf 2751668233)) (node (lf 1384489) (lf 900803495874592792) (lf 1384489) (lf 1384489)) (node (lf 106115490054320) (lf 1135006070466281524) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990887) (lf 1098992667415150600) (lf 1990887) (lf 1990887))) (node (node (lf 3288457225) (lf 756694358199435294) (lf 3288457225) (lf 3288457225)) (node (lf 8707709976289488437388) (lf 918820093407363100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044945627757707400) (lf 9298122895628379537484) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 6125057700878335901710) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84023517546404981246148614) (lf 1008905283517022260) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1387141674136125476) (lf 7084324435803647606824) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 16309199059) (lf 936833944576983060) (lf 16309199059) (lf 16309199059)) (node (lf 16577847519) (lf 882795691481792544) (lf 16577847519) (lf 16577847519))) (node (node (lf 86441664369572614550798350) (lf 116561319690324) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516147) (lf 1008900880974069804) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1071986464089030764) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 8707800041680603316260) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p30258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x474e22e83cea3a31a3400f51cf8256066a8e5c5652395473642c889b10c5472e07087171e5933c62b2856f0ad633c28e4c45908f1471e05c8afca38b1a8c8764245845e00b41698244a387028407651c1814203a28dfc0a1019546f686e841b0e7e0dda8ddc7370ead46e652a8217164946de22c847aa36b46d4550821d148146d610b822b16ed09f611b86c704f9455e8ab8221145e084c520452188ae14828d9c0ed0582028417e51b1891218a431584b2a35f0d6c8d6c4332357116c23d51a994f21e4c53b4a21944246a2335c35b08f519a633585ff0cd120a64498828a35346a45168213147d46a610b82211561469e31a9090946f469c8d4822d043a28da8d4d1a7147e086c53a51a7842e08ac1148b4ca34b0bdc17f82c1019107c60e881f0a27b44f4513c22d0456089c51351a3814203228d0c1d703a203228cfc57f0e81467605080eaa3370e1c0b2519984720b0400f5197a13e0fb40b2519580221a3a8c9c6b50977120c25d51918906018425e518f86de106a8c6c29f05e9462e44b87b6a313212c44a87b4a30f003c00a80eaa30b0afc1965183962a084c5bb51818d6e1b4224bc481092d45fe44a884aa2fb3e8c7ca82811f0945ee1178244a2f3019404951778212045c08a8ebca2eb0cb439151738d6e1b3a8b8c723057e106a8b7c2e108351ce639c8610a2db1d343bc516b88ce082a068c65508ce1e22066c0cd000a03428b4c569043a048285ac45f2169459e32887650f0d45960e5845102e607f28b1c1cb08a6038c0ff51618e921d0c347420b83a6082a8afc45b0c9a1e1c35f84370c5a1dec36e8f90a2bb19348ad4521857e0d5c199451d8a3a17b4290515b88b61e228acc7ad0fd5455e517821715654556115822714621e4c5175149a29208848a9caa10f1a2a8a8a4cb1722831e3458a4a218456089c10e8a20a27f2a84551879514e944f689e8a2d044a29d289ec22104522bba871c6370ef53e463bc877b0e6e05be350868e82d305a4003816e88ff08d401d86a9072e0a7c12e447d88fe102423e409b8136000c04c4f5980ca0262778c015001e194c07547a580021e943d147d98dc6143a292c0a50a4a032a078c07301e11b261ab90e2899b224c3ec40f1891616dc36284cc80fb11943c5407b8d3a12aa03cc23707820a5c13d404f80a60154027804d0212042c03c8ef11f3e3e4418e91511f9101e6085810900a2014c027804d091601e46c28edf1eb23d6c18e86c901e21334885865308be082a03cc10b02120434029804f009a01e47d08ef31f260c748a88fce80f3042c084807b00f201f4029804f009a44f489f914122a6454477a5141846e1b2418e8ef509d60a4c8a09148a2a7442c364848b01e2065c2665141a28209ea3e9c4610f091ea63d487d28b2b13ac36b458f8b1e16543085151846e1af41498278a29f1a6c368514d8e6e0f143b3514b86ea106a8a4c48b09d61aec265514786de0f428a2c43d0882097a8a1c12b033d45060c88a46a27f01348978f94a27b44bc7d1513b891208d4024801ea27315f4308513789ce44b289ac8970f9d35de6bb8610a26721e442347f5912e1fd2898c7370ecd44be275912d8d7644aa18dc12d083502b60eb80ac862b0c6c18a841a90df221c43744c78916131a895c48b099144a636086c9065d449611b9124a237122c88d5127a1e635a2892c27b0d7a1b2427f51238c8619245ff51218a9e447e3d787eca23b09f436186c70f15446e36484c8a2331b1c13d5117846e09f288ac12b033105862b8866282b710fc0f7415182c2054400f414d829a056c00f5113857e0cca0f7c63503dd4446362910f89161332886c48b0d92133287fc1d121fd442e11b86c904f9442621b847aa1fb074487e486191462182883c8450fa3221c3e848839122220a882c7370ea1440e3169101887a1dea435c89710812196364827a8f5f1ebc432480d913620323d6c7ad10d543c60e890f0a1ff18e487ec43503e143ee1ac8476a1f3211c43c87f8a1ef10cc86d509b8c72426a87ac82311261f7a878c63b21e143ce0e981d701d543c622181f0a1df08fc7f550ed8dba1c32875c35921c143a615f832ea1cf1ae436746d9857e1c1c12782f68daf1b5c33986d8a1cb1f8c44f488b8f5e222a871c43308e943861f68474a1bf0fa484e50dd847208ec20d47b38bda1f242a987b310cd436e15f82fa8ff71fec44a883ea1b30d4c1a58beea1af1104384877ca1ab112485c50d38f5e1f1409047dd906e1f1e44d87dc8f631ec43e350d187e63e6a867c24b08720bd2106c0e70419208644d8820a19b12342478610a1970da41c050c98186094c17e50c78de20b62862c36f21870afc21c841aa183072431381e0a14317ac85050bf887642f60aa90909cb73adc0848e5aa1770c4420283aea1730da41d750b782ba071a85ac1d30312082a859c2a706c542c635384b0a15f1fcc43ec8950ff503be077800d01e11e863d0887d0ce142b60c681c49037223440d481591462052855c12b003d42a60e9820ca14f15f42d0489991362262852c06301d5428e41a87e791461f9a3f7c87b0fdd42862f68552a13f0f9c84ec43108e9426e0e880c5087e07c23f1c7b10fc542660e480b503c6425e09090958fba226c3e041ef83a2055c0f750938d0a19f40e9820b031606243b3509183a207ba847c08f038d) (ReplayFast.packedGroup 6 0x12f2432c23123fd0f061e088649e1302943084ead80de443a728c43108f5225e363922c91231b7c3084887a31602123ebc1bd0fad16d62da9226910b122c03985b709951ee615486d289931aec0d4c48b099102663dc8ffd0d760264267848b0352132603484c8835339443dc81a90f720264267912d1ff91ee644287b91fd122164438e510132133c7fe82a90dad1ee644288871ca2018c3dc48879ff2136c04c48859ff202642678ffd1fe2136c2698e511fee0aac436c03d0129212e4488884905b005407947d78072025a3e7c64d0ccd1ee678481031f050516451882d080d026604c814500d239440d4c06f0f71060635d922e828b02640268ffd1ff2120c7f8814500ca019c03182ab1eca3f8c78486b50f9e16a425e8851110e1f5c7c181f7035605f40c08127074e06a47a347cfa43a481a38dc319083505167fe80990e3605120d4c3f50732400a0a3c231050a48620a2ce511eca06a40a38f6524063fe47f186b51ca23fc4241804d0b5212f4425889510da3ab47c18145200a3d1a0a2c025028905fe18b80ee828b120c25e8851110e1f5c42688970f9e049c0be817f04260e9c0a2837907e9480e728920300d61ee2901c1a51ff2051c7f186b51fe2120c0268f650b5212f4425889510da3e0c0df9005a00a197c2f4858920061a6c1cc91ba9d5b0a9c924487f8d721d9c33b86d0828f051c72848418e461a143b347a38d62153425d471b80d61ee472842938d0a1c8a0a3c06d0f7102667fe82931ca2169404c40b18072024a04cc2931ca23ff47fc84831fe20aac3d18099012213d4003802100723fdc7a3858b016201e40a38fe300c21ad425e884d112e210424c86910e3502c61498e511ffa3fc415587a3012200e47a3809909ea3fdc7b281a701611e8e7fe82931ca23fc415581a5037621fc04a84f50f4521fe1498e511fe206ec0d2803d0f4702c47fb45a589161aec27784c88b4708dc43241db8b4618042d241478b4e480c0cf40b19ffa0a4c72882ab1ff2120c7b2805f0b5221fc11886b5097a213444b88410f461f3c0ed8091004200e401b8f471d5a049c2c58001028e02c424a41db8b52120c02f84bd10962254436884d112e1f3c0de92071e8e3e0c09380330b16051c10a85e8805f00bc093858b03b6051a43fcffd052639441558fe3046e1af443f827a8963122425852338c6a07b290fc6750e45400634d923a9fff00dc04a4db7881a0cb2444c6bd053213d491947d58066162c093849902fe20fc44a87d485270a4c7fe487f878640122d7c489008616ba38ec54d0e39211e238878485270a4c348924910fe1c6e91d900487230e441c3841a85274934802829304fe491c91b8ff71b6e3f8c1428fe91fe248f47ff921f108e21e4444871b0f710efe1dd83bf241d1c6e8e183010646400435986db0e4a1c6a923c293248e4012928c47306c9491e13f80770d72491a927c73f0835491e36886d70d3a13ea6dbc29304fe08dc35e8279248e36dc7f4524d9d5a04247c15151863a4542912c6810d06007a149c293200947de18080ec9b6f0c743dccf0901fa3e0a149c6b905261a64924887f0da116be29b84ae85270a4c7f180530f723fe42d78f831fe206cc91280848b5f122c35c8db7004200a48fb8ff70d3a139c26584af0b5e16d4925c5350a521842917c69d245d489e2d786108f730a4c7f180531ffe1ae491387b91f0606cc04280291fee1a743685227a48e3fa443fc2a71fe11ee63dc887f10f20e9c9134293846e1ae4149827b07863fc2149c29324933fa4923c1151f0549163288788a4870c5c17080a7059149060dc83f4a47f1cec20d43cb85261b421e3c3c70796106a91ec69904fe48ee35c86d0a47308dc13d52378d7648d627392338d3a1b52918c6dd0e1d48be27386cea45b0f0c13d522b890200a424c52298dba1c8a913c7ff2435450e0dc9142a3fb47f438552258f6e225c420912d09ce3fdc802921f890200a424c858b243e400c1cc8f46a4471f1c3f45221858e106a8c5d18b1081487e01484990b12400c34d91baa43b07dc7c1521b84621ad413640798d7a01e243fc6b910fd4866181826aa42f0c04079487f8d6a08c424187b70f761ee444b883310f221fc42a87ff097a09ac2d38301242d4826429920904d5485e3b386850e661c8c33886db20014856152809aa427119c908c6550415483e17682df85be106a906c86b1099482e3b386bf22b9482643c87fea40f06940de8f470b52049c0be52058cce182429d5203878a4012900c2ed03ce476a8ffc30504d547f634287508b831c7c34745bf8b7e181c2e0511b80ea446a8fdc57d0b7947e639b86a70d1d42c624490b0835306a47c151f7804e008c756417d890612f40be91ef10a10f5e43c87b887ab0f5420883d6a3eb00dc8df405780ae07dc0be51f38d361b528f8c00700060662262c48b098947be44387d6874b01bc26443a3874a102c1d151ed8c5247ae325866290cb01d443251e982ae18d42d051e78ae21d528f2c4f10d3a1b3a8f1c5ff08c21e1a8f0c0370122003406541a183623cea0cec1a1001e06723adc2350082095a3aac6290cc51c4e3ad86770ea91c4638986750e212046446881095072a0c547855f15112a0e2b585651505477e15d8310a3bb1aac12f45918b2218428edc0a1018d476639b8752a3af0efc8eac3bb0835)) (q (ReplayFast.packedGroup 6 0x47d4174900c9ef3420c0888ed89ec7018c0488f478552421a788c895107d3c360aa843b0c724242783c1bd20c93c1619180ec9dc30c8c8e14edd9e66420c2a2c1051fb114fe29f86030a89335e43e88952436005491e48978d6a0184182854923f1225635a806110fa47dc135488d86561b0c88b45858656224a09ac5850e7e04d202bc05700ce225c446910d1e0d223644b8057013222544468fe319ae3b842d48ee70cba19a46854cd783763c0a446d2571119225644b805700ce335c26780991e8e0244010803d006e00e47828e8b1dba14540898f01112a3c34358858b092a20fc8bf8ce51e223b827a3c89700ae0264148888c99cb017c7a342e585ca1b863708ce49eaf1b1c13c4f45858e1a3a44bc057243a225c92d8f8a8b37166c2594f378cfa1c2a672c0a3059121be2f285cf1539214635b92288bd31adc939405780ae3b9c77f8fe119ae026432e8ce51e0e489c78185e921323b842d481ab0cd22a6a2f4c6b5099e06940dd81bd1dc23b742d484bd10a221bc2f4858b1e0a13d47854ce599ae13bc785405781323de402b8cd7013233942a5925d09de3f8484c810524a619a432d8d0a80af335c0d284cf01323394919885123de213435a848300b208c492e84f509de48740dd81bd00ae041479b8f5724a6049c01987a501aa05f202bcf631efe3d142d4812700ad487690e809899cb335c92e84ef19ca026292ed25d01313de60828f78a13301949349098a3c30bbc8f052738d321b42938c461083549be80183f6a4db18b43ba43b98772067a935c3990b3949a601b8090a4cb115c23c4fef8d82443a7f0ccd7099e09fc93284ef05520aac7f08f0301323f9c8af8fee911b223477352658132499478581071fd5499e314859ea2bf01648af5265854a3fca931c46724c31954854525d820a3e1291ec3a7033d466e181826a8dab1ae436a4f81886a4242672c1051f01335e9268cd71e0e48f477085a923360264773865d0cd2339266bd24d233648f404c925d020a335c7c05253a4a63e028cdc0992336498426b8f06a4c301a42658f0aa4bf0a640338094a4bb04147ab525b820a02628cdd24d013204148cd41ed8c7207b292cc6090cc5495e14880671129335e2a585a919ad49563278208a4a716a47ab524d80d2131a924c0690995491e28a8496a487000441f523d813248f401b9099a1323b9c07d8e96a47b019404c809303763c0c90ec1051ef929ee2e785e514f547e644d9192a337135c7c04f1187863c428afd2330d6a0c0c44d511d8c9e42a2863c62f03d9426608281111d153f8e2a585491e19228e315866691372154400826a912b0c7c449c6c304f1223e1098af4911b041408d8f0089971aec26547d5834e1f522e0c6bf0b8109ee147827a82fb017c0be48818856426243dc6b11fc51c76358871c805f06bc0174879846e447243bc42d218d21d6244921c90e7018c8ff48718d6e1ee20a3c053028d0f2e34c83ca90bb12248fc485b825a466a41ed15f22b907860e481e083f3072c0fc41ff839607fa3b8c7690ee109261178248848f08bc12341e38392078a0f2c1c903c907760e481dc83bf07240ef44958902125224dc481093508060e5820083fb072c0fe41fb839607ea134c23104d112f624184bc84d708c4135420d88c6083236cc3550db112e624184b8897f120c25f47f1907a1fc23f2c83d0fc91f2641e87c8906721ec42e47ab90661eaa3ddc8330f751e9e43c87a690a721e44294859911a216a404c88d10111f1644687c48e6b224c39a48239126208a403c893100d1ef644d87bc8f3f226c3cf4831913621623e5c8a30f9504a64518128813f228c04f48279146209a000c89500011cd644787348ce3220433845fd90ee17f2417c8750bf91f2e43885fc8f7b21cc2fe44079062101a3cfc82f080d04a63e58128813f1ef404f40018f3e00023d3c7a700011eae3d58000a4671ad4030854b097548be0e89232a45b1b0426247a380b61e8a90dc06124350e9624583a4a3bb08d48ee42458d2a09128c9c06123251f6624687d8a2c719248b146c988ae1b228a2c235228901ee244807a826b075409a42c984720b2213cc23704f109de11b82768a1f123428741eb83a207aa0f6c1d103d907ce0e881f284bf08d412f425d846a097212cc23504b1096e11a825a84eb08dc13a44ad891212b2259c4890965132e24584ca86ef08ec1bb4587891e161a12bc23504ad08260e98208841f074c107420783a6081a257c489095d12ae24484aa878701c41e148858d8a221203cc07100f13fa611c8fe8a2a301b48a8516788c2459a885c0752215435e31b90d6a44f016c0308efea43b14bc2575219882e104c1e8520987ea10c41fb52078afa16e27acc29101290bfe0dd82a51eb10be617c840d05fd480e274912aa3ff0a94048511980d2443a862c069200b1b0489545af8d4616ba801c45d2189225e0338295112d200641988009ffb18042dc43b7876e106a7f8c0631fe13fe6032819f000e02427fbc6bf0dba1a3a7f8c091000a03b21e1c237079a446218ac23707861b1c13b427b846e09ec13c83b70629225e11b88968fbb1f742374f4789063d1a2cbc075221904be09786108b23165c2c8449989021262136c23104d93fa637092429fc708c43d1830924113e0e35f9228878308dc1e04f65804a06c40424f478b52) (ReplayFast.packedGroup 6 0x14d60218535095d3c1e01284e11e0d41de020825aa0cb13ac3dd502ba41a464a523c6ab148d21260228848a01b194c8544fd98d360a5c8c04f778e760dda7b1c0450d520e6c12e4f55808612b2799c6ab009212ca3ecc0a50fb13b6637282c8949b1a1433a8756949311cc20d4a47809212c2051c0a3210d21d627288748147000474380a3209e291608a8fd894671a5c7834a238d2e125c8bd8511059646fa456c69d09e221d22a2c0490a8921d6021887490cb147c42c882e8a8b0a342a2485b8d662192424c2a10d3e0e561ca825c908f01d489b47bb80e644b2374c697092d165635d910689771a5c92342ed89e21b4a051c0a3221a3b6216fc5090dd1028e051906484f701ac8d940a39ec647bc8fa827b00023a1c84c80a30042010c020803f20ee40347aa86971e0e21243dd82df010a291c02a84eb2101028e8f78f63213247d413d908b00023a1c0518f55004a16545268a4709e213ac83b90810b1601543588a49010a076c3da869b10fa45fc36884bb0d7a1c5c176459581460b7e0008e871eaa00948f78f6323ea09ec84581bf0b2a1b5c03c9081099e40ac02a887b010a3ccc3da80a100d62252051c847014647bc7ec91f504f6000474390b306ca02f416f88ad1156291407e821b045a3ccc5198a4b01ce0c84327801f0256082a16fc0011d0e0ba480680270372216c7bb40a39ec647bc7ec91f504f6000474382df03723ddc05182e9201a009c42dc0011d0e01447b191ef23ea09ec84585950dae420426786b1010a462467240a386ca0d7c8ed80c7019a11c41f1800d014614bc36b9125066d0b7e0008e871c06288c42d80fd044a3ccc522920123b611c416f51f580023a1c0d98fd8a3df0a9c83251c1860247e2841c62d0ef53d8e84180011d0e045c7ec42ed84d640aa13dc0011d0e380c13f8f630006421c8868ed90082403414182872056413c83286bd04f611cc1768364a26b09fc36b510d80023a1c0848fd8a20f13ac1d25099899e1b5a7f0c2dd08353de617382dd070a106c190847121653d8e0008e871ec64034141902b050e413c84391511e66000474380fd1fb13d8e832827f210e1a7c12e839721193d1e268915e9e23018c05088949dbb00b4166917a91371aa412e47d18bfe16f23d4c43921b50a4603281bb012d05f634f825a80bf181c33140018002413c02f87a92102226c76e900d02fa008401e8039006e41dc7aa8ed909a6162c16687d082fb017c843806502fa0a440484f078b16126276ed0870076017c0328001209e0a8c04a84f71e21226e000904f04fe3b74806803b11353b761409087205601e483247a980be019478387a891371eac83247a9a25a421a0bec1bb20c9017e02f817c8d5f226c25e417d8d5e3cca02fc7a91db200dc7bb8001209e018c76e80950122133c0d2805f2056017478390810b521ad425e8855100241940de8f55024e05f40fa91c1060209ac140900d08fe423202fc0630f523b6401b8edd012a0004827805f210213b4788d08302363f6202fc0631dba161484587a91db200dc04a84cf01423ddc0008e0300be16a435884bd109a21ac84384f50a8a1af483b900d04f21a5c01a8497064a144406591a3087e0bda783c4ef210d3b7683282ab210d21162d484d709791f4634b917b21f212623d4c001209e043c7ec46af8002413c0818fd88a8b1af434f923904f20974801825a89371aac12e429185564192017c41305f500060178ed900021abc7994033807a13cc04a402f805e40ac1488067006e025401984f7210d1256355825a8067000476e402f9e8e15140178f5500023ccc843849b00ca3f8c83b80330b161ea427b84ef21064204919884d10d6126424a86910d2e14548068ed900761f36174825a8f53126c0328f4700021ea4799449ba10e3ddc24d802f1eaa069c093854500023ccc35a85a902fa07dc7ec47ab80ca06ec0484545a10e133c0008f330552151483b84d3210201a43d4c095006e3b64357c0f71fb115162a290830552133c0008f3300b208c40178f55007a1a747f1887510e21b4c03480651db2422c35790811eee027401584830a9a049c2d484bf8f56215425f454580021514799402f9fb200bc8419087055213dc783809a8b4b01a427780948937420417fc0690b4900be00081051e650006031800104fe00bc83b8fe3210d00be000827f00c60bfc2679065093640ac3d4809103763ddc017884d210e13bc84086b519c900be8328063000209fc3d4809103763ddc0de8f551fb20bfc267886b226a3f840178ed88f53126c81582ff099e018c0028021007600e48068f550d2e421c27784f72102420c2c58499107e45fc8c9854901da0c8c845449ba2a2421a17fc00104fe018c04a8021007600e401b900d1eaa3b6434b849b20ca0bfc7bb8fd90b1600bc88384988937018c84384dd09a6420c897908080033d1c00040b38a2215ca000c0631ef23d54843915120563f8c83b80330b163d8c002803b006e403476c86971e22419434b858b0066120411882ff1eee3f64093805d005e1f343d487d100021fe4422917b0166126a788c063099e13bc24c8f1121013d8e0318095099e3d8a7f1c03d09ea02527bcc06300723c1c0484f6380c63d8c8439151055240ac04a84ef09ee42047ec8f790142225441f8fe11e0e3d527f0c0330b16125424c85110d2e))) (q (q (ReplayFast.packedGroup 6 0x51e0eb81d30d6a051c90b51f7a1e603e469443d78ff20f5c8fb53178c1610543c45315a62a0c1c1818dc8a62b183c30586050c1a359c1828d7681e7075c0e980f29b5f07540eb825b046a19e400f4d2fa62613d46978281050e34c2697cdaf050a34ba989cdb90502371290bc26b242e35d2988c17503f545b6319843d22d929c61168a70a61f0e5c12c530d8176078a980c55b0c2e02ec0f1925726014c2e35186a10b3920e64148838a6131b8c3085307847208dc1965305a1e200fc97353038326065400f52bf8afa167a1cdc39b257d4c0630b851ea5ff1d143a5868ea5fb0d1c03f8124a5f7117c329819704154be633f86730ead4bde30d822725754bd6329818b04110b6e329818b04150b5e16d83fd05ad4aee21580b503c529c6113821d1551243611388d8904b41b473e84d520f5056e97a8825121a056c10b8a7082b72094486815b04364aea973c63b25cd4bae31d84430ef14b363428758a53318ec94c52bf8d52097a94fc63b25d50cd6328878686630cd42098330a45f055c917473988764a7a0adc825121a056c96692f50e710f5613783d48e734bb431781d10c9a32ac22190f125ce4ba40f7877b0ef2054c350873899574afc65552f5843624321e9c76507a54bce3cc8cdaa5e3055c2cf52ef88ca1e22976c62f217d4bae0aa92e6a5d318b43e752e788864242972c44321e214c487152e38f2233ba96dc36901be4ae2966c21304362b9a676c45b25a5223e1b492b8904b223c412890d04262bda447c90d104a4b544474ccf87c611f213bc6c704ed22ce21b91aa911f08746754825916624340ad92db111e10d43c6821d17da33b41a68ccf0c76424409b8155104a0fb45a24c5d8dd64b5a412cc5d104a2fb25d4c45706bd20965d4823f084a4b3441292d710221bac16d50eb88ae43aa667c0af017243fc66752db921a4b54970878d25b54b8631692aca5bf00e404a52dd886e47ba96dc21315f14b669608311102a202a96bc4370ef54b5631792aca5a710c41f48478a5a301b413a433f867e0aec37980bb05b10f4e0c883d2a59f19448ad52cd884a08fc1c1529f82aa07aa877c6a504b522ce486929f042e22ca1a4c34921dd22ce459879714f922ce45a88b30f1a20f454052cb8e7e2912964c43108f14a7e53f821712191fbe3f78310a46301c413a50e5847e0df491882da903b1a9412c47ef8fde2072486c90d16b1079694f90e503c94b16314927aa34f10d48d34b57880a0dfa486c90d0f1a2d6a5a2c45b08f124365ac890d0f2e2d5a487c35908f5243659b8b45121a243c41e52c185760cfc16c529f8dee188c3b8529988861dea39cc5250e714a3e22181eea463208c4074b53901a20845a94b5587fe0e0228fc5070a3d2d4e16c840507012cfe350923082b7056c94f8b378f322d62555c7a70ce1056e94f8b45121e24340ad8b57107a28e65ad878d16b1056e94f815b044e2aaa0add29f168a4a7c0ad8a3904564a645ab489d87c211d20adc15b25522d6a0adc90d121e4b1459b909b16a6056c5aa861d086610a4947889d10464b241f18b3f06d24b041c052c9a1362d4c0ad8b550c3a243448792c5166e10a4947889d104610cc964813723de432c59f52c98866071c0f581c1006e019404a92c786b611f2962c43307d205540e381eb038200dc05e8065012a007c125837107394b0e1f4847ca58304dc848862f25814a3e9478770a5831e3c5ab52af8c5a110432684610ef61e1c3c486ff255d4afe3c68ca8a57b1af436752bb843a329a95cc4510c8e05ec10083af256f20a43f552b58d4e12ba959c6c304ed4ac6326925aa53f4a7c10d8213043a2b9c653909b25354abe35f8f90a0270a0c80952ad8c9a1992955c79915ed4a7e21992ab253e4aac94c821315ee1e3457c529988664a648d552ab911e4aa410e8ceb0f1a33b2954c45b08664a9c23d488f843a223a953d0f10c760bbc3bd52a584960e7a93fc43306ae49fa951c57d0b754a8613183aca53f18b43bd870925354a762838552a4b349642a052478cee491a94dc5730cd14a660e892110c5e4244219845b0c9a483c3c384790e7e04b41c383bf06ed4a5e40d882aa52b0e643895293a23e154a948c64f21694a3e5ac86ef16a54a3636284c48e731ce43ab528b82760782944c57d0b394a1e23a928588260bda2f9c5f30a3d0a4e22d864d0f0e482c35f8292a507058c84852818dee2c6293fc45708f53e063178f80a4fb0da40a2527b8c96199293cd2570a3549de212861d0176050c0f2527599f2496e3148664a4af21643f052538d8a06a2924c6a904b1491e342870aa13b11541ed909ca47b011412b522784de0cb290ec69f04b1484631790fca41b18bc0f851f980e6131a8f7c45507c611e28b4c0b901ba0cf40ff916923131f143f643b788ba0edc19b44bd80a6136c35a8085231212f276ec6971db942ae277924883d300fc0b681d103d21842051c06d23f100060518000a10f01ac855504f8d6a09aa051d08723de028a743c32b111a03cc2309210948b04b41bb488d80da2232416c06b105a068a000d04f0002291474351f9865603b28fbc04f010947d640b8310a24b0da422784078622206c203510d807e032a846c4670caa1e1a051d08701461adc8a7908ca20f19343c350b380de401284cc55321171ebc417458580da1612840c67f0525) (ReplayFast.packedGroup 6 0x414245809704fe369c5968de70cba13b47ff90f31ab603dc6b9465d83aa182c30281d703a6198c5b5815b0116007c6a0865d1be935060e881d31a5f23b4109891e96d713746fa4b2d959e09fc01e81f789d20252082cacf21e62b3c04b827f020a1b5c045922524e5041604b81bb037a369c08293230c1a18142cf860b0b7635cc0e98def1b02379c6c6858b03ee16a45b54acf812e09fc0e98087159e369c0ad827f012e021c0318acf268a0412567c6990bd21b5420a860b0f15170e1798dae812f34bc2e1809704fe10640e8841503a6018c033806900ca35846c38d891b1a17a46c88337061215345968a5b04222b3a2e1cd2f04fe025c305860d0b8635046a68d8d078a16e404b827f1a5e170c934809b1ab6183c0e8860b0c0a074c27684e90a7a198c6fa8de70a2a197457e8b5d04222a1a6a6c1d503a606646c64d4183aa074c0cd8d8c8b8707540e986992476170c0cd92691a9a1b5c27b81111b1534be13f809703aa074c6c28065033606641e28da70b871b5c305860d09de16e2146c6990e1d025e04b8039007a182c30286650b8609fc04d8d791b3e1814306859f051a13b42c581a71b4a2a5c2b78a94851b182c30681710b7618142cf8da31b3e0a346bc409784fe024413f860b012e21cc6bd80670832105430281050bd20cdc331835f05de356499d85c383a2074c51041059bea369c0828d72812f363c6bd827f012e170c031806700d236a469781710c1618342dd926b1a820a0402b4d2f8d3248ec6ed45c384fe024204bcd8f1af609fc2e18097267a08dc69745c38d4605c413f860b0c1a018c03380691a5e36a436a85c300ae376c1408dca9b534c4c6ea4d2f89ea34bc6ea4d8f84fe1a946ba825b05e6349a6c1c6bf0e4535ee991827f013613dc276926b0c1a18142cf860b02e216ec6c08de7051a37ba6bac2eb21dd350630686050b3e182c0b885bb1b8236fc6bd828d8b52162c0d38a92828f44ec6ff8df7028e350427b8dfa828f0a346f8805500ee485c6f481471b7600d489d84cf09fe36a46c781ad1bc2021414182871b8e375c8a88d831ae9378689d8077051a485c27f8de9028e36ec34b8035099e103c30287b710d6126470085891c061a6c98d4da99b0635d403590f29b0703f46d44d5da3163d92146d13b1bfe37dc2758dfa828f051c01d8d41008248d46ae41479bf6051c4248de0828f37fc6fb913b1bf613dc6a084eb1be2015490b8de90052133c6c1934b04fe0a741468f651bae371c3da934d10fa051a9a5cdfb1c021a7c12e83971bc14c6e39b877b0ea14c6641f8301269d485e6ff8df7227613c46fd513ba2764c6c90b8d7500de018c6f884db1a81485e98c8de91bfe37dc90b934b1ab94d3e43e826aa69b0a148fb8d8f00d603fc6ba531983a64c649a684e11a814d3689d806909a637c29a5c0f71b5144ee89d8dfaa15f42bc8bd5217808614bc8d051c18832103c0e881d70192033402082f6a27737fc6fb81d3225e44ec6f88d41238237fc6fb913b1a8235748799216a65f00fc0635235821236a28e0c8ad1bd2135498c513b8c1e181489d8fff1fc6150c2b9513b8832103c0e881d705460aa407982f7006e031a6ffcdff1aea04146d4407583aa075c11b8075003d37fe89d8dbb269635742ac860f0c0a075c0e9934f1bae4d3416591c100de48d40748de90a760c04191831d006a1a5c8d08dff1b8e00dc3598d410506014c997917aa38344ec6dd90f300c635040368dc705064d3c6eb81d323824d4619180eea38337c435a806121e6018c6a084d903a637fc2a491c101dd48d69a58d5d008615649a78dd7269a075c0e9806f01d248941aa92351bf54d3e89d934b1aba156420c840f06720bdc9a6c60f03a218140eb80cd018e010c29d513ba69635742ac860f03aa18140eb804122764d2c6ae934d1aea4d3c0838dd6a69f01040e881d7269d4d369a58d5d008207440eb934d1bae4d3e17480c6a69b018c08c8d40a27744ec29d91a0a6974d2c0868d40a69703ec6ba806321e54d266e98df910b6370a9a2d32300d24d1a6accd591b4a03dc6b8533b9ac603ec6a7531f906e11ba8fbc1ad0b5212f2693d1f701e6349c6a9810901ee34cc0318d689a4f045408781031a4e018c6a451f781e636646a780f90216358c0318d2c81e74c7c079810f263e03cc07c91f69dbb00d434b93411db947de8798d6281e7353c98f91f701e64d128fbd1f72676106420a90f3065a0a646ad53479bce134c6f753238d4600f42799322a68b040c6a4533ba676356c98f90f301f235ca99dd33b23ee4d0e27b86d6a68343e424b533f816e2e026d7c03b1b5d4cf60ea81d7091200f400f533ba67a4c7c879933b020e352299dd33b26794cce20c841526654cf66ac931f021e369299dc113263d4ce635e86d0a66f0a5c2f4533589c2138c6f245bd8daa16f2999c32f01e5355e01180291aad4cc635e82970da14cbe857826aa65b136c2708de29aa3009c0118d50873701141cd532b882a1e1a8fbd1f721e64c7c07f810b1a9147de98f91f71a4d49ae0ea81d10c0a18340b3926b02c94ca66e78dd3264f1a8c991531f9aa63664879931ea64b094c17a51d183aa075c34591d0a64714b42575321926202d4469522583aa075c912531f81ee35a298ec1d302b636621ebc3d704894c6e0e9931982b636a290bc0f51ae9)) (q (ReplayFast.packedGroup 6 0xec249ac649224207ea44bc12d1eed166e023859a90f713d426448459c4a3c741428f168ff7386c1408e188c1f3c0478982831c39183635091fc8b7b2b3c6a780f51ac50416001912a809b013469f40758d721e2a026c14700421a646a38d35054e48ea010c02100ea041469e8d33009a041c6944105804201d469f804d083210540828333065a008403a8d451fb234d2082c105004201d42de860d0d7a09e414b8d348c1b008403a8d3e8b7b008403a8d3f004201d40a3804d1a5234c402c85bd1a76349c04b88ad1a6e134c43d88511a8516f66bc8d3e820b349c0a380030209013669381471466000c082802100ea28cc0378d3b00d634ac0368d310d6a182c30685bb009a34cc04b8d3d09ae225c4228d4310aa351c40086bf24360e9c8988d44892f0fb415640758b7a03cc0e9919d0b7a03cc6a881471aae01d426791a10a6e352c0eb81d1018e0b2c2888105012e24d424b87fa8b7b01d42678d51028e182c306806900ce018c03285bb1a4e354c8d08d570a6e16f402b40759a4e35440a381d10c1618340eb8105018e355c2d782cb00ea4894026806900ce018c03285bb00ae16f49a386b70d72183c6ed45bd83ae074406382cb234214440a38d57012e352c24b8d4c80eb051c6a881d703a2031c8d087070b5e355c6b4810503aa182c3028d5514e2474404a80931ab2122c03a801f055e0fac1f686630ea616f46d54d59a342051c0eb81d1018e0b2c2888d57012e4d1c6dc8de7092f1a5c24b4a719aa246840a381d703a2031c38082cb1aae0414026806900ce018c9a38a710c1e352a6aac1471aa246840eb81d1018e1c1c36745bd8b7a35026a8c003006e03ca6a6cde31bca36fc8af8d6e892f00d424b4d4b9b62373c01a8d5a8c1f025c307814703a2075c06382f31a95183e307860b0c0a18346e48deb1bf237cc7a38d769a971fec49a85c30fe621f442d9349020e359a49acde5020e35ba3fdc099020e35922e1c0350d2e45ea011c1d503ae24cc49a801e8043051c0118021099e35646bd85af1a4d008669380210b86051c08c80ff020a35c403790f2804700840118d611a4d008e01185c30ff604646f64a71883210548ba47fb8ff643cc6a685c28ff7170c0378d4c804735d43fd8023004a29c46a88d4b10923552538c1471aea00843fd8a71004e170c6b981470042355e0e881d705e6031a538c027005207440eb8d491aae36d42988a708ff700840a38d27020a1fec69385c31abe35340e98d6d80da46726afc419082a074c19780ef1a991fee69385c3028e35d434c86dd1ada1c2c386853105e635cc0a385310d6e1b7439183010ff60cac6a6c1191abd1fee0a385310a22015404b81191b86353482787fb0dd135ce08c80989adb051c69380211ad307440eb80c90e12031a468c0132329170e0a385c311a1356e04b814703a2075c06480c70a220b2c1798db10d2e125e24b90f922f5170e6ac85c300ee13ec6938147004235ca6acc1470042354e0828d2691a300842e18dd111a24c726a4c4f1264d234626784d509b24ca22e1cd4900de35a4010814701ea354c08088d08043000c07980430042373c27080210b8637440018d499aea051c6bc8d591ba5170e00180f30042051c6ba8699012e01546e685c31afa36f46ec933310f635a22e1c2971a9100860018d750832105401086bd0b86356c1998279052e03fc6b64d5b800628ce07981d32339170e6ba80210d7a000c07981470d321b742e140218042000c07981471aea1a646be8003266603fc6b340219466000c07980431aea025c0a3826100a64cb46bf9333262a00843da887d10b609ac35a8df28043000c079803f004202140d88d5a9aff000c07986991afb1b7435b85c39b021b74004800b081e18142e14d7b9af6135426f8dec9af7378c26c8de49467000c0798d75028e35ec6bc803f008635f451981191afd28ce021933500a6010401080971eca1edc4358119146602626c0c70b01861c326bec1191bc935ee6ba8003225e35ec6ba81470c16105408c8ddd266e1e226bdcd75028e35e408c8dc29af31aec34c84eb0d9d35d66ea81151b4d35ce29b91a09ac304140a34d5f81fe35c26adcd7d01fe357a6acc101224d353629885371bc929c617980ce8b873e44305932a812f051c2e1827f14e2025c6a68dd5050e36e204bca71012e34fa6a6cd270cbb010432e4d49882a182c2f487888b87051c53885c296d701246ba4a718d3209fc3058415247617a43c545c3828e09fc6ef85c30d4a0bac9878dfc8b87025c69f80971216170c001806d1ae603d45388d5a8b87025c48581d10b8635cc07a81011ab637d4596c2ef0a620332538c1d103ae29c2485c90b1a7d2b3e07e81091a91242e6e282831b71170e0eb81d3063a03a204bc09703ae074c2e190a51ad9170e48580970b8607440eb80f71aaa00dc538c2ef018d170e48580970b86018c6e681031ad923460828dd28cbb1a94179825a8b8703cc01b827f0b86242c20a8097081e11d40ea81d711a2007c11b8da90cba0252468c90b082a025c207847503a2074c468465d83aa0744305860503ae074c27b86630b7a350400f865d12450f2e35e83ca9217025c6ce48d18cba242c11288d08cbb084c10d88dc8b7b07440e98a70820b14c48d04097812e06ec13f860b0c1a041432e869909de16f4855465d959e) (q (ReplayFast.packedGroup 6 0x62469580d1211a195486e841b040e098436387150dca0ae42c29365049635e4309839d25fe04dc4b881e1089648d418653278f224d4c9a7936326aa0fac8b68dc90f324c9a9b2d0cd1f214c9e2118ca1264e4d5a9b1d3550f224d4c9a7843d0a660fac6e4879926b94d4e3c89353269e4d5421187991baa32846c78449263d4d86128839ca6771194390832f0d8e37326c7c80d0f8e10f46ea8c11162a4d5c05a933b0e9a05746c75353a6a64d6c9b083531b92362c50a82710dfe1c142328d9d22254d8621c935b0a664d849af8b14a6c310e49ad853326ba4d7e2ba8cf11f5d4d762118ca11a0211243ee8526a6b71e449a753598aea3eba9a9d3530f22466c780934f26aa108c3ee916d0f324d5e6088d3d1a354cee31b86332675363e3be83a30dd6363a9a9d35326ab1e6458a53538872466c7808791269e14cc211846f106e1f1c29387991a014d3e3cc8d24a69b1594090534b81be3a229a4cd13106a1f9c6eb5347a34a34a49a2c15907394cf62378d4308462b2299dc42319ee149c69e8bf8a603312c5bc933701ba4c0299bcbc304c6312a99ac6010b754cce031806b037d4cb62268dd6a6570b1420d4dab964a448c6d5532984764482993c4490fb94c76161841a8753072c3f388150752051298dc06301294c565bb887716494c4e6088d9f162947768ee8c48a1e70314879531195620374568530f8f2a3122968c46724c3034c93050d3a1a61fb22fbd2d1096e17dc2d6530d979e367c56852d18ac212dc2a751e981de3baa8bac1c70382019404a500f8afa47a238cc45303fd0ed60ea837121850c2e185840507691bd607391748a8f3c64968900e86db0abc03382b686d7037c65a409f81c2113c15d833d085a1da40e48627016a22046cf87db0fc220540a287c510220c2c188836b06da047416c82d50d66099438c85470dea009c04f8aaa9b7703742298dbaa6033bb49688f8ea5e320443f04739a5161ce2953cae30a4e323a952cad10a4e30ba945d0a9014237da941c655216949ae85480a71bed497e3a883a0a46b20543ed5227803a066a90bcb41192619245a08fff03fd36ae5928dab17fd370e31186f71b85480600c80eaa3fb112c2268b30a3bb03745bb51d38c62433243cc87900da49828e8c71716c9466e1a1835318914656339921ea3171594091517581ca007a8b4cbff01be2c923a0c3730e8144ee4af89610d1d449e5088a150d1d44861b8801ea2332ec406f8b1ca22710e486190dd06e61a3a886d16308a61fba1d4c30b075207e287cc8591b8232d2879c63903e537163b18dc4a1df0d3c1a58b86a1570b1419b508388ca1d8c3af8f44a09f424488681f09e8b43747a2841a9fff324c06f8b409fef11342248b409fc30d0c1a58bce9fb301040be4f598caa082c1e2878a9e8f324c0708c1c9e03112c7804dab889a36aa78ec1f1212200fc8df4f13984a2e841a08eeb1742309464192d104c60d047c64f0188923072743c10d1d35386e00c80ec9c3311948894e0386e6106a67bcb090a4e33da700c6770ce61d9a6ffcb911762458c58e427b841609ec8544dfd81de37f26e8c4391ba137f67758df99bf230dc06f8b309bf72eb42938abc9bf303740708b649bef082c854806b01d937ce04884fc870b10e41c28fe09be3010c2594def802a067a6f6c34f06862e426f5c7911bc937a639e868e9bcf14c42ba4de58f1a33226f1c63903e214c47d04ddb9c86376c7c64de1999232d42b28caf0aea02dc7d082ef1d3d3776281911909f1376e03382749bb3029c1644dd781be19240ff4dd586a60d2c6084dd3a11a360c0684dd185ee373e1c2841a9b1710e419c834306a63724624824b1b15373632a84670f15372e390868e9b930d3c1a98bc09b8f0e1417e4dc58ebe1a3a6e1c0b91b83157c28f4d8d8dee36326dfc2c305bd36f61e2820a9b77191c0ff4db981a642a26dac0dd1b6305cc0fc4daf8e3e0b7a6d5c0df03fd36a638a80d08f9b01043e64d69887635a26d1c17b0c8e07f26cfc62725750e2e1c582fc9b230be417e82bf06c5363e11e82d69b1b02e416c48339066204a6c5c2bf05ed362622991689b0f01b47434d579aaa355a6c2c4f724bd0f5e2159300805b00b41eb43d388c20f4a6c0c57d25e135fe32393109afb11049534d7b884e4a2a6bcc43925490bb634e82ec897700b425d43b982620ee253dc5e314f535de02c919a8253073409447358ed61cd204fc1cf013d09c61aa82709aeb10ac6a94acf885e2b3a374c0350dd135ce030904e9ae31aa49874d6f886e2d126b4c6352505359e01f92009acb116488e420d83a608326b0c43503dd097e352825e912f0e3444b459b8d4e166a24ac0490929357e21b90829ab701248ee4d5988b6456c7fb87869aaf1954068908d216a1afc3b34d5588b20b6a138c4650e4209c48744b5796ae0b526a9c6252619354631287dd2619353632786649a9707c498280ca9a8f187c09e842f03c1351613791d29a8710841a5846e9a7b188495d45278c4a149a69dc32b01a134de228817303f21fb43f5881b105242ea69ac1ff2312048a699c34d110134c622e92269a57062422f83ce9a53105c205824b05ed2b3e31381e294e315ac0904a338c7207c2299c70921c5149e05b81e2840f119c10342f380ce3d6212fc04105e6097a1d9c5270a6618421d8c3b307fe) (ReplayFast.packedGroup 6 0x2bbc65780b70ad6092c21c839d08220dbc641844f0af22d3432a827a8af3037409087bf0fce07e40b881c087970fac1258439268d0c9615f835505ed09260ef83151ab209248d28a870dd61c2417582ef06c60c9480183f703122e845778cc9195e15ac05b8e971d3e3a842bc84f70796381c1418e98a34b10e4973839926e937b653a935f15dd2a1e5438d59062a10e43bb84390712119486186050ef5049684a8124950f077c1b1824892e3108c543862119ed092612492c71ab2077c4b886eb004249ba6e4cdc91bd925c612482bf258e35640ef831512e211741fb4ded9bda2e82899d2e707324baa4c4d269006e4e32124c31504921c140ef8989258e35641fb846127423e8a3fcca7526f62bba124c31508721ddc0ef89891ab23e9418a82cb06f20e641cb8f391ef60be4018869504921fe489991a5006e010c7218f071f394dee1cc874d1e724d7e09e8cbca58f077c18a8189253e2e8457792c70e1233241a88de0a58f077c0c48d5907be3c4c96383149e2730949db8f12a0273fac8098e62a58f0afc9bd4e4197421e645e04d59862a10e42998d591c820c549638d9d20060ce423290c326be10e4973838d26e94d7e9af935c950f108c67b81e10a4e04f454353758c7643c4177877ca58f0c540ef92c719914c962288d34a58f10e4299935e9c83077c1b18d589ba31884211813d03c135666ac8dd11c824b1c0ef93251b923e6a992cba1274e29d2963c2bf264a018c033832c9c83062472050bb8ad615d47d04e4183be2e847cd8ded86a233226e8c4651ab136d684680d10caa1afc9b24d5983be3e6c4c4cded17420d0461241df9312077a68dcd1b0bc22a824c4c3e7258d077e93f81de92e310e46e882f70c0a0e5c3be41df92e22e449e283db1732113c1f48a4b062a10e48b68533176a2eb430e8989067211c46be8abd027a02dc0ef87db0fce20544138db521762c724c4c439235525c69e283db278e11c413b8315278a4f1c9e0847107b60fa421c89890dd60b8404b841b21ba0dcc1c487790bfe3564005801312e126269e283e907b64f1c2389375062a4f0421c877725ae1d141c485ff0c0a4c743c390dd0d7e1a3c468800b12e325c44c488c5012239029bad3c5278e11c418a93c1274203449ba53c3a7862a828d2c4390a664a643bb839723494f1e22d910906294dee21c937b0eed4e1621c825327094dfe21c825326fd4f166b78314a7872c5409e8d1aa78310e43a587050eed4efe05b81dea77b0d041a88c48a777426c65753b9885e149a9d7c28520310c5618a845b275d4ede0708cb4a18310bc86053958ca24bba18ad35b062a4e528c5c0df23154ece6eb8cb4a64b10e49349324a603037c9cd4315862a0d5c9805325a64a024218ac315275f4d6c9ca48a191421dc218ac31526014eae105806b2151057e21c815f018207aa771c1731dc54e661a2834117814df69be806503314e4e8c080750da1151e1a28cc8862b4e4c2a3828f06c60a3c18a83db25661e122a3d3930a8e0f741ed83628a8f4e649d593930a8e0d8c1f493b327524edc9da93aea76f3bd49d0869b1df54ed603180e9000a21ca9d9c43903a6195484680d1070a4ec610590a90d7e01ac9ce53af8f1a2a846248ca11c8301fc1318e40a75b098c65053aba74a151a9d4c78d23b94e9e03f8e44a74b1e345e053a38f1a2a829d0c6d123021ae43c2539f8f1a2dda8f8c1731eba39148f8806501214e6e567909502394e4e9c9939a86e30dc420d539da45246ca9cdc36327334d6c1ad939599921e342a3538f8e2a1e226edc5651969200e032819e8a8f4d6c665854707d20f9c1ed8aa3178601fc401938f08ae376a9c7d35b1996151c1f483e707b6200c980537f806e0bd2980c43908f5376e62593370682376a401cbc3154601fc651833906ae11c46259337089e0a2440187e7102a209c85d937e8a8f4d6c66584390a8e115423c4547a71e4e545bc930126b6332c3648bc318964cdc06e83410a8d4c069ca8ca3271e4d6c6658357260109de95982770f093d5e0338f56a72b4d6c9ca8ccaa72f019c91c539588b24e4e21c8478a7230d6c84f538fa6b64b1c665538d801a032213ec2b7055e019c13e427384e60f42889c46522254e2e03f8bb0a71330bc1318c8ea70f118c861538581820bd29c1c173075d442e0b8820a84eb09dc885827500e216fa9c0c791189521e632a846710f14dfe5518c4b16f236d4651537d86e204ac1ce5337a66e328a85dc65501a2082c854871502e2034c85d478b8eca1e2a9bdc39705ed4de6211842115914dde6e08d10a6eb03bc9b9cdf91de94dc621e8532a6df1f740ee535da6ba2c529b6c79919414dae0c581c0a2271c8438f9112a6d31bac16c53538aca344a8e8cb3123a22dda0c4c18902aa4b9c9ad4d8f8aca363a9a7c271224d4c9e2af8d109b1f375c2fac0df21a50ea63f380dd075217d40ff41898f224c9c9a9934f07be4da41b7843d03121e646c78b771a221fa499653699b3a400a192c0971a9e2af405b8bac831311740e981891a56106c1928206a6a74c9c9ad935307be0dbc21e83d326d21e646248d8f1a3e2ddc3f48dbaa6d311840e980d1211a106c3728d82a6a74c9c9ad935507be0dbc1e9843d0a66466c21193530f324d9e6248d1f16ee34046dd9363a446149a9a9c42308c210f41ef836f03a6))))) (q (q (q (ReplayFast.packedGroup 6 0x4f8e641879519414f861b28f9aa7bf2d343ca8b769bb31e346ec534188a24bbc3289340a7b313346f5539b9e2632d2932c67f0da113360ef843124c906d655084cd03694e2e0ef845725a54c960ae939f273635628c4d38b15191336550807f178106d65e08b771a2211440b98d990c92037c3f59325231213342af80af036a4f6468053db8d324e826eccdd926254e6e8a080b52736037c3c68d10a68336646d18d0aa2472c945ef8c1122464f6c5ff4dd59baa2f941a68cc8a1df43bc9a08be4a7bb19249edc0df0aca4c929ecc639026e07ca8c4c11d231207e29eac6850cfa1d9a9e8c7bf1102428643090a0a6c34e8c6ac9141016a4e6c03f93a4a6bf304c1a38bc299d715846755341868e2e82983c0eb260d3c4e06f856521a636626ecc7db1a221f9c6ccc4511bad1b8620b82c5018e00fc9b046c3870e2e1c1a68bc0870f0d1c1a88c1086db0ccc196827b8d8648e20efc27b27b244cc9ec843d02ba09ec0ef838707b60f741ae8d9907be0dbc230841b1e263a6c9e4863706da1df437e8dd905923bac002800d01ea0244721436d82ba09ec0ef838707b60f741ae93d907be1d343fc836d26f2112c370846e9e27057413d81df070e0f6c1ee835d27b210f41b78d9908c2106c9af80cc870f05749ec838721e209ec0ef93d506c23a6c9e48637087a1de49ea815d06c209ec0ef8f1327b20e1c878874d0ff23c0499e86e1906e1f1c3cc935716290e1e0ae827b03be4f541b08d9927b210f49a0863b25ce0e641c3877d0dc2106c2338dfca68309ec9ea8f1302ba4f641fb827f06c2077c06693d11c8618dc288843d06f2438c3bc85370a620e5c7ce8fa11ef600a434b84df2682091a9e8c15d04f64f541b081df27a14f669ea92c7a6b64b1a9ebc63122714f56218845b02ba09ec1f3835f08f54f4e00180eca7a300dc8ed92631bf94f3e22d8e50a79b19546fb53cb819a3a6c9e4d1c7159202dc5fc4ed9814e3b629e3ca2d00fe2af29a7d34f154549a69348037001a031a9e2ca5500fe2e1a9e0ca6b00fe2e62789c27b02ba06241f5835d1e25077e0ef83e71c3d345e2f08d16a76f18ec0e892991b6a1b7406853a78c6e438c37e8db4a38f02d48e350779fc241dc1ce427b84f605749c7c361271b387c7cd4fe1873a1aa41d04e1f9fc2387c612427b84f610ec5a253558e2e2ffa9a9d16718394d3e03f8bc28fdf1c543f749718dc2106a13dc15d04f62b24568833d26aa35bc4b84e1f86860cf45f2427ba69e25c421e827b22da1ddc3bc86eb0c6e387c9a9534f82ba25c421e827b0ef218dc066934ea70315945ff537b819a3a8a70fc42b016a0cf415d8e1f26ef4bc416c50f9a1f22c0a555cdd7186d0996133826515554dd60358198a6e31af488b41b580fe06d29accc4b0f1a31228d2c45925a509ee0ae91a504f62bbc7f0935586c23e6a65ecaef0f222c5a13dd1a502ba25c43a6836126b232f49aa827aa6bf1b848714cbd82ba06246128cc9150e0624612874d197a18849db8ddb11014d660ae836117ca4d568cd8f9aa6a705740668bf9016e3a729a7c15d179e02d474e4971a34a05741b08971150e3e6a9a3c00323b54c369c08c24a58f37ac66545138a261ba2937c311102a362a8d2c431168943e638b910ca1af114c3f3881503fe0c4431e938ea007157c4404e1f885634f467b4ded9bf237869a68c369b171efc9a981209af30aec05a8d9f0fb61f843f388111b7621dc68f4d598f1a3042543c345067a30424b8cc4b15a22f3c624930d0c4e10bc37888a18fca2282365cc13016a2c5a2bccb25016a2ac2249c7e110220b5a1d1c10d1c3d0c5640882d483bf077c19e8341170d077e5c88347179d057618a815d03be4baa1b6ca5f0bc230f2124c0bd05de0db400f41df82ba0c541d18315087209241258493064a1bfc3a5874503be1b2c4d689a904e21a3a249c15d21360c540ae83a30926466c18a815d1afa3e6a28ec6552199124e0ef8caf199215ac9ac40758d6e01d21e5c55f01c204821d1c39925cd05760ef86c7062a45b418a851d07961bac124835508720afc12582f5015e124c1d190d702ba25c43f088590f32340431293768a3b0c548b68493062a466c21183a321ae057412489710f8e20dc2bc8d7906de1472249c31507961bac1d190d703be05746578625016e124c9df916d1bd9124e87c87e087970c541e583a3862a124c1d186eb04920d5401086ff0e961d143a681df02ba09ec365838908ca430a365c3551f360d4c9a746c7a6aa2bba249c31507461c243a6815d03be09ec8cd84928af30f7428e43a3862a09241258439064a14cc1d1427388c20dbc3a592ff1b8a09ca1d1c3a3062a1d340ae8d8b09271e64249451d9e0211ba249cc49162a112c21187dd12e10e8e18a874d03be057413dca750bc232f20aec2490496077c18a818907d626b44d48aef04f6435c6bc83a3195e0dcc09b815d199215ac31280b7277e32f43f088590af21bac38286ff0a3a1a3c2498ca7011e1b2c15982b70d8e0bbc7544579862a09ec1e5c4390eed09ee0ef818915de26a44d68249062a09ec37f92ff04e2077c0c483150e12332461283451bc109ee13d9371062909ee12483cb06aa077c0c48aef195e02dc18a8cc90ad61d3465e8621184a0d1413d8137277e1f843e293b7024109ee0ef818904920fac6648c25068a) (ReplayFast.packedGroup 6 0xaec43b865522ce42d468f85d72745073e01f91da813f37fc6ac81cf01b217040e7809f08b21954068908d039b424c6c1409f839e073404f8ae2839b073c04f8ad111d623bc0e6426586b211f20e7c3591e3211f20e6cb03067a03842278369057610b43b480d10e2a0c4440b8819104222643cf882906fe17ec2f881cd039e0eb412082430e6a1dc43768264813f448c06887151b3e1f7c41187db102a02d42168273070604ec53588c11186297c04f8a8c87070e041c1840507fe0da41678c1d1e8e0c4278ccf1901b243ba78cc3ed07c2448c78c907714593c661f683e122463c649d1512381b22b245ef8bd914aa109c51f813b06d20e72877c78d18f541de8a08f199b3e1f7c411842d02760e043c68369194137fe9d28bc29b571f9c6ff43138d4a0c4a6d1c69f04b935b668980df0aca04843df87c10fce20346eb840105a91f0e40387c29ad3375c688431380760972187c31308020c3a681c69b0da219fc3a94cdf9bf203bc78c48399072435251fc627147d20e641c846e8b83170462841e1884e18840a181e0947f35ec6cf8a5492fb2ddc6cc8d10914311446d1489f82620dda370c4290dc2367a3fcc56518d5124e05a84931b3d1f8e024849a8dc304ec3ef882306f907f60bd8647075e4adc0fe45c181b231f44be898115ba30645ec809f18d5133634d8752873b43d41c0439b913e1f8c6bd42b3800e003c04842738c4e10bc4508ace83bf0bec17b80411135062662580dd16f105e627685ba82bb4e649de8b90829f005c00480c881b3340c0bc913302ba340c21e817903be036422e836f03a2106c162922121ba0e746a2826f099a0f44973814f260a18ec21e92eb073606244d68799142906267c8801f0d720194159417981b2340c0ae817907b60f7c1ee8dd506ca09cc31b843d03121de2139c0d902f20f740ae83db06ca37549e54189a2da0e643fc8f390f324f0a0bccd9d1a0610f40c486370ef2438c37e85c103be03641ce836f1a8a05e422e90dd08360c5c139926322ce004c91345c182ba077c06c839d099a37547cd44cd86b242721cec15d0d8613349f041899a0610f40ef80d908ba05741b7839d0b8105e60ae81df1a0610f406c836f08ba0e7437090eb1a8a4d140c4818d030a26b44d48179003e353c99546e182ba077c681843d01b20dbc22e839d23de05743618365031205e474d439d873a031c37081d71ad90e76020803f07391d3621e913308f115e69c08c1081b3077c6818579264e03622bcc1df01b2118c681843d03a643742bc93a70b8305749e4822e8af3077c06c84631a0610f40e990dd02ba4e9c06640d982ba340c06c90f1253e17046ea874d0af205e4226933d106a1f9c6eb8a3f02ba36aa51fc0b516051d3674e8e9b07ee0a6e1538ea0845f15d44a48e9e82f32f9405a8aee81b3077c68185c10e9a4a7c232815d1baa4b9c6b481d1147e10f4899929925d63e6c3a5838d2442106c38783170632144429885371dda3ed47d78cdf1f563ffc39484cf16ee120406a80d90202391414d937d1efa3d7411780350dd205e49214f258aea25247d7474d9a0610f40ae80cd0c6e1d343bc4d1b969a3c94641474d82ba1704681874d20ee170468d87991905346e3cc8d1aa0ef37546648b1526ae4de47fb87dc9a3741dc5a64a3fa53e17040ae90ef07ee4f822e0ca3f0b82057468190f1087a1de431b93c91d4d17060ef8d03099a0f9c51f84570e964e847508d03147e43c40ae85c117be02d457145c182ba340c51f90f10af249a40ef84cd0712115c21e874b0e9a0f9c94f8d1b26921d142e0841b06321b0c9a091230fda02d43e28b03278e462a9a4c15d03be340c8788457087a4b5c87186052792106c75183191d4b1c9475252699a06077c22b843d08f528fe68184cd22660574681843d019a18dc3bc8d0302ba4a7c26683e724d2077c36180af08ae1d343a58d1b274228fc724529f9a06057494f9349271606245f28aef016a4d841f58e9ca6c305745f280b521de4d7e1b28e9aa6930574057938b03122d346418dd51e4b4e6c6644d6da65635b2761cec31cd603d47924dcb8e3e372a997c575129240c2993c1d1087a118c8c4d0dd276d41de664815d1baa02bc9cd4a3fa78246247898a3f00fe2c720dac1b519413af6001816692974f244a54d6da65e41da4a5c57512923af2199c3331ada0cba4a4ccf1264e34022e0c6eb0c16025c98b87871292252c2e0471b88ae17fc302871b22b54d1e00c800b018d1b8637080c703ae106a9a2c251268947c69a3919c85e700dc17950a1a7a20482786d0a10f7d340e9638d0303be10c4675d26308c63c3423d4cd999d634442b68cd899d715946754f0d864603426f2c7951a21340e6f28d0319962de40ae8c1306961084226934908dd340e21881df08ae4d846f28b7902ba328c68183e907ce4d3c9af8d2527ba344a681cde503be115c218815d182611d419c83591a4a47c49ec8f0d1a061c443798fb2a7b337946518d2516f2057436593259e26344a8f8cca316f22a8c9a791f09bcb4c949ad8de4a64b077c992845d278b10c49b0c3db08f14c969928dea99bf4d842f385e119bd4d8654a85df14f94c969b0932502ba4f641f386c307d210c43c681b4a6c31e346505325a7b24e7c1f383e902ba1b0c9b0932501be4622891c15d07ce1b0c1f493c52245)) (q (ReplayFast.packedGroup 6 0x2e1e3f087c5079631aa555d0f51af52a5686e841b05ee222c39f824f0d1d25f64be8ca0950f037c6354a7586ea0f42538cb4d06a62dda4f2cc5706a631ea487c35504de117487448c195ba02dc631488b8d1600741bb483b802a001c0644817802a0322192c3250eee1dec127873b1181202e1a28a708ff3110429943a987521f6a3d2c42703c233da3c5c0a705f5151e8cd85468ddb141c2af85528cdf050c1ce45fb849a030c17c42bd86b610cc39a423388b243820ffc261061d027e219847a80a3027c0ff8051170e1e2c6bc41418f322f92028c0510dda390209cc7991741014637680510d8d01663cc8aee80a3016405a86ed028201446ea8e9b1a3647c443b8eeb023b037c3cc8d1080a3050402c80b50dda07fc18080d91baa43440d2880b26da11249318d4301a620ec3e28121023a336426780510ff231ea028c0b5085611246a188370f8e07740128835104e0da42fd90d502720eb411982bd00a202143db87b50f4a21f4337826a9017034438a80b5199232d42b2926301a642820a0c059016a1bb419c880b1a363fdc0a08d43106a1f9c3cc897c845f036459d8c7b1e2631aa0a0cb411942363c649405980b2033405a822e81ab15d474f40598dda036419b81ff0dda03540a080b50856375402c433798ae1e6463d414188ba03646ea8f9b07ca195454a908c81ab02d437680d90672202c06a8c57167631ec2268d8f18d503564058339016a10ac3768059a2ce07fc13783a70602027c06c881707ca3e3c74e8231066e3cec09c814123e23bb402c82690ffa0dac43b80d501be27943d2436b86d62d3219bd3470c6e117401f91db018e005400b82c502da0cdc390871f22c21de43ba840b0e0637141e84817902e077409d8a750f322a8240bc7db0f8e1f9c41b8817267a113443bc79916ed205e5a68a75198632d4409c0df1afd202e0ff87b181a20c8c93146ed83fe027c21b86ed05b22af2376c6ed03fe027c21b82d9163a02d42158bc10d861ec42008bb101be159469981210c261f0496b880d26d11ec60ff809f086e1bb416c86c317822c7405a8d8f17611cc63128dc08ddb027c0ff86ed0e621e2e22b8437121d1cc605a842b17822eb46fd86250de61f8442c8dc1176104a609c81288ddb10dc0e984570b8343749d342d988ae243a0ffc09f03fe2f3c2e08b2501ba3044543857905b20d848f4457981b22f64564842727922fe4293856b212d0b666089355086e2a1c87186eb0dda1fb444585790e6107fe2e082d903fe3094598844d186e375c3f3880a87531f9c55541ff85b2387c2e080d9057607fc5588add26222bbc22984251016114c1d490d708c22b8a0ffc5c105b20aec70f80d908561e2c22981ff18ae1ec4405c8351a851ec622980dd01b20ea486b846118a107fe22980dd08560aec68985fb0e2a1fa441b81ff0c7a17ac3c492bb08c21f6c1d4846f19051e2e15d8e1f01b22cec5a691fd185d1cd622a889c85b317043c582d90e691e2e1a68a8718910b6605a842b013e10dc2e080d905b22cec63d8c1901ba0aec22d90d7102e202c96042d98f1631242e080b50856027c21b8d8b080221dc16c88130f6237b26c5cb31016a363c61b478b8b8237e405a878b08a62ddc8e88b650aca04847868d328f1737e415d85fb1a261fa438a91d122b618f40ff45c18b821e2c6bccbe50f3230426a9c7170aa5344e15d85fb23e930be2fd8837085611ba2e0c78b1c3e03641b084670caa170455e8add15a22bbc15d844b1a863e6c41a9263102a209c06983110e2a373454a83e515c6442c86a4a959b7a0fca2e0c78b01b2170463d80d90f32315a2e0c0b50f160d8470f8a9517223094624938d24c6034c6178f0107ca170452f4c2f816a10ac237883b0f8a378254ac0b50f160d8470f8a9524c6034c617844b089e2e8464183e514ea170674d813b0b8130be15d80b50856387c2fd87c1106e04842378ddb199117ee05a87c70bf617bc95d4a958f164e3a546c13b02862a523c5c09f086e074c22c90dd274e1e2c21b845908f603349e4829b06bd23ae96092f11aa51e2e22c878b013d2306319875691331bac37990e315f921de37586f321c630ba40bc6eb0de6438c631478b886e11e22fdc42b03921f1c406879f03ba17c61bd82d4813f17ec609809f16f21b2c692834d0be2332c2268d8f1a2517c62fd8c131a4a0d3404f8b790d9637fc40b86cb162e304c5bc878b0be2312a40bd32519451e2e1a6842b057603742298d8b0fce20541d48dbb03fe0c446518d210c7a1c5422a878a8bf717ec8a0473595622b4498882bb21f22c522fdc5fb1ab11bb68b18bfe8bf7027c2fd84691b3e1f6c3f393df089a375c6f245fb813e17ec6cf87e110221f6c3f380b5273e37646509217069a100443b43ab88a2209c3f383ab03f20984069832c8bf7027c6ff8d9f0fc220443ed87e7016a17ec5a68dd5199221dc20093b28bf70f848b385fb04ca4d622fdcd9f0fc2204405a833d057635e498a45f187c2099204fc09f258d0e0e9878c2486ff0ca476c409f9bfe027c1c18ca3162e1b2c1bf45c1839e3ce21bfc0d918fa109c1b4837f07da2a8c09d839d03b90dfe1bf8d2487074a0c55191670bae34821bfc37f04ca312a1bfcc13069a0aec22780d124c61c54069926e813f37fc04f91411ab23c641328d9f0fc2204405a9359067a) (ReplayFast.packedGroup 6 0x19dc9d082591fd50c461b482bb089e0c4440c8829075d1b0e36584930b0a1e348c145858d86116c18a92d301a219549318a2d0416161423e81bb1aae19dc9d0825920264e92365c6cb1ab1201e2ba8ed08d97124c18a878d07da11f41ac833908521da458a918318920724068865524c60aec38a90b501a64494650449381b2124c365878d18f91b2e2498051070e09fc06c8807162e304c3658427047e28fc74d875b1ef528fe6098a2d1ada2de20fec45103f928b63d8835e900f1e34249c051070e09fc06c8d25162a31ec6088807101e10bc05a8c24862b124c234913d01b2014418a8795227e304c36582d718f9124e5168ccb199244f45778be501b201442498c56945b295451080d900a20e1c5168bd918fa2b7459d8a6518d602d403f9300945b288418a8051145a304c36582d7154528b6510831500a20e1c516807f1af22b245928bff147e42548c54d7980a2124c8a0431581b20c5252ad14908b61954105908d00a209fc6bc8ceb0f62295423e4257800e095a6bcc05104fe116c32a820b211a0d7c23e847b14ab0f149044a2d80a228b42498a549a370eec1e2841b0652081a370c3bb078a106c76c8206862b01441c3827f1a4a2c545508c7b1822201c407842f0dc202d43f084050629344e596809896bb37048e686ec91331bac44c86f321c6084c5ae4cf79592084c5924b4d8b960d7a5a0cb41044a086c5584b4195de084c5a64ae395c6084c5a04cf19676084c56e4b31957a084c58e4ad19662084c5684cbd9676085c5324a4b9496085c58e4caf9546085c5bc4c939496088455e4c8f87ce4b2252fcad10442297a535cae3044229aa638c18f00c607121d5c1730755124e1a8823f09250b5e11f835100fe0b5a249c6f10925310e05b81250a4d30f66be8afc986f037469a4c2f95a2098c5714ba98ca647ea407cbc1047e3042403d3131a491f0e5d484788e5b492440e877685af1cb416b880f100e0a2a396c72d05161f0c97e4c258fc21f7c408882316ad031621f80c521e60bd409b823d06f92eee1778360951b1fac4148a8c970f1fa43cfc2bb084a1e7a57ec435236d2a361b49382918335f41b047dd87da11f23d2c4430285172e94c92eb0886074422c91c921e24b9c23d83e1112e11ae1ac835b12e1050e22a83e108f101460a180511c810c962ba89491f41016639d8dca80a301640288143064a37ac2e5835508d514ce63e8b791a42223c651446ba58e21dc2208533089a15d44a48fa106a611ac58a8d111a021b669b18dd68d8f005c00893068b97036462b8aef19962d3465a836b084e11043248533195e149c3ed87e710c236643768c830e2a243a192c05900a2050c06c86c7064a172a335c1d306aa119415f866a864b034438f908d03a609c423282bf258e110420d873f064a1c143cc91268b9742340e9835508ca0afc4d689a91996110420d85cb17f20c92363c1431bd5151e8cd8547184918c622092c680b3016402884411519150631885430db215021d4c6a70ead01661d480510d8e14cc57e814315de2b441a1805921762c52363c143197a0ea63d287dd1662230436391fd0846014429983a891831b1c3d28059028623021d4c3a925491f7602c86c70f4a1f72460d30d0fbb0d0c6fe47a58d8e108c02880d917761e9460c88c118c60d0c5c347a5a6b61e945e78633187a19bc2e4836926a6310a3d2d35b179e18cc3d2842308960d0c3ee4c1da7c6328a5ddc6c700a214cc9ad46c7828603646128c57084e2eec65785270fb61f9c3638b4d08a64eca363c1431776036462b8467084e32bc29387e10f8a02dc612926110163322352c2f50dba1a94385466f884e19ba02cc6c7162a050c02c46c78d8e050c06c8bbb185e2cec60c8c5718f6230463180dd08463072617cbbb186e0ce40a186c7084e30bc3cc935c8cdf19bc0f04c378d8e2a34028814301b230dc59d8c1918ae31ec06e84230a66230460e8c62986f1b1c2138bbb22ce4d9c6fc80ef19e215d47794c2f984a33245a68caf01ba02dc60ec527212a202a5dac0dd1ac52c2600b801101d11b1e0a186c7151a014419c814301b22c2460c8c57084614cc4608c63170f2e1c2934b09951a01445da8b08977701442998a8c976b2ed4225879917752fe637f87051b892f3e23381d321ba30bc3bd4bbb884e0ce423788370f8e149c2998d00976b1e646244bad802a003c0764b0982862a340288c251992109c2998caf016e149c3f087c525a2202a546c143258d1b6624e85768cd7172c20d414380a249fc0a145cb91160afc99d80d1211a1c7c39f868f06ee1b641278015000e032417a414388b6014421980d9179e14cc0a1839d157a2e5c5d684270c4a02dc0f18dab0fb50e76219866a82872f3c02880d9186e18cc1ce8bb5157a2e5c0f08143084e1f7c41185cb21962e622e5c65522ce42d45dd85cb14950e7661b8633086614cc06c835b046605a41ce8b0915ba2b44516813f15fa2c541a2856b0aea3d221cec43306b608cc61b863301b20e7453285e118e10e76219835b0e6a08cc61b86330a66109c3d28a8d0fbe208c1ce90cb18390e7661b863308660d6c1198a8d0a661e9439a839d17f130de219845b03a6437496b8c2f8dfe36d21cec369084e0e725fcc427254e323c65087e1016e15ac1a287c51e8e04825e7cdff235e01425d8c44f24f9))) (q (q (ReplayFast.packedGroup 6 0x4234219845b08f2195410583c501a2074c93f86e10a810626846843308b611e432a820b078a498c06980d10e2a49fc23d833906b6324c5cc8abd17220efc96985c10392113c5e18b9705721da42178369080d014602b805104fe06242a18dc9258e1fe4192471b9d36390c07a8eea8bd300149e945858376082a2a1c189235a015a2a0d31d1b051276002800301d50c7e34f93a08313014413f80d900ae0c7c0c4836307e20afc23292c708821fe42ba89491b4a106c1dd878523c61dec2f4849c8313036402b845b08660624175858500ae062416e82eb05d20c7c1ab843308b6014413f80d90a8609dc1fa871b211a1e1c3048df901de3ba47448c2f016e4e2477d85410e251c6e13f845b04ee03642e080ef0e36106c39f8377000e097433986750ece360c922471b9b2a358c9d493368b83116c0e9924f1aad150e02b818905ba0c7c1ab843308b6014413f80d907c6150c20d83bb211a1e146fc80ef0e36385c01d919504b9150e02b831f06ae01440e9871b1a5a4ed46fc8d62877f116c3c3915b0d7e10cc0e9820b1aaa355c8a6873f22de1dda0c4c05104fe06240b780570ff212720c4c05706ae116c028827f0b82150c028827f077e015c1ab845b0b821cb40c493a10d7219dc33a87670ca22062468c015001e03a244cd0cd1bd218421dfc05700a217041ab845b04fe0efc2a1c7851bf203bc77a93a10d6e487a1dfc05700a20c7c2e0835708b609fc396818927421a7444c86990bfe182430583bf1bf2150c462c57512923bca44cc05100ae0d5c2e0827f0e5a062422d93a10cea20666c1915a83133bd49d481888e5b015c1ab85c101dd1c6e13f807f27464d3a2e0c3570866116c84680d10caa4ec22c2d2d70eee17fc31986a923761e1a18fc057063e4b1c3fc8f248943234400c80e8893b15d44a48fce863f015c18ac4331689015e18a80571baa0c7c89e8b410b0a498c0e9908d01a21954233837f0d7e42d416d838709421b0c3b386770e7e106c21e83f104b2127411f8fe68943015c18f8b41070e498c068913d0caa42d444684670416060c16d93ab211a1afc1bf81d31baa0c5484987670cee1a2c346873f083610f42e081bb0d9612840208d5b05421c6c88784ff0aed1c6e8bb8e628943015c18f8b4124c64234068913d08ce1954105818321261afc85a82db0ece1a2c34686cb062a375444683870cee074c1bf873f083617040dd81b90e6e4eac15886cf221e1c6c02584a112951c6e06680430c6e13ec29887748d971bd46c145c18af2451404480411cb515e615782ad011e1b3a24ecadd044a315a1c3c7b106c10c7e02b805104fe0d9406c8dd5062a4f2c31b833702823dec924881d0ee9050613f880f047e0502117c1d30b81015e18a843708b61b2c02b8a2119ee460c6b7847b25a647bc1f6889906be33c40b78ae30e5a2cc411f8369200e08bc5588b0301be3c2c95c9351272a2c3a117c213016a2d9475785651a25015e22d8315086e015c23d416f88b610dc9d0869b0d321dda02bc31f00a20e1c06c86cb062a015c6088ac917b22c945ef8bff22d2109c1b48d9927ba15e43f480830c6e1f1c4108bed03c2301495c8381093a302c09b92be80af014413f835f063e036418a84370e5a0e1c365845b045e08fc6c990dd00ae1e143c383190e421c7c2ff841b25ae1de4445873b02dd015e18a843701b2014413f872d0d960e1c18f822f047e015c74b91c721c61c0c91d8f8480af0c5421b845b01b2014413f872d1b2643743659347019a47c431b90e30dfa1c0c5968f91247602643b086c519b2015c280422f81b22b7462880b5045d0c7e22d8315086e11ec028827f01b20c541af831f07c61c6c40c89608e37116c21b871b0fa61e1c8f183190e421c7c30592d70ef2437420d86a10e7645843ab471b886e0eec38d92d70ef21bac35080972105206602880d911e2260c50a88c5016a0b5a18fc05104fe0d7c06c8315086e1cb4365845b10321f4c3c391e30e420c7c38f83230c164b5c3bc83d121ba1a8439d913b1b96248c47893471306279c05a823f01be3a2a40cc051070e1b2c18a84370ec62064608896112be45a42bc863721c61bf47c848198ec6014413f835f070e0364365845b062a10dc40c87890e3e0c8c52a8c7b15ba260c4bf8b3b14ca31aa52ac45b10321e2438f876301b20c5421b805104fe1cb4365823f14aa2ac458180df1e052956028823f01b209fc39680b514a929967c8856501be184c4404a559b663aac86e80cd0c6e4d9240cc0d9062a10dc028827f0e5a116c2ff92d70ef21a849d08a5510322b7252ac3150bfe4b5c21b87790d42116c30590dd00a20e1c06c86cb14aa31ec4c18b3b18d637142b280df0dfa22043128c6294ab116c028827f062a17fc96b84370ef21a849d080d90e5a206611f8ff28d97116c18a843703a6423406886551ade498c23d820b0d960dfc516841b191e1b8609884928d97346c3704315862a4b1a361cba1044a2af22c2cbe5044a2b22128c3eb04a2022415644938e7e0dda18ac31508b6124c96986c318f62f6463e8cf115ba0d34378842d01a219549318585016a1c5485a80d307da314423e835918320aec22792d88d87116c18a849325a61b0c6928b1718260d341098b7901a219549318715216a082c0698ca302e20c4462587b108fa0fb45e18d57047e) (ReplayFast.packedGroup 6 0x1a6c7c4425780a2062402c845b040220e40e8843504920fd46b0835f21ba095c328915b0f0e1c7c39080c50e263bea12bc05100b210d40e8818908b60804124815d0f1a3bd40b78532836b1d6c91e81ea82bb080402c818916ee344406f83d50ca2456c38a81b506ae05720dac45b031208045bb8d1101be014421a8059067206d41ea86510f0e456c63d8d6103a2092486e835f101e1c7c3908319018a106c389849304ae3c3a0dad1b5036909260779351062e461c8de87848403014421a845b08f6062402c883907c6092422d8051086a074419c8357061e0804375881d27b60ccc18c841b06ce0eec8f181f1212202bc09b82d711a245a488c842521c90cce40e83e3086a07448ad83b70bfe0b140f8904f0a620b5c4689169223208fc92e42d79dea292c65e91b9047e3c2a100c05103a2062421a845b10720924187835700b2459c1f1820125320dac199831908360eec8f181f1015e1e345e18aa318fa0b5c609433380a24a6419c843500b206248ad85ff03e202bc19988d122d24464212878d047e28fa1b5c3e311190cce77c87251ded0c3e9a8831723aa1f4a124c83907c6116c028843508f6062402c805106be35f4462863084032a842eb8d1e82bb057462491dd17822ddc1e48ca118f6114c1878369252e4a82062c1d10efd01660c4805103a2016419c88770a8e375423286c7087e0afc20d80c501b20ed412590cf270a34a451b85c106660fac88986990491031602c88770a8e119402881d11baa10fc15f841b06ce062453883750672279429587870f0a18f43288715018a0d4c6418cb506d6330c228817b04021fb43d786ed2775031666486e112fa344420f87e90fda037c41087af018a1bb4680452b8a8e11940e88dd5087e0afc20d888b04e20ce43638a710e7e124c096918721e638644a485750e3e372c54a86a10a560d4c10d8d1101be150a295c36b1e5d0f564478ca086eb016419c818900a2074423083290a8e3754363843f04e20afc487841b0e3e0dd496392eb25321a846e5912706a626b2194c435113901660c480510a5621dc1ea832900b215060aa92e7258d016602881d1031214ac1ea854108864bac94c86a10af2016443b8f23023b04741b541179bf237f487881171bce3c6a02cc0ef08ca1b1c02c87848af301442a092eb25321a84221887707aa062429588c10651150643b92c687ab21dc0c48051258e110c31d83d50a8203621eac05110ee4b1c97592990d4211840e8844321ba18ec29581890b260f94491826f0af21f4c1ea921914ea372c0c692011a6115e61f286a10ec61d7c2bc875704be055c0f9492380a206242958877258e4bac94c86a10b260f9466f4593a58e28dc6fe8f9b1f521d7c2c948c18e6e07bc3ab4329946e036486840598652106c445805890ef14ac028843523551dfe31d93648e5b1e34299472988a22a32295c18900a21cb4221863b0a5603644788541a17a28da295c0510e5a4bac94c86a108860744491852b0e52119486e87850dba0c64390841b0e7615046e5472991820142295c92300a21cb497592990d42110c39b87571afa0d8429581ef0b27119422181d107e61d8c1dd92211e8a15068938799135914ae028872d0886074449192eb25321a8439b87571afa0d8423290dd03de14aa08ec11d10ed14ae02892eb25321a8439b87570c7606240e88a371e4a4b9c87886fd0a56164c29886111f5e1dfc3288fb50e5228546e285409247014439692eb2532110c22d847906b20d6c22181d107c24b9c878889712e123c622d8c8e911f2ddc63d888f1a3d1cb63968359258d23465438b3a8d531aa43a9472d8e5a23441f692c691db18d46c048d180a220ac963472da58e1cb40c48839054e4dcc462d1b5111b1e34657483980a220ae21a8b4490330f841f3837689432c24250868e901301ac0cd46c384361b0a396c18901dd1b86664821b16ed1b2e1df841a8d871e545bc466b91a24dd2318c0ef1bf2150a2e0c923043626b22a1d09b1189150663d8ca116ee347c0fec36903f90f2662493ad17810e0e60e933707061e541318ba0831301440c48afd258e0e1e23381d1088646220c4c18908ce01440e88387087e43749db92c6870f06241c343bf87921b82144c4491071062684680d10d7e119c32a805103a210d48e4926327561ec402b83e7145a0e149ce4057a11a10d48e484670caa082c1e2926301a20744370841b06fe0d6c907924103d5014602b8051031244f45a0908d01a21954233926304161afc85a82db111a060c14483ad077e15043618dc921261d9c36586772742150c2c283f104a6404a2a1c05103122d042338541227a0efc6e48655216a423406886bf05b61d9c33b93a1206515061df805103120eb41448b41227a119c32a820b030642d40689263111a423402b90930d9609446c186310cd5101e8bb8e0d021e39821dfc05103122d0489e84670caa423406887b103990eb6476822513510a26478822513590626028805708b610cc93f847b06720d6c0c48ad114422cc48f792d315c633c41b4844f04c60efc144882b07590a26404881b051203f418743bf80a206248c1805724fe2b448e8871704262c0a0c4c05100ae10cc22d847924fe11ec19c908d01a21954931820b0e2a034c0b883c50312101c96983be880f29ac52f8263061e4a5c1d843bf80ae)) (q (ReplayFast.packedGroup 6 0x26b22cec5c7055616723ebc5c7099e004c00580950b8e122c3eb82a5055629ac269903f08da3f22535c489206e11b47df4a658c9e252e31786649183122424792668faf0a442e386810cf2122c2bc87b90fae40bc2368fac8faf19e434085790f721224269902d08da3eaa36ac695129515e6244857909a641522bcc48b20b10a462e3848b0af2134c26e907b05220aac82b42918af2122c26984dd20f60a4482b45798b8e299453588c10523002c00985c7099e1a0433c848b09120a443eb91f30daa16fc0ed86690af129ae53282ab11812996245848920d2135c83648c18916122446084d720a1297e16785c294ab118c16d459d8016004c26780950b8d05ae00e800b0912123c2ce816a949705cc0bb891c8b8f122424585c7146e28fe26d84e120d1283e2698e72934712dc4d1459d8b3a18d40b24a078bfe456a4fdc53121e1171e33c8681099e122c52584d3147d15e62bc8a070b8e27ea4eac9d514161bbc5074a4b8cf21a0426784890d9e39ca51fc6cf1cf128de2678a2d8d0219e43674a2388c6082a50ac0b724f1223e244848f111d27de32690cc8cfb19cc33e870e900706ec40149e7807a42c228ac5151db927967e685a91ec1260e2cf92b50b411c9e268902b0a251c7639386db0e3915de3268576893300d424c497f8c5a257a4bec5a70c310e56022839492e3282c1a88946910f221c9154961948e15c4799495f886e1de24a5c2cf22f50bae21a81ea84b31a7c14e82eb04b1252611285269247193c22c820a921f10e4861931d0e4523ae031809285d30a741748fd891a3169c46247b989ee1ee2462c6b52321230682b84d320a522767be8f8f05063912448c2d31c95223e314859c911b301c37b8cf89117114c06e86431a6921de218839f08ed20e65448a57017628ba40ece6f1fea0a0c80d480f801e3af2402c6f317151f5631592048eff10dc3bb47638c52429a3afc439082e371a3add30b11221c2a39dc4630caa498c10581830de91cb623287848e371aec26242df8dfa0b7a38cc0e325251b8631293be8d870b1c6d7463d8c52353220cc69b26610bee20c80210dd6103c17d4631804e026230cc06b19ad185e01a8a22884b10945ab45d9884a2d4a2e0c4810fa9164e2158d5083c710ac0f145798b9a17644fb454781ba1c622a1c00d0006031a1bac71b06ea385c0858e888a6f010c25743838a6e0e0a2a0c3c30b7114ee1419022882310f43be439f882210241cf452b846a14aa299c0a708350f661ec90328a5708e417b44938dd60082203c69b0d3e0e7a1f7c227043a2a9a145c43d25fe1df213bc2770223101c8bb81110236382213bc28b04ed0f669d78e6c87ab18e429d43c986960d0c4a843b786de11841e743b58c32186c30b8b0087433df41698fb2871f1a8c25543838d4637c21bac0ff01f2381a1b5ceed1f5e03ec74e43338bca0cca19bc06900760252199c5cf0bb62a4a193c38f1b9d0c961b79270861f380488242d79fe640641418e6c85170a2c74f810b1c8d0a2e08981191c0d09de7d08e871c85095e2e785db1975092633f8586845f10ec0e890dd2242106a100c67f0ce61d420efc5e50bb629ca0c6c3a10e6e3f8492f4189801a37ba0aec68b0d021d9a0a0c00f000605b209cc68b0cf21d5a08ec467045d045e05d86f311d502fe9758b3f253102f63028c5d012d016631991610ef1015e02b8afc80a30164028818902ba03642a08a3680b301640ae8dc90312014405e846108ca0d8c66f80ef1bf20fbc05f929925ce045c0de8e1c817f062405e84651bf203bc02c815d1b920d8c230930d023a1b8405f86c3256632d438b8f1e823b0d8c6e48dfc817f014405e84090312057451b81ef00b211941b18461082602fc84d811d03be1a84966870a817f06240ae818d00b2080437080bd08ca0d8c23084091b92014412481b5047e0e0c7ef40bd80b205746e48051017e426c05e8139129215d41f89030823b1b846e48383202902f605f80510282426c0c4805902ba08042e08a3703a210fc86e8dc9129215d409c8257258e0474975929925ce43c478d93db17f23d8c0de81b9017a1f4c6c390128283014405f805902ba372409c814084af01640ae8dc9258e1fe49974141a1360c9209cc051017e35f40a040bf80a2057405f8443258d02fe02c815d06ca37240c48051027206d410080bf031a092411f83f11fcd09265f2821b1649063662b821b167502fe0c4815d0272014451b81ef0b82074486e814125d64a6497390f1260a4be435081490eae1a143af873b0e1e1f4c20d80bf24520c9c00f818d07b108065d0821b163905060ae92c68273080402c815d06ca37240288139036a3dec0a08336840305740c48cc916ee1b84608844d1a8620d43f38d6882bb0624028845b02ba03643a692d31189057622d8051086a11ec100845b00a210d402c818903a209240ae825706ae35f484d8df904ee25242ba8f150f1a4cda12bc051031210d4100833900b20d7c12b830f0bfe194484882d7026e3ffc468911922d203f41b4823f084a0a2c1be882110090c3e22d843503a2456c3c383190836124c00a8007025a42440f5863901950b5e028818900b2116c100883903a210d40ae83f51ac20d7c39692eb25ce4be444b913108360c643c2425780a2062402c845b086a06d412b88d1223245a411f8f852742) (q (ReplayFast.packedGroup 6 0x232402848cd88f60ce43cb88f713da24a44b380df0b9523263cb878f143d0db640c836c91831a0433c848b0026002c24488c08d5f1abc02848c18da237ca08bc42b022d13ee245848909f522fe1ab8a70916b18dc386429182d6014445a8291043a05ac0288797125122d60b580510522195411589150f2e232223ac43508e90a4614886870d021c8c45f8323116a498c0b5805113da24a406f8d630b9e176c50589ff0ca2474a45fc6870d021c8c232816b00a222d43cd878f1366442450f48b582d61e5c0284291852205ac466805089f7230427d429182d61a1c3408723060215d414846af8f3622d2148c93909163f1c0b5805105221a0433c848909f613e446086d1117e09fc14c85a71f261ad403086ae927305ac02882910f2e2712460c6810cf2122c24488c109f123362b788cc8f4b11043bd451d83a614722e5c61b044e2202164c45b22b61e14328815c833319442dd413983a218e486640e992721fe402881390b961e943cb8013003203a434382c90c76110c0e8801d1252263c4bb80dd127642fc89981991dc6232249dc01d0d160ddc3ebc45b08351e9602889390f4a04e213cc453186d04e63fc92eb0c761a0433c80130016096c1af827915fa04e404886d10fae1e5c4a647d780260064074884520260d443eb41399ac242fc09c4939a5321a1c33c92a90e1d22fe2f285cf117d24be06e896e922b42d448a908c923b038c886451f8aba147a0f9c44303e52456340868b0ece240623382da91fb3fb47f282851ca9239e1b783db08aa0f3a470c6ed10c21f6a466c56313d922d63cb89b2915303b4931459d91523a8a247c2a304b90a36305866482ef1bcc751416b8cd222d42b88177051a05aa1bac0eb0a410a3631686870d0219e424784150c16103c1ba877b051a1e1c98b8d8306aa1b42247c62d13ed0dd6009800b234203ca0bbc669119a123c0b586870cf2002c00c870b019215cc27b81770b3a200c3dc8375115322a408481151d7d22a6732810f1c21200e07b80fd1c211ee671381091d1d0dd6009801906e9167600980191d46392c07a810b1dee3e941bac0eb0f6203b20bbc16b0ae613dc005848f003203242ce864d0026200c1ba80eb01da1ec43dc81770dde239a3dcc72f1d350dd6247926306ea1ee44f988fd13be24bc05b934a8f731c9434386810dde23843dc87231df1200e0058019019222a44809263100623f4109892e92031a0433c848b00261a2c244801901d603b484680d122d61ec4195872f1c123ae475d8eb3005206cc75b923b078a09fc3b385a7097922a600984890032042408780f7120203ac07687b11cba145c0bbc9df115249fc0bb49018d0e1a042448e211c3a1c9428b8e2913be238439148e7816e23f2470c1770dde0d5c454459d91c2123c47b868b044a08842ce89b31aae2322470d2ad0c56276c33c8629091e23dc005868b0032032405b87511d4d23761ab90f6919b1a040b586790ae21b3a460c08f0da122d6516816a915326743ca89da911f192c2dc416ba5c20a44454816b132e223c4e248a982d6122c24484f90ae24b8445488b5091f074424748b58d0e19e4385800b0032032445a899d1372237437780b71da522d63ca89df11fa089405b8ea0915326cc3c88a1e911f1e544e4448f8c5e27da0b5c16b0026006423e888f091e3592447c5c70026002c00c92ad0c5a18bc06480eb111e24bc4ef89f311fa02dc06f82131d11223e245848904be13fc03b92ad0c5e171c0b5847d0672223c3c689db125227b447b80b72601223e956862f0f1a167212fc25f0cd1200e3778915042623823ebc92901ba25da3dcc9cd01be24522e3c6690ae2097a2cec929042623da0bbc17713b61bdc4b341778dde1bc44ac416b8cd2122c005868b091205ac238825f09fe05dc15287ab07c616749059106891f3c148ae425f8ae618ac2bb866482ef122c009800b091247fc27f416b8ab219e4245801d0026002c244848f003205ac27f857104be02441f383e102ee200c0cc864b03a6359422c85b91bee034c88491d913ee015c93f85c711921e3446645c78b8e088447b878d11f9171e309888f0bc227fc4738d3312b905de009868b0032248c2ce80eb241605dc45f8985123a278c525821701be3b7a0bbd2e102ee26543c6898e82ef171c0bb817b1151171e7b58f6102063b9212fc3ed07d20f8c0dd81bd1246230409c897f0b3a097c480893b128a251c96d893884bf04e412f85c90d0e19e4385897113aa41322cec48b091e15e632585ba84bf1a1c33c870b13a227fc50183510dde41220b5c2910d0219e4009800b02d60fb41f483e31282097491c917d02b6355449189c10372172446089bc82d715e49e7816b052222d433c868b07ea178422a89bd22121d4c447416b8d0219e4009868b07ce0f842ce92110c5e10d4848816b0ea6357c884825f08ae445c158459d852222d400e800b07ce059446085e1137915e6009800b01250a46009800b099e171c04987d70522171c34086790af21ee42ce847c8af3002c00984cf0b8e02543eb83ed0af1268e22c900c8faf1f5c4d687d7134618a42ef89a493471f5c51b86650c96268c4d34a37946e122424590690b8e133c009800b14d6024a538c457230929ae24590590b8e133c2458013001606f47a9858b012a171c0de87d707da269446089ad8bc6) (ReplayFast.packedGroup 6 0x1c341d082a5112105d68b3804f12a202d405786890cf6004400d87730e1a43c4474895b1dda498c1f2819b119e22940ba8ede92b7004400b87b101d5254622e8011046a005c1d0888501d60c8c7ac48859dce0b4c77b477386d6013c05c83650d8f0d6499084350c71013e1b58931009e0f741f0895312aa107c2308773110a240c2268951106a11bc19c86c692a311344c5488588c2195410583c50f0d1dce1b58931009e0f844aa846107ba254c20f801712a20f24225846f106a1f9c9e6895512a2112c4ad8902809f013c4a8877308be240c58480dd1dd91dce02789511b3a43744b183451f360d8421b82698f1a25a2027c2351efa08dc7c78d9d06d624c434486830cf61a3411d83a7060211746a2868b07a2013c3fe87f5048a3ecc7db87730e19013e90d82691f5a013c4428fb109de3912166c9771f0e0b347d2497785a60b447bd49439b260b4c0a34891912238fa471c8cf01be238a31cc0af264228cc4a141f186c23baa0f6c237047618e40f681f1036e259e20483ce92b31c347eb48b788aa10d486e436b874e26141a3836b00ba25ba1b5c98506d6256494188b692b309fc11b8009002208ec11a897686d726141b5827f116e0f8c1b248b7817209fc0048011012225644ca845508e622dc03f8d2d21b922de05788a521fe22da4acc0b5015e0f6c4b3895911b1261613f8009002216944c2890306d6263c04888af00fe34b44ce895512ce26524cec455132f11cc86e499584fe0fe24c7c33907be0f8c4a98955089a107c237883513171f9c4adcdd712b5261613f82370012004411d82350b8225de44e8d2b0121170622f81d304fe494486e45a5874e25bc02e835112c5017611b8f8d046a3dec11b917d04fe002400882831c861eac04a80910b4a3f8c7ad84cf037a3e7c7ce805d0b523ce434b85c092e30d3c1a0895512a2115c363496f846e08d47be8f8f05023e6a1b5c27f015e08dc0048011046a005c7d8889d012a13dc075836a92cf11a41a7896704fe0024008809106ca390a4acc43b21e248344ac80d892cf02bc11b823500ee01fc44e83df114a22bc21d81f1017218e445b48a5914a02d445749598f361e3c4da47d38d0e1f4a2aec55d25392536044824d055924d6006800301912386231911c8e9b238429345558c8a158425b855485bf0b1c16f45f59bae158c2fa41efa5aa32840f7879b1909176634d91048a27115c1ac909e83df262c4ac81ef0a3a32820f7c95925d64b9c44b898b0bb229b431d90bf086a07bc87892eb2532074422d847b08364be41728319058e144c39645d9929a2d0c10e895921e202bc97381370c864a64375863b086a116c954847b0e9a24d45f0833918a617643f44935931624d42a38c9d183e1944977895d91821e1a4accca525aa1e3c650494d929a262c4a08ca1128e116421a847b187a2d324a0c4350c5e48344a09090929b10d467549478f1e32924a2c7610eba13ea4a0c9230016359249dc0b526ee4bda49cc64d08b61e1a106c64f041924d66bf80df192924a631686648e331934316878711821e22178c71922c509b6013828300a642bc13642e385c60bc420d49198116021c00f48f7850a216a005c0a1007e002a466d0a9081207c2464c62d0c9e110c848920d260a447410580a10015230635f877b0dba144a24cc6970b16126245ac06f098d229e7e88efd0202393a41ecea51d451f0e10993b88f53037c283855f12691e1632592068f070c943b3400b8016421a39dc00b0e750a2e005828a8efb002c994422f801608ba02cc00b00b11bd60058bf88d5f002c6e5468f80161bd2345c00b1e891a1e0058dc48d03002c981414d8016053233cc00b25fd054600581508a7b002c957453980164662290c00b22c11476005883c8a27002c7c844fb80161a3a00fc00b003d126e26f8512891f0bbc8df448b80d2480a1e3c03b091d0ea66ae8f0686eb00f425642c985920dd45eb86ef17b50dd637b86f118c90b266338bdd0de631fa148cbcb01be2c82049c03900ca06dc04941e5885e02ec0f2416b809212543d4849a82bb0e0c1d4877c82473e8c72482851f29002e0b5800a81d319343c1400b80161aba00ec4610f11006632a915a8017002c074892900a24aa4464401386a201fc091400b8032498c148801908b6074c6e6851d0016004c70d400b81d210cc1488681003a004c005868b06ae148415f853d08360f1c1bb9239219e34a429c91a2803303a4148801300320dd449482c900a213ec148848b22b6116c0748433125201442ff860b0ca205748d684790776232420d82e10ef5122e34086870d1619e4250829109163f3477e89191fb514fe1ed91468a7b115c1ab90e8891b3e647ed83091df903a64948051091a23dc21b80e90ab20a4422d80d1119913ee1158227114d123647b863b086a03a434386790ef627ec38744899fe640cc140901887ab1f0c23e42c9925201444648d6f07c60b22194c3ed04c90b2614882c88273116c3c240e981d213ec49c40e9927614f449d800b0032031c09c865112722304246893b09120f5434386790e1a24a4148868125d603a422b83590f0a0ca4898453d891a122429e88b50a7d23de49488f692771a1c33c870f12520a4447b8a0725ad24be22b90fa92530a448ae49198a9a24bc48c4915850e0a0472b48b58d0e19e445a870e91ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b841d68011002e0cbc24b80eb2696267a02ec3ef25c2008c1d6805d0b7a23644d7856f092e18e22dec05d16120fbc9708023075a1e7419783cf11e63a2405b852b816a02f2249c8d90f3a23ca1f7d2e100a10eb61d6822d12190e86232841a809b013469740238a560e8421b92e10046115c86e83ef009a35021f7c02307de006c1ac843708ae4374341867b0da2369a1f7c45706ae124a011d2e100a2116c01140bd93ae1fe44b1404d844e08744674023886e437430283a116120024008832f25ae02f423d84790b7a1bac02682a500460fbc5da88fe8e1302dc18446d3a5320cba363c6390f3a24944b98343061118e64b58907135e0d141844593867a03842e543cf879e2492295c45b03cd125e05a80b712aa1fe44cc443b8c9a1e22064c009002e0ce421d80f30da6032221dc239046a0ce421d80f308820bd221dc239046a10dc17a801a8743074c363437b86f6241c116891e86f7087410d89a8867715a42b789d68613033c06e90d2851b181414642cd859a3a8c4bb8e97059e3a6a183c33b08dd05d60e9817485a3112c2c9426986120c1c80841f3816a07720f8c79103e105d623390dc82cb18ec0f940f3887626bc1a68954819f190c10e85468037116c0048239002208ec00b801b086e079c20d802101e61bac87180ce803709a421a843102ea006c33d868d0ea6002411a8017018e0592134c239047614ac20d423784423d020bac26912c505960b282d305a23fb20b2ceb1059e3b02048c8fd0c7240541418e668037008486e84350862002400d8017018e1c243dc809106f605940ba87732642234c49b83a1115505d600d800902ca08dc11a8347115e05d403f8e31050238ca1bdc49706f60d441a38962892f08dc11a849681231ee43b9809086f74c844698273129d02460048011012210d4218868d06f60d1c6ab897086f7002400b80c726420dea3b9c4350012005c06387731f6610d42188009003608d41f691971d463cfc16681748f731a2433d870d1f491c2601090dd086210d438447738d1219ec38647098cf61a343a98009002e031c344870d209a1a2433d870d0d1a1d4c0878ed68a570024008801703a2031c0794493847208ec219852b0926106a369c709088214aa363c459086e437231cc287050239622e0c1af036638d20d5c1af036606ac716414f8d1219ec11c8235029e1c2c17e45a58d0619ec11b8009002208d404a86d308b911d6315925888bb39247ca82831f0910ee1a5835312c50f96492821311e50f7640187b8879f03744b943c981be4d321aec07f1c710cbe0048017018e1fe40a7422f8c5a35320f6c5710cd1079e0e8844321b9017600880171151013e230804f0012005c0f381ed018e017474e41ed846e017411d83d103a219ec0048239002208ec00b822f0836110c8ec41e79f6e017602e827f009e19ec34683a707ba0f841f281ed065e1d4c1ae92fb08be0f2411a8f890012005c063823903a208ec20d81e71e8200c47d382371f2e08d47c486890d0619ec008910f1f96486c3fe87f50daa25621aec05d0cf61a341ee832f0ea6005c1f0801106ba11740758239046e0cb41e4c2a71fa50d7611b8f9716123bec1ae83611f4d0d761e4830312d50cbe0048017009e01741ee83e107ca07b406381d10886118486e429b936a07c63cc8a1a83db19ec34681ed21e20daa0f6c009003605947488175053607b40f888b0853725ec0f8c34b05363a6a0f6c13b11b20d2c74d82a50362381a0bac953115e04ec46a405d809e08dc0048011046a005c0ba893103da01740638e971d32169414185c11c0e240c4c7809080bb013c0ba81ed1262002411c8011002e0e9c1978955069e01742e0835d120611744c7822f132907b60f6893082eb013c0ba8e9d03e205d4341867b046e002411c80110d1a08ec00b80c703a20f3c197835d08ba1a2c1e8822f088647647db43cf9f360d2c49e845508e907c60ba804f03db002400b8e9d018e07444b788b706c905d602783a703e2353c0ba834700ba26741b24175809e07c46a781750d0619ec346823b1266117434581ed086e24f41a5935e874304ec74841ed929e0e841ed81ec8743013c0f8837b8cf61a341b5c7531d4d07c60048017018e0cbc1b5844303e2002400b80c7065e0e9c1a3836500b90dae0048017018e0cbc0e886830cf61a3411d83a706f60d1c02e836b06b90dee0e881750d0619ec346823b12660dae22e868a865f074445b4175809e002411c823b002e0c0419e8175018e07441978455086a106a197c009002e013c180833d02ea031c0e882bb047208ec1d3835d00ba365c6cd893d0842112c6a18835028a49c411a8f7b03ce10ec79c837b126d05d66a78e9b133a0d72027c0af06d6013c05c8175264218e4878843503e3253c0f6c791127905d60ba804f016a02bc230832f21ba07b446b843512d60e849318905089a350c41a87e71bae25b20f6c175009e02d405c833d0742498c0f683e103e20374070891683db498c23080af046e004400d823b07a20f3c776876501ea03740cd8e45119e07b448843a18022005c076432f83a62c246938d9d0b7a0a94696417588ba013c05a80af0cf608dc11c8011046a05d407982cd065e437487690f1086e23643cc88f282eb013c05a80b906d602bc344867b046a1b1c0ba80d301ea498c1b288e321e2) (ReplayFast.packedGroup 6 0xc84239826b08361ffc1dc885311a101b6177803f06ca14c41af91bf08ae42ac0654031805a3e6402980251f8a1a5c1d48f4300c23ea47dc82a70d66043475482ef00624c641af405b92fa2312015c06b005619aa018c0251f8a1ba4288802d1f3201847d4810d09363aa4000803f091e016a016cfb908323f72012c02d1c9e3f5401288891f3100960128fd5005a393c27a8031013606f47dc40319faa00b472782a905463ea40308f8a805b00947ea802d1f1621247dc402d9faa00b47e684e7108e3e6401884cb225900c677e81191fa900b67ea8077005a09fc14382831f523e648a8806c805b3f5426d8055096a009c0168f9901f23d844f281ad010a1edc3da87f522fe339425c86b11fb6049c77e854b00623f42093d15106563ea442886d5000103e60168f991faa01e47dc402d804a3f5426d80f9004e1a740238dad23ee1ad47b081271fa222b42788d490a463aa425880010b221a5412282d3005a1fcc13681a510fa0e9c07a8d731dfa0c04102866a824f009c8fb8f6102023bf4035845e81f300942cd8fdc813b1aac1ca402b81da080c29940259faa00ac7d480251dfa02747e888ad01f23aa204ec0251dfa00ac0838fa880b7040477e402b804a3bf434e8f4302fa393c43d803d09ea0aa44388fcd1fb6120c02d86b10a9a0a044568d851d523e6404a802b013a08c40328f6113ca049c25f42819dfa21ec7e6869d09ea21c47ed8fd109ae1e8c427884b050203ec75442819fb63bf42d782f30002123438e4031915a00c20bec0251dfa046603b80f51d5222b4453406d8d7a0bb4453403181ea3aa2012c0250006018c0368e4f1f32132c7c580311f520a740be84bd1b4500c608c885b1fa100960188f8b226e3f341408e4f004a3ea41748ea90a2a04347e84515853a13c436b44bd9b5a3de47dc402580623e2c1408e4f1b5a15147cc82851e8606c4012805323ee12f426d8f610b4e02143da887d0bea3f6c1428053010a1ed443e921b074e35cc180882d040a080c42883390092145415081c70c31145643e8d73060205f46d18439112a4a2c3c5428180920a8c27a931a80633d0c0188f9922a23ea41408fd1115a13c4754810b1c9e0a6401e931a85033d0c0188f9922a23ea414081191c9e0a644364281a2a23ea427a8802806300c47e6859508be3f42018c0611f520a04727803108be3f444568ea90362136c1418053010a00b43da8001112a00146a444cb80c23ea41408e4f0506009c035806f1ec247dc7e6445f9faa01847d4845f054e3ee222fc0611f523f541408e4f0506138c26584e71f9a117c2d388c510aa20046b9810d0602470c754445f80c23ea47ea82811c9e0a0c01384cb09ce3f348fb8f6109c614547a1812b00a636b429487b5021a021475481a5110e359c8e7819f08be4372294c0611f523f541408e4f0506009c26584e71f9a47dc7b084e310fa45fc44a86191ae6464c05081a5060215247548fdb005a2144000451580c23ea47ea82811c9e0a0c029869d1eca1ed48bf91930a9246047ed44cb9faa01847d482811c9e0a0c271802700a61a746d6893f021a3aa402180a10a6a12c4257801f0a5216043088ef109963f3444a87b5110e0212140c06305523f8a030c6171c9e01847e682811f8a21ec7ea4281850222447e842818c2e393c0308fcd0502226c28a8ea9006e3f5427788a8913701847e686171c9e01a4267912d1fa922464488efd00c23f342ca8fd4912301847e686171c9e01a40838fd1225e3f5230bcfd500c23f3407f8efd0b2a04647e840619faa185c0308e4f09b213547e88fc510b722b445540618c2e01842698fc480c3185c03084d71fa101867ea869d0c2e133c0308281264622b40008ea9048a1fcc43e885b22e63f6a30bcfd51122393c30b8fd109ee12d444d8fb9055606ec04d489182323f4444888ab82163aa2448c0271faa0a044568fc50d2e22ac3f9883f01fe1b548bd86e91dfa00041658511112122ae35a806110fa09ac6bb83011dfa0284077889500d6484a30bcfd50502457c77e806302263aa401b8f110fe620fc30b8fc5114a3f8a454c4c91136019404a88a585563ee244dc2811f720aac2df89e5174d22468df8711260a0332443c1b1035a3d0c0058f609007046472747fd83a219442be924b11d91ee61cb889a8ee700a444346d3800e000c0cf46c795821e5455f45938ac6164a0f2c62503c918e60e993868bef136c507432f8c860cba2fac05311ed079e0f388c88b7b088c6e8453f88aa14fa295c6292511125e15493428927108c4a4442d8d3647620f7c1ef15c90f1e34f83c687df1c046df43ad89da43121bdc6450bed0c2e227830a8513107c144433b885a3632197c21d1b110b7e2208bce80fb194403e82df12890c2632889450f0d08ee3288239886e116c0f8c95d22b503ce19e8308819308e411d87d6817b01740f8878d136901760f889ae804701740f3846725c201748788051015e079c011837b08ca02f484d833b0d8d02f6011805d21e21b4c0f38465002e2eec58492e106f60144221863b1a9603cc6f18eeb0ade0f3a02ec02307de124c00480170472017419784630476074c20d8441018e0fbc01192e1075a03243d88e9b016e02d424b879d01790cbe1f7802325c20eb4064832f0f3a249447989e9089a108c36c852b0be90cbe011890711b2)) (q (ReplayFast.packedGroup 6 0xe5e3158d4c872b01d4367433b8c561992195c64b23f50c8626284c70ce6000c2574309a5ea062c8fd857d0b761b141d242e9882a103c0a842b388ca0542136c2b30cd20c2413685590ae2276417488f508ce079c3c88a1c85670acc49383098f3209b2179c4a5257d0bbe1b783df07a509b633485710ab20acc179830904da0bbc4f8426da2ba1c542b885590566120c2428321122627740a78d650ed2237c06981c90c4e154443187c704da19144e98d55258a22e44e782211a8d0c868ae87150ab20acc2408483090a0c8431280b70a36215c430855101a63594195892c8643457438a855905660c8449682b306571e3449343218902120c242814f1aca23ec47a80d30c461bbc2a891cd0a310c261798481090612144db899b134226c448486230dde146442b886124c6034c6d4855085e719342408483090a18b4026899b134226c4484838708ce034416f88db0e2a255c31286f30a32215c4308db90aa10ba624084850926189450a42b3a5c20acc33481ed0ab20ba432482ef8f1a27aa174d2d505d10bb63f88dd685a718ac0b042b393e219341598a0d05da0b4c3aa85c914010b4e32481cb090e120c242855905a6037c2a7886310ce1ef43f884031bad0bb6309866485670acc3348649090612142ac857113ba037c2a788670fe20b4c3d48d9902e2264c3b285be856719240e58481090e120c24292c514020acc33485590ae213b427289dd01be153c43188310f7a146c6d081091a710b4e332862f05a50ba617486270c46237a174c7690396121c24285fd105e1f943d782e913961f0c47242e98906121406f854e85a7084c47d42b38c2618740b089dc854715c43e7429d8ab219a214dc431231d0a2e14580e101ba2d9a145cc3901be2cca143c6c509150a0605b854701ba0d14869426d890a121c3de426b8f1a2bca0b3c03f102e059a12cc52d071d09163b783790e263eda11dc33d0576370c419833a8013116c21b8637001107c60228da2801300240f84239801208e211ac00904750816004830880fb002403e400b8012002a101c0090fa5066e004891882fb00244a24175801223020a8c0090e31053e0048940829b002439d412780120a2a08cc009113101660048058818b0024062410d80121bd207cc0090d5d03ae004868e8193002434340c780121a0205ec00902990216004867880db00240a84061801214f202ec00910b9013e0048520809b002428e402d801213ea00fc009003d008e91f877880371fec14282871dfd002600480230179005e8b383f6801300248d6801a802310e419240098046004402e800900221a3400b8a1100da23cc1f282210c9e248c46390b50316482c49c4017844e01b447940098046004402e8011004619ec004868d002e00b4218843508661d4c47980c712c602d4753402d8022008c34486830cf61a3406481d3082a01341ab84a1079e00b2026c1d10d1219ec0048235002e1c3406389631286353a008c78d00460a6c030878d00461a24341867b0d1a116c008843306ae03240ba897903a21284495804d01ba00b2008c78d0046018450b856f06721a2433d8011002e1c344b4808512560874027899108a203ac11a89ef1b1e037c442408583a60324931843501a6172c47c406180c20d6434486830e464572030c0610f1a008c03688f9042624ac0e98d65010a0c8c8ae408586be10cc064406180c201b60e88435019101863c680230d121a0c33d8009002e23e4030835906b61c344b480c7016a1c8c41e40618f1a008c47c8009002e253c2d2806112d2031c1af80b508ae353c4cb8e9c80c31e3401186890d06004400b843306ae053c4bc857113de1c8c07691ca80b7119421d40538f260142018c3e1228500b66b190dc8053168c2a0402584a61df2000cfd50052393c018806d1e863ee40de809b005a3e6402d8f8b00c23ea40148e4f00da3d0c01c8fb9037a21cc77e8053006200947e284f709de3f447e692330a962134393886b00021ba425d851123c23aa2036cfb9005a3e6402d8f8b00c23ea402980310052393c0128fc5093220fc8bf806d09ee13bc7e88fcd246623148c98efd0b4e27942a4806303763f6c3d582b31ff2066c1918005077a08146fb406d80621b5a02dc0291c9e3ee423f8fdc80a700a472780251f8a133c26984c91f9900c601488a51c9d00a60128fc509c23ee40168f99004a3f1401480311e86014c7c5869f05424602029c0530d2e0a0c1d4403180523ee40168f9910923e2c0308fa91fba0a9c34d9180805300947e2802900021a4c02d8fa900621a6c7ee405b9f7200b47cc8053004a3f14142806107523e2c4248f4280633f740168f991f7200c44248f8b05060a9c0148001004a3f14349805324ca0e6415384cd0eae16242cc8773034a4b5c1fc40319f720a9c7ed802900021b6c0128fc50d2600b47cc86b300a608c42408f4307523c1c141883f10863e2c3d0888305d21ccc75485171fba0e5c6b884cd05961dbc37d40299f7200b47cc802905060a147c58fa904b20e5c7ee40299fb63ee40168f9900a600a47c588491e863d943da8fdd10fa0e5c2fa82591f5100a60168f991fb61acc7dc8053004a3f140148dad00c21a5c7d483a9054e3d0c0188fd100da3aa407a8efd0b2a3fa47e691f71ec206e404282cb22f61fcc8bf805a810b01ac1af83650602) (ReplayFast.packedGroup 6 0x7361fb8053039a0dac05b878d188a2dcc06e821308330a7420a41cd87a6014c0e68030846710cc1ad8232839b1164327915d039a24e21fbc05325aa10621e9c79107a50f961f6835e80db0f94036430b84c60c2a1c1c3f7165e03845b142a3a4464bda0b0c161017202dc563416197ee02d457d405380a61e3c68f40318706058454f80310c56179c1518ce8879334cc3d983c8806305840188481998e0fe63cc8d228063058467f8a9f0706120c240803116ea0fe458980b70c4a457438a8d231a1e1cbc06f864916b900c61c18161153e120c240833919fe193c0a7845912464eac589847d08f602dc218843318f2303c066813b068e3a440188bbe8903058467f8383090a2dd48ae92d50e2a1204589448582c233fc1c1814f1aca2c4c0698625090a49fc6879003181d12160b08c4719fe0e0c0a78b13016e3594491806b08b2074c2428c0f022e348a242c3831272058454f8433235a11e41ad83c507722efc7fc920f00fe381a241c221042e2c4c0a78b7482ef03343888176890302dc6918d0f03ff037c0ff83fb1b1d0ff63df87c121ae1f1c1fe852682c31e440b0447f8ebe243a036c06d0ce10f9603687a6853712940ed416182c21e3454e41e5816e084c1f2416187f20f4c1c181e50c5619340b0829a880b0d641f087350816351214dc78d0bce339a0ffc6490e9907e63758dc083cb1064110842f070607941b5915d127202dc38a81ff0f1a07e20ffc6bf1aca248c191927f08fa03348a68ea683f311fc5b941e588320884217838322ba1c541b5845b27720a6c3ed87df0fce2054411878d16e6311422980dd03f205c40b98c9d03fe31dc09d81e507023034202843321ae0ce41a08735177907fe84e88e7067207fa1b5c78d19f90a6e05b84590c9e074c8ae89392516360c34286750dca4f5414d836a88ff343421dc64901be1d3220cc78d1621105684b8ace87f34b541c143f781ba037c61a43f389f21b146ee43958d320e521f2c0dd02421efc3e087e7106217cc2a343d38f1a33121e7c6271af50e6670187828453158c114438380a20bce3c782878f2e348a136c0dd08a601fc1a08d34845315bc686401988ce074c21b80191aae0dfc927908c842b118c470820b030603aa104d2e7001643c2071c64901c50656220815081c71c5c0719163223e15720b1c72922c90576362819481b3194406c410d8ca215f431987750ef61d2406cc409081e0814984878880db01b411482090caa08e410480d908fe355421d406d80da0f3c06c406d8412116c06c879700da1c54136810d040a1c7c4f5815d12e9043606c87971412173c06c406d84da082406c806d021a116c00c820504061e5c4938a09131a08540b1410d81b201b41138229041203648ad81390bfe19449ea92d7021a1bac37e879701b201b44ec89eb07ae25920aec0d900da085406c8641090612140ae426d841219cc33a826d045210dc02c426d81b2176c1e9422981b21e3c3cb8a1c84130f9406c404f8c66013c3ba4195a21e03c4037820682c7036431f848709060a1a0aed16301c60bca0abc6330ef21dd420587030dfa0324101919f01f105262c1874081b309b402840a58276432a036c26d02ae01b41fb8a1880db058c000826d02ae01b44fc85e1118623bc9738149260a43c42e48a050c7608d44d580d90886058c2ef89c303a21204241875d02ba3eec26085b5014a007a0b1c15704da01b44fc85c9140a23bc0b18a190c7608d411489aa82c7055c1fc406d82ae09b4477806d140a175c4618d6113560654136815711de01b450285d7070501b6136815711de01b46b089ab02c606563c88a1882c709b40ab88ef251e01b68b3826d02ae065449088c311de18d44c3845102e601b411a8a19041204dc0b1898106d210a41c0881f104e42e2104c15704da469c477406d82ae09b447789ab00da1e449738a1880db09b40ab88c3032a24844d58219130e05cc2f389c30ca223bc0e886350afa1844240848302c60fcc104806d09823eb2104c651001a143488a91fb1eda128c0be419582ae09b446185e71386194447781d10c6a15f43088399032a00140548208873319448b54383a51e230a06cc5a704da055c11480d885e7447c2ab415782ae0e62143c17b114245642d641578f1e055c143847f0876240424582f30bb62782179c64102ae072c10e90f125320e0c37580af25ce04dc2408487090a368432c865b0f9621947de886925ca273c24084870c2a1632143c5db1401055e3c7841902ae4a3c2e78a0c82af10640ab88ed094a0a1c0c78187003e15f431a81d10ca21844052922e82af10642f188ed201e1a9c0ab89c702ca105429b428791da055c32891fb25460a1c0df41958c6a0654063806d05e510662f288cb0b9e106445e443b8bca10ea245c5db123511fe2e785db13e9117e05081bf266600dc00f42098ca615f431a81d10412233478480c68877176c45d44198c6a08d41f244158ffa055c0b244038ca6268c22c90f125ce002c10543f984da0fde3c68a12845309b4116821b04522814490890111850f963cd879713610f4e3cb89fc879f1e5c49342398c6608e21dec65500110e663cb88f484db0ef41cc826d079e177c4df43cf8b920ef6958826d13760e642e989f4874f11549e24399873219a4288826d0ae50e6632589290cca18ac4ee878d13b1))) (q (q (ReplayFast.packedGroup 6 0xf5428745838dde1bcc52c455b8dde1bcc59443d58dce106a181d047204a0c0c796401b8036183a18fc31f07a915062ad8540834317040d040a5884e02921c5c4390715126e24d92c68b03086c996416181820582079c21d01e5155e10986d8888710ac49d43a989c20ea2062c44301891546225844d1665153621e80850ef1152e3cd85e50a6915263cb8c268a8b1e5c65b45358f2e29da298c79719610f561ea8c27069a2f1a1eac345067a2f9a18fc35306860d2c5e84275821639120cbc1970eca2ea2136c1bb08b9095616e8255237903061ea927f07aa46b429887f901820ce4299854b04da01dc13a888b02bd09d62a2826d8a621fe41ea854b0a6614d4290833901821524077826d02be190c06e84531a6a3bb43fc852108e20f8c13a8ee905063b9c18f8ef48a930f5421984590a9211e22a5c5630ade1e3c68a454987aa14c43fc8535134614846aa853d00fe116432981d30866030410592fb00560fd41c48e4c8a8b0f5429a8d551fe2268a245c78709161e22298c3d50a624b3a2a0c641253911fe22c81d3086611e4945847e8a7b1e5c3c78aa48a6f116c1024535a35e0f52136c26d02bd14c629891ad07a914ce3c78797189914c61ea835b0182195c2ba82fd08b60cd433a91811f9d07ae0dd81b903d514a63c787971a3907ae02581ea866b360c19a426d8c861e5c3c78aa504da3132290c7970f1e2f12020c357057e10cc02040218042349c37591c08a3b18042ff85ba8a3700f401c859e8a33019403492a28933446c24c4517811e291a24cc4990d760ad224cc2b509320ab228ac0ff1ddd143677d8fa701fe3932020c8dd00820bda267c0dd099d13ee0e3859b09fd12f61c684bc8343068472244e78ce63cda267c0df18750c6e0ea831a899703740708a3c8993452c1c644c78f1e316a1eac3d50ff2126e3cd84c687ab030432b84c90f360f542638633021a0b7c37f8705040a11942ba849a89931e6c3cb84be83f321640fc8776825b0a2c09644c78f2e1e3c66644c1984e033c5a744bf8bb632fa24dc0ef1de612fc24d8b46897f037c0708b2a897b10e486444bb8afa16e403991fa89730d4c1a1834f1725128e35d85be824f18dc09344a181f201f224dc0dd1841126634f86ce808301048d1448f894a13fa246c03d008e06fa1d0c2bf0741122e3ae848b06ee4c740be448b8ce619dc33a837722e111ae37180a90a1d10fe2ed8c22882f360c3c443f99876037c59a43d58ade15a465843d38c021f421c5c41707150e36383870100590bf62b785630ad233ca0f5c18f03d5031e32984632152082c0c980ea8183030406382eb844e0874104c797156507ae0c3801e818f0304063821d2552057e3c7879716f5031e060822d043a1e5c5a740c183a6194c97d838d087e426c1758463057e42a410580e50412031c060815f03d6011417e841b248e2912175c3d308b20e3421f847900ae194c22c820b03264eac0e9815f0a724a2c1c882ea87a724041c6822d04560e1c8d4406f80de007a1ced25323f50e361c68901144d0e366aa822704560b963cb8a2e82c3014c93f802300a60b9422d839d00621fe41fc879702c10b9684680d10d7e014c22c81d3006210dc17292831aae22cc898873f22de1dfa172c03105be18cc0a1c65707a504b60778ef2804700c4029812d25d618ec96b86a11ac242fc3ab873725ce10dc8f7889721fa07440a1845708f6008c18c813882870b943eb412d82860e340298031086e0f5489983f508aa11ec1af863b25ae4bac35092e7009a04b437e820307a61d0c07c41438062014c31d92d725d643f497381d1086e050c44b84371166116c235438d80624aa4029412d806218ec029895f08ae4b5c350805103a210dc2cd85750cfa1c3c38f922102720e340968f77077624bc9d08ddd14f50f4e1998d17153508a611483d31a3d121609d936e87ff34f433787c707fe4c7a029c05309034b84018424388c6079a120c80d083e112c15d85f10f3d01b6120824300d90a260b8828887a7159468542878e7a04cc2c34161988a2c4467e828716e5014e02881610f3a014a0b0c7971989014e3cd8cc4806300c4029833902c20f4c2428c0f068e1202242c3d302c2014c0188433090a348c1a890eb177d121619c8c47068212063ee8bbe87a712040b0c03100a60f4c0b0833906231f742424161862205821e9c053067246b41e9448786d219ba242c485170a0d345de448586a20d1c6064483890631141a68bcc89070d1419e8c0c87f30fe45c7835118890fe61a2834117790c461a5834d198905865f183531819014e02983f9198e120c6078487162602d4691816122ba1c54687856506222dd4109864901be0f22188c0530062120c6078161090e2c4c1fc8cc70622311c67680b51a9a18f43d8862b0e2603347604311a2ba1c5415d848506222dd4109891d1a1d0c466768c7922ba1c54491929102e20c4464f43f980a60fe2243d2d502c1121606980dd24c62dd2241c03102c2120c219915d127249fc8f793d51b05120e0298480850f08742b4870882c3014c1438d2080a7014c2e38160887701940d143f7807a071a0b0c16107ee014c1e9842f22ba1c543c68cfd16e634341b5c2130875073649a919c82c3014c1cb81cd07ee0764029803107a633b43d8927f0c7a1c4c06681611d8107360e685c700a5) (ReplayFast.packedGroup 6 0x18fc2c882c1098e164c113874d060518d605b80b517ad182e305861d8b9e058230bc78f0f2e31fa305c3250caa00443cd85910b1118163cb8c588b230e6400482c1098e164c2c844c78f1e2b821cccbd515ae164c62a432580221e6c02b8387098d09062b7860482bb05747f78dcc80230904008890108720e62120c01108ce4b4c008879b0caa119c39c83250a8a1e5c12043258f2e2bc2120c59317cd067e120849a8023067c32a846703a60c940608010864b119c0efc4310c1611ea0cfc79b0caa119c0e9865724c6484c9d581891bee2eb4054849b087a0c940cf822b27ae077a1ccc46703a603448468d830d7e0b0c1cc460b991e0d7a221c33d08851116222837e8c0b158c63640118022484a221c2bb08850dfe0e9846701a24234931837f2425178e70782851d69160e914867321d9137626e90088a7f001c00181a286ff0dfc36544dda04e0a0c74044a78c2e13742718e728943392c0d88f3e88433cd40d68e2e882342048ca875882eb18143058175262d101e03881c48703102c4b3433f87b60dbc20386d126721ae429f41e388560cfa00cc01924c5055e224842108de078c41b41498292055c37e87030e8603e41014241887a04720f1c13b06d20e020a4c6c302ae013c3a487210405049e3e381e303ba17bc120407d80fa1bf438184a102fa1d140a4407d8c6e104436181270e961c8403e438190420e02064c6fd0e0603220bac1750f0d0c1e1839162891709340b6447fa5f2453a185c14b02b2007a11dc57d094d064e18580510bc618d430e863b25f6248c245915d1272064c3ae85b719d61ec406380f90cd210c423e85830ae5064e32589230326457449c876108fe1e345308a8f0476295a23fc459066a1b7497d81d308fd122e0a7865b258a4bec491864b14622a948ae8939016e1d843ae85b70cd215cc2458ceb0f62031c07c843108fa160e04683f48917064c97d845903a64a2c19a92290cea1d442c1847f886611fc24545838b063b5a32dc64b125118ee32d9157009a18ea32dc61d0c96252a32cd1cd1b85132e2658a5b01be28d230ec61d0c6b013431a461d8c3a196496a863d22ad1966026861d25aa18f431d461d809a00c496a865922ae35940698aa50ed228bc0e48a970af618748ae8715151e2a0c28386452131196602680310f1a172454c463b8f1a290c1098a308c6b2a243c68a8a8bc70c2c02886350bc618ec028863506161e342f1c5e314ee2a941128387145d178e97085e28c6b18d431d878d0c6918ee3c88a768c6b0c2c02892e114f2086c5214151887a05422d0c6290b41186624e88ea87fb0ff4262430b8616014205dc6250de602ec6ba92570a3d0c2e970830a8c2f41b42708e7c87fb22d4360911b0661079631281e48617454c30a830b0c32185430b871106161e3452b86f701720ff452086350c5e10d478e8ef701be2a3a31ac0cd1d4602e405b8a248c2f185c18586198f1a2a2230bd2d50616185c2198a2f016e186452084591aca034c23d83390831186630b830b145e4ee43ed87e724fe29848b18a8e8c2f1e3418543fd829e4dea185caa515164b5451880b70616033438885831d450c2e54592d5146202dc49c845b086649fc531834507fa290c6b2892301a605c48d6847910160d6c1e287bf149e29bc40a882706150ff606e8345016e0ff440546158c2a1e443c68a768c2b2a942f1c79914f117763cb8cfc860f428c210844b060d161e3cb85868b831744011458984561e5c43745878f1e2c62298c5d105e50b063c78c6e83131954233926a802337dc16080110311100e1fd8526876b223468e422b818a08ac182c79b0a6108ae062830504560ed42c484030a790ed61158305018a089c514422b84560c1618280c50bc50c161da80c50f2e1e3c32983050bba33e21dac0c5022e1e3c8b385c10c8645943f487c7076a1e5c2c343b581820ed42f886138f2e4aec5fd41178f2e2d7a062c5e50c26179408b80c5043e14f22ccc79b15e115a63cd8cb68a6b1e6c5f344a78c664c2c086421f886e33aa046c4a7011a1b3427f40c5818a17942cc40c58bca031410f85350cae14f42c68a20818b179408b86570ca211940608569272a1e1c29e871f0e4215d406280cd1d3e1e5c41c46138f2e1e6c53b460f847e3e2206ac0cd01a915063d785408bfb2c9c37b8b7a8a83037c2a0454d8c764a6433e854c8b5b1e6c5a7454b8f2e33ba08bc54b022e16b42c6822b0a7916b606086571442455422d86510416064c4d181d3086e22cc6b7915b0f0e0dfc3ae841b10320d7a2ccc7971481162610e822b1475045e08b85e50f2e298208bc54b0182045c2d682350c7616642f885930b1116663cb8bfa86071e3c5fe41178a96166411a863b0606045c2f282e48b971e5c5824117822e164c2f28a8e8607194411c80c1060516662a580c10b320cbc0af85cb0bfa015c57e88f106bd17f60608711017215a432b80cd100e17ce37992808b970cbc0af833d0ad2116c3288db90b9516662f285988be31e5c57f45e38f2e2a222e0c797192116ee603848717c116e63cb8a568b5b1e3c3cb8d048b4b35d405d93768b371e3c3cb8c148b331e3c52c45918f1e2f722c6c63b04690ed630982350769161e2c3863b1a0916263cb8cf28b0f08d4682430584723412181c5e50bb62942134c30304d23c6c1828f1487ab)) (q (ReplayFast.packedGroup 6 0x126c02b801922da01f406080bf8cae002424d805700324bac3a2929903a20c1421e82cb065e153405f867d033e0b1c9ca87830e5901f600486570936015c00c916d00460c1403680b700fa030606780c104ad01f632b821d05960352011c79b0cae002424d8057003210f487186eb0ff245b406280cf00fa01b40aa8165015e03cc011819e819f00240a1407d888610fc011c07d04ad006633d879d0c09002622d800925a60312004c0190866002402b868119d6004200cc0db0012015c3408019077a16243384009804649fc06d82290046036c21b82d901f2015c33780b50482036c32b816f0b9e002406685751d9d002602b866f0046087406d8009029219443cb81748047187402b819f019e1fa43e3845b01b610dc07c92f70cde163401183e50ba219c207cc0570f2e2f6a06dc0570c2d035e1a2834d06a22df202bc79701ae195c02b849b070e173c029926301a601b41138161084e034438a865503a614d497b80b50fb61f8443087c50ad2158c320874d0aa60484182850506964f5c25f40d78cae015c24d80db25d64a6435080d708ca173c102805281af015c2e7805302c2459c18f8361022e1e6c3cb80d7184e037416040db80ae045c03685cf00a605848b3821d0f361e5c6428569027214d206bc11703961e6c3cb8c850a6a13042fb8c2680db1e5c2cc405786f2116c07c81d300ae423406886bf00da484c93183bf01ae10dc6b788b306fe106c7f480c1229a1dfa06bc2270b0d01b607c806d043e03e403683bd0b12195411c837900ae035c06d8161003216e411582e514ba2a1454e81e31525036e07c806d077a10dc84680d10d7e074c22d85a727aa38043b387370e7e1dfc20d870f05c222ca06bc0f900da0ef42c4865504720de402b928322ce035c0b086530bb9035e3cb867880db01b407c80d7006235542f240d7825a0de407c908d0caa116c2d3853f1c0205348ec85c50b9a4eac00285290a9602f414d406d86f203e402b8587211a034435f87150caa074c22d8533025a16b443c806d0b36030421981611c021d9c29f873f0466472420d91ad0a424e842c282dd08b901b62278369084e072497b80b505760cf43ed87e11762205440885f90ed61db42a4830d05aa034c06b80db0462099c103806d02e204a2096c0f92506459c298853c81f3057c07c812d25520baa096c0f924fe1e5c0af80f90ff2195c17e8575025903e632f815f01f208240da80f902be1e5c0f781fd04062c442e58235259e366431b87150fda15042f84209841208a62c685cf0045080e2c68022836b459c07c87970b9e008c58840f982be06d407c82f30f2e08a431982350c1506d60da815f01f2076421b86570f2e173c0ba82350c6618dc2dd80cd05fa15d411580b521d605bc76741759a1a327460681398546366207cc1b502be0de40a486570aea0bf48b3879701f2173c2ed8d1881f3116c0ba84370c66257c96b87490e8619f434580f902720eec497816f20b9052622d8175086e18dc87181490e061bf44af87570406452c18c88b284531e5c2438b6e836b057c1bc82290b9e186c32b83830f2e06d2114c45b046a4b3c3198335149a1b743bf41b5890608a44408c0c82bf18740af859b036a14f411f85870b820874321916702c616b211fc21d0c864bdc3ed87e722ca16b48b38530836b166c0af821d08b60de411f8587086a35841f290eb0e2614840da860e847f166c0af92f70fb61f9c0678533047e0ca4290423fa5ee1f7c41187e1102202d411f468386962202340c797167911ae23586108cf71e6c62c46798b922a5a335c79b0cd519c63cb8a668cdf1e5c56f453f8ba214f2246c53f091919ae3cb8cbe8bef114c2fb465394ba28ac54e8a9303c6294a102d3950e3e0812210c1ab08410cfe218833e85e3192417843098ca60c22140c56b050118fe10b881282eb103c0ba4589834a16221ffc42307fd0a0610982808c7715fc3a94613833642b400f460b8b9e2dca212c0df0aa90c6e18d816c864b0c940e3423f847e0d1c21245f786d22e1a0f1d27725e2078a097c16d03aa04ba23cc4a503b6492402543e588f20f9423d43c1a0be0b3c818433388460d2c1ff415982b2022c0e34303878201e427f40e781ca039c18140c58b120de406283330bcb179429e4333a2da01f4199454b8f1e152a2d6c797128d16968c388088b2728fc2fb8e788b2344a4756439986962e221c4c74f07121a2a0efc07302b9031606283990b4e077c29e44c7885616921ccc5d101890bce3cb8b4283bf45b419941438f2e14d208bc7970b5903160ef8ced018a0bcc8b68142818b045c0ef851119da031208bc117043a131c08b81df033e0e6406083e9105616443ed87e7019d16462f8861b0c25131e08b81df098e067a2a4c33d23bd131e10e822b0733194400480c108a6190c2cd92cf0a8e037415d833d0fdd045e0ef8011022d0c9600581c4822f045c328800902bd077e3cb879b03bd0b060778d6a83bf195c24d916d097d067e16081df19da067a181c30b038d077e160819f0b1214cc3fc845b03bd067e3cd8548802300443cd819f058246942a442c18f2e306a0cfc19f0022162432a80090a65067e008879b0cae305c0cf858880230044060860b01a2423435f92831081004630580110f360c941cc8d550caa0344931801906fe1c540698031083a) (q (ReplayFast.packedGroup 6 0x2e40ba41ad9ede06b4735422d843e2c12115ce251e2e0a0c7854229a0420a0c7fd4227813214ec73e42238446138c26b8e78844739f426d907a843f1544211846f106a20dc3f387c70b7a2dbc61f91631a0d08468ca918080bf180402f41b1836211720d9cf890d2e3f0a09cc139044608445a741b1835e06cc71b41ab835610840d881a71c7508763c68058842b209410a84df09a239e210ace7309b241a20b7c799042901661158059001205bc96285e119f1016602c821f19da01f202cc22719fa05bc10f807d25da32c410e80590b9233e210ec16f043e01f423081510439089e0b7821f00fa4bb457f8cb1044a108c1778c9108921e44682862d087a35341598b5f18620d0c113421f86f208a410f8085044a2bfa114c16f0456192c114894b15fd08a6658822b1aaa2d7c109816f04560de41148c91090e4b1467c422b82de193493a85c919f908a610f8cb125ba34141f1807d048a4ac40b7421f80fa05bc234808515fe087c5af9291192201642438cf8843f087c20f844d044f11bc41a87e71bae33ca10fc16f06960d0c5fd8c3108ca065410e41fd8846121202cccb119222bfc10f807d044a1e44682816f0c7a2d7c0fe805919f9087e658916d043b1e4468242198c9a104c15f82c3082e441a10ac79116f5082603e813f1615039e06288e10112039a103cc2b068632a2008ce510021080e149915c82eb05d45618799159505d65658175009a1e3456641b5a72e101c91c40eb83a60c5c1b880ea832715ac621417780a2013410181b506b22cd41ad8193040e171c0868ad502ee08845318d55006218f42e48c40836b0d64101804d040e064c1ad833922ba4b5438a81b515aa084c61d84cf0aca19241e44177836a05dc619420784060d6c1ac804d17a5080e3c6819281eb0f747258ea301ea3bda0c9c19322b907e6315861083270d641ad8bd10e2a193496a8ad3009a31348408c390406367c10387db183e21848b383e103f200c40c9828b0aaa0b4c615419386b20d6c96a908115a6080c0268583189a116c5e880b50c9a064a103c35918720d6c96a804d0b06313422d8bd115a602d43268d9f0fb61f9c6cc8b3303274a2c0c98ea283f331345e88ad3016a03340fc87111d8d064e1ac835b17a21dbc22d910725aa23c456990811b0602d433a87530406064c75342038442084c5308d57166507e60fc8bd10dee30c20fcc6f10dde2f220c9c35b019a18ac2a183590c9a0ce433390811dc2156422d910711e242a46c181930cea1bc43a982911df506d656a80b517a5064e6268bd115a602d4145841482fb2b143788b0082cb156c59186f116c1057e2fe8b5e82ab2b2c2f98afe829f053c1919316829f115c207847a821b053c02840d989ea00f425840d38c9a46c4331407d836a01f49708c7e80fb06d403e8b3d01a6036456f40d3836a01f459e864f24b607640698a670ede31cc3898169027a08da06cc14f0325034e06c8c7300fa2cf43c88c591aaa31dc2bd81b51aca021456f81c90c3e1da432786650c56319406880d30e2a31b4322850721161bb206cc07d167a18f40da407d82be2b7c10981b502aa31dc03e92c518e501662be862d0c960ba4086823b0c221b7c06c817d00b203a4360920680fb06d40fc8c7f0c5a055463b864b02be2b7c0b28c590846113431086610ab2080c60d834301ba11bc440883717b61f1c3fc807c840706d40aa8c770c9607e463f862d02be2b7c0b28c590cc21564310846518da065406f868317b507e60b281938f2231620aac16518b2057c56f81b50c9a05543f487c709263194451815f15be1fa43e3849318ca1fac3d687ed0f5e06d4326857118da317c06f81930e2a0074629817b06f505560b2815518b1064e3f687af084a31b20a4c0dd08a6052491a8548801300240c941f3801232220f1c00916d907460048ca6836b002463d419f801229f20bac009159105c60048af482df00246804165801231ec8ae8715009a31fc49c864d02be2b7c0b28bdb235a49fc19c8c1b01ba0cec0048c7b009a31fc63280b708310596636800902be2b7c31381490fc221643ed88610fce31ec32680df1b32370c6298c650eca18ac63b86670aaa15c462f4161885607ca0afc00925aa31ea0aac58118d9052610992ba8287016c24d413995e20864559412d8f221e6458c4129857e1a9486d412184260214579411d8c960b4a08bc117156e02e455d4117816a4cfa07cc465220d03ce7cd82751d3900be204802e81ab03547338f2101fa1432070d16707e1036e2978f5481ab04540818e2a819f4bb402840c58c9e0852060c88d0de21bbc5fa40bf8f1a2d3a042d2d500a300240284025857e10e431c802505e901f62498c6480db0d2c1a98b2680af16ac2a74023857e0d5c21988dd05f6132200cc3f901c203745b4401187ea11f2004c0bf00fa1e74011800900ae195c24d8019022e01b4116843d0022034408e861b084615a438f8721060a149c04280b703f21f8203ec07d017f008c004865709360e1c08b407d8046002402b86570936006408b806d087a45b400880d1023a089c38f8721060a02143bb86eb00fa0f5c060407d80121512011c009004615bc2b185688047195c004849b00ae00648b68023060a01f43ce866b018a01b405f85350b8a0582062c44d0f3a002421185570ad101f600480230cae) (ReplayFast.packedGroup 6 0x87465941fb823e32dc5ce8cb906a210bc0c941cb80a20214174833300a6015c32682d325c201dc0e5834f06a6016408f8bb28397108c226846f106a20dc3f387c70b02124c02c879519e9015e970864700ee015c22686c7069e095c06f829d1a69015e32682d325c22ae45748af315e21da4311835115d615ac32381cb01be141c8c587bf0fce21843e5805703f50cce028832f83760caa08fc0b701be157c08f87bf0f821f9c3e3832d8806375a195c64b0cd21994276933485d30214174832b00a20cb410d92e102421e34578432d95522acc3ca92e115690c6618c8aa686570ba4028822504260cac9708b508657089410980be865313b433442f384260bca191caed04362aba18cc21b15710c363148982860b19a402842fd87a649ea15bc603056d0bee10d8213047a0d4455c42618c96098495142f5968e089455642f3844a2d22178d037051240fa177c2ef03e60d145c642ef83e62e8a175c1bb00a2193c10584630bd24952174c1bb2425008e27080228107020c01142e78ace008a172c56100450b8e2ef802285b315b401142d589be008a168c4e300450b2e2ea8022858f174c01142bb89b6008a15cc4d900450a8e26b802285231354011428989a6008a143c4d1004505ce894817281cf0fac0734275844a0cca121c3e70485098e2d9828681b31a7406c415182a2014212ac2e704a90986314864b065615f43b186c50b3e44ac00182748493014c96b8030847b2bc41098b4e846f0ac417c82370472045c2ce423786a2404a11ac5170fc508c615f843308ae106a111c3d50c210856325823482cb1c4411c811707ba3a8a040c0810045057e0b2815e840f18d415d415b9d86056c1d18e8c83e70d3c1a88341184d07860e381a100110746124819f80461b3c2628592833b06fc15c418d894e140c011417b8c5a0142064d299019105ce2cb8ead065905c625b802282c31b4c8bc415b820203ec70541578a02088c011414f89fa085401141278b26008a037c0a900dd013e2f380238046013c655804f00464b840e840c9a20205a2011c08502e2055c01180c9004602140b882210046049c0ad40c98442067a011c0510046193c19d8051004608bc22c82a302ae02140b88009029e334c3128d751af62fc463093910191053e151878d010a05c49dc8cd0828b0e5c02841278c9e055c057c33b0011008e028804d02e6053c16382a300a202140b88127084e0f3c6bd81e1027617bc3128ce303ba334c057816117e210cc0bd8c2d08ae0d5c15f88dd1a4e0bd411e82e306ce0df440f814503e6081c011864b225208c20bdc173054602140b88127079e35ec0f08ce30bd617b4163805101ba151c2eb87ed19d21ebc8f6855919de354c66e4127829e049a0b9c15700a20134148414f80a201340bd82c7010a05c4151819d218204dc2188051029e07cc1b783db031a24e20a7c19d02ae0a24228808502e20a8c0ce90c1026e10c40288d4702e624e46cf8beb059645943f58829075e0ec41b38261031a0f9c5d28263046e0e840a788be8597192466a419d82ae0b2c540417b874e014449c915d0d7e01340f982c702ae4b148988031033a05ec7af42c794720b0602680508547014402682a283cb0d140f242a385820a8c3ed87e705aa1e345ac87db0fce0a8c16382c105aa1e340f382d119b50b565ad8cdd0c92459431f81f322ce33a2168c7db0fce00c431f82a2858f0a8c16382cb8bc2338a163c2c70f1a3382163c5e105450b06028839725350a8e0ab829195020a263c68a7e84870d6c1258876840f055c54085d719d1079e9628050839302dc398415799da055c6aa815b00a2196c96287131f6e3f4c1f686d682af0144958804d00621724670878d19c5049e62f878d18c103265d586d7013601fc72440618afa1d6a027c799010a4b8c0b88061009e0b0423487f902ae112c1038bef019220dc6a140c980c21fe45f787c70582049c69e807d22da3382030c0c900c205c40288b5908ce079c97140c985460162030c1c903e6013c02c80610192124c3f087c5016e0b041a183cb052101860288061009e0b04234820718560b445f741c988460b042248157068611bc41b87c7092601620abc04f185503263c88c2c809f0b1c027844d0582350c41a87e70b024bca027c46500a2193416382cb05821e243c386bf0e3e2cdc86c87990f2233bc121815102e2317c1ff828919c229fc0ab804f039207cc37584010192131c02c42c7858e014423281950f324b8a163c79917dd0b0e15f863906e612f2160c085044a05c2144d29103e60a2490941e58ad607920e4d0d903910aee05c8ad8857306ac00442b78c121992151c2a3010a05c2151c799089a108c2ab8cda852333743ca8cda82e305c41488af92556013457342938b523f2a148c78d15ed07ce1488c8103e60a4c0268c8c8537141c17842938f1a322a148c799191501c6038827b07861cb49184275a1621a9c02e858f0a1212ba133c3930e8e0e2212bcb050f2a2c1a122c791196d07f6909806b24c5072605a81fc815702ac20d40a5955602920a2c4510396051415c83aa824f072420f80b5024d090615586d6847f0adc95e82ac84771e3455f4239847208ec4028bae84771bc43778b80847301645c486f7178908de2f08c28841301f409d8208846b3ff433242318f0a0efc95140b9816e))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc038824f0542258427f81d103f215ca038c4670c9e16140ca929110f20ac417c8699072a21441698dcd27aa1c2a037c64f03a60b6c0c592f50bd22eb4204841300e20fac037816d037e117c8c6406f8c5215f4951806f0c2101c616d841325ea062c3278c7126d6071400f80c7011e02a486781fb061204ba02ac4b905dd002e003833900161f74022c0d7008a2f441a38b92808b0cf41a08b888017116419c809e800f014419c846305b6011415f8173018a001c126808904fe2384072864f04160834038808d01ce030c0ca8111021602f43898fcb1d4e015400580431e8206cc1d48fc2817b18a405e84a50b3e18ec0ed41118002476472640c3800e01c4073833908c60b6c02282bf02e60314046864f05a608cc126808911c20394105929103a60454138819501f24f548ec850f0e16046417c86290016010c73a8e391d0a162c236872f197d01c619c846305b6011415f8173018a001c12680890c9e082c948827101f238048738767047e0ac439e87370372075c2d0819f0ae609642fd4045800e0ce43ee80c5000e021419c804504a24b8422240459a762382012c025069e0d441a38be6804b00941a6835316fd00961cc8ba2800f118c16d92910c9e001c9c98e0101f1001e022846305b6009447080e5018a001c0cd820d02ba014c24785c905290096106846305b60114061815d00a61b5c012815902220d341a58ba2804b1b5c106846305b60114948815d11c203940628339057e4cec038802505864dfc0218573029d01c636b80c307e20a7402383f6808b01c493f804480e30ce423180c5000e2384072864f04160b6c948808503c20b4c0cd927f019a09dc09180710b2210348d54123a1be4874278804b037211f2038c0cd22121c4427f8495059a01c409182371711078623182db06724424163803082231b5c0888b8282b30d441a38c01022305c47e44045872e0112051c3251c29011652a8339008a0c440294045818a02140668339008a0bec0884045818a0214066800711c2039410684630c9e043c08a83390ae6066c02280c321be24a43888e1104720d442e483b5017a11e2022c115021e021406688e101ca031400385730336028c02281e10542383a051c115021e021406688e101ca031400385730336193c231820b0672028c0dc804b09e2383a051c8e101ca0314003819b055a028c06840c38186021417540c3810a0bbc08d810f02060ce4151805108c608344708a5501ca193c062820b00a60ca41818ba315e232dc1a3864517ce0afc012843904a64dfc02180c305ee016437586250a0e370442b886102b2154a181ca5500a6193c231820b018a2384072820d0236043c0818339069a0d445ce8ab916fe191415f80250872094c9bf804301860bdc5cd86eb0c4a147c283885710c215740acc54f0e2a05c4874830302b10ca617782a314aa014c0289291018a2384072820d07e2172414a80bd038e0bee04582c685d70d4c1a78225157d0a8e17d82a306a60b161128ab285470bec11e835116350a5614a8353069e2eda14accbf06a22e7a02fd1ed00be192c1d9838e8303060414a82ab05460bac73442a385461ae41628e5f0512479472e42c58d720aec01191e520690a8e1518e61057640f2151c2a305a2397a14ac2950172026a14ac29523e61ae416282eb8576410a162c29523e61ae47344295a0820aec73341818d76060491b91f30352399c011903883031aec15581810d9e1a6c73341818046060481c903b0d36439a149c57100a103b69748050818f02848ce80c701d9098e32593d684bf19cc0d4425d811e02e2035c0ef01da01ac49142318f3201620f1cf710b52416a0ebc295052e055a09ac655026901361948b6f03c601343c68b7083ab499c2d0805d8d7e01720dec43323dd04d690980d1211a498c131846a817306ec028805707c606f47c081cb03aa04d48ae89390cd2075c35f920b10fe15c4898873f2102016411880b9019a3b5209ac25f00a2015c0e581d501160fa41f181bb037a0a4c130845b22ba013449c81d70062482c700887f026a1cfc840825d033608c4162841b08e60d243c685c918110a4e0de805100ae3e04149804d0f1a2b02149c1bb00a2015c4918293009a1e3458f429380a2015c1f181bb22ba013449c866903ae1afc1d680312262084c149425f80ae0fa4028807d037a3e0412f826105d62b6a08fc213023d0bae0e582eb00a1097e0e5805707d206ec028892307c601dc130825f05d70cbc2e4848085d324e40284261a562014212fcb951672313c1a8821327ba31a20ebd15d0cd24ab41d686010af1072e12f805080af01440dd81cb00ae4954175931a80af072c19a805705d201440dd81bd1b4e3cf40eb8261058e2dcc3cc8b4a83af075c194cb490f322dba0ebc58b1fa6279c7df41cb80a206ec19582e900a206ec02981cb065227920e5c1cb05d201440dd833b1c020d9a0eac1d703aa066a1b3c64d25c2014c92d910505250cee02982e900a206ec1ef836124b61994316833a86c31934028433b8e260a4a19ac2e900a206ec36b84ef09ee017c2bc805313ca4004149c2931ebd015e028866900a2193402b833380a20cec2b9429d9f920a247df4257a4f607ee30083d324a615e20e5c4ed09d213bc1f9405780a2193416992e10666014c174808500ee015c0e581fb043b) (ReplayFast.packedGroup 6 0x6b42be81b7054d01460ad8050816702cc02840f981f20142156d10300a100a6014805083ab0754028405f80be014212bc25700a10aae17e8050854f0c3402842a3a4ce0142131c26300a10a86956805080d701ac028411d823a014214cc5a100a10a5e15b8050851b0a340284215842a0142117c22f00a10a5632d80508433086402840d381a60142148d25b00a10a3e93d80508407080c0284195832a0142074c0e900a10a1e494805084f30acc0284277a3d6014202dc05b00a109c623a805084d31e1402841ed83da0142132ca6500a109663b1805084a73e04028425192460142127c97f00a109364b080508497359402842478c7a014211fc7cf00a108f6908805084774b840284237a18e014211ad1ed00a108ce8f38050845b46c40284223a2ba014210fc64b00a1083631480508417193c02842058cca01420fdc62b00a107e64478050835f06bc25041e1844204620efc23b1581076e7a881a71ee5075e7ae85a91f59049e27f812683a3119410241cf89ce49ca033c0671125070e244831307b105e60db8178836749fc07741ad8ca24a8a0cfc78d1981066e73182d12089036682c80d920a1062636b800d21cd06066fa82d11a7d05761cd877082b73e0c49c836282b3119c0a840ff88a236c2065c081042e09e2055c0ab0445031621883e72722092c1cf860d004d02ce04480c481331adc038c6d7001a1b3a01ac1190426057a013c35b250d0036059869d0d361b34028800d0532446c038400d84fe1b340ac802701661a6434f80990d3a19d4339864d01fe405c01a82a90352032c3f9887d001a46546e9878901de0574134831f1ae640f201ac64d0d321a6c936869f02b202cc04c80270d3a1b34339869104fe00d40ad871b22561eec29581ad0cc2185431781c302820de41cf82470f121fcc8ca887d0019056e05981590d3a1b340c440cb84fe414c1e085c2801b0c0413f8d7320ae06a41d2912b0932003400183550faa032c0ad415d88124a1208ac04f099503fe013915d04ca4652059c6cd0aee0cca013c6990556060401380b301fe040c72540b385561a7c34d819f1caa0604397802703360a5c155869b0d2209fc52f82cf0fe61fdc43e888301661be43368d771cb1009e0ae80270b2a0604155869b0366045471541b382ba009c2ca82ab1c2e067e366802303370aac34e869b1cea0574013859503021a7408a8514804f066c155869d0d3639d483586990d3a06040cd8027022a3f02013c19b03021a7c34e8027022a3dfa013c69b0d3a06040cd819f04fe009c36a87f310fa35cc2fa8301232a41e20cfc297203d066e366802305561a6c73d86cd051102ce36680b302bb1a7c0ac82ab0d3a00d404c8181052e1a6434d86cd04fe05740c4906f1ce2407436a87f310fa17d483890b301fe3c9a0c4c1891ce20aec833418980460a2473b4181854e1b340c0417d8b6a4a320aec0231cfd03e607480f92329053e0a78d1c82b31b3416c80510d32156434e86cd05ce1f5402c4155825a2bc20a7c791197d048e0918cf50de6300a09cc139029e04e41168cb6829f087c0ba8ab3060e2b4a097cf671c7a0a0c7b4407180e241f473f829120e500a6147864b0b4600a42bc41238de21bbc5f9411b80b2345437b8c00815702ac30840e781ce41d201ac0990c6200d4738407180e241ac15c8e7480e30b54038411982aa05d4379817c82232c3409d810b98ea04f457040e7851241fa06ac0d50a1903963428a45263902be028864d015d035e2048db6818f149c92b81c880ab009417c816b00a9030e79582891e51027e19c809f022a040c087808d0186035c07280e7018e03ce05c803722e9039e0798e0481cb035c046809f021e040c08a80e51c0a02e474640e580a2027c08a81030236021406b83390216039206bc0c32666023404f810f022a0ce400380ef233a115c86f910901e6383c6818e128187001c028808501860ce40779187093a115c86f92b102d9030e0618085011a027c08d810f02060454028833901ae039c085c08d067203ce05c847c81cf3814072ce230ae246b406640d78206045496f80c78dae3892061c0850672003c0018261258605b205ececd05123b2a054c20120c5027e19c87dd013e0ce48d68044813f0ce404f847c8147461c0b6409f867246b402892b1013e0fb405c833908ae442486f8713000e0ce4726850d02164ccc8ce8ea6813f0fb405c80850672115c88490df04c21c4c726850d0216073c753408d86721f7203ac23d04360b12038ce7b050e39fa021c0430a5e468a037c2f30645002e17a821b04262baa003c0512522193c042800703a60ce4005831f00aa01bc2339263242621e40c185e9251606246fb90cf015201c40dc816d036e18a415a861100ea15fc3b380f3022a043c0514071800e002c18f80510672021402a806f08ce0654931864f03a64a2c0c48df7219e02a404686290c2215fc04f858500e20a8435480bd022a043c70940bd9c92042c753409f800e002c19c8051010a0c7c02a806f00a6423c163408d800e0144327800b06720c7c02a846725164a4443c808d211e027c157839505f1027e003800b00aa014419c831f010a01bc046908f038e062432784672516433c90981df032a0f1c11a829d021e1c4c764408da4c6193c2338df701520214037921303be4a2c0c181d30b0a)) (q (ReplayFast.packedGroup 6 0x41840af800d1f61009e002808908f900160028027006a01bc03c8361050e0234042822305d20a848d6847d238a38040fd8d5b019a0fb4116800304f6027c80982c2811b00d49614079806a333a037c005004e049c01a847d07c6116c8d58203081a05ca01ac035039501ae0fd82a0808f09845234035804e00d40ab8293024e011c13083e925a63ccc27d839e808f0a34023928304a2092c22c8247030600fc03587b10bd101ae013803502ae0a4c0938085096605b433b81c7113e2922023c297004e00d40ab8293024e021403583e3037a47bc0e381c5019a356c2068047030a184c05680ef06b20c7416b81171d8901ae0138035024e00141748e01054212341164035810a0c140f684e5006a01ac0c682e907d20014888836105220502035c47108e60f8c1f4828d000a009c0dc807301e2443c33f889f083600fc12581a302660aba01fc0a7062e01aa01ac0050b2e009c0e381c5025601cc078910f006a068c1178247015100d622a83d1081647ba013c2e9000a009c6678e010fba48ea013c02725ba4a0c1828189052600d40d7835b007e05da021c123023500fe3888085019a03bc1b0822319da0a442088042806b0f8c0e283cd038e4b74941808506b21b2419f80e7039e07c404680cd0171009e0028e0104060d6491d40058066098401a802707d20fb40028da3010a00fc2398471051a0ad40ce8201018a0efc995835e807f00d4037802707d20fb4002811d026e11fc14a8d55007e03540d991a30472028a01fc03500de009c1f483ed07c600fc0028da3012100fe35e8079247205040df4005806a009c1f683e9000a00fc90e80c5823a021418282b5019a13c40f5409188fe024201fc035004e0fb41004027806a0c1427580270d720852013c085004e00d403781c5038e061c676816c804f00d401386d10d3e01bc0e28191036a0a5408e81cf01ce071c6aa8153007e080404680b9903a028e08b8ed6811b08e408c815f04262272013c03500de07140c38191031e071c08e8295004e1c4404280c50d920d6c0b693711299009e01a806f038a061c0e3811d052a02340428433018a122c013408d811a1804147408d860a00d403781c5030e071c08e821f011a033401f8525019e07a2046c295006a0c1427581f90bb208f401a806f023a0a546aa822308fa4d440bb804381ea04640af821301ba3bea01ac08500860984044847d0086000425a8095014600d4021803301120c54021808d06bd028e04a837509e60c12044c3ed0171010e14a808907d2079c3898305010a028c7e98e81021203f476a80431e61028e11481bf01120a5409383e3012a0fb41f481e7252a168c6aa8085014611cc238828d05564b2c20d817f02ca0b8416e80e50d5a14da0b2c0cd247a13740b240a38452022404281bf052a0fa40f392951aaa028c06a42298112049c1f48295037216dc15c87132111022667681e7052a02220cec305042a4194155418d833a09740e04105831a04140ab415d8c4e0572112c39102d106b6081829c820308a473c40fb844e03ec115403d838e00f48ba4093857206b4049812681f703ec0808e0e8147127405142118c4e189467a42058abe0afa09fc2451a2904462ac83048217042c1bc813f0221007e284850b005a130c00f40e79a06453c1f480e6840349fc0d7c211044504de93984e725f2093a074c137035d026604c818901d105f60fd852302f906a61688e82832706a40c990488353064c39590848333446c0d482b083271c94397904a8317398c15d903e82f3087c106913880e31aec038415b82f61dea034c06920b1008e81b80231cc5036618c822501b1041608282350641041603d84ab06ea12b4339810502ad039e85b820081b3084c58d40b3956a2d445b0842306a608940c9408d860a087c12e808f09e60364143845700de4b4c044c71320c501be27b830480d30a2482a403380d20c12000c21f01660004019808f011212bc256825f02b50036109811880030004019806f001a0a94046400d80de0004019808f0112021404a815b006a00340c58256806b023c14e821f050e35541ad8711006a039a04ac21f016501be0008033011e01bc9298094816707ec1024095811a06ec155408d843e02340478287054d0236047821f0afa0a8c0db839c80df01bc2be82a3036e06b2037c033011a0a7c037818b012901be10f806e811b00cc047808d0376095a046c0010066023c17880b30b7e062c046800c816700cc000916704fa02cc04ac47d001b0004019808f012a0a72000c033011e003436786bb031209a415b818b0552000404a808d2085025604282b280d30a3c032c1fb0ae500ce03280330609019610f806500d201be0cc8601040900ce01980d901720254045803700724dac0e0806f1e960bfc7a6406f80de16dc36b905880df01bc82882ff20a901be03782ff042901be11b90591f6240142c5822300dd025605c809509da13dc82c40d9843e083411a857d0a32146c1518179012900ce10f80d9046a146401940d983ee124405c80d883ef00f403481f6858b3d441448f52824304845a842c38472045c75f42bf8aca01620e4c1c910ae217c3f387e50659018610f8060817f02fc5a842b98afa0a8a15bc0710312128a030c20d00c10ad6182828f09d61472159c2e300dd0abe15192f921110a9e05481a882b7) (ReplayFast.packedGroup 6 0x53c3cc819e803302141608b06800f001c002801f000e014417482230d7e1c5422d801900ce02d4034821303b20124066821100861c440a481471d8e3b4c1398ed71876099c2164069800e001403480af0bc2341a034c051000e00143c68d090bc22a42033cc010f1a300a028c2c1000f08ec0034019803208ec2348006803301ac0338009042607640fa806900ca001c028878d04461c540108c3b00320a041a286471a6e00c48b38c968043086411182e908b610cc0104051800e10cc035806500ce002410981d903ea34543e187db08b60ba411182190fce01c4010c6c906ae04a401081cd126a20ec1d091d700a101c60fa8c39051636ec07f803122ce3252034c069058232da034c0370dd6110403582c104f201a4656406780d600140338039196e001c0ca803708ca1bac034c1e51841019e0028213089a108c03384930f8e20dc003879908de06541a184651871019e0358230800f04fc3c6800680c70d84055405f86c24eaa02bc361261101561b0878880a31cfc1b6402b86c207f4128824b03a6456c22d8005086223c47288ceb168a00ac1af91c300a21d7a000c093000101261b08232808f11a409c40458426072201ec17b019100ee0bd82de80730014013403782f61e92008c005002100d623180ea805f098400ec5e106f200bc0858713000a05a467d8d1d161a1894110801d177202947a783e119350076110807f003900be1bc8713000a05a42f0802f0442189c09d80350182019405b86ef1d2a00dc05282bd193100de5db898906b900d6110842902b900be2f0878d161500b63888e9103c23a4a013c23b00cd0096278807a804715cc082401b8846006a00bc053002b001405740078f3232e2000c0170672049c011800100a600c400280af086e026c39a8161058a069c7ba828903b5000614e82cb000202bc00b92830206043c01280c3014202f2000c2cb024e005c0578001000e10ec00a8025824e040c85280c2800f005c1658007015d008e0938017007202c403181ad0185005e178812700d2015c90a400b82de02fa001c1ed226a07ec14780170006049c0ab852d0526002c0fd80af0596092200dc42f1999005e005827f001a0a4c04d400b83da002c0238003001609fc36b81270076015c01c917480170c14005827f05261b5a005c0030016005c0ab852f024d005e005800304fe00dc01c80f3052613e424f80d2801707b4001800b0072015c13f803d00d1002e13f800502ae0a4c093852d002e002c1b1831d0106383c71280f71c91005e093800504fe01540c5400b82ae0a4c093852d000a09fc16b81010576394c48a818b06ca02146c884390882005c005928307e1005e13f800505ae0384018400b85ae00140b885a9001609b4097400f841202ba001c1ed03f6000c147922c8007088c00180710036005c012911b04fe0cdc1ec8ddf00460d943fc81d1028603e4232916704aa003c802402584fe0cdc012401784fe006c19b80710006005c012d28d245a1cb40114017806a09fc00b401b80e2025400d402384fe0d8c0f980228037446c926801a803f013c057400384fe48dc00180952459000e13f81f72236000c04a801ba51a009a001c01b0a46000c13f824d0d56012412d83ef005a1b1400f821f04c612ec912401f8a5a07ec124801f000a0b2c057401f84fe1cb41b1401b800609fc00d801f0d561f34138401f84fe07dc88d81fb003e09dc946401f8352089a00dc27f03ee446c5b586eb012e16bc02f88b501f5000e13f81f72236000c29685af0d46006c024825b071a1b140cd81a900e9006e88d827f03ee404c11381130bc5000e13f81f72236000c00d80831cfa007c80989151ca5007e88d827f03ee0f640248a470f72027412c928d0351006e00d827f03ee446c1ec81fb10ea007c126804904b61ee404e816b005e0a6412c8607116a47e41248845041e0b2c0df84ca803f006c43a852304fe07dc88d81fb12160be400f83fd0662087c9eb8611096216c4511849c803f404c13f80448037446c13f81f70ce61aac89583a52026006c039833103e6001412881148007446c13f81f72166211400184a90d56242c809801f020e089a00fc0db02fa0be4174802480074014001800f245a087c13f81f70962007c9eb818110ea349a03ad023050a39f2037c00514d2178463a406580ca019e02c87990439019602c800500120a84106878d0bc233ea02bc1bb000100e60db8000806b001404a82c700a5009e74190290506402a00ec3510ad602dc09286e080030074000820b144500060028001010a01dc18281cb052613b412e802700ea08ec01a8121010a00143c68074806b086c3ca80b2804f00140eb8052803b00149098085003a01d401380d9054207ec0bd860306c6015c0008053060a070401c803500ca021c27684f701de078c0c98f5703861c44244814b061614e432e80ac806b00140138057038200e4182808505420834000803500a50076150820d000a009c02b800100a6021418281c10072007401ac067075a078c35f8d8321021e04372876707020edc18d401d8002009c1508305000a015c106817b0bfe014c03284ed03c6001402b801d061e3eda013c2a1060a023c032400180020a3c25a851c801b07ec11f4005860a009c002808501120b041508b45092e07ec21985730e22023c045835f029a))) (q (q (ReplayFast.packedGroup 5 0x4d2002c29301d9000e11d80030f32013c0098049000200345a8800f000a004c0cb8c87044232cc0038625014a316a009c00d0bc23302007c053001a17241308cc0801b1e34001400783a615f4030817903a6119c21c820d00c6034484687d900ae0e2c0ea4005800a001c024804e800f001c001878d17d2088403280bb1971001e3cc800380060984002c5e1003d000e00182610bc2000401d804c8007098400185e1197d000e000826103b2000c0ac815100da1194023400384c2000c05a85e1180d000e0d281d904c2003c03e82210006016421181dd0fbe1f1c4118837009e047402985c9180e2d546a140038006108c0ec8511016e033406386eb055a00f40078e90800700045b38c011a0e056413a807c8003005c00281f5001a0a4c02c80130e2a000402d80ee800300040038005002e00341498059008a1bac05b8003034a084c0ec80df003209847448167019a3b6c01b813d003d006600b800d000a0a4c02c8019002500360008213000e037c00681111de5003600681f5000e0014000821303b2081402c81cd016e3a7a00bc0050002001c0018081023e005a00cc71504450016002801b00ca07ec00c401b800a006c1608026803705ec00cc0010426000c0d281f5047e0a4c04080190c3202647244019800602040008213000e037c7768ef50482385a00bc06b00b1000e00b8003015e00540f68001000e00e402280130dd61c5400c8557083a056c00d4019888e015200bc033058e005a009c0010426001c06f864906d61bb41fd82ed10cd000e0578005007207b400140058002084c00380b7008a1c9439781fe800702bc0008007013201ac01c802300ee047a000c0850032001400381f50026455c000820500b2088c001871505362b4a001c0130002016400c800701be19240fa82c104462c64010871502ea196437640018032001405782c105d200040ef80030eba00be2eb803080030064111871503ea00140099157015e001c06f8649000200bc569916308a61fb440d854902ea090c15e807d02c607ba017c01903ea00140099157015e001c32483590a2601f40b181ef22ce101439a826f0b4a035a000c01904460ba435f82c10e6e00bc38f83590a26017435484cd0e2601240cc8000805f006411182e908b60b040028013015e001c3248ad3232a44148ec804908620f9c17280cb067211da009c01904461e3400385650032001406f86490e2a019c0048217058200bc0328ae101c6157456a88670a261f2400981de80cf1e3400c8005058228c40f6804e8033021411d8050800f001c0428b050f321e3400c8aea80a30554096826a808701bc3c6807c803f) (ReplayFast.packedGroup 3 0xf9c193835f006a012c01281b1022e08e4074802c802746dc001400d84c2003411792fb005d0036000800c802300440d2808504c205a2008c08504c2000c21881a5101e004400991c9074e4452009c1a5101e000c21883db222a074c1258459236e00fc11240118002000c128800c800f0004003800f84c200362f0804c8017000c1178713021a1c4416482071dad001e001822f021a0514150820d003a001c4788042800f000c174845904a2092c0d28ff10f6211f41e280108007098400140058002002a001c001000a002c132800500060142002c001000600140428aa90f322aca002c1d3000e0014027400782f6)) (q (ReplayFast.packedGroup 2 0x2a003c00308b2092c0e9823b000e00440d5800d002600fc20d8131002e491c0158376802f004c001845900be092c0e98007002206840068253034a005c1ad804107ea0e148d94017800e00440d0800d00260a8430081ab0006116402f81a5060a074c125803f08360ee4014823b04a6098400e80cd0016) (q (ReplayFast.packedGroup 1 0x2001c005000608ec02982470b92007a000c06b00020022002c23b000a000e00a80018002003c0a28003047600441298261003a001c2188433019a) (ReplayFast.packedGroup 0 0x180051202)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30258 : (runProg 6 (evenMask 217) (s30258,get4 s30258 0) p30258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h44 h60 h64 h72 h80 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u64 (R u60 (R u44 Z3058 44) 60) 64)
  have u58 := (R u64 (R u60 (R u44 Z3064 44) 60) 64)
  have u52 := (R u64 (R u60 (R u44 Z3069 44) 60) 64)
  have u28 := (R u64 (R u60 (R u44 Z3071 44) 60) 64)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30258 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3506,Z7542,(R u1 Z18 1)⟩,⟨Z750,Z4667,Z750,Z750⟩,⟨(R u29 Z1474 29),(R (R Z5484 u103 103) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R Z6678 u58 58),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u8 Z159 8),Z3773,(R Z7789 u59 59),(R u8 Z159 8)⟩,⟨Z990,Z5019,Z990,Z990⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5653,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z6871 u52 52) u58 58),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4192,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1148,Z5163,Z1148,Z1148⟩,⟨(R Z1869 u108 108),(R Z5807 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2770,Z7083,Z2770,Z2770⟩⟩,⟨⟨Z537,Z4451,Z537,Z537⟩,⟨(R (R Z1330 u28 28) u58 58),Z5318,(R (R Z1330 u28 28) u58 58),(R (R Z1330 u28 28) u58 58)⟩,⟨(R u109 Z2116 109),(R Z6210 u52 52),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z3255 127),(R Z7402 u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R Z7599 u52 52),Z35⟩,⟨(R u8 Z788 8),Z4904,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u29 Z1502 29),(R Z5534 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),Z6738,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1030,(R Z5047 u120 120),Z1030,Z1030⟩,⟨Z1751,(R Z5698 u120 120),Z1751,Z1751⟩,⟨(R u113 Z2553 113),(R (R Z6940 u52 52) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z377 8),Z4235,(R u8 Z377 8),(R u8 Z377 8)⟩,⟨Z1182,Z5208,Z1182,Z1182⟩,⟨Z1950,Z5855,Z1950,Z1950⟩,⟨(R u127 Z2831 127),(R Z7115 u58 58),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z563,(R Z4523 u103 103),Z563,Z563⟩,⟨Z1356,Z5368,Z1356,Z1356⟩,⟨(R Z2185 u108 108),(R Z6311 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3318,(R Z7426 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R Z7657 u58 58),(R u65 Z67 65)⟩,⟨Z900,(R Z4933 u120 120),Z900,Z900⟩,⟨(R u93 Z1535 93),Z5570,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2384 45),(R Z6780 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z290,Z4101,Z290,Z290⟩,⟨(R u93 Z1076 93),Z5086,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,Z5736,Z1800,Z1800⟩,⟨(R u113 Z2613 113),(R Z6979 u58 58),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z476,Z4276,Z476,Z476⟩,⟨(R u8 Z1207 8),Z5253,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1974,Z6010,Z1974,Z1974⟩,⟨(R Z2942 u125 125),(R (R Z7199 u58 58) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4568,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1394,(R Z5408 u120 120),Z1394,Z1394⟩,⟨(R Z2240 u108 108),Z6414,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3393,(R Z7448 u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R (R Z7718 u28 28) u52 52),(R u1 Z104 1)⟩,⟨Z936,(R Z4975 u120 120),Z936,Z936⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5615,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6821,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u8 Z310 8),Z4156,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1125,Z5125,Z1125,Z1125⟩,⟨(R u44 Z1833 44),(R Z5770 u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2714 113),Z7054,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z503,Z4352,Z503,Z503⟩,⟨(R (R Z1251 u72 72) u120 120),Z5283,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u8 Z2037 8),Z6106,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u127 Z3042 127),(R (R Z7305 u59 59) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z694,(R Z4623 u103 103),Z694,Z694⟩,⟨Z1444,(R Z5450 u120 120),Z1444,Z1444⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z6514 u28 28),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3455,(R Z7490 u28 28),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R (R Z7554 u52 52) u58 58),(R u65 Z22 65)⟩,⟨(R Z772 u80 80),(R Z4679 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1484 93),Z5492,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6719,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z181,Z3824,(R (R (R Z7840 u52 52) u58 58) u59 59),Z181⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z5025 u120 120),(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5667,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6886 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z364 8),Z4211,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1167,Z5173,Z1167,Z1167⟩,⟨(R u109 Z1905 109),(R Z5821 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,Z7087,Z2780,Z2780⟩⟩,⟨⟨Z544,Z4496,Z544,Z544⟩,⟨Z1337,(R Z5323 u120 120),Z1337,Z1337⟩,⟨Z2136,Z6258,Z2136,Z2136⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7408 u58 58) u80 80),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R (R Z7621 u52 52) u59 59),(R u1 Z39 1)⟩,⟨(R u8 Z794 8),Z4912,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u29 Z1507 29),Z5544,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),Z6744,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z233 65),Z4056,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1034,Z5062,Z1034,Z1034⟩,⟨Z1755,(R Z5713 u120 120),Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R (R Z6944 u59 59) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z429,(R Z4240 u120 120),Z429,Z429⟩,⟨Z1190,Z5220,Z1190,Z1190⟩,⟨Z1957,Z5958,Z1957,Z1957⟩,⟨(R u64 Z2848 64),(R Z7131 u52 52),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z570,Z4534,Z570,Z570⟩,⟨Z1374,Z5377,Z1374,Z1374⟩,⟨(R u44 Z2198 44),(R Z6330 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3326,(R (R Z7432 u59 59) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R Z7673 u52 52),(R u65 Z71 65)⟩,⟨Z908,Z4945,Z908,Z908⟩,⟨(R u29 Z1554 29),(R Z5577 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),(R (R Z6787 u52 52) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4108 u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1091,Z5097,Z1091,Z1091⟩,⟨(R Z1814 u103 103),(R Z5743 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z6989 u28 28) u58 58),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z486,Z4294,Z486,Z486⟩,⟨Z1214,Z5261,Z1214,Z1214⟩,⟨Z1983,Z6030,Z1983,Z1983⟩,⟨Z2989,Z7230,Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4584,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1402,Z5422,Z1402,Z1402⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6434,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3399,(R (R Z7455 u52 52) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R Z7735 u52 52),(R u65 Z118 65)⟩,⟨Z957,Z4989,Z957,Z957⟩,⟨Z1606,(R Z5625 u103 103),Z1606,Z1606⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z6827 u59 59),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R Z347 u72 72),Z4166,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1133,Z5139,Z1133,Z1133⟩,⟨Z1848,Z5777,Z1848,Z1848⟩,⟨(R Z2731 u125 125),(R Z7069 u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z508,Z4362,Z508,Z508⟩,⟨(R u29 Z1255 29),(R Z5290 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2045 8),Z6122,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7326 u52 52),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z715,(R (R Z4634 u103 103) u120 120),Z715,Z715⟩,⟨Z1451,Z5462,Z1451,Z1451⟩,⟨(R u44 Z2264 44),Z6550,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3462,Z7504,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,Z7570,(R u65 Z26 65)⟩,⟨Z778,(R Z4694 u120 120),Z778,Z778⟩,⟨(R u93 Z1489 93),(R Z5499 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6726,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z188 u72 72),Z3854,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1021,(R Z5034 u103 103),Z1021,Z1021⟩,⟨Z1712,(R Z5676 u120 120),Z1712,Z1712⟩,⟨Z2522,(R Z6902 u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u8 Z368 8),Z4218,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1172,(R Z5179 u120 120),Z1172,Z1172⟩,⟨Z1924,(R (R Z5828 u103 103) u120 120),Z1924,Z1924⟩,⟨(R Z2784 u120 120),(R Z7093 u59 59),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z548,Z4506,Z548,Z548⟩,⟨Z1345,Z5335,Z1345,Z1345⟩,⟨Z2171,Z6278,Z2171,Z2171⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7414 u80 80),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,(R Z7635 u28 28),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4919,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),(R Z5555 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z6750,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z256,Z4078,Z256,Z256⟩,⟨Z1038,Z5068,Z1038,Z1038⟩,⟨Z1762,(R Z5721 u120 120),Z1762,Z1762⟩,⟨(R u49 Z2587 49),(R Z6956 u58 58),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4254,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1197,Z5230,Z1197,Z1197⟩,⟨Z1966,Z5978,Z1966,Z1966⟩,⟨(R Z2863 u52 52),(R (R Z7160 u52 52) u58 58),(R Z2863 u52 52),(R Z2863 u52 52)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4539 u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1384 u28 28) u59 59),(R Z5392 u103 103),(R (R Z1384 u28 28) u59 59),(R (R Z1384 u28 28) u59 59)⟩,⟨Z2230,Z6354,Z2230,Z2230⟩,⟨Z3337,(R (R (R Z7438 u28 28) u52 52) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R Z7688 u28 28),(R u1 Z90 1)⟩,⟨Z923,Z4959,Z923,Z923⟩,⟨(R u29 Z1565 29),Z5593,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6798,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z299 u72 72),Z4124,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1111,Z5110,Z1111,Z1111⟩,⟨Z1819,(R Z5757 u120 120),Z1819,Z1819⟩,⟨(R (R Z2676 u120 120) u124 124),Z7011,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z492,Z4314,Z492,Z492⟩,⟨(R u8 Z1220 8),Z5266,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2000,Z6046,Z2000,Z2000⟩,⟨(R Z2993 u124 124),(R Z7251 u52 52),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4596,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1408,(R Z5427 u120 120),Z1408,Z1408⟩,⟨(R u44 Z2249 44),Z6458,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3417,(R (R Z7466 u59 59) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,Z7744,(R u65 Z128 65)⟩,⟨Z969,Z5002,Z969,Z969⟩,⟨Z1637,Z5633,Z1637,Z1637⟩,⟨(R u49 Z2505 49),Z6840,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4172,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1139,(R Z5144 u120 120),Z1139,Z1139⟩,⟨Z1856,(R Z5791 u103 103),Z1856,Z1856⟩,⟨Z2749,(R Z7073 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z512,Z4404,Z512,Z512⟩,⟨(R u93 Z1286 93),Z5296,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,Z6138,Z2067,Z2067⟩,⟨(R Z3183 u58 58),(R (R Z7351 u28 28) u59 59),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4643 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1461 u124 124),Z5471,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2301 45),Z6582,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3467,(R Z7514 u28 28),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3539,(R (R Z7582 u28 28) u52 52),(R u65 Z30 65)⟩,⟨Z783,Z4703,Z783,Z783⟩,⟨(R u93 Z1496 93),Z5516,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6734,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3874,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1025,Z5040,Z1025,Z1025⟩,⟨Z1736,(R Z5689 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2549 113),(R Z6933 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4224 u103 103),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1178,(R Z5188 u120 120),Z1178,Z1178⟩,⟨Z1945,(R Z5839 u120 120),Z1945,Z1945⟩,⟨Z2803,(R Z7107 u28 28),Z2803,Z2803⟩⟩,⟨⟨Z559,Z4518,Z559,Z559⟩,⟨Z1349,Z5358,Z1349,Z1349⟩,⟨Z2181,(R Z6302 u80 80),Z2181,Z2181⟩,⟨(R u64 (R u60 Z3282 60) 64),(R (R Z7421 u59 59) u80 80),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R Z7649 u58 58),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4927,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5562 u103 103) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),(R Z6761 u58 58),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z263 8),Z4087,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1042,Z5077,Z1042,Z1042⟩,⟨Z1787,(R Z5730 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2603 113),Z6972,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z465,Z4264,Z465,Z465⟩,⟨Z1201,Z5240,Z1201,Z1201⟩,⟨Z1970,Z5991,Z1970,Z1970⟩,⟨(R u113 Z2927 113),(R Z7190 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z594,Z4548,Z594,Z594⟩,⟨Z1389,Z5401,Z1389,Z1389⟩,⟨(R Z2236 u108 108),(R Z6378 u52 52),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3357,(R (R (R Z7442 u28 28) u59 59) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R (R Z7699 u28 28) u52 52),(R u1 Z100 1)⟩,⟨Z931,Z4964,Z931,Z931⟩,⟨(R u93 Z1582 93),(R Z5604 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u64 (R u44 Z2447 44) 64),(R Z6815 u58 58),(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩⟩,⟨⟨(R u8 Z305 8),Z4146,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1119,Z5118,Z1119,Z1119⟩,⟨Z1825,(R Z5763 u103 103),Z1825,Z1825⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7029 u59 59),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z499,Z4336,Z499,Z499⟩,⟨Z1232,(R Z5273 u120 120),Z1232,Z1232⟩,⟨Z2030,Z6070,Z2030,Z2030⟩,⟨Z2997,(R Z7294 u80 80),Z2997,Z2997⟩⟩,⟨⟨Z671,(R Z4607 u120 120),Z671,Z671⟩,⟨Z1412,Z5438,Z1412,Z1412⟩,⟨(R u44 Z2253 44),Z6478,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3434,(R (R Z7481 u59 59) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3756,(R Z7763 u58 58),(R u8 Z146 8)⟩,⟨Z985,Z5010,Z985,Z985⟩,⟨(R (R Z1655 u80 80) u128 128),Z5641,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2509 113),(R Z6850 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4182,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1144,Z5155,Z1144,Z1144⟩,⟨(R Z1865 u108 108),(R Z5798 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2757,(R Z7078 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z524,Z4414,Z524,Z524⟩,⟨Z1307,Z5305,Z1307,Z1307⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6174 u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7398 u80 80),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z745,Z4655,Z745,Z745⟩,⟨(R Z1465 u124 124),Z5476,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2307 45),Z6614,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3495,Z7531,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3508,(R Z7543 u58 58),(R u65 Z19 65)⟩,⟨Z767,Z4668,Z767,Z767⟩,⟨(R u29 Z1476 29),(R Z5486 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),(R Z6682 u59 59),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z160 8),Z3813,(R Z7810 u59 59),(R u8 Z160 8)⟩,⟨Z992,(R Z5021 u103 103),Z992,Z992⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5658,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6872 u52 52) u59 59),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z361 8),Z4194,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1154,(R Z5167 u103 103),Z1154,Z1154⟩,⟨(R Z1870 u108 108),Z5809,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2777,(R Z7084 u28 28),Z2777,Z2777⟩⟩,⟨⟨Z539,Z4452,Z539,Z539⟩,⟨(R (R Z1333 u28 28) u58 58),(R Z5319 u103 103),(R (R Z1333 u28 28) u58 58),(R (R Z1333 u28 28) u58 58)⟩,⟨(R u109 Z2121 109),Z6214,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7403 u80 80),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R Z7606 u52 52),(R u1 Z36 1)⟩,⟨Z789,Z4905,Z789,Z789⟩,⟨(R u29 Z1503 29),Z5535,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),Z6740,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1031,Z5049,Z1031,Z1031⟩,⟨Z1752,Z5700,Z1752,Z1752⟩,⟨(R u113 Z2554 113),(R Z6941 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z378 8),Z4236,(R u8 Z378 8),(R u8 Z378 8)⟩,⟨Z1184,Z5213,Z1184,Z1184⟩,⟨Z1951,(R Z5858 u120 120),Z1951,Z1951⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7116 u59 59),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z564,(R Z4524 u103 103),Z564,Z564⟩,⟨Z1357,(R Z5369 u120 120),Z1357,Z1357⟩,⟨(R Z2186 u108 108),(R Z6314 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3319,(R (R Z7428 u52 52) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R Z7658 u59 59),(R u65 Z68 65)⟩,⟨Z901,Z4935,Z901,Z901⟩,⟨(R u93 Z1536 93),Z5572,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2386 45),(R Z6781 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z292,Z4103,Z292,Z292⟩,⟨(R u93 Z1077 93),Z5091,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1811,Z5738,Z1811,Z1811⟩,⟨(R u113 Z2614 113),(R Z6984 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z478,Z4278,Z478,Z478⟩,⟨(R u8 Z1209 8),(R Z5254 u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1975,Z6014,Z1975,Z1975⟩,⟨Z2978,(R (R Z7200 u59 59) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R Z615 u108 108),Z4571,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1395,Z5410,Z1395,Z1395⟩,⟨Z2241,Z6418,Z2241,Z2241⟩,⟨Z3394,(R (R Z7450 u58 58) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,(R (R (R Z7720 u28 28) u52 52) u58 58),(R u65 Z115 65)⟩,⟨Z941,Z4977,Z941,Z941⟩,⟨(R u93 Z1593 93),Z5620,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6823 u52 52),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z320,(R Z4158 u103 103),Z320,Z320⟩,⟨Z1128,Z5133,Z1128,Z1128⟩,⟨(R u44 Z1836 44),Z5772,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2719 113),(R Z7057 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z504,(R Z4354 u120 120),Z504,Z504⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5286 u103 103),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u8 Z2039 8),(R Z6110 u80 80),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u127 Z3043 127),Z7310,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z695,(R Z4628 u103 103),Z695,Z695⟩,⟨Z1445,Z5458,Z1445,Z1445⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6534,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3456,Z7493,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,(R (R Z7555 u52 52) u59 59),(R u65 Z23 65)⟩,⟨(R Z773 u80 80),(R Z4680 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1485 93),Z5494,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),(R Z6720 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z182,Z3829,(R Z7844 u59 59),Z182⟩,⟨(R (R Z1015 u28 28) u52 52),Z5027,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5668 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z6887,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z365 8),Z4212,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1169,(R Z5174 u120 120),Z1169,Z1169⟩,⟨(R u109 Z1906 109),(R Z5823 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u120 120),(R Z7089 u52 52),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z545,(R Z4498 u120 120),Z545,Z545⟩,⟨Z1341,Z5325,Z1341,Z1341⟩,⟨(R u44 Z2151 44),Z6262,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7409 u59 59) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3577,(R Z7625 u59 59),(R u1 Z40 1)⟩,⟨(R u8 Z795 8),Z4915,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u29 Z1508 29),(R Z5547 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),(R Z6745 u58 58),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z239 65),Z4058,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1035,Z5063,Z1035,Z1035⟩,⟨Z1759,Z5715,Z1759,Z1759⟩,⟨(R u113 Z2558 113),(R Z6948 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4246,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1193,Z5224,Z1193,Z1193⟩,⟨Z1960,Z5966,Z1960,Z1960⟩,⟨(R u64 Z2849 64),(R Z7139 u52 52),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u44 Z572 44),Z4535,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R Z1381 u28 28),Z5380,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2204,(R (R Z6338 u58 58) u80 80),Z2204,Z2204⟩,⟨Z3327,(R (R Z7434 u28 28) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z87,Z3642,(R Z7674 u52 52),Z87⟩,⟨Z920,Z4947,Z920,Z920⟩,⟨(R u29 Z1555 29),Z5579,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),(R Z6788 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z296 u72 72),Z4115,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1095,(R Z5098 u120 120),Z1095,Z1095⟩,⟨Z1815,Z5745,Z1815,Z1815⟩,⟨Z2664,(R Z6995 u52 52),Z2664,Z2664⟩⟩,⟨⟨Z488,Z4296,Z488,Z488⟩,⟨(R u8 Z1215 8),Z5262,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1984,Z6034,Z1984,Z1984⟩,⟨Z2990,(R Z7239 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4591 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1404,(R Z5423 u103 103),Z1404,Z1404⟩,⟨(R u44 Z2246 44),(R Z6442 u59 59),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3401,(R (R Z7458 u58 58) u80 80),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R Z7738 u58 58),(R u65 Z125 65)⟩,⟨Z959,Z4997,Z959,Z959⟩,⟨(R u64 Z1621 64),(R Z5627 u103 103),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z6831 u28 28),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4169,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1134,(R Z5140 u103 103),Z1134,Z1134⟩,⟨Z1850,(R Z5779 u120 120),Z1850,Z1850⟩,⟨Z2734,(R Z7070 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z509,Z4378,Z509,Z509⟩,⟨(R u29 Z1266 29),Z5292,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u8 Z2046 8),Z6123,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7341 u59 59),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4635 u103 103) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1453,Z5466,Z1453,Z1453⟩,⟨(R u45 Z2297 45),Z6554,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3463,(R Z7506 u52 52),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3533,(R Z7572 u52 52),(R u65 Z27 65)⟩,⟨(R u8 Z779 8),(R Z4695 u120 120),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u93 Z1490 93),Z5501,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R Z6728 u58 58),Z2329,Z2329⟩⟩,⟨⟨(R Z189 u72 72),Z3861,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1022,Z5036,Z1022,Z1022⟩,⟨Z1723,(R Z5682 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z6912,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z369 8),Z4219,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1173,Z5181,Z1173,Z1173⟩,⟨Z1936,(R Z5830 u103 103),Z1936,Z1936⟩,⟨(R Z2786 u120 120),Z7095,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z551,Z4507,Z551,Z551⟩,⟨Z1346,(R Z5336 u120 120),Z1346,Z1346⟩,⟨Z2172,(R Z6294 u80 80),Z2172,Z2172⟩,⟨(R u64 Z3278 64),(R Z7415 u80 80),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R (R Z7637 u28 28) u52 52),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4921,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),Z5557,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),Z6751,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z257,Z4082,Z257,Z257⟩,⟨Z1039,(R Z5069 u120 120),Z1039,Z1039⟩,⟨Z1763,Z5723,Z1763,Z1763⟩,⟨(R u49 Z2588 49),Z6959,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4258,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1198,(R Z5231 u120 120),Z1198,Z1198⟩,⟨Z1967,Z5982,Z1967,Z1967⟩,⟨Z2893,(R Z7165 u59 59),Z2893,Z2893⟩⟩,⟨⟨(R u44 Z583 44),(R Z4540 u120 120),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R (R Z1385 u28 28) u59 59),(R (R Z5393 u103 103) u120 120),(R (R Z1385 u28 28) u59 59),(R (R Z1385 u28 28) u59 59)⟩,⟨Z2231,(R Z6358 u28 28),Z2231,Z2231⟩,⟨Z3339,(R (R Z7439 u28 28) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R Z7689 u28 28),(R u1 Z91 1)⟩,⟨Z926,Z4960,Z926,Z926⟩,⟨(R u29 Z1567 29),(R Z5594 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),(R Z6800 u52 52),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z300,Z4126,Z300,Z300⟩,⟨Z1114,(R Z5111 u120 120),Z1114,Z1114⟩,⟨(R u44 Z1820 44),Z5759,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2677 u120 120),(R Z7022 u52 52),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z496,Z4318,Z496,Z496⟩,⟨(R u8 Z1221 8),Z5268,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2001,Z6054,Z2001,Z2001⟩,⟨(R Z2994 u124 124),(R Z7259 u52 52),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4599,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1409,Z5429,Z1409,Z1409⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6462,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3418,(R (R (R Z7476 u52 52) u58 58) u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R Z7745 u58 58),(R u65 Z129 65)⟩,⟨Z971,Z5005,Z971,Z971⟩,⟨Z1643,(R Z5634 u120 120),Z1643,Z1643⟩,⟨(R u113 Z2506 113),(R Z6842 u52 52),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4174 u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1140,Z5146,Z1140,Z1140⟩,⟨Z1857,(R (R Z5792 u103 103) u120 120),Z1857,Z1857⟩,⟨Z2750,(R Z7074 u80 80),Z2750,Z2750⟩⟩,⟨⟨Z518,(R Z4406 u120 120),Z518,Z518⟩,⟨(R u93 Z1287 93),(R Z5299 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6146 u52 52),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3202,(R Z7356 u52 52),Z3202,Z3202⟩⟩,⟨⟨Z722,(R Z4644 u103 103),Z722,Z722⟩,⟨(R Z1462 u124 124),(R Z5473 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2303 45),Z6586,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3488,(R (R Z7516 u28 28) u52 52),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3540,(R Z7583 u28 28),(R u65 Z31 65)⟩,⟨(R u8 Z785 8),(R Z4714 u120 120),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5517 u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2333 45),Z6735,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3875,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1027,Z5042,Z1027,Z1027⟩,⟨Z1737,Z5691,Z1737,Z1737⟩,⟨(R u113 Z2550 113),(R Z6934 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z373 8),Z4227,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1179,Z5197,Z1179,Z1179⟩,⟨Z1946,(R Z5843 u120 120),Z1946,Z1946⟩,⟨(R Z2809 u63 63),Z7110,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z560,Z4519,Z560,Z560⟩,⟨Z1353,Z5364,Z1353,Z1353⟩,⟨Z2182,(R Z6303 u80 80),Z2182,Z2182⟩,⟨(R u64 (R u60 Z3283 60) 64),(R (R Z7423 u28 28) u80 80),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R Z7650 u59 59),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4928,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5564 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),(R Z6764 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z267,Z4095,Z267,Z267⟩,⟨(R u29 Z1044 29),Z5079,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1788,Z5732,Z1788,Z1788⟩,⟨(R u113 Z2604 113),Z6973,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z471,Z4268,Z471,Z471⟩,⟨Z1203,Z5242,Z1203,Z1203⟩,⟨Z1971,Z5994,Z1971,Z1971⟩,⟨(R u113 Z2928 113),(R (R Z7191 u28 28) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z599,Z4563,Z599,Z599⟩,⟨Z1390,Z5403,Z1390,Z1390⟩,⟨(R Z2237 u108 108),Z6382,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3359,(R Z7444 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R (R Z7703 u28 28) u59 59),(R u1 Z101 1)⟩,⟨Z932,(R Z4971 u103 103),Z932,Z932⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5606,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z6818 u28 28),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩⟩,⟨⟨(R u8 Z306 8),Z4147,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1121,Z5120,Z1121,Z1121⟩,⟨(R u44 Z1827 44),(R (R Z5764 u103 103) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2682 49),(R Z7038 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z500,(R Z4338 u103 103),Z500,Z500⟩,⟨Z1238,Z5275,Z1238,Z1238⟩,⟨Z2032,(R Z6078 u52 52),Z2032,Z2032⟩,⟨(R Z2998 u124 124),(R Z7295 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z682,(R Z4608 u120 120),Z682,Z682⟩,⟨Z1440,(R Z5439 u120 120),Z1440,Z1440⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6486 u59 59),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3451,(R (R Z7484 u59 59) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3763,(R Z7770 u52 52),(R u8 Z147 8)⟩,⟨Z986,Z5015,Z986,Z986⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5643 u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2510 113),(R Z6853 u58 58),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4183,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1145,Z5159,Z1145,Z1145⟩,⟨(R Z1866 u108 108),Z5800,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2759,(R (R Z7079 u58 58) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z531,Z4426,Z531,Z531⟩,⟨Z1315,(R Z5308 u120 120),Z1315,Z1315⟩,⟨(R u45 Z2084 45),Z6182,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7399 u80 80),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z746,Z4656,Z746,Z746⟩,⟨(R u29 Z1468 29),(R Z5477 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2308 45),(R Z6654 u52 52),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3498,(R Z7533 u52 52),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3509,(R Z7544 u59 59),(R u65 Z20 65)⟩,⟨Z768,Z4675,Z768,Z768⟩,⟨(R u29 Z1477 29),Z5489,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6713,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z165,Z3821,(R Z7833 u52 52),Z165⟩,⟨Z995,Z5023,Z995,Z995⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5659 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6875 u58 58),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z362 8),Z4198,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1155,(R (R Z5168 u103 103) u120 120),Z1155,Z1155⟩,⟨Z1871,(R Z5812 u120 120),Z1871,Z1871⟩,⟨Z2778,Z7085,Z2778,Z2778⟩⟩,⟨⟨Z541,Z4492,Z541,Z541⟩,⟨Z1335,Z5321,Z1335,Z1335⟩,⟨(R u109 Z2128 109),(R Z6234 u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7405 u52 52) u80 80),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3568,Z7608,(R u1 Z37 1)⟩,⟨(R u8 Z791 8),Z4906,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u29 Z1505 29),Z5537,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),(R Z6742 u52 52),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z227 65),Z4050,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1032,(R Z5052 u120 120),Z1032,Z1032⟩,⟨Z1753,(R Z5703 u120 120),Z1753,Z1753⟩,⟨(R u113 Z2555 113),(R Z6942 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z379 8),(R Z4238 u120 120),(R u8 Z379 8),(R u8 Z379 8)⟩,⟨Z1186,Z5217,Z1186,Z1186⟩,⟨Z1954,(R Z5864 u120 120),Z1954,Z1954⟩,⟨(R u64 Z2842 64),(R Z7120 u28 28),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z565,Z4528,Z565,Z565⟩,⟨Z1359,Z5375,Z1359,Z1359⟩,⟨(R Z2188 u108 108),(R Z6318 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3320,(R Z7429 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R Z7661 u52 52),(R u65 Z69 65)⟩,⟨Z906,Z4941,Z906,Z906⟩,⟨Z1552,(R Z5573 u120 120),Z1552,Z1552⟩,⟨(R u45 Z2393 45),(R (R Z6782 u28 28) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z293,Z4104,Z293,Z293⟩,⟨(R u93 Z1082 93),Z5093,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1812 u103 103),(R Z5739 u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),(R (R Z6986 u28 28) u52 52),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z480,(R Z4284 u103 103),Z480,Z480⟩,⟨(R u8 Z1211 8),Z5258,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1976,(R Z6018 u58 58),Z1976,Z1976⟩,⟨Z2979,Z7205,Z2979,Z2979⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4576 u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1396,(R Z5413 u120 120),Z1396,Z1396⟩,⟨(R u44 Z2243 44),(R Z6426 u52 52),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3395,(R (R Z7451 u59 59) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R (R Z7725 u28 28) u59 59),(R u65 Z116 65)⟩,⟨Z953,Z4986,Z953,Z953⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5621 u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6824,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z340,(R Z4159 u103 103),Z340,Z340⟩,⟨Z1131,(R Z5134 u120 120),Z1131,Z1131⟩,⟨Z1845,Z5774,Z1845,Z1845⟩,⟨(R u113 Z2720 113),(R Z7066 u59 59),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z506,(R Z4355 u120 120),Z506,Z506⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5287 u103 103),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u8 Z2040 8),Z6114,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u127 Z3044 127),Z7312,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z696,(R Z4631 u103 103),Z696,Z696⟩,⟨Z1447,Z5459,Z1447,Z1447⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6538,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3458,(R Z7498 u58 58),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R Z7559 u59 59),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),Z4687,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5495 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6723,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z183,Z3830,(R (R Z7846 u58 58) u59 59),Z183⟩,⟨Z1019,(R Z5031 u103 103),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5670,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6890 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4214,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1170,Z5176,Z1170,Z1170⟩,⟨(R u109 Z1917 109),(R (R Z5824 u103 103) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2782 u120 120),Z7091,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z546,(R Z4499 u120 120),Z546,Z546⟩,⟨Z1343,Z5329,Z1343,Z1343⟩,⟨(R Z2161 u58 58),(R Z6270 u52 52),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7411 u80 80),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R Z7633 u28 28),(R u1 Z41 1)⟩,⟨(R u8 Z797 8),Z4916,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u29 Z1509 29),Z5549,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z6748,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z244,Z4060,Z244,Z244⟩,⟨Z1036,(R Z5065 u103 103),Z1036,Z1036⟩,⟨Z1760,(R Z5717 u103 103),Z1760,Z1760⟩,⟨Z2574,Z6951,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z440 65),Z4247,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1195,(R Z5227 u103 103),Z1195,Z1195⟩,⟨Z1962,(R Z5970 u80 80),Z1962,Z1962⟩,⟨(R u64 Z2854 64),Z7148,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u44 Z574 44),Z4536,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1382 u28 28) u59 59),Z5385,(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,⟨(R Z2215 u59 59),(R (R Z6342 u59 59) u80 80),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3333,(R (R Z7435 u28 28) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R Z7679 u58 58),Z88⟩,⟨Z921,(R Z4948 u120 120),Z921,Z921⟩,⟨(R u29 Z1556 29),(R Z5582 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6790 u58 58) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z297 u72 72),Z4116,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1107,Z5100,Z1107,Z1107⟩,⟨(R Z1817 u103 103),(R Z5748 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2670,(R Z7003 u52 52),Z2670,Z2670⟩⟩,⟨⟨Z489,(R Z4300 u120 120),Z489,Z489⟩,⟨(R u8 Z1217 8),Z5263,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1996,Z6038,Z1996,Z1996⟩,⟨Z2991,(R (R Z7242 u28 28) u52 52),Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4592 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1406,Z5425,Z1406,Z1406⟩,⟨(R u44 Z2247 44),(R Z6450 u28 28),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3412,(R (R Z7459 u59 59) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,(R Z7742 u52 52),(R u65 Z126 65)⟩,⟨Z960,(R Z4998 u120 120),Z960,Z960⟩,⟨(R u64 Z1626 64),(R (R Z5628 u103 103) u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2495 49),(R (R Z6833 u28 28) u52 52),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4170,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1135,Z5141,Z1135,Z1135⟩,⟨Z1851,Z5781,Z1851,Z1851⟩,⟨Z2743,(R (R Z7071 u28 28) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z510,(R Z4390 u103 103),Z510,Z510⟩,⟨(R u29 Z1267 29),Z5293,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u8 Z2049 8),(R Z6126 u28 28),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7343 u28 28),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4636 u103 103) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1456,Z5468,Z1456,Z1456⟩,⟨(R u45 Z2299 45),Z6570,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3464,(R Z7509 u58 58),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R Z7575 u58 58),(R u65 Z28 65)⟩,⟨Z781,(R Z4696 u120 120),Z781,Z781⟩,⟨(R u93 Z1491 93),(R Z5504 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),(R Z6729 u59 59),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3866,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1023,Z5037,Z1023,Z1023⟩,⟨Z1734,(R (R Z5683 u103 103) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2529 49),(R Z6914 u58 58),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z370 8),Z4220,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1175,(R Z5183 u120 120),Z1175,Z1175⟩,⟨Z1937,(R (R Z5833 u103 103) u120 120),Z1937,Z1937⟩,⟨Z2787,Z7099,Z2787,Z2787⟩⟩,⟨⟨Z556,Z4508,Z556,Z556⟩,⟨Z1347,Z5345,Z1347,Z1347⟩,⟨Z2179,(R Z6298 u80 80),Z2179,Z2179⟩,⟨(R u64 Z3279 64),(R (R Z7417 u52 52) u80 80),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,Z7643,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4923,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),(R Z5560 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),(R Z6753 u28 28),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z261 8),Z4084,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1040,Z5071,Z1040,Z1040⟩,⟨Z1765,(R Z5727 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R Z6965 u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z455,Z4260,Z455,Z455⟩,⟨Z1199,Z5233,Z1199,Z1199⟩,⟨Z1968,(R Z5986 u28 28),Z1968,Z1968⟩,⟨(R (R Z2916 u58 58) u59 59),(R Z7173 u80 80),(R (R Z2916 u58 58) u59 59),(R (R Z2916 u58 58) u59 59)⟩⟩,⟨⟨(R Z586 u28 28),Z4546,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z1386 u59 59),Z5398,(R Z1386 u59 59),(R Z1386 u59 59)⟩,⟨Z2232,Z6362,Z2232,Z2232⟩,⟨Z3351,(R (R Z7440 u28 28) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R (R Z7691 u28 28) u52 52),(R u1 Z92 1)⟩,⟨Z927,Z4961,Z927,Z927⟩,⟨(R u93 Z1580 93),(R Z5600 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6803 u58 58),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u8 Z302 8),Z4130,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1116,Z5113,Z1116,Z1116⟩,⟨Z1822,(R Z5761 u103 103),Z1822,Z1822⟩,⟨(R Z2678 u124 124),(R (R Z7024 u52 52) u58 58),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z497,Z4326,Z497,Z497⟩,⟨Z1228,Z5270,Z1228,Z1228⟩,⟨Z2002,(R Z6058 u28 28),Z2002,Z2002⟩,⟨(R Z2995 u124 124),(R Z7285 u59 59),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4600,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1410,Z5432,Z1410,Z1410⟩,⟨(R u44 Z2251 44),(R Z6470 u52 52),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3422,(R (R (R Z7477 u52 52) u59 59) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,(R Z7754 u52 52),(R u65 Z130 65)⟩,⟨Z983,Z5007,Z983,Z983⟩,⟨(R Z1653 u80 80),Z5636,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2507 113),(R Z6845 u58 58),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4175 u120 120),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1142,Z5152,Z1142,Z1142⟩,⟨Z1860,(R Z5794 u103 103),Z1860,Z1860⟩,⟨Z2752,(R (R Z7076 u52 52) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z519,(R Z4407 u120 120),Z519,Z519⟩,⟨(R u93 Z1293 93),Z5301,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6150,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7364 u52 52),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z724,Z4651,Z724,Z724⟩,⟨(R Z1463 u124 124),Z5474,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2304 45),(R Z6606 u52 52),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3489,(R Z7517 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3542,Z7589,(R u65 Z32 65)⟩,⟨(R u8 Z786 8),(R Z4715 u120 120),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1500,Z5527,Z1500,Z1500⟩,⟨(R u45 Z2334 45),Z6736,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1028,(R Z5043 u120 120),Z1028,Z1028⟩,⟨Z1749,(R Z5694 u120 120),Z1749,Z1749⟩,⟨(R u113 Z2551 113),(R (R Z6935 u28 28) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z374 8),Z4232,(R u8 Z374 8),(R u8 Z374 8)⟩,⟨Z1180,Z5203,Z1180,Z1180⟩,⟨Z1947,(R Z5848 u120 120),Z1947,Z1947⟩,⟨Z2810,(R Z7112 u52 52),Z2810,Z2810⟩⟩,⟨⟨Z561,Z4520,Z561,Z561⟩,⟨Z1354,(R Z5365 u103 103),Z1354,Z1354⟩,⟨(R Z2183 u108 108),(R (R Z6306 u28 28) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u64 Z3284 64),(R Z7424 u80 80),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,Z7652,(R u65 Z65 65)⟩,⟨Z883,(R Z4929 u103 103),Z883,Z883⟩,⟨(R u93 Z1533 93),Z5567,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,(R Z6773 u52 52),Z2382,Z2382⟩⟩,⟨⟨Z281,Z4099,Z281,Z281⟩,⟨(R u29 Z1050 29),Z5083,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1789,Z5733,Z1789,Z1789⟩,⟨(R u113 Z2605 113),Z6974,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z472,Z4270,Z472,Z472⟩,⟨(R u8 Z1204 8),(R Z5243 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1972,Z5998,Z1972,Z1972⟩,⟨(R u113 Z2933 113),(R (R Z7196 u52 52) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z605,Z4564,Z605,Z605⟩,⟨Z1392,(R Z5404 u120 120),Z1392,Z1392⟩,⟨(R Z2238 u108 108),Z6402,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3361,(R Z7445 u80 80),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,(R (R Z7706 u28 28) u52 52),(R u1 Z102 1)⟩,⟨Z933,Z4973,Z933,Z933⟩,⟨(R u93 Z1590 93),Z5612,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u44 Z2453 44),Z6819,(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨(R u8 Z308 8),Z4148,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1122,Z5122,Z1122,Z1122⟩,⟨(R u44 Z1829 44),(R Z5766 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2708 113),Z7039,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z501,Z4344,Z501,Z501⟩,⟨(R Z1248 u72 72),Z5280,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2033,Z6082,Z2033,Z2033⟩,⟨(R u127 Z3037 127),(R (R Z7296 u28 28) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z692,Z4615,Z692,Z692⟩,⟨Z1441,Z5441,Z1441,Z1441⟩,⟨(R u44 Z2255 44),(R Z6502 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3452,(R (R (R Z7486 u58 58) u59 59) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3765,(R Z7773 u58 58),(R u8 Z148 8)⟩,⟨Z988,Z5016,Z988,Z988⟩,⟨(R (R Z1657 u80 80) u128 128),Z5645,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2511 113),(R Z6857 u52 52),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z358 8),Z4184,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1146,Z5160,Z1146,Z1146⟩,⟨Z1867,(R Z5803 u120 120),Z1867,Z1867⟩,⟨Z2768,(R (R Z7080 u59 59) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z534,Z4449,Z534,Z534⟩,⟨(R Z1328 u28 28),Z5313,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2110 109),Z6186,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3209 u125 125),(R (R Z7400 u28 28) u80 80),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z747,(R Z4659 u120 120),Z747,Z747⟩,⟨(R u29 Z1470 29),Z5479,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2312 45),(R (R Z6662 u52 52) u58 58),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3500,(R Z7540 u52 52),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R Z7552 u52 52),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),Z4676,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5490 u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),(R Z6716 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z176,Z3823,(R (R Z7835 u52 52) u59 59),Z176⟩,⟨Z1001,Z5024,Z1001,Z1001⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5661,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6876 u59 59),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4210,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1158,(R Z5170 u103 103),Z1158,Z1158⟩,⟨(R u45 Z1873 45),(R (R Z5819 u103 103) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2779,Z7086,Z2779,Z2779⟩⟩,⟨⟨Z542,Z4495,Z542,Z542⟩,⟨Z1336,Z5322,Z1336,Z1336⟩,⟨Z2133,Z6242,Z2133,Z2133⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7406 u80 80),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R (R Z7620 u52 52) u58 58),(R u1 Z38 1)⟩,⟨(R u8 Z792 8),Z4910,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u29 Z1506 29),(R Z5538 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),Z6743,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z232 65),Z4052,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1033,Z5057,Z1033,Z1033⟩,⟨Z1754,Z5712,Z1754,Z1754⟩,⟨(R u113 Z2556 113),(R (R Z6943 u58 58) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4239 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1187,(R Z5218 u120 120),Z1187,Z1187⟩,⟨Z1956,Z5954,Z1956,Z1956⟩,⟨Z2843,Z7129,Z2843,Z2843⟩⟩,⟨⟨(R u44 Z569 44),Z4532,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1360,Z5376,Z1360,Z1360⟩,⟨Z2189,(R (R Z6326 u52 52) u80 80),Z2189,Z2189⟩,⟨Z3325,(R (R Z7431 u58 58) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,Z7663,(R u65 Z70 65)⟩,⟨Z907,Z4942,Z907,Z907⟩,⟨Z1553,Z5575,Z1553,Z1553⟩,⟨(R u45 Z2395 45),(R Z6785 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4106 u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1083 93),Z5096,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1813 u103 103),Z5741,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),(R Z6987 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z481,Z4292,Z481,Z481⟩,⟨(R u8 Z1213 8),(R Z5260 u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1980,(R Z6022 u59 59),Z1980,Z1980⟩,⟨Z2982,Z7207,Z2982,Z2982⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4583,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1401,Z5420,Z1401,Z1401⟩,⟨(R u44 Z2244 44),Z6430,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3397,(R Z7453 u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,Z7733,(R u65 Z117 65)⟩,⟨Z954,(R Z4987 u120 120),Z954,Z954⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5623,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6826 u58 58),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z343,Z4164,Z343,Z343⟩,⟨Z1132,Z5138,Z1132,Z1132⟩,⟨Z1847,(R Z5775 u120 120),Z1847,Z1847⟩,⟨(R u113 Z2726 113),(R Z7068 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z507,(R Z4356 u120 120),Z507,Z507⟩,⟨Z1254,(R (R Z5288 u103 103) u120 120),Z1254,Z1254⟩,⟨(R u8 Z2043 8),Z6118,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z3049 u124 124),(R Z7314 u52 52),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z714,(R Z4632 u103 103),Z714,Z714⟩,⟨Z1450,(R Z5460 u120 120),Z1450,Z1450⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z6546 u52 52),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3460,(R Z7501 u28 28),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3530,(R Z7567 u28 28),(R u65 Z25 65)⟩,⟨Z776,Z4688,Z776,Z776⟩,⟨(R u93 Z1487 93),Z5497,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R Z6725 u52 52),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z187,Z3837,Z187,Z187⟩,⟨Z1020,(R (R Z5032 u103 103) u120 120),Z1020,Z1020⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5675,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6896,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z367 8),Z4216,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1171,Z5178,Z1171,Z1171⟩,⟨(R Z1920 u103 103),(R Z5826 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2783 u120 120),(R Z7092 u58 58),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z547,(R Z4500 u120 120),Z547,Z547⟩,⟨Z1344,Z5334,Z1344,Z1344⟩,⟨Z2170,Z6274,Z2170,Z2170⟩,⟨(R u64 (R u60 Z3276 60) 64),(R (R Z7412 u28 28) u80 80),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R Z7634 u28 28),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4917 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),Z5554,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),(R Z6749 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z247,Z4062,Z247,Z247⟩,⟨Z1037,Z5066,Z1037,Z1037⟩,⟨Z1761,Z5720,Z1761,Z1761⟩,⟨Z2575,(R Z6953 u52 52),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z441 65),Z4248,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1196,Z5229,Z1196,Z1196⟩,⟨Z1963,Z5974,Z1963,Z1963⟩,⟨(R u64 Z2855 64),(R Z7149 u58 58),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4538 u120 120),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R (R Z1383 u28 28) u59 59),Z5388,(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨Z2229,Z6350,Z2229,Z2229⟩,⟨Z3335,(R (R Z7436 u28 28) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R Z7680 u59 59),(R u1 Z89 1)⟩,⟨Z922,Z4950,Z922,Z922⟩,⟨(R u29 Z1564 29),Z5591,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),(R (R Z6791 u59 59) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z298,Z4122,Z298,Z298⟩,⟨Z1108,(R Z5107 u103 103),Z1108,Z1108⟩,⟨Z1818,Z5756,Z1818,Z1818⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7010 u52 52),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z491,Z4306,Z491,Z491⟩,⟨(R u8 Z1218 8),(R Z5264 u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1999,(R Z6042 u80 80),Z1999,Z1999⟩,⟨Z2992,(R (R Z7245 u28 28) u58 58),Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4595,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1407,Z5426,Z1407,Z1407⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6454,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3413,(R (R Z7462 u52 52) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,Z7743,(R u65 Z127 65)⟩,⟨Z967,Z5000,Z967,Z967⟩,⟨(R Z1627 u28 28),(R Z5630 u103 103),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u49 Z2497 49),(R Z6834 u28 28),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4171,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1137,Z5143,Z1137,Z1137⟩,⟨Z1854,(R Z5784 u120 120),Z1854,Z1854⟩,⟨Z2748,(R Z7072 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z511,(R Z4392 u103 103),Z511,Z511⟩,⟨(R u93 Z1281 93),(R Z5294 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2050 8),Z6130,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z3158,(R Z7345 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R Z720 u80 80),(R Z4642 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1460,(R Z5469 u120 120),Z1460,Z1460⟩,⟨(R u45 Z2300 45),(R Z6578 u52 52),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3465,(R Z7513 u28 28),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3538,(R Z7580 u28 28),(R u65 Z29 65)⟩,⟨(R u8 Z782 8),Z4702,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u93 Z1493 93),Z5510,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R Z6733 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z191,Z3868,Z191,Z191⟩,⟨Z1024,(R Z5038 u120 120),Z1024,Z1024⟩,⟨Z1735,(R Z5685 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R Z6932 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z371 8),(R Z4222 u103 103),(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1177,Z5185,Z1177,Z1177⟩,⟨Z1943,Z5838,Z1943,Z1943⟩,⟨Z2797,(R Z7101 u52 52),Z2797,Z2797⟩⟩,⟨⟨Z557,Z4516,Z557,Z557⟩,⟨Z1348,Z5347,Z1348,Z1348⟩,⟨Z2180,(R Z6301 u80 80),Z2180,Z2180⟩,⟨(R u64 (R u60 Z3281 60) 64),(R (R Z7420 u58 58) u80 80),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R Z7646 u52 52),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4926,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),(R Z5561 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),(R Z6758 u52 52),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u8 Z262 8),Z4086,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1041,Z5073,Z1041,Z1041⟩,⟨Z1770,(R (R Z5728 u103 103) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2602 113),(R Z6971 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z459,Z4262,Z459,Z459⟩,⟨Z1200,Z5237,Z1200,Z1200⟩,⟨Z1969,Z5990,Z1969,Z1969⟩,⟨(R u113 Z2921 113),(R Z7188 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z593,Z4547,Z593,Z593⟩,⟨Z1388,(R Z5399 u120 120),Z1388,Z1388⟩,⟨Z2235,Z6370,Z2235,Z2235⟩,⟨Z3352,(R (R (R Z7441 u28 28) u58 58) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3671,(R Z7697 u28 28),(R u1 Z99 1)⟩,⟨Z930,(R Z4962 u120 120),Z930,Z930⟩,⟨(R u93 Z1581 93),Z5603,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R Z6812 u52 52),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z303 8),Z4134,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1118,Z5116,Z1118,Z1118⟩,⟨(R u44 Z1823 44),(R Z5762 u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7028 u58 58),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z498,Z4327,Z498,Z498⟩,⟨Z1229,Z5272,Z1229,Z1229⟩,⟨Z2003,Z6062,Z2003,Z2003⟩,⟨(R Z2996 u124 124),(R Z7293 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4606 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1411,Z5434,Z1411,Z1411⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6474,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3427,(R (R Z7480 u58 58) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3741,(R Z7761 u59 59),Z141⟩,⟨Z984,(R Z5008 u120 120),Z984,Z984⟩,⟨(R Z1654 u128 128),(R Z5639 u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2508 113),Z6848,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z355 8),(R Z4176 u120 120),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1143,(R Z5153 u120 120),Z1143,Z1143⟩,⟨Z1863,Z5797,Z1863,Z1863⟩,⟨Z2754,(R Z7077 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z522,(R Z4408 u120 120),Z522,Z522⟩,⟨Z1304,(R Z5303 u120 120),Z1304,Z1304⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6154,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7390 u59 59),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z729,Z4652,Z729,Z729⟩,⟨(R Z1464 u124 124),Z5475,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2306 45),Z6610,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3491,Z7523,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3563,(R Z7594 u58 58),(R u65 Z34 65)⟩,⟨Z787,(R Z4716 u120 120),Z787,Z787⟩,⟨(R u29 Z1501 29),(R Z5528 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),(R Z6737 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z218,Z3878,Z218,Z218⟩,⟨Z1029,Z5045,Z1029,Z1029⟩,⟨Z1750,Z5696,Z1750,Z1750⟩,⟨(R u113 Z2552 113),(R Z6938 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z375 8),Z4234,(R u8 Z375 8),(R u8 Z375 8)⟩,⟨Z1181,Z5206,Z1181,Z1181⟩,⟨Z1948,(R Z5853 u120 120),Z1948,Z1948⟩,⟨(R u127 Z2828 127),Z7114,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z562,(R Z4522 u103 103),Z562,Z562⟩,⟨Z1355,Z5366,Z1355,Z1355⟩,⟨(R Z2184 u108 108),(R Z6310 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3317,(R Z7425 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R Z7654 u52 52),(R u65 Z66 65)⟩,⟨Z894,Z4932,Z894,Z894⟩,⟨(R u93 Z1534 93),(R Z5568 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),(R Z6779 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z282,Z4100,Z282,Z282⟩,⟨(R u93 Z1070 93),(R Z5084 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1791,(R Z5734 u120 120),Z1791,Z1791⟩,⟨(R u113 Z2612 113),Z6977,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z475,Z4274,Z475,Z475⟩,⟨Z1205,Z5248,Z1205,Z1205⟩,⟨Z1973,(R Z6006 u52 52),Z1973,Z1973⟩,⟨(R u113 Z2934 113),(R Z7197 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4567,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1393,Z5406,Z1393,Z1393⟩,⟨(R Z2239 u108 108),Z6410,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3392,(R (R Z7447 u52 52) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3679,(R Z7707 u28 28),(R u1 Z103 1)⟩,⟨Z934,Z4974,Z934,Z934⟩,⟨(R u93 Z1591 93),(R Z5613 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u64 (R u44 Z2454 44) 64),Z6820,(R u64 (R u44 Z2454 44) 64),(R u64 (R u44 Z2454 44) 64)⟩⟩,⟨⟨(R u8 Z309 8),Z4155,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1124,(R Z5123 u120 120),Z1124,Z1124⟩,⟨Z1831,Z5769,Z1831,Z1831⟩,⟨(R u113 Z2713 113),(R Z7053 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z502,Z4350,Z502,Z502⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5281 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u8 Z2034 8),Z6102,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u127 Z3038 127),(R (R Z7304 u58 58) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z693,Z4616,Z693,Z693⟩,⟨Z1442,Z5449,Z1442,Z1442⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R Z6510 u28 28) u52 52),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3454,Z7489,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3767,(R Z7782 u52 52),(R u8 Z158 8)⟩,⟨Z989,(R Z5017 u120 120),Z989,Z989⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5648 u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),(R Z6860 u58 58),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4190,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1147,(R Z5161 u120 120),Z1147,Z1147⟩,⟨(R Z1868 u108 108),Z5805,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2769,Z7082,Z2769,Z2769⟩⟩,⟨⟨Z536,Z4450,Z536,Z536⟩,⟨(R (R Z1329 u28 28) u58 58),Z5316,(R (R Z1329 u28 28) u58 58),(R (R Z1329 u28 28) u58 58)⟩,⟨(R u109 Z2115 109),Z6202,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z3254 127),(R Z7401 u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z748,(R Z4660 u120 120),Z748,Z748⟩,⟨(R u29 Z1473 29),(R Z5483 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z6674,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3505,Z7541,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30258 ok30258)
