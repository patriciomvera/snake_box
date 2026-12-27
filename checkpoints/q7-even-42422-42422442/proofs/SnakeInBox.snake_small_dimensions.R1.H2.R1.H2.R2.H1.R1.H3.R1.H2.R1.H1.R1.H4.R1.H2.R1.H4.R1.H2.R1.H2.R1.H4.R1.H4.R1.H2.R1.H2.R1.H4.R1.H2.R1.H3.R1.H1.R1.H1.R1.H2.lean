import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s29815 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 140753326932056) (lf 57349)) (node (lf 88255274414894044026257412) (lf 14227767363) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 121509793800333) (lf 1135024765385277484) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 738668407972724750) (lf 17114718439) (lf 17114718439))) (node (node (lf 11208351879) (lf 954842291477438480) (lf 11208351879) (lf 11208351879)) (node (lf 7315234859) (lf 963880281084330000) (lf 7315234859) (lf 7315234859)) (node (lf 9003002017000365523092) (lf 14362787894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310323415) (lf 738672806019235862) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 25840603750407) (lf 774711505823563816) (lf 25840603750407) (lf 25840603750407)) (node (lf 135252212498582) (lf 14362574876) (lf 135252212498582) (lf 135252212498582)) (node (lf 17114587295) (lf 139654620758136) (lf 17114587295) (lf 17114587295)) (node (lf 1157564758855778496) (lf 1107975676206039076) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1252030385236402194) (lf 864791194952532022) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 8412670170696942895236) (lf 7379472340983537303592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 7674728314962298044424) (lf 7047274567) (lf 7047274567)) (node (lf 3195187) (lf 130849266401336) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 15033172003) (lf 100617059377319) (lf 100617059377319)) (node (lf 130855844003982) (lf 9371846805035894243374) (lf 130855844003982) (lf 130855844003982)) (node (lf 68727597867093) (lf 78071231725582) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11342520453) (lf 878294296783290396) (lf 11342520453) (lf 11342520453)) (node (lf 131403384938639) (lf 9372080975723843518480) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549304248956297300) (lf 9371900858127027437632) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 66528306077753) (lf 82469278122006) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9346855575561) (lf 1135014319756378152) (lf 9346855575561) (lf 9346855575561)) (node (lf 1581237) (lf 7527046288075924013086) (lf 1581237) (lf 1581237)) (node (lf 827459) (lf 5534653800828964536328) (lf 827459) (lf 827459)) (node (lf 3211529) (lf 9076897052742051069988) (lf 3211529) (lf 3211529))) (node (node (lf 1237129) (lf 918839882200670272) (lf 1237129) (lf 1237129)) (node (lf 57729259986953) (lf 100066832859176) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004648) (lf 9076861008551869251592) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3350935) (lf 8560226106682844512324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 3825541159) (lf 1135043458626453624) (lf 3825541159) (lf 3825541159)) (node (lf 14027399313) (lf 7379562419573154644020) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028053) (lf 738671708655091732) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 24740957888523) (lf 10469269532) (lf 24740957888523) (lf 24740957888523)) (node (lf 3691421747) (lf 7379472334386467536924) (lf 3691421747) (lf 3691421747)) (node (lf 6510321741) (lf 14362935368) (lf 6510321741) (lf 6510321741)) (node (lf 68727329366109) (lf 1098960780235833366) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14026940553) (lf 13087637548) (lf 14026940553) (lf 14026940553)) (node (lf 4228243487) (lf 8264961087021922041886) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 666607515399782408) (lf 1925351) (lf 1925351)) (node (lf 3211543) (lf 1044926379994955814) (lf 3211543) (lf 3211543))) (node (node (lf 10551960965571011592206) (lf 1135014321366990912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 127557309112516) (lf 8265096200508301541416) (lf 127557309112516) (lf 127557309112516)) (node (lf 1117020815994978472) (lf 7674584201973245181964) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3260743) (lf 1153055658179723332) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7231862348606289805445) (lf 756683906732064784) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 7379472327789397770256) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933972369429) (lf 9150539922645040398388) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826975260727) (lf 1153029266679037972) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 95118293082253) (lf 864777994370547742) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339772796967) (lf 963875883843059740) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353229) (lf 9150593983432754987092) (lf 16980353229) (lf 16980353229)) (node (lf 140754603131102) (lf 90164651556900) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 10182981059645083369476) (lf 819754099167117364) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 46734143692805) (lf 7822338308443889827870) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693605) (lf 7231871349203642138632) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 107758045659192) (lf 3195173) (lf 3195173))) (node (node (lf 1008911880251736208) (lf 1144024269602144328) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 59928820162629) (lf 7527082324569524437036) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 140746884169740) (lf 130307900154029) (lf 130307900154029)) (node (lf 3211609) (lf 140753461166150) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 90119) (lf 3178857) (lf 1153055660595642472) (lf 90119)) (node (lf 99517145063557) (lf 1135023667417153620) (lf 99517145063557) (lf 99517145063557)) (node (lf 8707800064226900869260) (lf 139649520484396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983726) (lf 738668410120208398) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 40134926016521) (lf 117660831580176) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315234829) (lf 112159850332176) (lf 7315234829) (lf 7315234829)) (node (lf 135254830145746) (lf 139650191573046) (lf 135254830145746) (lf 135254830145746)) (node (lf 9372063017957968363702) (lf 8560027923010472411158) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 96216999387271) (lf 810740296400142376) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737953558569) (lf 136349911810076) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585320401457348696) (lf 140746615382024) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195139) (lf 8707800041680603316260) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 117659959320630) (lf 12282159251) (lf 12282159251)) (node (lf 12027736542807803314182) (lf 6715425583125804515368) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 936823494653034504) (lf 7449927719) (lf 7449927719)) (node (lf 3424565) (lf 1108015258624950328) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3228021) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 1117015865977405536) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712209) (lf 9371900848231422787630) (lf 1712209) (lf 1712209)) (node (lf 68727329300533) (lf 9076861011850404134926) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 110512261177481) (lf 878300893853155356) (lf 110512261177481) (lf 110512261177481)) (node (lf 130853629116558) (lf 7822131141761518780444) (lf 130853629116558) (lf 130853629116558)) (node (lf 778323) (lf 123158187999296) (lf 778323) (lf 778323)) (node (lf 136905775554793) (lf 7674728322658879438870) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 44531361898505) (lf 878301994438541356) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482925) (lf 9297933719155262193694) (lf 1482925) (lf 1482925)) (node (lf 843843) (lf 630578719320277000) (lf 843843) (lf 843843)) (node (lf 3178765) (lf 936839987327336486) (lf 3178765) (lf 3178765))) (node (node (lf 253979) (lf 954868679756505152) (lf 253979) (lf 253979)) (node (lf 57730333745221) (lf 105564391079976) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196222757233557544) (lf 639588117598289932) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3506497) (lf 9076734940747651481668) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 7822122127965194256400) (lf 57728185999399) (lf 57728185999399)) (node (lf 1008921229187940496) (lf 105565196386356) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905641074869) (lf 747678906701889556) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 24740957888517) (lf 1116999920441557020) (lf 24740957888517) (lf 24740957888517)) (node (lf 92487031301390908245950482) (lf 9297933718055750565916) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389369941) (lf 139651399532616) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 1153051257046138902) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3422740499) (lf 1144021519279570988) (lf 3422740499) (lf 3422740499)) (node (lf 175926223028280) (lf 7379562407478526738462) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 6124994647185017716744) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 1153035864956862502) (lf 3391773) (lf 3391773))) (node (node (lf 14966579343) (lf 954873077803057219) (lf 14966579343) (lf 14966579343)) (node (lf 1044949476249731208) (lf 14362673192) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 8707610877302113878028) (lf 15906726091) (lf 15906726091)) (node (lf 3162443) (lf 1098992666072973382) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617319431) (lf 810737552788455440) (lf 2617319431) (lf 2617319431)) (node (lf 92919873962120) (lf 95667175669776) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327403610133) (lf 9298167918430513791028) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798705064518622167094) (lf 140747421040660) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 112711552966797) (lf 954870333990141982) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508519) (lf 9371810766343270563868) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826911) (lf 139652204838996) (lf 1826911) (lf 1826911)) (node (lf 141304359002337) (lf 1062939679261130788) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12147990677) (lf 878307492533633076) (lf 12147990677) (lf 12147990677)) (node (lf 97926681115943859833552900) (lf 963886879093719070) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 8560036922513145774088) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 5906153528) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 13691543628) (lf 417827) (lf 417827)) (node (lf 100344237589254090412032012) (lf 100067101294636) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 9002947933666353479692) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359067) (lf 1062963868517204048) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3342697) (lf 9076897092324469669996) (lf 548875)) (node (lf 8412526037914533249156) (lf 1753123) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027415695) (lf 7084369475098456277038) (lf 14027415695) (lf 14027415695)) (node (lf 111830139851395719213236274) (lf 1153011674090078222) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9740205152082650513412) (lf 9664225296) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 129753983254668) (lf 9298113855443775946768) (lf 129753983254668) (lf 129753983254668)) (node (lf 135254830145686) (lf 9298059838636526469184) (lf 135254830145686) (lf 135254830145686)) (node (lf 9372058511608756486326) (lf 747680005273993238) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11745239183) (lf 864783491727163427) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023605) (lf 9372080982320913285148) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101321425) (lf 90168208588836) (lf 15101321425) (lf 15101321425)) (node (lf 3285391) (lf 1153035864822644772) (lf 3285391) (lf 3285391))) (node (node (lf 12282159239) (lf 12214362166) (lf 12282159239) (lf 12282159239)) (node (lf 48933166964805) (lf 98967321215016) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 140746615734280) (lf 16040927463) (lf 16040927463)) (node (lf 3178809) (lf 140753998102584) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335443) (lf 3277175) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 16644595832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750363153) (lf 138550143057966) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434528969722038816768052) (lf 6124994653782087483412) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1006739467) (lf 864776894858919964) (lf 1006739467) (lf 1006739467)) (node (lf 4362461225) (lf 6715371533333206204444) (lf 4362461225) (lf 4362461225)) (node (lf 1810643) (lf 9298276011418640646208) (lf 1810643) (lf 1810643)) (node (lf 140754200477940) (lf 1044917583901933590) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5435957257) (lf 900827139401121836) (lf 5435957257) (lf 5435957257)) (node (lf 2072749) (lf 7084360459103108497438) (lf 2072749) (lf 2072749)) (node (lf 942147) (lf 1152998479547695112) (lf 942147) (lf 942147)) (node (lf 3162383) (lf 1098969576328593446) (lf 3162383) (lf 3162383))) (node (node (lf 10478164980977407000588) (lf 117660629622848) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933703852041) (lf 7527172394363048755240) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835899561) (lf 7674512144379207122956) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195205) (lf 1071964470836396100) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 7046766629) (lf 9371648630159615164432) (lf 7046766629) (lf 7046766629)) (node (lf 16309199059) (lf 109963242962996) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040563618513108) (lf 81368558534676) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 81000834017453136196747268) (lf 756694358199435294) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339638464533) (lf 7822230220953321111580) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389369885) (lf 14362968140) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902529118) (lf 747687702794911780) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161207443) (lf 900815587817930787) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 105563719991326) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 738665109437841416) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 8781695105466144456742) (lf 3522845) (lf 3522845))) (node (node (lf 1581215) (lf 1008916280780783688) (lf 1581215) (lf 1581215)) (node (lf 13758980235) (lf 136350717116456) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 1062926485121597452) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244369) (lf 130849266401350) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764852231) (lf 878301992559493136) (lf 4764852231) (lf 4764852231)) (node (lf 127554691580040) (lf 98965710602256) (lf 127554691580040) (lf 127554691580040)) (node (lf 102762974726248130400632852) (lf 9372062981116543303732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672231) (lf 1062930883168370708) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 7527046286980976582794) (lf 10940039198) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93694038668630720082395158) (lf 9371846795140289593372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101321431) (lf 16644751480) (lf 15101321431) (lf 15101321431)) (node (lf 141304358772929) (lf 7674728330355460833316) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 14295670933) (lf 1008913530995081268) (lf 14295670933) (lf 14295670933)) (node (lf 125908377215173) (lf 14362591262) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 74771488768008) (lf 16443613413) (lf 16443613413)) (node (lf 3260711) (lf 17180442680) (lf 3260711) (lf 3260711))) (node (node (lf 29140078370853) (lf 1135019264605519939) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713566560397) (lf 105564659515436) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930401964) (lf 9076861010750892507148) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3318163) (lf 9003056057440805912656) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 136353804738680) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16040681615) (lf 105564793733166) (lf 16040681615) (lf 16040681615)) (node (lf 135256306770130) (lf 78071231610894) (lf 135256306770130) (lf 135256306770130))) (node (node (lf 92918464454791) (lf 1135014318145765392) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154436111) (lf 136349106503696) (lf 3154436111) (lf 3154436111)) (node (lf 66526426865737) (lf 9371864829330008408128) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440393785) (lf 8707610882799672016918) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11745222791) (lf 1008898686447255592) (lf 11745222791) (lf 11745222791)) (node (lf 11511308769138242388008) (lf 92369580261406) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 17248821457) (lf 17180876870) (lf 17248821457) (lf 17248821457)) (node (lf 3514795) (lf 9003056033251550101540) (lf 3514795) (lf 3514795))) (node (node (lf 118209782210711) (lf 1144014369366499382) (lf 118209782210711) (lf 118209782210711)) (node (lf 57729796874311) (lf 7084369471799921393704) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 1153035862943596552) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 1098986069003124804) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 2751782949) (lf 17046683683) (lf 2751782949) (lf 2751782949)) (node (lf 14027432137) (lf 7822239241346715402292) (lf 14027432137) (lf 14027432137)) (node (lf 136905641320629) (lf 6125057704176870785044) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624254603) (lf 954870333855924252) (lf 13624254603) (lf 13624254603)) (node (lf 3020234769) (lf 92369446043676) (lf 3020234769) (lf 3020234769)) (node (lf 1728715) (lf 9298077857433082495048) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 1153035863883120662) (lf 1024123) (lf 1024123))) (node (node (lf 114908697059465) (lf 954870334929666092) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362592287) (lf 9371756724247253647390) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 639585919782993928) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 882796792335859750) (lf 3178773) (lf 3178773))) (node (node (lf 1810589) (lf 12885450816) (lf 1810589) (lf 1810589)) (node (lf 128107132035269) (lf 9298059825442386935848) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425576) (lf 8707538819708075819020) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3342661) (lf 9003056050843736145988) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 878287698908119056) (lf 13221601413) (lf 13221601413)) (node (lf 3825541129) (lf 963862688898023440) (lf 3825541129) (lf 3825541129)) (node (lf 16309182611) (lf 112162266251316) (lf 16309182611) (lf 16309182611)) (node (lf 9298262528114529304756) (lf 1098959680723943444) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 112710479093899) (lf 878300893987373086) (lf 112710479093899) (lf 112710479093899)) (node (lf 11363446580124630417428) (lf 100066027552796) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15101304989) (lf 139651667968076) (lf 15101304989) (lf 15101304989)) (node (lf 115457101795695841518534718) (lf 8707610890496253411364) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 46731190509587) (lf 11677319203) (lf 46731190509587) (lf 46731190509587)) (node (lf 1728707) (lf 963880282023854110) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 8560027915313891016712) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 1153051258119880742) (lf 3473695) (lf 3473695))) (node (node (lf 1843357) (lf 1117002666804314179) (lf 1843357) (lf 1843357)) (node (lf 1679437) (lf 9372080988917983051816) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 882782498684698636) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391829) (lf 1099005860212703302) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9597689991) (lf 918823943845543952) (lf 9597689991) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 963870385479532560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098999269653364932) (lf 109963377180726) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775440055) (lf 9003056024455457079316) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 17043571204107) (lf 1134993975838007326) (lf 17043571204107) (lf 17043571204107)) (node (lf 135801968320663) (lf 9298077833243826683932) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587351) (lf 138553498501216) (lf 17114587351) (lf 17114587351)) (node (lf 141303956119745) (lf 936838887815823396) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 30238650327059) (lf 13087703092) (lf 30238650327059) (lf 30238650327059)) (node (lf 125907840311429) (lf 136350046027806) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547813) (lf 1062924286098341896) (lf 16443547813) (lf 16443547813)) (node (lf 3260715) (lf 1098992666072973368) (lf 3260715) (lf 3260715))) (node (node (lf 88253503491431971867082756) (lf 117661972848724) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306960662733) (lf 116559775957036) (lf 130306960662733) (lf 130306960662733)) (node (lf 13503584176538450182190) (lf 6051198666989325418510) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3490145) (lf 1153055658985029712) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3228003) (lf 140753461166168) (lf 90117)) (node (lf 99517413531813) (lf 14228676692) (lf 99517413531813) (lf 99517413531813)) (node (lf 130305886822541) (lf 123156845821996) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452463) (lf 7231862345302922264590) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11208417415) (lf 954870333050617872) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 109960827043856) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098999269653250196) (lf 123157516910646) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310192311) (lf 738672806958759958) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9961448974183116652550) (lf 774711499381112872) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737953558581) (lf 1135024764311535644) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843297) (lf 139654889193596) (lf 1843297) (lf 1843297)) (node (lf 1157563659344150720) (lf 140748494782500) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1252030384766599174) (lf 900827140072210486) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8412670172895966150788) (lf 8264916056523206393896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 882780299661443080) (lf 7047274535) (lf 7047274535)) (node (lf 3309875) (lf 17180590136) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 96218610196615) (lf 15033720928) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071978771065159822) (lf 112161863598126) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727597867061) (lf 140747018387470) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13490004101) (lf 878296495806578716) (lf 13490004101) (lf 13490004101)) (node (lf 11745411214) (lf 6198817663272125448220) (lf 11745411214) (lf 11745411214)) (node (lf 1549304248486494280) (lf 1008923977160851520) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 66528305946681) (lf 1044917583901818902) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1140973581) (lf 1144006675268616232) (lf 1140973581) (lf 1140973581)) (node (lf 1581229) (lf 7822194193255813709854) (lf 1581229) (lf 1581229)) (node (lf 827427) (lf 6124949611188743929864) (lf 827427) (lf 827427)) (node (lf 3260681) (lf 1153055656032239652) (lf 3260681) (lf 3260681))) (node (node (lf 1220745) (lf 918841539252813888) (lf 1220745) (lf 1220745)) (node (lf 48933703852101) (lf 9297978760649094119464) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282128667113555558440) (lf 1153051256106614792) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375425) (lf 8707800059272789360708) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 2751782921) (lf 1144050653250650179) (lf 2751782921) (lf 2751782921)) (node (lf 15101206673) (lf 7527136372163099492404) (lf 15101206673) (lf 15101206673)) (node (lf 139104933028021) (lf 8560027921910960783380) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 24740957921293) (lf 10940022812) (lf 24740957921293) (lf 24740957921293)) (node (lf 3557187603) (lf 7822194192156302082076) (lf 3557187603) (lf 3557187603)) (node (lf 8389402717) (lf 123158724870216) (lf 8389402717) (lf 8389402717)) (node (lf 1711436586065756252) (lf 140747555405846) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 936828446616682632) (lf 1116999921515298860) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8523341871) (lf 100066161770526) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 666607516339306504) (lf 1990887) (lf 1990887)) (node (lf 3277079) (lf 140748629000230) (lf 3277079) (lf 3277079))) (node (node (lf 10551960982613777399830) (lf 1144019869408149568) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114362699776136) (lf 116559507521576) (lf 114362699776136) (lf 114362699776136)) (node (lf 7449976939) (lf 8707601870102859120652) (lf 7449976939) (lf 7449976939)) (node (lf 3293511) (lf 114355115524166) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 774708755769425936) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 94567664025616) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327135158293) (lf 14362771508) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975162423) (lf 81369766608916) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 112710479126669) (lf 900827138461597726) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339772796951) (lf 8265006121918684200988) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832738461) (lf 9298167936022699835476) (lf 14832738461) (lf 14832738461)) (node (lf 140754603065566) (lf 936838887815708708) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 12147925139) (lf 819754092724666420) (lf 12147925139) (lf 12147925139)) (node (lf 97926681115943860034904130) (lf 963882481047142430) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 747672309632122888) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 1062957271447273528) (lf 3227941) (lf 3227941))) (node (node (lf 303139) (lf 954875284275494988) (lf 303139) (lf 303139)) (node (lf 44535388872717) (lf 963869287846936620) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 936825694213242892) (lf 139104127590605) (lf 139104127590605)) (node (lf 3277145) (lf 140753863868486) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155655) (lf 3211625) (lf 1153056760107286632) (lf 155655)) (node (lf 125906229469349) (lf 1144030862041055299) (lf 125906229469349) (lf 125906229469349)) (node (lf 8707854109071898132620) (lf 9298276000423524368428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1990771) (lf 8560027918612425900046) (lf 1990771) (lf 1990771))) (node (node (lf 9740061023700435124228) (lf 1008913528579162128) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403915789) (lf 963886878154194960) (lf 59926403915789) (lf 59926403915789)) (node (lf 122060220809366) (lf 7822320312737077985344) (lf 122060220809366) (lf 122060220809366)) (node (lf 9372063017957968232630) (lf 8707601875600417259542) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 9731956871) (lf 878300894658461736) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023607) (lf 138548935098396) (lf 66524816023607) (lf 66524816023607)) (node (lf 1585320401457348688) (lf 140746616168456) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3219847) (lf 8781587017975575740452) (lf 3219847) (lf 3219847))) (node (node (lf 14429642899) (lf 1008913531129298998) (lf 14429642899) (lf 14429642899)) (node (lf 1468229558381068294) (lf 7084360464600666636328) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7986798663) (lf 74772696842248) (lf 7986798663) (lf 7986798663)) (node (lf 3359031) (lf 140753326932024) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 1144037461594194016) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750395977) (lf 14362722350) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329169461) (lf 1153051256509267982) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13490266249) (lf 819744752848519196) (lf 13490266249) (lf 13490266249)) (node (lf 130853629116558) (lf 86871887822876) (lf 130853629116558) (lf 130853629116558)) (node (lf 778315) (lf 136352327729216) (lf 778315) (lf 778315)) (node (lf 141303956300009) (lf 882787996242837526) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5435957263) (lf 864785697394393132) (lf 5435957263) (lf 5435957263)) (node (lf 1482909) (lf 9371720695450234617886) (lf 1482909) (lf 1482909)) (node (lf 843811) (lf 7674476113383164837896) (lf 843811) (lf 843811)) (node (lf 3195149) (lf 91265371144230) (lf 3195149) (lf 3195149))) (node (node (lf 221195) (lf 954870336271843392) (lf 221195) (lf 221195)) (node (lf 48933166948361) (lf 9150449844055423057960) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915977) (lf 7674485122781442850828) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522881) (lf 1153035866970128452) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 85771570872336) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 9371810779537410097204) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 747678907909849108) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 42333143932933) (lf 1135014318951071772) (lf 42333143932933) (lf 42333143932933)) (node (lf 1482805) (lf 95667980976156) (lf 1482805) (lf 1482805)) (node (lf 6241820701) (lf 9372081006510169096264) (lf 6241820701) (lf 6241820701)) (node (lf 17249050861) (lf 1153055655092715542) (lf 17249050861) (lf 17249050861))) (node (node (lf 5570224147) (lf 878300895061114926) (lf 5570224147) (lf 5570224147)) (node (lf 2105537) (lf 7527136360068471586846) (lf 2105537) (lf 2105537)) (node (lf 1925315) (lf 675614715594063880) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 1044926379995103270) (lf 3440925) (lf 3440925))) (node (node (lf 122056462221454) (lf 954873085252239432) (lf 122056462221454) (lf 122056462221454)) (node (lf 12175328511995280900106) (lf 1135024765116842024) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943819) (lf 1153012773467504652) (lf 16040943819) (lf 16040943819)) (node (lf 3457357) (lf 1107999865461932102) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764803079) (lf 878300893047848976) (lf 4764803079) (lf 4764803079)) (node (lf 127554691580068) (lf 9150368766067990708240) (lf 127554691580068) (lf 127554691580068)) (node (lf 64327135043605) (lf 136351522422836) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672243) (lf 936830092259754004) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 6346382602072256233604) (lf 117658684211230) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424767508503) (lf 963880281889636380) (lf 65424767508503) (lf 65424767508503)) (node (lf 8523620447) (lf 9372081013107238862932) (lf 8523620447) (lf 8523620447)) (node (lf 141304359002305) (lf 1098968476816965668) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 14295474325) (lf 900818886352986164) (lf 14295474325) (lf 14295474325)) (node (lf 117111747322053) (lf 116558836432926) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 8707610875103090622472) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 127550328717368) (lf 3162407) (lf 3162407))) (node (node (lf 1351843) (lf 13690830915) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114947084) (lf 9297978762848117375020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598604) (lf 1153035863212032012) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3391835) (lf 1098992666073038928) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3195245) (lf 1153055660864077932) (lf 286739)) (node (lf 8412526040113556504708) (lf 1753155) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040845521) (lf 100067235512366) (lf 16040845521) (lf 16040845521)) (node (lf 16577896691) (lf 1153012773601722382) (lf 16577896691) (lf 16577896691))) (node (node (lf 9740205152083120300038) (lf 13087408144) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1433647) (lf 9371900831738748370960) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 9371846814931498893376) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 747680006213517334) (lf 2039929) (lf 2039929))) (node (node (lf 10671480971) (lf 864783498371137576) (lf 10671480971) (lf 10671480971)) (node (lf 66524816023593) (lf 6641584558137745408030) (lf 66524816023593) (lf 66524816023593)) (node (lf 17248821471) (lf 107760394485828) (lf 17248821471) (lf 17248821471)) (node (lf 3293443) (lf 1044925280483475492) (lf 3293443) (lf 3293443))) (node (node (lf 14429642887) (lf 13087719478) (lf 14429642887) (lf 14429642887)) (node (lf 57729259987013) (lf 9150395800859894513704) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 936823495189987336) (lf 16577798375) (lf 16577798375)) (node (lf 3211577) (lf 936856480001867844) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597587) (lf 3309943) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 16912769148) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1513262256791060552) (lf 139649654702126) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 112434676557187076642734132) (lf 675621311724306452) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 2885804043) (lf 900827138327379996) (lf 2885804043) (lf 2885804043)) (node (lf 3154452497) (lf 7084306414808068325404) (lf 3154452497) (lf 3154452497)) (node (lf 1810635) (lf 9372062987713613070400) (lf 1810635) (lf 1810635)) (node (lf 136905708437736) (lf 1062931982679851030) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10035389073414974177288) (lf 918828887084392492) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 2072733) (lf 98966650126366) (lf 2072733) (lf 2072733)) (node (lf 548899) (lf 7231763262812585050120) (lf 548899) (lf 548899)) (node (lf 3244303) (lf 140748628885542) (lf 3244303) (lf 3244303))) (node (node (lf 1279072873654468628) (lf 1008913531800387648) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 57729796874249) (lf 963880282694942760) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 666609716570521612) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227973) (lf 1098986069003272260) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 7084261372214724771856) (lf 31338833158153) (lf 31338833158153)) (node (lf 14295916691) (lf 9150485879449511854132) (lf 14295916691) (lf 14295916691)) (node (lf 9298276040563618513076) (lf 936830091722686484) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 81000834017453136398098436) (lf 878294296917508126) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 64325255864357) (lf 963869286773194780) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101305045) (lf 123158993305676) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902529086) (lf 7674593222366639472676) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 115458788458643) (lf 918829986596020270) (lf 115458788458643) (lf 115458788458643)) (node (lf 680003) (lf 9150449838557864919070) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 7231862342004387381256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 9003056034351061729318) (lf 3359007) (lf 3359007))) (node (node (lf 1843359) (lf 13423108168) (lf 1843359) (lf 1843359)) (node (lf 1925323) (lf 138549740404776) (lf 1925323) (lf 1925323)) (node (lf 68726792478765) (lf 140746884055052) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260753) (lf 134148203937862) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2617434119) (lf 864780748316999696) (lf 2617434119) (lf 2617434119)) (node (lf 127554691563656) (lf 9150395787665754980368) (lf 127554691563656) (lf 127554691563656)) (node (lf 117112149942421) (lf 7379562420672666271798) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204444672215) (lf 1071938082557329428) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7527046286980775231620) (lf 10603749406) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855654) (lf 7822338307344378200092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843423) (lf 16913186940) (lf 1843423) (lf 1843423)) (node (lf 141304224751841) (lf 882795692824231972) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 117110136283269) (lf 12080021539) (lf 117110136283269) (lf 117110136283269)) (node (lf 117111478853765) (lf 1117010365936238622) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 936823494652919816) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 114355115524152) (lf 3309863) (lf 3309863))) (node (node (lf 29139809902597) (lf 1135019269370642508) (lf 29139809902597) (lf 29139809902597)) (node (lf 121510062301381) (lf 9371810775139363586092) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413527748780) (lf 1153051256375050252) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3375457) (lf 9003074071839315427408) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 138552827994236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040845455) (lf 9371810776238875213870) (lf 16040845455) (lf 16040845455)) (node (lf 2007157) (lf 1098956382189060110) (lf 2007157) (lf 2007157))) (node (node (lf 11342520455) (lf 1143993478645571600) (lf 11342520455) (lf 11342520455)) (node (lf 7449468967) (lf 138548129792016) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769417) (lf 116561118134336) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528440295481) (lf 1153012774138593302) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11745353871) (lf 1008913530189774888) (lf 11745353871) (lf 11745353871)) (node (lf 516123) (lf 9150341752166807830558) (lf 516123) (lf 516123)) (node (lf 1153045214564942032) (lf 17180876888) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3547567) (lf 1153049058962374692) (lf 3547567) (lf 3547567))) (node (node (lf 7896026205551422750854) (lf 1144021519950659638) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 44535120453641) (lf 7527091329569755938856) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 1044909887320686600) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 1107993268392083524) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 17046986878) (lf 31338833174565) (lf 31338833174565)) (node (lf 15101206733) (lf 100067638165556) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576213) (lf 738671706507608084) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624270987) (lf 117658213703708) (lf 13624270987) (lf 13624270987)) (node (lf 4362444817) (lf 9150341751067296202780) (lf 4362444817) (lf 4362444817)) (node (lf 122060556353738) (lf 116561655005256) (lf 122060556353738) (lf 122060556353738)) (node (lf 1040507) (lf 1044917583902081046) (lf 1040507) (lf 1040507))) (node (node (lf 9731940489) (lf 1008900885470511148) (lf 9731940489) (lf 9731940489)) (node (lf 8523358271) (lf 7084369466302363254814) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 1152999579059339272) (lf 1990885) (lf 1990885)) (node (lf 3195157) (lf 8560172046994641551398) (lf 3195157) (lf 3195157))) (node (node (lf 121506572181645) (lf 13087801408) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912455598217) (lf 8265060171711282511912) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 1153003977374351372) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162439) (lf 1153049061109858372) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 878288798419763216) (lf 11074183301) (lf 11074183301)) (node (lf 7046897705) (lf 92368640737296) (lf 7046897705) (lf 7046897705)) (node (lf 8929188018558074372242) (lf 9150503893848021368884) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040562678857908) (lf 140747420925972) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 112711552835723) (lf 819744752982736926) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716797751741530132) (lf 7379562406379015110684) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14832804045) (lf 14363033684) (lf 14832804045) (lf 14832804045)) (node (lf 141304358953199) (lf 9002758795676143108132) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 29139004465157) (lf 11678277678) (lf 29139004465157) (lf 29139004465157)) (node (lf 1613893) (lf 109961766567966) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 8707601867903835865096) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 1153055656166457382) (lf 3490079) (lf 3490079))) (node (node (lf 1581201) (lf 1117002671837872200) (lf 1581201) (lf 1581201)) (node (lf 59928820162635) (lf 95669054717996) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429720636300764741676) (lf 8560172032700990390284) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3424597) (lf 140753058463814) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10134560903) (lf 918813493921603600) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 100065222246416) (lf 1417261) (lf 1417261)) (node (lf 990909030104334484) (lf 9150485880549023481910) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775308983) (lf 9076861015148939018260) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 17043571204103) (lf 1135014319085289502) (lf 17043571204103) (lf 17043571204103)) (node (lf 12282282134) (lf 8265096193911231774748) (lf 12282282134) (lf 12282282134)) (node (lf 14967038111) (lf 139653010145376) (lf 14967038111) (lf 14967038111)) (node (lf 1157564759124410592) (lf 90165859631140) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 30238650327047) (lf 1135014320561684532) (lf 30238650327047) (lf 30238650327047)) (node (lf 8412670172896167502018) (lf 138549069316126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1098953083654176776) (lf 15369543845) (lf 15369543845)) (node (lf 3326251) (lf 140751447654456) (lf 3326251) (lf 3326251))) (node (node (lf 88255274414894044227608610) (lf 1008922877850550356) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 121510062301325) (lf 9298113870836938735660) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718443) (lf 666610813934665742) (lf 17114718443) (lf 17114718443)) (node (lf 3514795) (lf 1099005860212703320) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 140753863868504) (lf 155653)) (node (lf 95119098552453) (lf 1117009263874179139) (lf 95119098552453) (lf 95119098552453)) (node (lf 8707854109071898132676) (lf 136350985551916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 738668408912248846) (lf 16040911023) (lf 16040911023))) (node (node (lf 747680011046158471) (lf 117658684096528) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 3020201997) (lf 9371846788543219826704) (lf 3020201997) (lf 3020201997)) (node (lf 135804116164759) (lf 136351656640566) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805189939383) (lf 7674584207470803320854) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 96216999387275) (lf 878296496611885096) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772813353) (lf 1144031963566293020) (lf 31339772813353) (lf 31339772813353)) (node (lf 12986944728738600517712) (lf 882780302010253320) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 936838888352776228) (lf 3162371) (lf 3162371))) (node (node (lf 1252030385236402182) (lf 954863187500105782) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1468213065706651654) (lf 94569274638376) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 7986864231) (lf 8560172030501967134728) (lf 7986864231) (lf 7986864231)) (node (lf 3326259) (lf 1099005860212703288) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 15033172035) (lf 127005338443943) (lf 127005338443943)) (node (lf 130856783577230) (lf 116559910174766) (lf 130856783577230) (lf 130856783577230)) (node (lf 66528305913909) (lf 936826793724870670) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11342585993) (lf 783712101566103580) (lf 11342585993) (lf 11342585993)) (node (lf 15973343398) (lf 6715326497336932417564) (lf 15973343398) (lf 15973343398)) (node (lf 1549304248956297288) (lf 14362869824) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 66527500640313) (lf 1098960780235571222) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 44531361898509) (lf 1144021519011135528) (lf 44531361898509) (lf 44531361898509)) (node (lf 1581213) (lf 94568603549726) (lf 1581213) (lf 1581213)) (node (lf 876647) (lf 630578718380752904) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 882796790993584166) (lf 3293449) (lf 3293449))) (node (node (lf 10067542152) (lf 954868679756480547) (lf 10067542152) (lf 10067542152)) (node (lf 57729796874309) (lf 963875884648366120) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 1153055654153191432) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408193) (lf 8781587035567761784900) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (node (lf 7046766631) (lf 1144052856904466556) (lf 7046766631) (lf 7046766631)) (node (lf 123709085556937) (lf 7822284277342989189172) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641205973) (lf 8707601874500905631764) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 42333143965709) (lf 10469531676) (lf 42333143965709) (lf 42333143965709)) (node (lf 7717953587) (lf 963864888726618140) (lf 7717953587) (lf 7717953587)) (node (lf 6510321693) (lf 136352864600136) (lf 6510321693) (lf 6510321693)) (node (lf 1711436586065690716) (lf 9003056025554968707094) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1204243) (lf 1135001675037114412) (lf 1204243) (lf 1204243)) (node (lf 8523341855) (lf 9297978755151535980574) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 7674512142180183867400) (lf 1892547) (lf 1892547)) (node (lf 3326231) (lf 936839987864404006) (lf 3326231) (lf 3326231))) (node (node (lf 10551960982613777399822) (lf 1144019866924638272) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 127556839309448) (lf 9150539916047970631720) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315742795) (lf 1153011673955860492) (lf 7315742795) (lf 7315742795)) (node (lf 3342663) (lf 1044949469739221062) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006706695) (lf 774698305241579536) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402121) (lf 9150359758868735950864) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327403610181) (lf 123157382692916) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798732086666477846630) (lf 1044916484390305812) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 112711552868493) (lf 918821190502998046) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638441930791) (lf 105563585773596) (lf 34638441930791) (lf 34638441930791)) (node (lf 16980353181) (lf 136353669906516) (lf 16980353181) (lf 16980353181)) (node (lf 140204243271902) (lf 90165859516452) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14295408787) (lf 864790088797028387) (lf 14295408787) (lf 14295408787)) (node (lf 97926681079912863791333380) (lf 112160789856286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 7674593206973476683784) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 140750642249784) (lf 3260709) (lf 3260709))) (node (node (lf 319523) (lf 117661435977804) (lf 319523) (lf 319523)) (node (lf 59928820162573) (lf 98967589650476) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 8560226075896518934540) (lf 139104127590573) (lf 139104127590573)) (node (lf 3293529) (lf 140753998102598) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 548871) (lf 3260777) (lf 9076870070726705397868) (lf 548871)) (node (lf 6641602578041397330052) (lf 1144030866671910996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8707854107422429315212) (lf 7822230230848925761582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 8781388847497343172622) (lf 7986913395) (lf 7986913395))) (node (node (lf 9740205138888510980100) (lf 9663963152) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611185293) (lf 116557896908816) (lf 11611185293) (lf 11611185293)) (node (lf 1108007568553951382) (lf 109964048269376) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9150697582724241866934) (lf 9002749780780306956310) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 96217938927759) (lf 819747502097350696) (lf 96217938927759) (lf 96217938927759)) (node (lf 66524279136297) (lf 139648446742556) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585320401457315920) (lf 882787998591647766) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227907) (lf 9002947946860493013028) (lf 3227907) (lf 3227907))) (node (node (lf 12282224791) (lf 12214255651) (lf 12282224791) (lf 12282224791)) (node (lf 1646665) (lf 7527082322370501181480) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1044909887320539144) (lf 7986798631) (lf 7986798631)) (node (lf 3408183) (lf 140753461166136) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3211639) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 16644333688) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388905489) (lf 123156980039726) (lf 44535388905489) (lf 44535388905489)) (node (lf 112434676557187077582389300) (lf 1153056754067488782) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7379454313395251101828) (lf 878301993364799516) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362461229) (lf 6346436651858344083484) (lf 4362461229) (lf 4362461229)) (node (lf 104576584825608356753915930) (lf 138551351017536) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956283625) (lf 1153029266813255702) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1140957193) (lf 878307491996762156) (lf 1140957193) (lf 1140957193)) (node (lf 2072757) (lf 95668115193886) (lf 2072757) (lf 2072757)) (node (lf 942187) (lf 630578720528236552) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 1044926379994841126) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 117660629598243) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 9298023796645367906344) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 639588118806249484) (lf 128108608430249) (lf 128108608430249)) (node (lf 3547567) (lf 1044942872669519940) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 3825541157) (lf 9150287701274697891856) (lf 3825541157) (lf 3825541157)) (node (lf 12470512450370236071954) (lf 7527172400960118521908) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 139104664330421) (lf 8560036929110215540756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 42334217805837) (lf 1144000075715338268) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579221) (lf 7379508363183486566428) (lf 31339638579221) (lf 31339638579221)) (node (lf 8389369933) (lf 8265096220299510841420) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609204256988) (lf 747687701855387684) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10134659219) (lf 819750794189783086) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 7822284265248361283614) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1153003977105915912) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 1062940778773020710) (lf 3473693) (lf 3473693))) (node (node (lf 1302685) (lf 117661166534723) (lf 1302685) (lf 1302685)) (node (lf 1679563) (lf 123156577386536) (lf 1679563) (lf 1679563)) (node (lf 130857723322570) (lf 882782497342423052) (lf 130857723322570) (lf 130857723322570)) (node (lf 3178833) (lf 140751447654470) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1543626759) (lf 819744752043212816) (lf 1543626759) (lf 1543626759)) (node (lf 1044928033423917192) (lf 7527082309176361648144) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102762974726248130400632900) (lf 138550545711156) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775538391) (lf 9002947938064399990804) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7526974222789667537028) (lf 117660831694878) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424633258007) (lf 109961632350236) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510338079) (lf 15034138720) (lf 6510338079) (lf 6510338079)) (node (lf 141304358969569) (lf 140748494667812) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 12147925125) (lf 900827139937992756) (lf 12147925125) (lf 12147925125)) (node (lf 125907840344261) (lf 9298113863140357341214) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 1153012773199069192) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 129749620408376) (lf 3211559) (lf 3211559))) (node (node (lf 1368227) (lf 13691805772) (lf 1368227) (lf 1368227)) (node (lf 114912724082885) (lf 7527136367765052981292) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930598572) (lf 1062926485121859596) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3490139) (lf 140751447720016) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3244397) (lf 1153056760375722092) (lf 548883)) (node (lf 1368103) (lf 1753283) (lf 1368103) (lf 1368103)) (node (lf 14966988943) (lf 7379562416274619760686) (lf 14966988943) (lf 14966988943)) (node (lf 16443662547) (lf 882783596854050830) (lf 16443662547) (lf 16443662547))) (node (node (lf 9740205152083120300036) (lf 1116971880478695440) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3154468903) (lf 14362476560) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 7822338327135587500096) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440393833) (lf 747680007421476886) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745222795) (lf 918841537642201128) (lf 11745222795) (lf 11745222795)) (node (lf 11511308765289750364200) (lf 7084306415907579953182) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15101305041) (lf 1107993268728021060) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 1107975676206186532) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 1135014320695902262) (lf 14429905047) (lf 14429905047)) (node (lf 40136939708425) (lf 9297969753449839362088) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 8560226073697495678984) (lf 15638257831) (lf 15638257831)) (node (lf 3277113) (lf 107758045675588) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3342711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 16912449603) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396644407632368042000) (lf 9298276001523035996206) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104933028083) (lf 675621313871790100) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033287691) (lf 918820090991370268) (lf 5033287691) (lf 5033287691)) (node (lf 4362461201) (lf 963862689703329820) (lf 4362461201) (lf 4362461201)) (node (lf 1827027) (lf 9372081002112122585152) (lf 1827027) (lf 1827027)) (node (lf 140754200477928) (lf 140747555258390) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 79724190736521) (lf 918841537910636588) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362592311) (lf 9150395795362336374814) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 639585918575034376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326223) (lf 882796791127900198) (lf 3326223) (lf 3326223))) (node (node (lf 1279072873654468620) (lf 12885426211) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 57730333745161) (lf 109962437656616) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835670185) (lf 8707529812508821061644) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260741) (lf 1107993268392230980) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000375941) (lf 734172510832263184) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 7526983229984559317008) (lf 57728185999397) (lf 57728185999397)) (node (lf 16309215443) (lf 9298059832039456702516) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040563618382004) (lf 81369766494228) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 95117487743115) (lf 774708756708950046) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864341) (lf 98966515908636) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101305037) (lf 136353133035596) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902398014) (lf 747687704002871332) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1220629) (lf 954858784151855150) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 9298023791147809767454) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 7674584199774221926408) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 1153049059096592422) (lf 3408159) (lf 3408159))) (node (node (lf 1286289) (lf 13422362691) (lf 1286289) (lf 1286289)) (node (lf 1663115) (lf 139649252048936) (lf 1663115) (lf 1663115)) (node (lf 68726792429645) (lf 882782497476739084) (lf 68726792429645) (lf 68726792429645)) (node (lf 3342675) (lf 135247849783366) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4764917767) (lf 864770297789153296) (lf 4764917767) (lf 4764917767)) (node (lf 3020251147) (lf 9297969740255699828752) (lf 3020251147) (lf 3020251147)) (node (lf 121510330671253) (lf 105565330604086) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672183) (lf 1098959680724205588) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7527046286980976582788) (lf 13087522846) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93696104730989123407855638) (lf 8265060165114212745244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114603743) (lf 17047404670) (lf 17114603743) (lf 17114603743)) (node (lf 141304224751809) (lf 8560172045895129923620) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 7822230220957683957892) (lf 12080930868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 125907571875973) (lf 1144031963700510750) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 74772696727560) (lf 15906676901) (lf 15906676901)) (node (lf 3326247) (lf 1044949469739221048) (lf 3326247) (lf 3326247))) (node (node (lf 29140078338053) (lf 1144026468625399884) (lf 29140078338053) (lf 29140078338053)) (node (lf 130306155323589) (lf 109962706092076) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1153052355886694412) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 9076861048134287851600) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 139652339056707) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130856783577290) (lf 109962840309806) (lf 130856783577290) (lf 130856783577290)) (node (lf 68727329415253) (lf 140747018272782) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13490004103) (lf 878288799225069596) (lf 13490004103) (lf 13490004103)) (node (lf 7449468943) (lf 139647641436176) (lf 7449468943) (lf 7449468943)) (node (lf 12691900407449987481672) (lf 9150539929242110165056) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528440164409) (lf 82468070162454) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 6420178585566483398790) (lf 11275624488) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1007679) (lf 9297915704756752678942) (lf 1007679) (lf 1007679)) (node (lf 843877) (lf 5239505895649074839560) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 9076861023945032040484) (lf 3383707) (lf 3383707))) (node (node (lf 1237141) (lf 900825483422752832) (lf 1237141) (lf 1237141)) (node (lf 57730333745223) (lf 7822239234749645635624) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 140746615881736) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 140750642266180) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 17046683715) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432081) (lf 9297978767246163886132) (lf 14027432081) (lf 14027432081)) (node (lf 134706483601589) (lf 738671707447132180) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 111060205011083) (lf 117660831678492) (lf 111060205011083) (lf 111060205011083)) (node (lf 4362412049) (lf 9371702679952213475356) (lf 4362412049) (lf 4362412049)) (node (lf 1810525) (lf 9298113886230101524552) (lf 1810525) (lf 1810525)) (node (lf 1007731) (lf 1062931982679998486) (lf 1007731) (lf 1007731))) (node (node (lf 114908697043081) (lf 11543085091) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228309023) (lf 7527091324072197799966) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 6051198663690790535176) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 1153029267886997542) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 1116998268757762112) (lf 1302559) (lf 1302559)) (node (lf 128106595131529) (lf 112161460944936) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150634525732254580904) (lf 6125057699778824273932) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211591) (lf 9076861041537218084932) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 756683904920084496) (lf 13221666949) (lf 13221666949)) (node (lf 7046766601) (lf 9150341744470226436112) (lf 7046766601) (lf 7046766601)) (node (lf 1744981) (lf 8265096207105371308084) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 7674728321559367811092) (lf 2023543) (lf 2023543))) (node (node (lf 95117487743109) (lf 878301993499017246) (lf 95117487743109) (lf 95117487743109)) (node (lf 134152566636692) (lf 7527136358968959959068) (lf 134152566636692) (lf 134152566636692)) (node (lf 16980353237) (lf 1135024768069632084) (lf 16980353237) (lf 16980353237)) (node (lf 1153061708850118878) (lf 1153012775078117412) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 46731190509573) (lf 11677491246) (lf 46731190509573) (lf 46731190509573)) (node (lf 46734412161093) (lf 9150485867354883948574) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1153011673687425032) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 107756837699640) (lf 3522847) (lf 3522847))) (node (node (lf 1843345) (lf 1135017070347386952) (lf 1843345) (lf 1843345)) (node (lf 44535388921869) (lf 9297942734051098345516) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639757) (lf 1153029266142167052) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539285) (lf 1108015258624950342) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208302727) (lf 918841536031588368) (lf 11208302727) (lf 11208302727)) (node (lf 3020251173) (lf 9150404794865009737744) (lf 3020251173) (lf 3020251173)) (node (lf 1098999269653364884) (lf 112162400469046) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310421719) (lf 1153055654958497812) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 25840603766799) (lf 1144003926154002462) (lf 25840603766799) (lf 25840603766799)) (node (lf 16510279846) (lf 116558702215196) (lf 16510279846) (lf 16510279846)) (node (lf 2089183) (lf 9298276029010826690656) (lf 2089183) (lf 2089183)) (node (lf 1157564759124410560) (lf 1044925280483328036) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 10256632915856606773254) (lf 1144013269854871604) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7822338331541218279556) (lf 139648580960286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 140746615619592) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 127550328864824) (lf 3178801) (lf 3178801))) (node (node (lf 88255274378863047984037892) (lf 14227767331) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 1008923975818674220) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485231) (lf 6051207674188580175886) (lf 140203773485231) (lf 140203773485231)) (node (lf 3539297) (lf 140753058463832) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 548869) (lf 3342691) (lf 9076861061328427384936) (lf 548869)) (node (lf 125905692598437) (lf 1117009268907638868) (lf 125905692598437) (lf 125905692598437)) (node (lf 8117504253868195217548) (lf 138550008840236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718383) (lf 7674584203072756809742) (lf 17114718383) (lf 17114718383))) (node (node (lf 1122313) (lf 117657408397328) (lf 1122313) (lf 1122313)) (node (lf 7315234853) (lf 963882480107618320) (lf 7315234853) (lf 7315234853)) (node (lf 135804653068439) (lf 138550679928886) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372063017957968363734) (lf 738672808166719510) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 9731956875) (lf 810740295393411107) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136309) (lf 123155772080156) (lf 66524279136309) (lf 66524279136309)) (node (lf 12986944728738600517712) (lf 74775045652488) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 8560226089090658467876) (lf 3187075) (lf 3187075))) (node (node (lf 10671546515) (lf 954863182198366262) (lf 10671546515) (lf 10671546515)) (node (lf 12027736542807803314182) (lf 95668786282536) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 1153029265873731592) (lf 7449927751) (lf 7449927751)) (node (lf 3391797) (lf 140753058463800) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3195253) (lf 1335431) (lf 1335431)) (node (lf 100616656707719) (lf 15033983072) (lf 100616656707719) (lf 100616656707719)) (node (lf 130856783528078) (lf 9298113871936450363438) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727329300565) (lf 140747018534926) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13490069641) (lf 878297595318222876) (lf 13490069641) (lf 13490069641)) (node (lf 15973343374) (lf 7084261378811794538524) (lf 15973343374) (lf 15973343374)) (node (lf 778333) (lf 1135024766727454784) (lf 778333) (lf 778333)) (node (lf 141303956300021) (lf 140747555143702) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1140973577) (lf 878297596391964716) (lf 1140973577) (lf 1140973577)) (node (lf 2072769) (lf 9150359766565317345310) (lf 2072769) (lf 2072769)) (node (lf 942183) (lf 7231754255613330292744) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 91264163184678) (lf 3326217) (lf 3326217))) (node (node (lf 237595) (lf 954868685058244672) (lf 237595) (lf 237595)) (node (lf 44535120437257) (lf 8265006128515753967656) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757367775272) (lf 1153056753664835592) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3440961) (lf 9002947964452679057476) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174537) (lf 6641530507245635469328) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724066449) (lf 963875885453672500) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905641205941) (lf 747678905762365460) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 42334217707533) (lf 13087506460) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691405331) (lf 94568469331996) (lf 3691405331) (lf 3691405331)) (node (lf 6241820749) (lf 138551887888456) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675347548) (lf 9076861016248450646038) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1543675923) (lf 1135014320024813612) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 9371765731446508404766) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1153002877594271752) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 8560226090190170095654) (lf 3375389) (lf 3375389))) (node (node (lf 10671546511) (lf 918844288233209928) (lf 10671546511) (lf 10671546511)) (node (lf 127557309112456) (lf 1008923975550238760) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040960235) (lf 7674593209172499939340) (lf 16040960235) (lf 16040960235)) (node (lf 3457353) (lf 1062963868517138502) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1543577607) (lf 878296495001272336) (lf 1543577607) (lf 1543577607)) (node (lf 128104447385737) (lf 9297933711458680799248) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933972254741) (lf 9150593965840568942644) (lf 48933972254741) (lf 48933972254741)) (node (lf 113039213253971786519593014) (lf 1098959680724058132) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 112711552835717) (lf 918841536971112478) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 9298023790048298139676) (lf 31339772698647) (lf 31339772698647)) (node (lf 9298167940976408625308) (lf 138552693194836) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304359002361) (lf 1044925280483213348) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 117110136283283) (lf 864790088998453300) (lf 117110136283283) (lf 117110136283283)) (node (lf 97926681115941660810297348) (lf 9150503881753393463326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 747672310840082440) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 114354578571320) (lf 3309861) (lf 3309861))) (node (node (lf 352291) (lf 1008918479804039244) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 7822239236948668891180) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 8707800028486463782924) (lf 130307497500845) (lf 130307497500845)) (node (lf 3342681) (lf 1044949469739286608) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155659) (lf 3309929) (lf 1153052362329145452) (lf 155659)) (node (lf 8412490009117514285188) (lf 123159665205344) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8707854109071898083468) (lf 98967723868206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679251) (lf 9076536752677232869390) (lf 7852679251) (lf 7852679251))) (node (node (lf 79791760605864921497911300) (lf 10939924496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 9150539902853831098384) (lf 130303739076749) (lf 130303739076749)) (node (lf 135254360342678) (lf 9150485886046581620800) (lf 135254360342678) (lf 135254360342678)) (node (lf 9372063017957162926262) (lf 1153011674626949142) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10671497359) (lf 878301994170105896) (lf 10671497359) (lf 10671497359)) (node (lf 35737953542185) (lf 9298275991627431346204) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585320401323098192) (lf 90168208441380) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260675) (lf 9076734923155465437220) (lf 3260675) (lf 3260675))) (node (node (lf 14429708439) (lf 12215148598) (lf 14429708439) (lf 14429708439)) (node (lf 44535120453701) (lf 8264952085320225423400) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 1098953083654291464) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 140753863868472) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447522) (lf 16643981379) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53331750395921) (lf 136351119769646) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434676557187077582258228) (lf 6051207677487115059220) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1138699) (lf 864780749122306076) (lf 1138699) (lf 1138699)) (node (lf 3154485265) (lf 6641584557038233780252) (lf 3154485265) (lf 3154485265)) (node (lf 1827037) (lf 139650862661696) (lf 1827037) (lf 1827037)) (node (lf 1153058410315284712) (lf 82469278236694) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5435957261) (lf 900814488306475052) (lf 5435957261) (lf 5435957261)) (node (lf 1417373) (lf 9371729702649489375262) (lf 1417373) (lf 1417373)) (node (lf 876611) (lf 9002641686692668473352) (lf 876611) (lf 876611)) (node (lf 3293453) (lf 1062940778772758566) (lf 3293453) (lf 3293453))) (node (node (lf 1279038238836817932) (lf 117660630409280) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57730333810761) (lf 9371810772940340330536) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835899593) (lf 666609714423037964) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178821) (lf 1062957271447437380) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 2751766537) (lf 9297861653864642740240) (lf 2751766537) (lf 2751766537)) (node (lf 14430150867) (lf 7822320306140008218676) (lf 14430150867) (lf 14430150867)) (node (lf 134705544077493) (lf 882786895388934164) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 81000834017446539126980612) (lf 1144021518205829148) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864371) (lf 7527082315773431414812) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241755165) (lf 116561923440716) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 7231871364596804927524) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 864786796906020910) (lf 14161191059) (lf 14161191059)) (node (lf 581699) (lf 963875883977277470) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 6125057697579801018376) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 140748629147686) (lf 3490077) (lf 3490077))) (node (node (lf 1302673) (lf 117661167542344) (lf 1302673) (lf 1302673)) (node (lf 15772262603) (lf 9298167911833444024360) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 936825693676175372) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 127550328864838) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2617368583) (lf 819734301515366416) (lf 2617368583) (lf 2617368583)) (node (lf 1044928033423917192) (lf 7822230214356251344912) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102762089264516544363790356) (lf 139650057355316) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775538359) (lf 1044916484390453268) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7527046280383705464964) (lf 1008913529518686238) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 9298059818845317169180) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523603999) (lf 1117015867252473952) (lf 8523603999) (lf 8523603999)) (node (lf 141304358969537) (lf 882795691616272420) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 14295408773) (lf 117659824316468) (lf 14295408773) (lf 14295408773)) (node (lf 112713432342661) (lf 9371900839435329765406) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 882780298319167496) (lf 15638241445) (lf 15638241445)) (node (lf 3227943) (lf 134148203790392) (lf 3227943) (lf 3227943))) (node (node (lf 1351717) (lf 1117004870861127756) (lf 1351717) (lf 1351717)) (node (lf 130305886871749) (lf 7822284272944942678060) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 140746884317196) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3539291) (lf 8707908152260916215888) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 1153056760912593012) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 136353804124227) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040730767) (lf 7822284274044454305838) (lf 16040730767) (lf 16040730767)) (node (lf 16577880275) (lf 936826793187803150) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731907719) (lf 1134986279256612880) (lf 9731907719) (lf 9731907719)) (node (lf 3154468879) (lf 123154966773776) (lf 3154468879) (lf 3154468879)) (node (lf 66526963769429) (lf 112163071557696) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393817) (lf 8560036930209727168534) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10671480967) (lf 117660831776808) (lf 10671480967) (lf 10671480967)) (node (lf 11511308769138242404392) (lf 963862689837547550) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 17248821469) (lf 135248185573446) (lf 17248821469) (lf 17248821469)) (node (lf 3416479) (lf 140748494929956) (lf 3416479) (lf 3416479))) (node (node (lf 118209782145171) (lf 1144014371850010678) (lf 118209782145171) (lf 118209782145171)) (node (lf 48933703852103) (lf 9371756729744811786280) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 9002947931467330224136) (lf 16577847527) (lf 16577847527)) (node (lf 3309881) (lf 1044942872669372484) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 16913031292) (lf 1384489) (lf 1384489)) (node (lf 1513254010118275088) (lf 7379517383576880857140) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 136905641320661) (lf 9002686729286012026900) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9597722763) (lf 918841536836894748) (lf 9597722763) (lf 9597722763)) (node (lf 4362444841) (lf 8264898035527627112476) (lf 4362444841) (lf 4362444841)) (node (lf 1827019) (lf 112163608428616) (lf 1827019) (lf 1827019)) (node (lf 140754200461544) (lf 936831191771381782) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 9731956873) (lf 954857684640227372) (lf 9731956873) (lf 9731956873)) (node (lf 4362592303) (lf 9297969747952281223198) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 7674485120582419595272) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 7674728331454972461094) (lf 3457297) (lf 3457297))) (node (node (lf 10537312397) (lf 12886237248) (lf 10537312397) (lf 10537312397)) (node (lf 99135754527523827993837576) (lf 9150485872852442087464) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1117020816129425608) (lf 7674521151578461880332) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293509) (lf 140750642413636) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074117765) (lf 702640711203520528) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 86871082516496) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430134419) (lf 9371846808334429126708) (lf 14430134419) (lf 14430134419)) (node (lf 9150688575524852891828) (lf 1044916484390191124) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 112709673787531) (lf 878296495940796446) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987297813) (lf 8264961085922410414108) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980386013) (lf 138552156323916) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544365527102) (lf 8560036937906308562980) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29139004465171) (lf 117659421663278) (lf 29139004465171) (lf 29139004465171)) (node (lf 1663171) (lf 9371810767442782191646) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 738665111585325064) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 9076861025044543668262) (lf 3440927) (lf 3440927))) (node (node (lf 1581213) (lf 13423370312) (lf 1581213) (lf 1581213)) (node (lf 15772246155) (lf 9298275998224501112872) (lf 15772246155) (lf 15772246155)) (node (lf 68726792429613) (lf 7674728317161321299980) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375445) (lf 17180590150) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4765048839) (lf 900809545336029200) (lf 4765048839) (lf 4765048839)) (node (lf 7181017131) (lf 9371756716550672252944) (lf 7181017131) (lf 7181017131)) (node (lf 134704470204565) (lf 9371810780636921724982) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775440087) (lf 140747421188116) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1171471) (lf 1116999920575774750) (lf 1171471) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 112160655638556) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827031) (lf 136354475212896) (lf 1827031) (lf 1827031)) (node (lf 141304224555201) (lf 1153029267752779812) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1237015) (lf 12080144436) (lf 1237015) (lf 1237015)) (node (lf 117111747289221) (lf 123155906297886) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1044909887320424456) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 1062963868517138488) (lf 3162411) (lf 3162411))) (node (node (lf 55528894341157) (lf 117661971939395) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724033677) (lf 112161729380396) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648378493627318318) (lf 1153055654421626892) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3473761) (lf 1153051260938453072) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 139652339622014) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 122059750981774) (lf 9298059828740921819182) (lf 122059750981774) (lf 122059750981774)) (node (lf 68727329415221) (lf 7674728318260832927758) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731907717) (lf 756694358065217564) (lf 9731907717) (lf 9731907717)) (node (lf 25841409253391) (lf 9298275985030361579536) (lf 25841409253391) (lf 25841409253391)) (node (lf 1549291054346960968) (lf 9298113881832055013440) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 66528306077785) (lf 936831191234314262) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1187857) (lf 1134999476013858856) (lf 1187857) (lf 1187857)) (node (lf 11585104751532353863706) (lf 9371702681051725103134) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 942181) (lf 5460866824533992112136) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 1153051257985663012) (lf 3178761) (lf 3178761))) (node (node (lf 10134659209) (lf 900827140743299136) (lf 10134659209) (lf 10134659209)) (node (lf 48933166964745) (lf 8264961092519480180776) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196222757368004680) (lf 1153049057083326472) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522875) (lf 936856480538820676) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 17047249022) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101206729) (lf 9371765743541136310324) (lf 15101206729) (lf 15101206729)) (node (lf 139104933028069) (lf 7674584206371291693076) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1155085) (lf 1008913529384468508) (lf 1155085) (lf 1155085)) (node (lf 1369119578441187344) (lf 7084324429206577840156) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 6510321749) (lf 9371900862525073948744) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 1071939182068957206) (lf 2072701) (lf 2072701))) (node (node (lf 14026940557) (lf 11544059948) (lf 14026940557) (lf 14026940557)) (node (lf 8523341879) (lf 963870386419056670) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 6124985639985762959368) (lf 1876131) (lf 1876131)) (node (lf 3162391) (lf 91265371258918) (lf 3162391) (lf 3162391))) (node (node (lf 10551816850382935736334) (lf 1135012667535654947) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 128107132035209) (lf 963886879764807720) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129196200) (lf 738667308461096972) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3227975) (lf 1153051260133146692) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221798021) (lf 756694357259911184) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 6641602564839673528336) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327403610195) (lf 116560312827956) (lf 64327403610195) (lf 64327403610195)) (node (lf 69827109511223) (lf 882786896731209748) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 112709673787525) (lf 864780749256523806) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 7822284264148849655836) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 123159530176596) (lf 14832803997) (lf 14832803997)) (node (lf 140754603131118) (lf 882795691481956388) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 46732801187861) (lf 1116988373153112110) (lf 46732801187861) (lf 46732801187861)) (node (lf 42336097181701) (lf 9298059819944828796958) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852630117) (lf 747672308692598792) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 936856480001851448) (lf 3178789) (lf 3178789))) (node (node (lf 1843393) (lf 1144024264971190339) (lf 1843393) (lf 1843393)) (node (lf 59928551710733) (lf 7084360466799689891884) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639725) (lf 76971720097804) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178841) (lf 140753326932038) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10134610055) (lf 954852740864573456) (lf 10134610055) (lf 10134610055)) (node (lf 3020251149) (lf 105562780467216) (lf 3020251149) (lf 3020251149)) (node (lf 1098995421161226388) (lf 116560447045686) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135805995245751) (lf 6125057705276382412822) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 25840603750411) (lf 1144021518340046878) (lf 25840603750411) (lf 25840603750411)) (node (lf 16510279830) (lf 9298113862040845713436) (lf 16510279830) (lf 16510279830)) (node (lf 1826975) (lf 138555109113976) (lf 1826975) (lf 1826975)) (node (lf 1157564759124213952) (lf 1098968476817080356) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1252017190627065862) (lf 1144021519816441908) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 8412634141899923931268) (lf 9372080983420424912926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 882780298453483528) (lf 7449944167) (lf 7449944167)) (node (lf 3162419) (lf 129749620555832) (lf 3162419) (lf 3162419))) (node (node (lf 88255274414891845003001860) (lf 14228414548) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306960629957) (lf 14362705964) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 6125057700878335901710) (lf 16040943791) (lf 16040943791)) (node (lf 3162467) (lf 1108015258624950360) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p29815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b46e0803f00763bc471f840307094436035911f0121021e77c80871da601a48a08ee300d2443289bc4f7097544360488005221a44ac742510d80d20b9c0c184918e862074248510ba1a63c2e89b87ba810f3be40f68f090b260d3c0358087046208cc16f82f91d0a442c048800503061d0c40e87c10712161c0938f0b0542381a885c2930e4e1e8440f81271c0e0a8478585c30b0e17da3d8c58721a10e1602a811f024e44347034087823e049c0968e07010e370211ac1b700aa03b2043cf0500d6164c04382351de20f0c01f85b7012215ac3908f0d10761ec48914235816e0d3c0f6859306aa15b402c85b7006a442c0a282350d1e0b7c17c81bd1d0a05f41c28744a2bf16542dc515d8cd6154a89dd1512275456e39391598f4220d28abc83b100214d28aac1ed0465454e2b685bca2a30964771514f805603ca788cf0d0d5a3c4286ac1e500d202562c690d48127024c0008094a29b0ba43f88773228d449e89385eaa2971d243aa5149807e448a8a3c1e50b1e08728a2c29904350e163d087c50709450e035809322831c9c3d087c521a544fe1a79104a27b1aac788513b9df201ac890481190221dd2880c2e70d420b548579100a27344940485137907244d638f8090a26741743de51318fe21dca2a4c5490c1144be868912da1722022895c03b033a38fa894c29b0435449e2a48650a2470d342b1846506cd442e11b83c31aaa0e3477c91231e163be42c3806b069e0e243dd88390e3e02440498037000a00ec88581271c7e06dc703911b037a071c8848e84a24b1c9c3d087c521a1448e6aa806b0542381c09391218126447e39387a10f8a44761a78384a237047c0938e0721b20a8487583f1083a0c8c27981e089230d3c3e08384891f123c25a8490a23301740d25117825a022a88ac44f0919444e0d18e3ea223119c1b3510fa20a441e8838182a0530d54814510d836e4362408c7a110221682885c03d00723702884c34f071205fc883d0f70f8144162c583888e4b1fc4392510380da02c400b50b583c642d2880c1e521fd1cce4178732a1ff160c039821ca1fb07940a382e7043a43ee0c190f98ee243de40e874282e708240b982dca1eb06a435d84eb068a1b5480d81c2a1e713dc244465b877215b42db4655879a107a2f9c65b0a7619522f8c5f30a7217c205dc425083a02ec08e50f18b021692877c57b042511ce23984baa1d702dc07550e78c26194a871d0e321d6439c7f350ed8a6e14e430450eba1c63dd2874c573080617ca873c6a31fe143963d0881083fb078c021828b03f9438e8718feb0d423dca871c6a50d3e3de2870c61321b51a3e05b811c8d171a2c2a1868ea1bf07b486ec59b04691e7e18f87ad0f3d1e3e41b878ea1b7165c36d8688a1b302dc07648279076209a86bc6db0c11430e03590c2a1ab0ba410e50d38b1e43461a78386a19f1d94415c81d105543363d5871e952313cc20f4a6f952229d43108a6e9523188c3128a90a197023c3b0c76110761c82864c7ab1011431e41c877ca18b42e43e650c3869e0e1c04790c18f7620e438f50bf88da210c3edc8370fb542f6303811d083d42ee2c885b8907f005c3af88390e091c5e41f87170fea14221b2c34d06c942e641c87baa16f078c0fe46158c2a12ea85ac2d10aba011c0ff50b38ab60ea42d250b183ca01cc173821b215f0c543b588390f2142b60c784fb039503d628086e281e303c400d80f4a157136c1b58406a15313e434186e08c77192c31d8552a14f176436250a58ff21fec3d450a3897e125428250a1834e142423481b2a13f13f42fd86e2a13b01741be470b802e1c2c384509b8cd61b8425a8618a133142c36b909790961fca828c00d0002414284ac56d06f5424e2b782630b7542463418700a11f140c0f0508d8b2a08ca845c56b0b71422626d840aa10f192435947e38ed21e4a388c7110fc6128a3cac81d0f2942161aa81eb00be00d2841c4db09751cee41d873a902f20e440b50818642078283fc57b00be0dfa3dbc7f10f6d41f63f0876990761d8238ac7150ed14146251905106cd41ee4069079903a1f8a83bc2d518c141b626a83cd0876101a3a9d06d0ea541d62fa82a68e3b1d4c38e90738fe6142a838c59b046541be0f68234a0db21343f9506b82ca05bc01a506982360a9a833c4db08f5419682c850aa0c713f430386e28e5b20bc396473d903a1cf240ac82f102941863098650a0bf1354203505d90761ec282dc7490fe9416681087f4a0af1edc3f88766a0ab16d41e45053894641463d8883b0fc1413e3c488370e95413619d83431829412e2e385eca0931e2441b88428b83164c2db45bf8b7e14dc2e050478e32211a822c5970d11410e425883ca083408481c503f95060aec5fa503d87a212ea81dc2bd150540ae35c902aa0731ae426890378c461b0a17ac33505e940d681683488eef1e943a4c8410e911c1e383877704f11e1e4208786a0670d5c1ac84baa063055430d847ca05f069c26881b2a05b40843d242f585820bd2815c4d10d8540a62bb8380a04f1d7c3d5c8390ed51c6e38d87aa8fff1c1c3ff8534a04b053401a5023889e11f2810c841107d407e3d1901d909a1d4a80dc8510eb71fec3ad484b909a212a3a7c84b109a1e8a38cc7190e9d143e0d384c5036514360d484ed0672070a253c50f094e143280cc3d30839) (ReplayFast.packedGroup 6 0x7b4117421383d6084a108c1eb0421083e0f5820e845b07b4116437d86aa0df21c1c3550705116e1ac845a841b07ac106437f86aa0dfa1bdc35506f50be604182f89e1313f47844f0d86aa41fa782c07100ee37fa77cc3f706fd3a162278488870f061c01a4063870e0684031421d8b060794838821c80c73a1403180751df105f607f817c9de301cc0f28f0b21f243fa771c3a922213b4e02491109c7f171c2f544038ae6100a3bac7a10ee91eee124913080c70e1c0d180628e870f442054687879a102a1c4c5970d0d0e062e39018846713e437240639c7e018c77c85811dc608cc769824922b243f2119cef900c63b8c78286a5073a38fc2c0834f070e07b403e91591d0a051c88783891e1e1eec3e0859b107220743ef874309463c2c22e846908ce0b7c7868ef1046615dc1aa805301560e028acc1a1070d43f687e8e84a203092488050c98cd21d168ac8744a0e343242d242f983da0be4838510f869e443a897d12f0b4545de27b848c9c0f381c0c15171879a10723ecc8410fb144461a6855b222145b61e985ea88eb053c25d447388ea11ca1b3c34d06cd45ae0f2821ca26307942c191308d0f1b6c34351698242023a86ec08303da0be486e51678b0243428afc5590d3e43c2894c03b0121448608a80349aab079489448198b0644821c3cef91aaa01ac03183a10b020d3c40c8386a283172425d50e5a1ca1c9a784c6070dc9206603183a10b0209743e187bb0fe220e4407871f0122024c8a08f090aae168a3b5c76b10721c7c04548018bee14d440c883b1001454603990fca27b136c23e5113801e040a84cc24700d2163434c915e9e2313ac84c482d8b0a20b2783c2d50d3243ea409c83b1025018e8a88ef91e0e018c782839f1aaa3b8c788859522263b4a788c0631e0a0e447788f07071a0e7c6aa8ee30d26109476980770b1e090489e8f0f05d202543ba87a1106a19a43068f10a27b44f47835165879a12ea212c56d04ca16ea210c421096e109287dc24705d242bc04a473190721cc240dc82f1035431e86382be85df0bbc87d9146a2a33be40318f051dc64544769839f1aaa444e8b282410b1e01dc87e9112a2c702bc08151519e0a018c783839f072235548a88ef08f3321343cc831e905b170c334882d106a20ec3d088010e8a14d40098182a19b1d0c40e8722810f079409382990126433410b406380c6021a8a2c14708ce01240b0512183ca090c8a2438589e6146a031cef9070a01f403d80631da6163c7718e85069e45b2881c2d508d60582540c51d21a10e166aa8ef900c60e140418ed3033a3b8c1238e3f0076442a1c2cd551dc63be40318e8522062a041c28ed295030d3c5404385870a3552887c2eb221d440e77180631df2355412c91209503091c8b1438581020e12384c2e7228d120e039858d21f9021e0438d551e0e120c0d08ef915020ef47788f0501563b8c74280750e12440c3499166a2073b8c77c8a8101563a143848f0500ea0ef4778834f2206444a384c2df05ce1c22881d103227615548b84a81a2ca3b8c08f807522d202b400f8053009e3bc471f916b0d262a047828ed30b2a08cc8bac2df220545ae08f9169015a013c71f80531de2007c03a834f1e0a45ac769858f048243f28b5c595046616f416f8555227545a603a9168a2bf0254306866922b21dd2846c67b0601120e0438d551e0e120c8af47099da607b4846448383421c2223fc47f0962120a384cef91d0a1c247828ee3077a3bc403a869322d63b4c1739166a2d71c2477c8e851e0a0ef477885ab0b6a01d434981ed04660b7c8b3d1132207051c23381830946381e3a287a10fcd1c267428ef90e123b4c540cee305ce163c03a834f07121f0440e87430306051c88947098b2a09940f682331df237045408e850b2a09940f6823305be1c226e0c67b091d1c2603a834f034604ec09b8e3f1b82381c0a3804103061d043a1883b103a1c243e091030a560e228afcf07010e457c6aa516186aa0e028afcee31df2459c2aa916b22c23c148af8ed322e209048a9517382061ccc3df51718d3a45c478751619dc616f42ca91611da545ae8b59164a2cf459c8b251718b2616e28b7c4b9096e12228b0c24122c1459e7718ef9069e01d48b38ed30b1e45b617383890f861fc43b98241228d459e77c916b00ea0d3c0f6859522a208cc77882df22ce3c128b5c0751dc645a61a7823704ca3b4c8b1c1e50b1e0b9c8b1821ca2cf44ec889516583423a12863d0c70ed545868b08bb71e0a3c3c35185931e1a15ac2de51638eea1e843e28388a2c32edc34e8f04a2a7029c52e51518b2a09941de9152a2770124233814706ce060c3d7873f90721cfa043cf07010e44ea8a6c2eb0cd1148e291851d22630b9c10e440386aa0164201512b88d218c2043d151010d07261e68422812b079404a40879df2021c89e8f0f1dc601ac0e4913f1da645343e15105836e03b2785c1470305021e8a880871df10e160938e06810f01ac0438f0f070a3b4c8828e8522563c2a882c34f05de44148a3911ba2621f0a785c0871e1e01ac785913e870b021c78781c983da01ac08f8127025a381c6e080b7227e1eec41c871f22c200dc01f803b1de238fc1aa8385036e00d420083f1029e12ec0e4911b0d1d45860358090810f021c77c440388060dfa886c0670121021e043910d2283)) (q (ReplayFast.packedGroup 6 0x16041cc90d10f7e42e43e8880921dd0a86150859920dd0bbe150883081f30e24702838901f20bbc1c680ab151638342c381a11bfa01d454087c121ee01f40d18df91c023c2c16f82eb22aa166c7074a8b9c1202ac1a7807d071a16648aa82df034606846fc8dfd00ea3c2c87b87c1150214742c0913b1c160ef47014a8180ea434241dc7f30a110e26031812b0342068c17780a3014e03e441d826500fa16541188293071a0e2421ac071223a22243df8ef90e66458c8bd43898342068c17780f91076099403e83bd1df63b847418e3d1dde16548aa838d08422a04351838908692a0603691748f9f01141f187ce94f314243c187f48f9f10dc3e787cd20ba42e4540483b80c604ac41d484d80e21ec414e91729077213441d82ef00e203e4210859900fa0e3405581a3034245547218e8905be426488e484d85de0f04210883b01f2166403882ef071a160486887bf0e66014c1aa807d0156068c0d082310526040c0578ef922f520ee1778ed3014e018c09582ef01562962402d10921a110d634986a30d3a422c790421f8a8217aa07cc0f9034237f46ff82ef1c0a163c782838d21a21f143ba8e0102fb090438440f99e020bbc03180a703462a2c1de80f91c723b54767812b08ce201207cc2ef071a0684426806310760d3c78081a315160ef4053858f212a087c81b87bd0f821f1487b90790eea05f453c80f9086a462a53cc2411c75213617780631e02068454580a7071a429c7688ee11d062134173812b1e0629e435591529517029c41b812b14b121062b485b8843f210476f417d80de07940d081a31dca3a1c72082e7028e012410f817d0e1510d63498063151610d41f0849f0842119c85d85691c892a2e24b88059516206477c847a81f3163c1a7806f03ca051c024870b01f220121c4ceff07123c0a8c5c467094510d684a90c5086946262338e38a30f0f342024a79860229e28c2d0790f81460e26b86cca2ff01cc3dd4f0181560bba426c06f1e02213477d4f01a06e3b84351869d1dfe45fc780518189a611ea8bfcf0307121082780c06f109a3c021c4c6130d4e0e228bed0b9212908762ad86a5043944268628436a1ff059c0a950ef886e168c1ec90eea1f713fc0e550f98532086a740c795002d1c3638681029cff014c2b6837e907701c4740883b1cfd43be2aa837e85df0bbc66050998f8243dc7854f1585ce426240ec0b901d90bbe03182ef105d120e39d874085df43bc0268063034620742b6916105de0dfa212c26500fa02b2177c4db00c6207487d81a121f2108477c859108fa109488490ff05de0e5c71e8ed109063c02177ce411e2a0bbc77d517b83da054c01a4837906e3b9c1228ecc8e1b1ccc3865133a26643428bcc47b0972101a877c06321de20bc660515f879a101a8acc8090b5316a428e85a6a1df43bc6604ef184920b9c778514781621c2a898c5730d0d44467728f1304923b52887c477205143f62c885baa1df43bc87e85950849442687d90a7072e090476a50fda1de014c2b6837f21fa458287fc5910ada1aa42db42ef9daa051c17750fd89b610841e686550b22102c27e85c70546182287dcee1072e3b9287cce87072e3a0a1e8c3d1017943be40e806290df0794437916b0e261dca540ca8106c9434e2b485baa14f3b441208ee09da73b4c77050a187b210da84cd095223642d281bc071109920e641c90949e0f15cc1bf4ef9896a12e420f4ed384b63bf2426d0950b1e0a6441c481d903a3bec1cc8f12908301c441dd0950b1e0a6412088398f8a1dd410d483784b6090476b48318b3208c2417c82f1df60e3c779482f87460e5c7774819895e2062411c4f30ca9208639e8016903b0ebc1cb8efc903312cc20f4807898a4282043c243010d201603a9108900701a487d42ef80ee0bba3fdc3551df11fe61ce915e8fe3019440c47ef85d242623f6c0691e0d148e03985228e1301dc38447eb8d72429a0d9c1a7036506fe0d481be838b06a40e246c78d721b1a0fdc1e303f508060f1820083f3078c0fc41ff83c607fa0dac1a7036906be0d381ae8363069c0d84363869a0d8a1b4c34d06d10bd618182f4838706a40e141c18352070210fc1e5043d085e0f282168437079410d421983ca0862369c6bb0da51b6635d86d88dab1aec36a46d18d761b423f4c6b9206d1b0e35c86c287170d3c1c546c58d721b1236bc6bb0dad1eb61d48ed28ebb1eb43ae47518f5a1d423c2c7fb0f091e863fd87f88ef31e843bc470f8f421c3a39ac7a10e691c9e3d087268e271fc438947e58fe21f923e1c7f10f851cbe3f8872e8f9720843e547c790421f1a39bc8210e6d1e2641b87888f0721043c1478190821e02308c84d0c211e6e426879a8f1721343c547d5903a20c23e8c82f0fa11dfe41d877e8e5720ec39543cb90720f2a3bdc8390ef51c1641c87048c23208c3084535900e14d23e4c8050a691e764018534895b1fbc256479b8fd212b23c2c7ed09591e0e3f584ac889b1f5422643cb8f920f2a18fc79d063d1e063cd831e85931e0c164477f8f020b223bdc77f05911de63c282c884f31de413c470f8ef609e200bc70f002d1c3638680168e0b1c1400b47138e26005a3d8c0710f6142d603b9146a13b07ac87741fd8ac207f284ac07721a5424e12a90b4a0ff0d5484e507186aa4252787c595212508c60f68230845f) (ReplayFast.packedGroup 6 0x1eb4803857f10721ec402c8fbd0ab644ba3d8c0451b4201ac8068839100a38a43d887c50f861c9c407809108420fde3d69007107201146d0803d007e00ec78e8fbd1cf615ec1fb838308ee3ffc3fc9010900b02dc0228da100d640343d690070afe2a2c01f803b1f7a39ec88283d907ee3fd4098880495171eb480380451b4201ac806857f1bfd1eb60228da1151604c47fa812d1be21fec7de803f1fba1eb4806858700d637fe41c91388ff715b41dc87fa951701146d08fdd15160e7c7ff4a8ba01a3f7441c8dff15163d5a6ffcdff1f7a40347ee8587008a368441c8e0b1e3a00f48614e0b80be37e23fdc0590ff537fe8068fdd0b0e01146d08839007e430a6fecf1d00ae37e61318e0a9aab16246aa4a5985a629625dbc56b0d5a16da5c0c04501163682530c56706c929662b281fe879f0f3c2e647e38fc60c52481cdfd02c121be8be871e8f5b01146d087ad072a01647de48658d5a4052430c0451b420ec47ff485d8ada3ef2426c3ab1ffd20fe1f184368f5b01146d0838d07360e543d648399f12011412c8da0901b430404647298e52033a404d17d1ead16a60218285216d157602482d103fd10963ca831884b701cc173916a83df05c481140718316054a022c1ef1e3a01147ff8fdd0aba401c1ce8071046e09844048f5680e301c40f78f1d00a2096c194821084b73ffc7ee855d200e0e7421281ef1e3a15e412d455d884a3f740f78f1d008a3ffc2ae8391072e3ef47fa843d1e19157602285a903de3c74133856f084a3f74022811f02761572405c26700a2382a2aecdf10162213487e900c80e310947ee81ef1e3a0144022811f1ffe04dc0a0813b1c523fd46f88071072e157480382670f9f15bc107455d8b0243443e787bf1f7a1f448508f0c84b7401c7ff90110d3e3e24359825b176d109602284251fba157402280a903de3c7402884291c160f02404d0370b5304dc714455d871a0ef480385810aba38a403890d10f86203c432840e8abb04dc022440f9ffe1eec2d441ef808a04dc0f7840e886b113c89b41ef808a04ec714806d03c607bc0228df10522010c14280b1034639ec0a380a51f1209341688903107d10960a08ff4843b01dc2c78d54828b119c1b3404583420112077c7e3063101167ee8ec701de38a403680451be201347ff848f028a10d47ab807d084a02b4803823704c216041ce8f891e3a4344352855d043910d6036804d0532163c21a9007101243442d083910f5b3fd47de856d0ff510d62c7839d048a20e20a2c38d1d8e38a40368145200e160486887bd20ba10d47fa83bb1f7a1eb46ff47bb8d4a3e2221ace2902562a520a2c38d1d8e38a403683bf1fea04ac88e87c508421dd42c887bb1eae099403e823103460a4c21a40ef808a37c40268ec700f20514056838d01de3d5c0398fdd0b1e4344404c7c50eea1eee0be8f8881df3f7403c814505de40340228df1009a02b41c680b71d8e01d42c390d1091e1ef482e87bb200e0ef47058fbd1e3a159c025836507b203bc19790d88f7721945e441458156051210ed12d21e105167ff80451be23e2403c804d046e02dc763821d0d261a943519007202209942b58f5700e60b9c404877121ee05142db45a1872e43420a2c5450a8e051401a459d8b2216da10ec04d1d8e087478e82370b3a1e4c3c887950ed21eac40685a10f76401c1328f57101342d47ee47bb90123c722d0c07905be0b9c7ab84250542401c806855d0afe16822cecf1d046e1eec16f859d05ce401c1328f568b3b3c7411b80790b3a157413582a1201a15fc2d0880b0ed220268498dfe8f770c541688dfe843b08dc05b807904c2099c7c48f57200e01cc2c187bb05ce1a943b887ab21ee20248598fbd210a05160a28182808b3b1c7ff885d1c52218452c8b81008a296411b80bf1e3a0a44021828514c221bc7de8f8900a6068c78e8e7b028e0b4452f81f905ba1d942bb873d22c211740b0404594b208dc0228fbd00a6068c7c48e7b028e010410e8b811e3a0b440fc87650e7a058422e846922c215dc8084b81846e09847ab8df91fb90876029823704f60a141578f1d04c2099c84e8f57200e0b2c2c186a52161011652c8237008a21bc5c082851e3a0984133821d1f112e0611b81a31f1239ec2338a871e3a0984133821d9eae08748034a878ace42dc82b836694b301e405f80ad00a601447de8f1d05220a144378b81049a3e22437c3911fb921867ff8ec710ba38a403c80ab10c2123c52c886f10ca401a437c0bf077a0efc7de8ff508120f8c543486584b63e22430c38d025e3fd470183bf03463f747de90071cf601d4022858122663b8a42ec86f1d8e3ffc0d18e7b028e01040d18e7b1f1202ac0518123016201b44328f1d10ba382c803485d84b61a944308e0d10ba1c12706c38d22b1382e2b78e0984220ca41074e058af60842437cdff00823b1c0a38123016201b47c488651e3a014443780ad00fa3f747ab82411bf121be7c48ec7046e09841338f570602401c173858310dd219602080bf03de078c126828505a20a44432883f907e07e2701c053077602b2700c57b041d2a0654087118e221f02106c051041937fe0d18e7a9bfb1cf43b24df98b1e06840d18f891d8e454473d421d80e60b9c10e440f83423b1a204c4090966103a545c58f00ee0a6c41c4831a2be0f34257841c8713))) (q (q (ReplayFast.packedGroup 6 0x169a3f5c4cd0fd51fe631587f89bff0f5408380bc9bfb08a417d4df18c3640aa6d0c33b0da9358e2e385710bd51cde42487369a9318ac36140dd81ba35226a5c1110c0e0a9a6a4c0d50069313e25b840a970315cc8b04a8b8cba05dc18045a989de16a2481c4b9081521860b8847c8ff31fe4361485d90961b5a426c45302a5211608482a28fbb1d443ee4839889e122a406c193091d20263108623189d141642387a10a0920161a286d5203607123fcd04905b51fc642790210fd11ec622784788eb3132431086c28e6f1884815471fa0861b0a2d4c33f0b4f197c36a457b87d21f2c3a643eb908a1f2c1f5447382ee197417f440184420a8a1c4c7370eb10d961b2838900ee01d46a4438986ca358c0398d4a86cb019c034806b1d2506ee034839f221505362b78051041d051612685a88253296416987e2811f15ac2bd40658096296482b9122808b01fc812403b880205140328389008a368420d8419011e00dc01e803f00763c747de8e7b0ade11cc8b0408f82520e240328fdd008a368420b8ff50736053441c808e82530e2403284011fba01146d084171fea0e6c20c841b029a051409488390e421c7c82e8769217242548688f570a3a07b404082631e3a3e242d4803d14b242dc0ff8df1202209ec16880b71cf601548878fbd06ca0f6407981bb206612ec0a78034880305341c68fdd223e1002047c131011d10060a2840107723fd41c68839008a368409880928aff163c10d455d8cae0cb43284401808a36847de803f028a04a42da85b3071a053441c80650712105c20d84191fea3f74098808f21861c8428e858f20ba1da41b283671eae0f641f1845d04c637c478e8f89016e42dc0ff8a590aba09ec16590111cf6195c02a8615037603ca1f8c5a9025a432a0a6c045029a36820a2c0451b4205140a6c06b1fb905167ee80451b42053401b803f1f7a00ec73d80391be2051478e812900ca0e240228271010202dc1aa81eb006a053c0b287ad08020fc420d84ba829b01146d0900707421604892814c85430204150414d907201140488da0828b01146d090071fba0e842c0806b007a37fa094c145008a36840948f1d007a0e2403280871eae01a441c9135029a3f722bdc5910d5a16e2177c4f50dc105362bd8145808a36847ee83a1200e0e242c885a682530e240228da102520e347ee83a1200e16442b785ba82533f740228da1025239ec01d838900ca021c7ab80691072442a094c389025201146d08065010e3d5c0348839028a05342bd871f05de02422bdc38900ca021c40442ef807e00e47de8df1016e4212094c06500fe3f740228da10252401c1d08145871201940438f571d8e20e478a8f8882530e2403280871eae3f7403f8ec7003220e42b7821105963e2438482e70ee21e5418a86932175021e04082ee80cb3e2409480451b4238a403281451eae15ec76382e7010d15ee0ce857a825304a44268fbc825315fc0948ffe8aff05147ab80451b42091c7c441298afe37c471480451b421fc480387fb1fea04a443087b08fe301146d08e29076a049c3d8c7b1028a3d5c0228da11c521c7c3d587f90fe2401a3fcc71f217215fc6f881451eae1fec7fa8861100915fe2bd805d028a3d5c71480451b421fe4803824b0b06203488790110ab23ffc1da869f0afe43942d2480d828a3d5c0228da10ff2401c2c18e2904960e342bf871f0f5601948b58f89028a3d5c2bd82e7033a3b1a3fcce29008a36840908039028a3d5c0328fff1fba163c1cf885d101a1fe2432c727011921767ff80451b423f741cf81451eae163c2b683890b2238a403285bb046e44942bf4805a12a3f720fcc2d103f115ee73d80451b423e240a28f57048e00ec7148065024e022c38f87ab21f2163c7ee455b8af6201223bc24f0aca0b5c045825d8ec207fa0a2c25d200e01146d08e29024e0e242cc8065028a3ef47c4825908ee3c74787838d0126447c7ee4477808a368412c856d024e019401e885d05a22e041698e7b0e3e404423b805d217245841c6911d1fb9051612e9007008a3684714812700ca05148088f89008a368401f825917021c8482e876914b23c74787838d22463ffa0a2c25d200e38a41c485991f12156c1318f1d10ba01146d0803f1c520194093825d200e213404687210ed2156c1318f1d0ace3e2412c85a9028a37c22adc3890ad6156a0a2c25d200e05142b38dfc828b0b2c0228da1007e38a4032812704ba401c426808d0e421da482e836706ca11741ec8fff028a39ec02a8df91e3a093c85b827b036f06dc8a78174909b01144268da090bb01146d08259007a049c032808b0e421da452c90110e3e42e40ff851d0ff22edc80a47f9808a3684032838d0ff1156e43290ba84bb0974714440f8af6017c704425d8ab601146d0825d024e024c392880f081d1eee02c837c8f6301140498da08f5b15ec02f83828b4f01146d0838d072a21742dd457f807201948b443899ffe0e24392880f0f6240343d690070afe20e43dd85a687131ec41c48df1107201146d0812d0125201602f91608ff343447ee455b808a156c6d047b1808a36843d6855b200d0e263d69007008a36841c4855b876a3ffa1fbc90303fd0e267ee900d0f5a401c2bf8839008a3684035855b023e434486187c3006e00fc4078fbd07ee3fd41e383888ab701146d0806b201a) (ReplayFast.packedGroup 6 0x35a690291c89abf1d4492c4d4f9abe353c12a8d68a4cb12bc23d52638e8e0d0c80e8ccca4c31404819525f8eee0d2292ec68f003243628f0d1e1195137f603c807d054506460c88dfca4b71664304524b8b26492c344523d8bea391231cc4550cda18e430c5225a44a32a290fc34509de487c7224e2d868a48f26d3ce2d024e369a922c0bf24894676268919ca4b321243635257834209a292ac11721f5494e1e68426a2db107c32a916ca4a3197c402524f89ee107291ad2351ad947c627b91f0a49b166c0408230a32b17d42104737a05e1d4439b467189fa19c48ca86e2a49714ec2dc524982aa0692923cf331ada094c76e52458e321b7291ec2a3054a03dc2fa923d22b1490e15382a30b32490603e91548b4b0e342d2523f84e609ac86fc07d21bd48f680d8e44a47711a4361523988ca3d9291bc4cd07ca1b12116cef90915020e117822d0106123a91acd5d047e367a919d0cf0c6148c60bb848ea45f1924916c17105b948ae37390628dcb180c37251d1879a10348e8855aa3e347c424552299e1247bc2cd82a48cf3193433c522784424682912c32923c9488e2da86b6a4434764429521fa036070a90ed1b908e6070a90dc4b10972103290ac33b242938a67228e2922b148660c781caa42f0f9c7af4c4f895e313a834c60720d133362778ccca42b20f44249213a3664762908c0790159483e33a91f8a3fb068c16e4117822e47f2906c11f03c147768ee91aca4170d040e2512182324482904c4d1240a06ca903c5af0c8e1aca902d0472055480e0c681caa3cf136c8f3520185ba380423f51ff82ee06928fec11300691f3e2da87cea3f70ad461651f989fa1b828fbca23144e154a57ac4cd09a22bd2119c673046547d61e985cc9317262c184891aa39f136c1b591cf08f147ce8f98746a33713448cd91c8a3e740740e251f1897210728f7c2a523da0a9a5a0c339066a2d028f6c08122a9333607e81c495f72bec8ae8ccca3d714ec29b868ca3d32eec8ae8ab68c2f185c2a951e786d610128f2c2bb1805478e3018552a3c30af45e651df887210228eec6751e11476e19a9034a3b31c6c1a451d7a05647560aa861b08fd474e21c90aaa3a310e434351cf897210128e6c17108fd472e1058272a39313447de467986d611fa337c66f0cf2154a8e3c4f708450fc612783f088ef011c23b4f118d763c428c8c04723214716130840e8ed7090c3b55105873e4412898c3cd2261462e2b2918aa21f0ad48874f1d88ae3c7287cc44f1e0107e602381f88b4301d42d04a8780962a1a35ec06f21f1184635e8610889b0d4c226477b83d21dea164c1e905911de60f487788eff07a43bf470f83ce1c3a383c1e70e0d0f2e1a883ca84f3079c13c51b989de46e28dac4f3236946a627991a88ce313f4338519f89aa467a530c04b14c115fe03b857e9a9313246a45149875645220e5c4ff0395380602f8e00829b099c0a64e7f877a39fa84ec05f2139470e1a2901d109613bc8dc81c30cba05dc24650cb899e432a8e0c4cf06921ddc86551bf8a3211228dec4ef107a407442581c523770a7472251b9868a1b528dbc22105f546d61e6843b084546ce277901d1096070c17586d4a2bb133c8ae41cb8236072a8d8c4eb0a1144c68988406a35f3c148d6c70320c546ae0cc90faa353135421d851a904302c40208820a34f142484bd0970da9469628086e090c3192443051a3a14a142a8d0c18d05f51b7626881b48ce3180433886dca33f0f3421d840aa33b06d48cdc75110921b128ccc6730d61465e04090dea32b17ec2a951938e3a07128aec0c503690ffe338915c87df0fbc1ff84baa32311a416b8160836f01540db518f89b646361e68434a24f15c4893518b85ae07fa8bdc4390ca945d60258567216d45ce21c85eaa2170ee488544938d06124a832d0650d8945a61fa8f0c94db015c5365113a226060a536c575051e083a1fbc56505ae0fda52fca5f019a29b28b1c04d0159450e1219142a2b313bc0e2515389a21b128a7d01f069144fe1a381e0a18f0a6c8638d54904320840b051398ce6122289ac58f071544262b9805307764422899c1951b8144be052888ea25b04dc449480589de20123b5c0690ed63552892ca6914fe443e1568a62a21715cc884c3f506fd44160358253012143d6033808aa1e302c409180cea1df13b47ff4009819e002404550e586720d22388c711227d432e06681b4a187088413850c182e20692859ca8d092e2a62858c3590915429e2b9857108f1428626190350d89422e19a82f106921e9e3c787a6a0eb172c25d505b83da0a8a824c4eb0d76069c2628782a06f113c23d502586aa0d5c2025015898a3ef22d3c33f0b4d40462628fbd20b61422806c4c51f7a401e82d850a896f12e425b848c9fff07147fac7530a113f7622784f721e6122c32e817721e93ef606181b496af13ac2768b569f1305a416e4845844621127abc57904253c8633984f90dc13c7627b818b09193c163398f0898f708841804c538d0639ea61bcc7b18a60c2c61b4c7b86220c0c63d4f0182d611ea771c22105493b4e3118625197908be2cd822e9d8f130c3f44e9388ae054a741c04f015939ee0ca82fe9c8b0d1427786d69c730f5405e45498a86152213ec27d05b138a607b90749c1f13f43714e0d8cea1b82705c221054a1b6c17e45a789d6)) (q (ReplayFast.packedGroup 6 0x327a579c4c5098212fc5794b6996e6125c5b44d259a4a04bc6b95293898212fc4f1491392020aec48951a789d6469a6b3cd670472355a202c4e30809249e15a82bb124d494e0f59252a5030dfc00f855281bf037c01a4af9898613142608af8a4eb006c00c811ca4df130c26284bf15fd485e90b8f76a4a707b41344ff59f863f9c1d08d929daf15cc1bd47538ea6070a6bbc4ed1fea070a6acc2e70251353e028921084bf356412f82491a9d35666ac8d770476094c6a74d779e5a08f46bb4d599dce3b5c1238d58a44f063c2454abf818a2afa906c4c30d8547a63d0850aa32740d43ac4c9d89da0ce48c94b6796ce327424a8c8ea3cb453c0e24c8b868243ba3b5c12d0ed52d9e24d849719152d865b0849716cd3ffe27683391ffd478625c84268d1b153c2a2868c853f0d040d4829ea36f18dc937516d879a039421e90888847108c25d84510c0918ee26e84fd213e1b3431d86010dc543e626e92b28f1713f484f92810dc109f60d3815f04fa4a821fcc43d22bd0bc63a490210dba454c05f83f885b7189416d429fa03a1e2c3cc81bf053e0bc285bc061152d422e22791c298d301840ed8a96971f088408882a287f72e3c1fd8c68971f188c5c7506f89be43e23b0c0910ec242da82dc4df08f540c601580250239185e81986170975369e20b83c084d709ac13480ab0b6d082610480a104d1338e26e8478999b06248db406180c24784030927498bb0d0c6664bcf979a07c46014b8f8c423172030c237171e2f3c0304ca389ee470a5e7c32f23c92f061f08cb6974f19b422a84888aeb14dc2ba906e971f2e3c6544b9f8c563e3a5c7c1d700c12bee82585c725892b8e30a86588f4f33e49298c0280c34b5c08f806103c10bce1608335253a1e9c179406180c241a49654ad7882e1a1a55bd2a3205d1e262bb855c85b70b6c95046678ce64452319c7d50ccd0fee3128ce287f3173c14843878d064452030ccfb0f120cc4030422586064a720c2ce290e8d01863c4811f030a01845e792cb03a248945c78ab7259e2f045d39203173e0c0c94e8bc70f4a1d24810903123d1088e32f862e80c34b5c030920c830f214c36b40b9830e2b8a030c06125961e2496b8331023602e20c3c12f026234c205cc4010dfe072c0d090ad19061a2c3194061a5961e2456b92d7066202e4030820524064b6c151822504c60fec2a78e39070d01863c492cb25ae02e456b833105224b6c15382a30b8e088c27f81cb0342061c0ce82730b6245b42f583f507f2018494940b995ae0a3491380b895af046c82d40b9823602e21fdc6ff215a1a4435a40b98546088c08f84ff039605dc0d090ad030e067413985b5190602e456b80ed006a19541fd903295af0a8c10a9225023e039c02c84491df2206423d8c6505822b5a05cc0db01724b4a571cdeb025a3662319c6331b4d2b5e57d8ae315ae0c0c8454afb95f61d1c641833f25720c0c65152db82364b2a1c3c1cb02360a8c1118386a5b300ac00e80eca5af0c8c3c44e29a03a212c71452d38892107a57dd2a115f54b2e96592d30f114b560919158a5a7047c0c2c32303c106060c2800b030147e6817902b02aa47e2968c74925414b3e95090471a9106360c690fa90a7213c42991d9a52e4762966c41721f54b2e0e891fb19510b6e0af82daa59308140738290a58f013407652c58a6e1822961c33b25830c441a452bf8156069295ec2830f314a0695b83fe8f131e2494052b789c24ada155c2ab0db14aee32086b0855717d415546138c261a223c4c3270f114ae63c582f1042a0a8a95bc5e30c7e1b32959c6410d991e2667c8789160d4a562da8270a4ef0884902875b10a239142fa82a4a40b456407b8400a3f3186c811478998061e248fc811f227d47e63c491f9240a32a48e48751109249dc95a9294a4ef0abc6165205a40a30b48e492770e8d47e69598ca923921d4442492950cea1bbc8fc52b3a3921d1c3c48b77243a33ea3c4c1d1250109f63a3874b0f321e2413e5295a5664a5295ac6ef20c51b462fa865d0da14ace81c8cf6a56315bc10852afa03a4562956d21d107a40e2955c56f05214aa60ca84f722294a9e2b58658a4eb0c8c93a5031889e136c817903120554a962ca91eca5470b5c81552a18996057c0d947f989a2057c3fc529f8f4a4a7619a83489c530d14714529b907a1fa23f8c4d10fe216a294cc7490365381602f8e04a52f1d24810902f209f0b5481542dba09e0b6a94ad22518c949be32285529abf13446af86dc99df0d641aa84788c67197c677462fa4de1e8a28fc6330a3e18ba949c4ff1c7240cc01a51e38bfa478a948c22301094a3e017802101d54a3619f91b30e8d4a2e277834503854a261a291b2a2b30d148ac528789b6103425c848094c30e345305285a43a1e8a929c5d919a51406280811b0c0e494a941c56f0ad60b72116c4f704594a068f28ca8855317d407b82a8a4ff113c93ec36b20cd49ee1e98434a4ef320c67d927716ed18162ff86050aa549e62a085eca4ef212c91e833d203a456407b82a6a44b0c8491242ed867e13bc8dc82ed038549d65e682b9180549ce15382a30b324552938c457097548762778345203a212c90e506f84d609cc03e906ea4df212c8dc50eb80b243aa936c68f003243aa935d02d205549a626d8404a4cf1a0c17f52598b361a22902c2af1805) (ReplayFast.packedGroup 6 0x3be07785b10b5e07cc0db8bb5191a0c2463c867b198106de35586a90ade15b40db849d23fa3edc6c3839f1f39127624e86a90ade06dc16e86ab171a2e7c6ce83951fad2e7e354856f23fa06da5c6c3ab08ca4c4a24ec1b70b6215bc24e922f1785127635581f3049a35ea0f9c49d0d561aa42b685af1f0607cc65d86c1a4723e3a24ec6ab0ada2ef20f9c56f245e06de2d880ef036e31245c881f30ada16bc0db8c51067f1aac5de41f3861230ec33d8c62836f1aac35485af0ade15a42b685b101de06dc19f8b8d176a323418781f3173e32ea0f9c30f1f1e4c7422e830f1f0636fc5dd86c117823bb40f991230f6a41e424e4bcfa442368224ec65d0d264ca424e84eb23d236825ddc30f1f152e3635586a90ade15b45dd8b8d179d36fe7b282d31ded2e3623f8b8d1b7e068c85b4b8d88fe068c5c64dbf88fe0eac0d19320979f2f3c355856d1af60b4c5decf83177a3d926bdc56d0ade35e69868f16979f16c40778ba9179e0c0c5d0867b17912f3e35586a91f1d2eee35586a90b5e15bc2b4856d0b6203bc0db833f1776326c5e1830f1f063d943558bbd87223dc25ddc62b25cd06de199832d21f20cc495b86cd09ae06dc6548c9718922fc46468ba919360d740f884951de506de5dd8bb515da314465d8bf5196e0c3c0af81f1019a38ec0db8dbe97772eec55c8b9117862e145de8bcd092a057c066835d1cbe06dc6ec4bbb979e0c3c6328c5f1af62eea5e7cf23264635e45e7849518bd4c8e7758edf08ca0adc5fc4f239ec23b946bd81f117f20d745fb4d7b98be0d7462c4bcf979e31926bcc1f1179e12545fc433f81de16c42b6856f0b5e1aa46568bd3067e35e46bd8ce7245e31b45e9830f198e4c8c7914d7b998e125467c8cf30cf6321c1848d7b0112077454d4d7b9ade11946bd4d79867e1aa42d7856d0b6203bc6568cc717a635e4673849519f2077415e8a9a867f1aac2d880ef195a2f4c7c1830f18da0ca46568bd3056e301a077c33f01de076c1938a9b06460ae4603532589a611e298fcf4307223cf2791cd6f072235c25d8c3951de50cfe0ed8f23067e2ec424a931ea5cf40147e08f2f87223f8a791c6ab0d5216bc2b7856d01de0cfc7918f2f23fa18ac6284f2f8d561aa42d7856f0ada03bc19f8f2323fa31446608f8f0cf60c1463c4f23971a42dc2328da51e46094c7c7433f81de15b42b4856f0b5e1aa43558f2f03b60cfa5e0c42924d20e8c5e050b7a5ce361a19fcb8d067e11fc98e815503ae077c85b84c3264a2bb40d987490fea4c9c28584eb265333243398cc0a64f10a49349162a64b4c84991c3ab073e3d741298eeea643361c1c88d90867f19740ef90b719b619ec339833ea63f077c85b4f2f83b63cba98ec4b9096611e298dcbf90bb2333a797c0ef0b6215bc2d786a90d5647f40eb8f2f18be0c8c57e8a8d17f235ac0f880c31b894c662788838a62f134c23c92e9896a146a7f9cfe91fe611947d15163a2c62a0c2158a88a2c710c42178cb6867f32ec5468431098633a419f8c7e9e5f15b43548d79834611fa6b5d2e922c5356e7978d5b1af208ec6b54f2f9e5e094c1238ed89e5f3ba411e8f2ea62b0b5c0d18e5aa627068c6d2433f867e4c462759096a61f136c23c52e79dee094c7b2505780c63fe41698f7a846301f41184b8d9f062e3478b4bb181de1aac2b78f83049a3c5a5c6c2531b3903be2d8856d0b5e1aa43559311171a46a4077436181ca0a42077c6ab0d5216bc2b7856d0b624c445c683470aaa1a4c5da8bcd17623edc82b8bc306c23c5c8028f830c5603ba82bcbb5179a2ec47db83d908ba3c5c8028f830096296482b8368976312545e1930f17912e360ef8b8d177a13345da8bc3179a10ac5e481d10ce6113c97d8b1925ce2f52077c0ef14b12e365d8862b26260c845c64bb197624c4e5da8bcd06ba2eee24a8fb697632ec45dd849520094b9e23c84af25cd4c462d8832717a54c3e26d87b0a61b3c0c1c88ef6a617134c8115141a14e45042f55309a296070a983d1b1234e1fd43fe90210e361b0c34c83488f171b9c3c553058c0213f420e524d898a292a87dc5dd079d3c0692690fa8cf305c433c44df89be3c02882c03d2209438635390e095eb130c57a518b808e462a71cc1151c7147d62ff91f4a2770d3489d506589864192608c33f18214c0e12882391e8d46f619b91bc90bb13ac42e8508a6034b4c7fa8d83074a366a97fc4c3098a232a97ec74903694bee27584ed163d4be690a87eaa5ef273c97ac49513f1497e92f81b480e3058c038414f829e069296dc56d25b54bce27584ed16e94bc62bb8382991703f464552efa08e1faa976c29d22b1482e07e920a9a57049c091812b1a554bae27b848a9a3b04c40978d1ca3c312d48f052e98046006407552e7a38641ca3a9c7530a1536b627687470e9240743fa8d39838a04ac2854bbfa5ce34e40968dac97672ecc24a8bbea5cf048c0938d2ca5cb12e4259847ca3d347a44285097a12e142a42ec85d0fe54b8e2758da0a1f70be487d52e186763c4287fc45321fd4b7e1ac854f0a8a1a2424452dd8e3a456296dc05922c14b4e9698fad072a3f3a96bd2d31b060e4c6c552d387420eb47ca52cb898612fc504407188ae01c2866d0cd02fd2326459849b11914b160ca82faa5730a1c1428de6a5673c341bd907f0aee0b72951c4c3097e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e02e8053034900263fd87b3046e000c07786a90d561a4c004803904ce44240058df71bc237146f98dcb05a6159414381fb0ebe1eac38481a11b75002e077838d0072014c8b0845d1cfe0f6488487b304ce1a4c35586a90006002411b800b1eb63b747ac82d30aca0b1a007c043050a43c4068872f0a3a1d9c0a2400b81de0e3401c805322c2117473f83d922121ecc1338429046e000c35586930016010c034400b81de0e3401c805322c2117473f83d922121ecc34986ab0d52000c0048429046e034c00790051fc6404c145800b03423b2a007c45d0d260b4c52c87650f2a20ac39e87630e5a1d7c3d5800f03420ff2007c31900ee15fc15a800e81a703bc1c6805322c2117473f83d922121ecc1338429046e000c355869300d33c0c78b8f1f0512002c0d08e8e80731a4c35586a901de000c3d980090ff608dc17b83f300d2103c01c80d30ee61c9488b40d385ee1aac3fd840f0d261aa407780030f6608dc00481ab00720fcc03487b5071a45842ad805d0d82034c169856514b204a43b2876705ce20ac392808b023e04841098293043615fc293912b1fad084e170839f07fa084c71142e19d86389c109c1c724e906ae17b86ab0ff6103c01c86930d5203bc00187b3046e00241f983ed07b201a43da845d06ee04b404587210e461cac39d8769104e1e5452c86c11aaa003c165821304f643c40d5839f052b389c20b900283571ccc20b8e22801f003c10d851d0a4e18c2007c31505ca0b8414a800e81a739dc1cf8e68801f147c18c86b9055a033c06981ab001e13443cc81610e8e06ca207cdef073e37821f6c7b506aa0e342c9907106fe3c3422e803700ba1b040948a59081e4b942b282df0ebe1d943b387ab10561c9431885270c160fb494043f39e9e0e7c7a143ed806e01a410d808b0526047c22484f326161a442fd80f524ea109a17bc6ab0d521ed434980ef00061ecc00487fb0b2636446b68d311b3a10a411b838d0d2609a492991690ab63c346d1845d07b20fcc1f68289001635340ce8d47227a408c16a84b508a2185c03582df213e1a42068c6bd21e21cb43b7406ba15e42d2005c0770e120b9c3b687710e5643dc3ca90790302060c18b84a1000a003c87880d1098a3272004c7fb046e0e341328f0f0d821ed4005805d22c20dfc885845d07b20bdc01e8a590ec61d9c396872500120e7c03591171bdd002601e8de1025a0a1400442f785a615946988da3058f07f414287630eca205441586310a5a176a005c40f05ee002c6a38d310082462c0948765058e1092005c03d0016296217bcd9d1fae39dc6f7806b0ed50b1e19a876510561cf43af8565042a19740058d091a16351c698846923220a14318800f028e0b1c2968d4d05ee43743c682930e0e1e02005c7670e4a1d9439e91051cd237848c8812d001611da3dad0051b4a0e7c7f147b3871a1ebe07785930b751dae09684768e673d0c6f0876b1fc11c5638a87331fae0e6c7f64733873e0ec47e647159b3a36641cb8d908d83357478b839f1e051496923824704763572049c0931f9a3e741d18fd6881f0b441698e7c87fb3f8c7a18d591d690d8e7ce83ab1fad0cfe01e812883ff07fc6ce83951f6d07fe1c8839f1b0d024e0498fb7071e3fb2049c3971775000e077859300060e342dd800303fe1aac7c180931afa0e7c7b84093846e099c1328f711dda3ccc1cb80770b1e3dec88487fb1f16374c0fe875f0f561af46aa8e1d082e3e32001c6ab000635f404981a11d4d024e35581ff000635f47b880ef1f061aa47c783bd06c6164c34985bb04ca3ccc2c78a8080071aac19f8ea700ce000c6e98039012604b404640938d560cfc7538f7100ce447a001c6ab067e3a9c7b8806707fa103c70e911d0f7e1f043e2873321ee1c9c04680930006001411b81030306450c14982df045e3cca207c3fd0d5607fc3fd8f7b1f060cfc7538f710d523e3c0778693081e0d8c25187df0fce42e439390950b42024c7998587046e021c7c6440f87fa1aac0ff8f710b2616d48a18f3301024554207867b1dda093c5e443fd8d5607fc3fd81311ef50d8e22e846922c2017472d433f8d563dc4355806b06c60cfc799436383fe1aa43558f8f01de0be42da82631dda159401e83f11ba61fec02c84031ef60dfc7c58131050e2a0c0728bf4867f1aac437824300d60d8a0ffc6a90d563e3c7c186931eca1b0419f81ff1afa414c8a44363833a44a472d41ff867e1aa43558f8f1eca158c7c186c107fa3dec0ff8dd307c60d8c3d987d1025e20fa0ffc6ab067e1aa47c78f651f0601342928f8b14da3bb402591230f5e07fc1328f3322fa3dc20ffcf8f14da3bb402591230f721c543da873d0ac62a1c0ff82391e660be40d18ea7228a396a543cf8f14da4c547764a6d84ce29b2292c6ab07fa3dec19f86a91f1e3d942b18f830d821a4c1f083630f661ed440a882b177a176c29686310596149477682672561149635586a91f061b047c78f650ac60cfc1fe8f7b07c20d8c3d98815177a176c29287af21722a1c11b82391e660be475385a11ee12ef613d8287029a3bb21fec0ef0b260efc2dd833f0d561aa47c186c11eca08dc1338eed150e09ec14382851f16374c1fe813d0be20ccc0784bbb9f560e447e64b9f8c62149c12d4b8d850e45d224ed0cf03fd07ce16b8e52836f3da47ae83ab1ae1) (ReplayFast.packedGroup 6 0x454c05f85cf23bd1d360e3874d0fea1dce3a490210dba0f9c8a9474d8382134428584e909da1d320ccc199143d1d361ac8a15244e23d2087c441021d12061ac84808e6f07042688737038e0d543fa846b07d31ccc4f141c78382275c3b981c7088210e43b589ed09a2224c8ae80c50e9a1d243e587f507d212ac285457b818a15ea3cac4db19dd1dbe1aa85b5081b02ac1e241c7881a07043b989d706aa0d647d581c707821aac273d0f3141d071e0e08355081a1dcc26881ad034e1afc35c81c70a161fcc3fa8749204240bc36e902b22a602fc2e784090e66139c81984f713ca27e41ef84630f35071e1ac84e909da13ac0e3848191da44e447f41c786ae107c0e390b1142910360e0877309a20d5c1aa876f081a120436e874d0e921d443e587f51092142c8a984ab09d213b42e783e90e6e49a43d7875911d21e544fc47af86ae23dc50c8795883e071c8584481946202fc0e08355081a1dcc3b789d709a20d5c3d78481018a03343ca902b108e1e8428584e9078644b420f47958c461e52240c1c106aa1dcc3b784d1035a1afc39b84810fea1ccc27347af86aa1afc29e83570a9e42ac3288fa70c42280a3cac941065225e2206c9d70f2a1104206479583821dcc3b789d709a21b743a687490f961fd428584ab07d210e439bc50b09d21cda3c6c43910f9103644980bf0f1a0314206478d93ae1afc2a5853d22e510364eb843903821dcc3b7840d095e13440d686bf06aa139c39b87330fe91cde1ac850b09da279491388e6881b0d5c1aa840d13de120624081550e6e40bc4f18751109240ac30d8cee89030d541ac8481108e1e84253849708f6278a240c35506b240ac3ac861b0902278a3b9c7730cd31454334477386aa1d8c7d5476f93ae0d543b7872f88821cba3b7ca2909a21afc29e854f06aa222c3b39225259e1fa432989fb108e11fc38c8155205d043e1ab84ff021e107a0e0c1c113ad1cb64fd860b13cd1c1e19d8348838310a41aa81c10786029c396870709aa1d9c967860b13f51cb60d686bf0a9614f4010802f0bd603b44f687210ed613cc396476b8a96151429e854f23ed1d9e445922512e11cb61aa876707ca1cb47df476786aa1cb46ee47638a261cb628b9032838310a41aa872d03821fd43a490210ec21b748a980bf0b9e10244f6472d88520d541e184e9142a06848584199a1624b7c0cc88fe8383070450a46d1892e28620e0c4d10a1210a41aa83c10786151429e83590da2070438384af09121cb4395c0ab0b71070639583590382278c4fa849709f244e44f741c183821d863a49021246e1b72396c673147d1cae21483550c161ccc0e0c75508520d541e1835706b213dc975841f02ee03dc0e084f7014e0d64913872a8da310a41aa872d14061b44399c7492042475c817472f814e0f0a396c72d0e9240840d5472d88521b4642786d08e57216c21788e68da30d5c1ac90f30da2493a390c3e307c2467238ad04722a511ae3a49021205e11ac815470986aa0d64269870908f61c4630d815524111c261aa835926491c1e1ab8355204a101c2e786c1817e4672348c46508ce4822334c5112065182e1ab835506b2136c23c9269080e186c2e780bf1abd12761aa83b1073e3e4a090c56102410b962b2804b093a0b922fcc44f24ca20e22bfc6a11725158e35081288a5b19dc2444523a06a454a28fc1a102a511de8288710884b091c86a40cf904a20a43ff872d0022033a207c44113ad100e0ef86fc87fb30dc6398c41060e323a1f9cc05185e0ab465543ed8b1e08e435e902722e90da603e805104c202b21b1c57726150bde54d85d915110b9623285630c610b862c58668858f01d41c542958d52439a12dca6314b60adc53f424f8676130c983421989da4192109c7af0b7d07fe3d287a903f71d2481087a10357201c815414586164a7209cc3cd21050486143824f0ec1034631888270fc1002635587b3001203440908265263e3d3a090c6ab0012034e0ff83631b21034634986ab0d52000c3d9800901a23f0411b8f9d03fe099c6bc82d3034201ac1738eac81a31a4c35586a900061ecc00480d101a608dc1c6859307560e4409080931b223f8c133856308ca35e402582d314b21d7c3b287670f56205c41587b70c620da429685270c160f6435e8e230272112420b841508223f8414d85f904321b3c16f8691090a145425d41218d561aa400187b30012034406983910756051409082671b21051635586a900061ecc00480d11e5e034a090c6930d561aa400187b3001203440698391046e11946bc8eb505a601a2069cfb7200a3fb406981ff1fad034e11b82671e2e012c52c875f0f563f5c2c780770d7a355414a40d18852024a004c7b30d560024068812101a63d3a090c121072e1c541328f4282433d24069c2650e29034600487b3046e0e3400180ef0d521aac38a805304ce458406890571ff21174349806903423ae2068c6ab00121c541c687b304ce08dc00186a901a240147eb8f1705a61594069875f0f561c240d08ec281a707ec0a282871bde100c80040d180121aac38a80ef0f66099c11b80030d521a4c1cb838d1e063f8c169856501a21d7c3d5871500a6458422e8765105618c4293825b03423ad2068c1fb028a0a1c6f084031fbd01a617383150f2201a43d5852280d31e4c3c888270f562e7a01cc2e712c1)) (q (ReplayFast.packedGroup 6 0x15141c685b7093a1aac5db85110d2608dc06981fd004200cc37f86bf007e04a41ca8fd51fa618340458efb1bf23cfc17489928253034c1aa82e509ce00847da8fb30c1a022c7798df90fde3ce2045c03d14b215941698765105618b201fc35505ca139c29e8545071a16dc24e86ab176e1444349823701a60b7c01f8fb301160cfc779408b86aa3ecc29e85450b6e1a4c0108df9060216f416a819d1cbd00fe16f835505ca139c29e8545071a16dc24e86ab176e1444349823701a6008401f83951faa3f4c0948efb1bf20c0479f87ed033a398a019c35505ca139c29e8545071a16dc24e86ab176e1444349823701a60d1c01982df062e1e4c3c887690f56022c01f83951faa3f4c2128a591e7e098c77d408b846e0d547ca8fb3216a3ce41318ef3007a2962019c53d06aa0b942738545071a16dc24e86f5068e1aac28881b70d2608dc069806b085200cc014802103a2075c253926f0fea11ac3a4819b0ac206940aa817505960c643c8879721721c940458f951f6a162c163408b85ca019c069803f072a022c7ea812d05d606c445645bd9f6a200c79c456181a60b941aa8eaf072a3aaa288c0d305ca0d547b483951ec106de2a781fd0a7a15142a591f681a70d5417284e703fa0e342a2853d073e0eac2db85bb0d2606dc0698009176e3e6c7cc876b0c1a08dc1d5839f06aa12543f78f3504c63bbc01e856514b20b4c91944e7a5a60e7c1da83ab1f2d12761aa80d288f30e441ce8d8483971904273406b80d6072a172c38d0a8a0d5423c82e525ae12746cd42e586aa11e42a2838d05ca0e441d4849d1b19139e1aa835919c511e650a847906aa4b5c6cd853d0a8a0e342db835909ee144223cca150a7a15141c682e507220ea46c685b71b1e0d541ac84e708f212bc288c0090911139e1728465140512765db80d288d70d6487943e983b61122172c3551b060e340fe80d30a7a15146bf839d1b0a16dc0048bb705ca125450a8a03091e067423f42e586b2139a170c4fd0e6d07f60fe866900d507f633481cb86aa072c6c18d8b071e364a0e5c3550d220d547cf83951f85071e276833d0ea5024e0e3800f06ae0d541ac87630126145428884ba801f071c1c685450a7a0d540e585bd001e01ac0fe82e107460ebc7cb82651eba3cd42db80091f360ba417e899285c301ac1aa82371f260ea47e282671ece018c1aa8f9307523f14049838d0a8a14f42db8bb70d2600247e48fcb05a6183417241fd838e01ac1aa8093046e0e342a2853d072e0e441ce8fa104ce09947af80631e6e01dc0fe8fa50b3a2edc34980091f4e3ea4306809505d21dc43ea82e083fb06b435f854b0a7a0d546aa876d0ed207f48a98fa3108e1c642f6902f04f607e20fecd550eda1da4409802106aa00bc2b082870b8607f42ed90c71bae0f6408f80ec80d712741aa8714801f01ac0e383e9074a0e3c39083a70b7a08dc1aa83591b163f3c13382651ed220bc79f846b0862003c0d092eb1111003e09d81371bbe003c710446b80d6071c1f483a7071e362c39085bd03961cb496780a50ecd0fa603581cb0ed60d5425387f50e92408423587730dba454c05f85cf08120fa2035c35503963e7c1aa8f950b7a072c0e38399073608dc1c685450a7a0d540498d831f5a099c1328f61105e3ce42db83550d261ab40048fb31f6a0b4c174806a8b7b072c0e3838d0a8a14f41aa85bd0c163e7c7ca83990b763eb2305c38d0a8a14f4305838f074a16ec7e7460b871a151429e8fc3072616ec7f345bd8396071c305838d0342068c2a2853d0b7a0e8c1d483910b763f122dec35501260e342a2853d0e123e4c1ce8fa10b7a1ab4004847f091e4bd45074709871a151429e8355072e0ebc2dd8f968c17072c0e383550c161c2438ac7111afe0e5c6c0471187460e446c447099b261c241c78d8a8e130d546c1460b8396071c1aa87090c161fd424e84a70d230e9c1cd8f94893b0eac24e460b838e0d543a490210d221b748a980bf0b9e102448a808910fa073c0ed88e7134613b430581ff07d11c260e581c706aa246c044888b039e076c47789b30c161e943a490210dba454c2e78691017e10244f34691838e0d543b08773093a3e7a305c25921c9140638a902e8397072c3b54463a5de432a0e5c4290396140430587f50e921b7405f902122a6173c817815506aa40ac30d84628c17071c26884a70a16126c27484eb0e22281c4fc87371419140628081c7071a1122280c1cb06aa14043fa87331405140621481c709a2129c285849b09d213b427581cf090223da231d28714050f7e0f381e90f01072e21481c70ed6125425387f50e924084817902b08c6072c0e7843d2042454c3a486dd09a2069c35c89ed11ea0f7c276878283974b3c0e5832112f1072e0e3838d089210a43b58495094e1fd481091530e921b7496781ad0d7e07840e5850110d6252c15a89688a031afc1c6844903c2182c0e5c355039614040d086ff01a5182e1948289224a249c49641c793ae182c38481c113f64b3c397876683831c240e381c10e9a1ebc3488a028f5f145428b8fec8e9b13cc81947098e12182c3b5471186aa0d6483387110f291cde1ac91388e5f0d54397460b838e07044eb84d10e9a1cdc3d784a70a161a4427484ed0f6610e430547b386b223a491389f88f5f1d3439b89d706aa1fd43a490210dba) (ReplayFast.packedGroup 6 0xbc21c85f8805f10a4513802f0a161d340cc402f8a8a14f42db8a270fe61fd43a481b70d360b1c01783199f7a231a017c84b005e487446b42c790ce2164865878c836f151429e84390b6d00ee07980210516076c0eb81c1144e151429e803b0df616dc214800f06ae13f421c84270e1206dc163811b0fea142c2768668858f1d2481086c50e42232a01dc76f00750a2e0eb802108520704513800f064e07441538e0f082a40cc25e8669063213b40a6ce2920e503ce01989d706aa103201dc03303f900be4a489430b4e24a2010c1db001e0d5401081d7251e20c2010c2c706aa0f042a5853d0bde1a641c6835507860534031872b0d2600840db87171f8e3e8c7f486ad0d56159c7f984770075008634c872b06aa0f0c0a680630a9614f42f786f500420d5401783331fee03cc2c5828b1bd51c5e2a5853d0bde06dc7fb469b919e27d486589488d33076c0e08735144d1a5638b86c485170a2c49a468d9d9a090c6a8418d898212fc0c685f8884b0a1c6e2419989d20662207cd87081e3642071c35706aa038a209c413084a402c34c8f86884b1a543508f9088273e3c80b869b2011103e1c98d9e836f06dc51b41b981ee02fc0a1418d89be278a007c5f50a96151401981c1144e109421481b90ea6003c3048413031a110421e89e1133e17e4970418d8382289c0f09203206612f44dd818d06760cd44cd418d9e2228fa007c1c105c206e420787530e061094019800f082e11040c6400f93ba003c459418d85c207840c691a5215a1a32207c1c1144e0b843a981b9084a10a420b840f03c249840c684dd137642b43b387fd0e3628c40a289928ecf129c368c6d113f1103e2128033081d1d8e14481b48333070451384eb09da28340e581988ea70c9c3a98093146d1d4e0dc88c68e9b129c285849709da23da18cc319148906e62128413037240ca39bc4eb09da23fa212c42500661cac4eb40e986ae0d5427180e9080d1cae1aa872a884b17d42a5854505c2182439b8a3f11ea3914428875b068a07045138425007f0d640e18177007d1cde1ab84ff0236107a39ac893085e27b2071c4e301c5043e21481c1144e0b842a2853d06aa0f0c1e085b90152043c014472b8786151429e83550e560f02399c96d13ba35244e542e185c22852087c9ed085e043c4494029885200a2397c6e7241d1cb626284bf117100a627e802906ae00bc85e841c8e4b42941a44721913240544a3449389f20d640ca84928cd319a444e4715a4ae0bea384c4c3098227ca348c4e3206519a604988fa8bf3131426088b682d705ac2fc465386b213ea319d2a10fba11c2071c0e3080d18b60e1914b2541182e81690e48bf30d541ac905a89f713ec91345db88fe194c2dec35506b2137423d44e589ca40ca2c6c7770365162e7d583e71bd5158610182dc8a230cec8d344d982ee120632e848e841f083c4dd809303ae231a235d0211a91083e1078093117a083c0ea80331112273c3b782bd122d109627484eb09da1202202c1d5118d083e04980332266083c4c188ad0ede243c15e81d510e1083e89982e1012600cc29e802106aa0d6421284c3080a2784467876f09be24945068309253a1e9481086c31a92186c107897e884b024c0e0803306aa0d644e888bf0ede137c4c589fb253a1e948108d4903aa1d9a202c033080a1094181830912da1dbc485442589d611aa202c4eb09860b841a380930d7e070421286c30c36101494e87a31096368432e849d8dfe1ac2202c4c30126109436285cf0d86186c275833500660d5c1aa8309093a1dbc4598f89039a080c4718931236617643f989c70a1610a4202449d8a7a0084450820f9f120cbc1074425a2660b84019883d10921c6c24e84d9061210944f0876f1249109642584eb08491366425901d22660b84456899b09d636840e6865d11ba123c0bb850c893b4a741a4833b13350cfe4e0833f1412125c5208a1b05c229142759133132a00cc4ee876f12420c24235d29d0f46212c212cda107db1974235433f86aa0cfc52083e98c92473219fc355143605c42fc818f032a05dc47d89950a1a407c0a2411d83a604720e0c2c7087e13cc3b1851b09b2135c01981c1146d0c6604988ce83830704463431789ae13d4374851a85d310fc1e042e5a2b2406c36b42c78066275a0fec9dd012622ca0dbc9ed0bb225020d8c2c10ff105a612882391e9504a6278848a82072164049889881a7207c39a81028117068475b406b850e0fb2019c03306b2068401fd2eb142900ce1c685450a7a0d5417284e70b76034c1aa82e509ce0e342a2853d0b6e1a4c288849d176e1aac01986cf007e098c035808b05a63f4c1ca8fb28117034c172835517623bea035c35505ca139c29e8545071a16dc24e80330dce28dc0db835505ca139c29e8545071a16dc3498511093a2edc35580330d9e00fc035842901a61bbc37382630116024c4bc8169118d022e1aa847f034a0b740bb84a70fe61fd480e8749204204a4045897b12d2024c28688a9039a2362094ca091356024c28688b9039a23a2045cd4925422704465850d039a23ea01fc0d305ca0d540458fd51fa63cfc306842505d2163401f408b872a3ed47d98f390b16183421282e9007f18cc3b8403386aa0b94273853d0a8a0e342db849d176e01ac0fe803303961e541f486fe80670d5417284e70a7a))) (q (q (ReplayFast.packedGroup 6 0x21dc12f817510fe057c1ae8e4e81db25d437981d3035e077400f8031005a46a407688c304be05d44f480c51b5e057c4ff425f8a9a14fc87c83310bdd06be4ba81ed035e077c46f830311b619e447541af92ea1bcc0ef81af05de3c844d78303131106be0ee897506621a440ef81ed04be09bc27783450cde22bc4958981018606bc3a3901d10964a2c8ac8c5d05d603dc155894e8cdf0c0c4c741af803e19f40d781550cdd09be4e18303132d097e34881df0de607b417d82fd034209bc0f681eb0d2a097c489469589ae151c29f83850b7509be37984d70a9a14fc0f681eb04de1aa436691a90bdd1a460ef81ed03d621cc181830f10da1c5442f467d8cfa0c0c45592a1130919f645792a1134d19e60ca908c8ce31904811466f8de6135c87c864108fe1adc23e910b25d1199e27c86668cd30b443f190928ca723f42868a2a8c9b1aac2dc463b8d063c22319c2b9127d18c648080c3113d1816050820504d107be32681ee8bf7088417e44e79a56347469b812d1b550bde17b8a6288f3139c980871108f235fa2fcc023003203b22edc4f722f517168a781c28b7b0fa4786922e8b1b05c4985458b899e031492f45538d7213243c1454f909e21443a4875b25aa06d22a5c43d0d0d15160eb8c75065e2fa415d81d514f514f6116842102ee17d490f44e58ad6418226fc6810cfa03a2249c4c5236111de276920a81a7034c2fb44478b1a1c1a219c749204247e2213d01d0a190e1621f8384884710fc18b44158996057c319440d8c0217ec074409d8146027401a44059df243ca1ffc399086643148b3400f816e015400742ef8cea0bba1f6c59121a50f2e0a482e30efe1d040c140b58b8a02d409583db086e0f2c3e64359897e14221abc84f10a21d243ad81c506ab40bc41086dc867f13bc02243198e8e20f417a42e189a2497c170852285eb1b748a982e1817e173c8cf4045868a407442591590dae03dc2fa91b4801f003c02242c7801e4a02145c00f0f15095e0078422849b003c31d420f801e46da0fec00f0c09072e00791e28383003c3384199801e49520c6c00f2241045e007811682d7003c1ff413f801e19ba087c00f20d5037600780dc81d3003c2a94035801e00d2033c067028e433407440cf819e18c2081c4c309d61a52077c05306f903a601e910c81c7332c5788c57259e32fa06fc13f01e1035e5c48b8b06162e4a049ced31012315201fc339098a36b40da403b81de16ea019c00f01ae037a014c0290066378c1f08dd880670f941f38f9e80533fa46f683e31f5d00869508b22801f0a2c47a800f0382289c071828b04ae0ce427680210052129c3f9901d007d008620282570382289c00784c51ffe03dc08180e2801f070451380e305c20a2c1aa8359001e23dc24b88ed11d213e4837848b0cd206742de400f8382289c07182e100661b44007816b1179003e0e08a2701c60b8401986d109da095c19c800f098a024c01081550a1e1d1c3a4901d0fea071428580f7039500860e08a2701c60b84010803b0b7a0cfa019c1c1144e13b407182e104ae0d6424984f9091605dc286901d0f461fcc074810f00661cac214850b031a4bfc33c872c806700cc07182e104ae276c0a28982821f038c27c81c1144e0d5483784e52596066428540e98382289c12b835901c613e424581770a1a40743f987570f1e1d5481084890cba124c276803306aa07f4074906f09ca1a449658733021e142a0fec1c1144e095c1ac80e309f2122c0bb850d203a1fcc3d1849309da0ce401982e1098a142c1a484290e5630da074c25711520bd445640e38382289c145825706aa1cdc51f80e301d22854107803313b6238c24b824d13961d1c83781fd119200ec0aa850e841f28541f6820e83fb2854074835520de05c401985bd03f9083e1638a3f100a03dc10742c781d20a2c01988e2841f28fc0e08a2704ae0a2c39b8da110a21e8400784a7039710a421040e981d2063407184390e5506360e08a2706aa0d640c640e98382289c12b8a3f05161cdc07484290a160d5c3f940e98e56038e0e08a2705161cdc0078355081a1d1c3f981cb01c613140da850b017e10a41e180a710621cd2071c1cb0382289c20a84bf041e038c949872d11060c6449c843901d1083e107835506b2137c1634415881a1fcc0e08a2705161cdc20a41cb881a1fcc01981c1144e0a2c39b81cb116605ac4e584bf082b142c0cc8a14839710343f980330382289c1458737098a024c284850b13ba072c0cc92f6881b095c0e08a27147e0d5e42592e30cba40741ab850d02ee123c50a4357851623d218cc2bb04ad0b1e0e588ca8517194c50a4257804226ea128c7a321c9093680e884b0a1a13646d041b79ffe0a7442e40e3a5261cb422380e28333003c1ab8429249d040e007835709fa109a010c323004100be91a823d04ae3d52010c1c1144e076c01781d70042131492688a10572228a010c1db112606640e08a27004210a401781d703a2040c15c88d68333075c01084290382289c276850b0fea1d2418c89408207234c08184ed200d040e4828fbd114103ce41b824d04a208e4796403b8a7a153c1aa85da805f075c0ed802f004210a40e08a2703a20c9c33484ed020600ec45382af114500ee2628093200e1c82017c1db0042070451385450a7a075c079828b00761bac37a81d10b6e) (ReplayFast.packedGroup 6 0x318a377c43b10451b4626d920920560554423924522f10fee1fd8c6719c218ac67e40958476025230bc33b049e130c1a4869d0d461c7c971453f8a7e35d411e8ee48a7f08ec1238d568a4b13cc21d917089bf12943f28832827b04f402681d921b1085e14c806f042d007e00f853e801f007c007409d803e0272206c01f0819106e00f84de8067007c019428b803e185a12bc01f0515093600f8256841f007c12641fd803e083a0e5c01f03f9070600f81ca8333007c0e0418d803e06620b5c01f0319045e00f8116827f007c0b5410f803e04fa074c01f021d037600f80dc8073007c0744035803e00d2013c01f0b8e165c20d8616803f007c4db8039056e009a1abc469008e0d5a01cc91d0a4a00e200fc01f0a4b09ec013424b8a4a3ccc776823d1af900be01792351dba092c78d469b89da403234cc84b203a13bc34c81c28a0b130c2828d488d332a2c8dc467980b611fa296c44f09ee14b22bcc6f32305159602885791c1111460a3806d0e090fde03680b10e1909763649126807b159401e910505a6094c12e4357828e0fda09cc4510271002635880090d6d0c560e78314830f0cec2758186862b0c8c2008357062a2eac8998ba4862b0d5c19884010cf20c545eb913317950c566a5832f054e17d42008315157a2aec90f817705fe19ec55a4315854e0ca42fa84010d320ce416f921f1c8a487442888530e8e1e8c3ad890712121b74817870722b202c40a38041062a01b4740469988022f5233cc35708022c6c2009133162d0d5e19783290662100433c8357163a2a8c5898623062218c419d8d4b163d0d5e19782a7065217d419884010672352c34c869b172e241c4848aaf09de1b5c90f921d09a221443a3883d03661d6c3ac814722b201b41ab469b8672188c18890e50c621e8c90e8abc8d332e545ec928525851a561488e05081119e6191832f06520cc42008b15175a2e2c55992ad1a962eba338c4f90ce61b9c370465382be111a1c3c4f9070d18a633d92a8870f06541c3432589a60c9230fc4d3070917be26e86708aeb134c3d842958ad60a522a3c54515b10bbe37682ee879f17841e742f386060bca1f8c5690ae9010e02183f08a7f13e426f86e084d7113c97541f197520aec5c241ed8dde3c820f5d22f1c020fa2016c7250a11009e49f8323005a24fc4db833103d60cbc461832912ea256c1588027146506be062919c805b00b44db8323127d00b649f802d065e230a016c02d03e206bc2f78331123d06be0f5832f03e20ca44ba802785ea1afc013402d83e20cbc0168a33118607ac194897505ea009e01385470a7e07b40f5891d1446263c0d7826a83e30af444781f111e2352c30f8a3a85530aa4872461f83da38b22a8d1bb22b114d6267925e85fb13d4371402d864e0cc401642c78c52187c29a426f86120d220d7c1ed0cf207b40d7867505f906be16388c3098a25d401381af25e61a5447e826f06924a5c18787550fea248c0e2850b0bde04ac2a8426f91fa4bcc0d784c503d61e8c3d287a9203a1d2481087a10ca607142878ab70a1605dc07b8155085209ba34ac97511860b1c0d7885303da4b8c32e82fc8d23063c24742c783da4682142c61b050900c63768f20804f009c51988c3068e1a54018869106720b1a348c63106521a42018ca2d062624742a3853f03da07ac135402780620ca40ee80268d2b077401642a98f46407442582a88d1b0c0c8ed86c28cdf130c305c3110c161fa2319c5cf0d8918c69358348855345641548e448a9b125c1ac442589da13141a4925f0f461ea405f901d0f42071428580f70852050a1a5d0211d8d0c96278851a860b130c284428582aa4c2a0f8c1ed03e1097e27586d6843338d476082d71d0d03ae31787068073007c2f7802d936e009e337888e803f0c9c49f834b064a00e4013801f03d60a24212401f803e00b409d80ea8073009c92980391202076c31988628073494c192801f005a2474144803903b603aa01cc1ed03d60a1c34682411b79009e013803883e304341514039864200e41a58219050a076c0f58863034207c412f886d060a3bb2142c03903d607b42a6853f0bda356a10cc1db10d100e610c912f007108660f681eb04d200e60ed885e804f009c92986331239009e192832103da07ac10c802701e62472013c11f003e009c056802d01d60efc0d181a103be074412f86330c62227c48f890d1232234401c86dd067a13b409591f284331a54192832103d61a640978063050a077c0e882188d33007c016811f01d607b40f580ab0e2a077c0d081a30072018421889d2807307b40f580631b8e373c6db80391b611a56192801f005a047c075832103da07ac21486950342068c38a81df03a21a646e18dc91ba236e401c8db48d3307b40f58219050a030c76c8ee91d160b9c4554219928a24ec10c88d48d2b153429f85ec80730b4401c469192ea28b43118a3288f70dfc23d467d89e2422a337c2bb127d17be05292528aa307b4434830310da19e4442403183be00c451989b703ba223c0ec897505760af448e81ed03d6494c0d0893f11860bec4c782f586060bc494f42c783a623c2155c74920420bd2137c0f90349097e0f682fa835f0ce419d88fc8063076401840ed888a146a018c6f303ba135c0e981af12ea15342a3853f003e00c42a880ed10aa46a41c28879058e)) (q (ReplayFast.packedGroup 6 0x13ac35d8785108e1e0c3a890490fea28040d58a34850b0dc438684eb0da213141a9835120921fd428584290d76069c3c288470f061d4419381b3036a055405f873720561b1491b861b0b9e4b943a2908905091d16368835106a61c3426284eb0d760dc482487f50a160d140df81db11211cde3c788f9068a1b4438684c506e213ac1a9835120921fd428586bb037e1dfa067c2d50ec6033a1b8c78f0f2623cc386835306a21b44824884f25c6131435d81a709d629e419d87a506921a7439b874506e11e4e38684eb0da213141a9835120921fd428584290eaa213c4708e4522b24a2c8dc85f513621e4607b81770cba1d4a3c7c1cf0e1a13ac36884c506a60d4482487f50a161e0c3a881b5025e22423c6c49714151e2e3868881092e22523c1c6d10e1a13140d3835306a21aec27584ac8eff076c44b474ba41e2642237c70d0da24a840af874b0fb611ba3bdc43d03911dce0aa85ee8ee3113c6514307879a474a16dc2c1060e0b6a34bc6970d851dbe1e68439249d1b46368870c8e5713f4395476b8142333404d80348ecf19cc24746d18da223123abc42b0a15003e22785db079a49f400790aa8ea712dc8e342fd8dae1b542fa865d05f91d364de849713511b46368833314691b460ea81d70da226e427686b9098606a4172875506a20d4c3cd87f311221cf627684c30e730ce469c4737802a00341a9835103520ce43cd84df0f46060c17583488e6b285c24b89f686e30d4c1a881a90f060dc2237c34d06a612fc2374733889e439465187a28e5b0c44196896e8e571c0c3704725856a2572390c35306a206a42768a788e2b0c9c4d447118dea1b9c4e2470d80222892368c1cd11e50c6e1a98351005a0c6c18e8a788d830ef47e7457b80a62e0225ec6e920c500460ef801113710a160e888e4808b40843a4902f050a40aa008c01113aa011425e44e989e24452022c4e913d610ec26a870d008a463450940458af61a4c50084990d820c5c0228a3c86330cfc18c457b945e15ec51e86bb09d227ac1a983510da21bcc51a81d30e1a23cc0d384d109de1e6c18c46d189d246a44f5457b89d227ac37691a889d3076400889d5118a13a4216857a8d8328bc50087211469120e2418182882b189420a458d86d61b4430d91cf263a173c36090aa8023004425ec1d311e5108e30d86c50b9e473a008c011084612f22bdc34d06a24574267857a897b28f421f84bd142513a60ee889089bf06a41a98351095a1d740e144bd89de0d14222c53d01ee0714402875b0cba214491e843f05fb45bc92742a1879a173c8f34011802228d438881dd03b20a8426f82fd0dda231419c86b903520d4c1a884d10f361e0c2a987470eaa13a444a42fd89ea1ae40d4835306a211143cd87830e8e1d5417e889122ba482c8d4906312a50bf642b920b114a181c17e4445897a1344266851b088a22d226fca35054207640ee871106721ae40d4835306a2137c44d88cd09a21e6c3c187470eaa13a60da81230389137e0088a3505421c441c685030e2a1ae40d4835306a21e0c2c684df06e10a862778a3d03ba1c4419c82a109d20e1483184b10c3e221c15a89568c3f19cc87944e989d2187c8c9830b20c61c9415a88908e4b255c854894c8c3f225483182b512bd13a630f906311020ad44aa42a18dda077438883390542284c5008891056a28bc4ae91930c760c2c4c842a18a32145c2748a13089e43cc150883907a6067420d847d0aee40da076c4d501d91c460ef89b88b1b1ae40d4835306a21e6c3c1883d109e1b0c34b91b88aa71ae40d4835306a21e6c3d1883d21ca1a8c3614371867214c4294884f0eaa1e948dc81c3229a4392150d24f0db643ca008c011146906fe0d4835306a212b43ae8751038a04940da40118e1a0d341a7801109a613cc50988391f2a10d40c9818b06e60f5401a4011802206fc15081df13610a8621f834f1fae077c4de89a90dda0dc44e241bf887e0e341a6834f14024b3c5098f951fae0dc42a980f7037e123c8f88eaf0db6290c89982a113323da41738f3e837f0d3c1a68f95067200342908177034206fc6c58755203a1d2418c86dd0f5a010c77d4553880a176c11684210f5a06540ce86db21c20b744be437183520d4c1a884ef0a7a154c07b875522b100463908011140109e60aa80bb814e0692008c4d30e2213a4277801103b20d341a788cd1176113c7ca848909760dc41e9841a802302ec39080110c36188c2c6401186721ae40d48531002a004400680070a5e40ac9048631107a211c424830b0622407438c81610dba1ce439e873f0ef6060c3cf81bf04fe0a5c13c471183521c5435c835306a21e1442386c30fd2186c2c6ca130b1a25da05dc72501761ae40d4835306a207740ef871110ea1344256879b0ea20c648ae89a0817706f41a6834f09d213bc21f861f03ba077c4d889c5089e43cc41c8f950db6064c0c58373084205ac05d47258e4a077c4d44725869a0d4c31084c908da1f6c421902b0e211c861a683530c42132485f87588e3f03dc29e471789ea1bb428d4715946a1344386471183b2077c458470d83b223120b4c16922211c263848fbb072a3f6a384c3ad07423e72382d01d1096154237dc4f71d090b961a883530f050116022833909e213bc26b843b079a12ec77c841d01ee17d4172404589de01143a392a1065a) (ReplayFast.packedGroup 6 0x12b6003882c890f001c3ce4483800e1f22239c00722ad11be003871288db001c3854423a33e2e04836440b899218ac3634389a33e102c8364133a2b20e24099440ba4ea2e021dbc5191f6d0d4e3769062854310a4217843117fe336c6688cc10542466a1a8c4230d850d3e00383450986142c78887f30fea212c81091b90d861b1430685850abe174c400403f807e048c0978c9c833313f4370866b03310d363ac90590a990c763d187f3107a0d2418dc3050d464832172c3450d7606a480e884b05da1e62142c4d10e8e20f43b19152837f133c1a28535251a06d20b0c0070c4601b481c9209108e051c0ad871903061b748a38740824b1d54427800da37211cc9454007800e003450981cf24321c94448400d801a26e2067c44f09f502363a387f3107a1b7491b850a80231a0c3954007800e23ca006c00703a223ca003c6d10e1a1314003800d0e41001e38684ed0da213140d3835306a2001c00886b9095a1e141728751108e1fd481588071401010e2b6840c800f001c006c6b90021001e00686d1034e0d441a9870d098a13b43c288470086001c30d902b1469010e36881a70e1a13b4262835106a612b43a881550365005622784f90915001e00386d1034e0d441a9870d098a13b43c288470b9e454c008c00d1469001e368870d098a13b41a88353034e12b43a881b5017e4b9417287f50a1610a43c2884708ba0034844800722a628d2003c6d10e1a1314276835106a6069c2568751036a0b943fa850b001a0f944f8800713420c8c49991c903b621ea003c6d1034e0d441a9870d098a13b43c2884720560b943fa850b095a1d440da83e503661c6c3ae85330a62001c29485210a5e0ce439e83490aa6033a006c1250022113c26e800d0086007c85384f90029007e27c844f09ba1b343258015803e41d4371400d850a28f40468339024a00440df800d203a1e8c9608145070e0052006c70d09da1b4426281bf001a142c214812509f20ce4008850d038a05dc07b91150db6108200ac4dd03de258a006c33900221174368870d098a005400680070fe61fd43fe901d0e921c6c28681b3258205142418160837f1b9c517408d864e26e2021c2851479004600887150da21c34262831d06720edc39040118e2a049438684ed037a1b4426281ad00220d341a7831b076e0d1c0f0808d014e1cb428584290086102c0bb848709be344c1e386ab0ada06fc20d86db2031102e38686d1098a00440d681bd0e2a0c6c1db8347011a0784053840b249206ca205c70d09da1b4426281250e2a0c6c1db808d0e5a142c2148747203a071407b822c8087049438684ed00861d1c80e92310385010e38686d1098a00440d681bd0e2a0c6c1db8347011a078405381b302aa109400886d1035a06f438a831b076e0d1c0f0808d014e47fc021408d88da0a1438689df13921b9c24b89d880871c5418d846d037a1b440d68011076e0d1c0f0811f024a1c342768285098a14c41a6800d000e14a428684df0eaa40743a487f3036a142c0218d151a1a1a7433281a1106a21946824043885202fc08f80430342014c05384b717020df4270840a808702342ad804288db0a1438684950936282c3738a0480870034290834f1a0e343c1d88042811b0a14298800d000e14a41a7838d1a2e341c34e808d22b619921dbc2850e1a1c443a686eb037d0c6e368870d098a13b428487f50e9206d43fe871b1aee05dc8778715024a1cdc3a586e7145e0c6c4d4814524ce261a18dc70d09da1b4426283b7063626e21dbc46f076e0c4c1968966876f1b440de81ad0022078408f89b90e1a13b436884c50a121fd43ec8353069a11b4350846f0ffa1c6c3fb87c7002a0034003834f028a060c87b872321ea0edc396832d12d51cb63fa87490fe64074396474b850a282c237832d12f91d1605281a48e6f0a1437581db0246226a38ac70d0da2131438a8d1b0e411c56092870d09da1b4426281a706a60d443a284ad0eba1d4438a872d1372076c39b870d09da1b4426281a705ca1fd4285835106a612b43a8812f03691cde142878b03da226a396c1bd0e1a1b440d68011068e143428781e104f305dc13c47158da21c3426284ed06a20d4c0d38745095a1d4438d875d0f0a14c400683310e5a06cc38a81b506720d24286827f063e0b341e547158e1a1cdc24a87148e6f0c9c4ce47358aee0dea396c70d126e125449741bf850a1c343c68a42824b1c341a78737024a1cd439686e71a321dfc39b870d024a13b436884c5034e0d4c1a884ad05ca1d7438d87f50a161d2c19c850d069206fc0bb8887034a029c0528bb3061e0cb44bb474b8e1a13b436884c5034e0b943fa850b0e6e049439a872d0dce26c40ed8887037e0cf43a5477f8e6e1c3409287350e5a1b9c0aa870d09da1b4426281a706a60d440d987470f361d161a78d18824b1d140928a2e8e8b1c3427682850da213140d3835306a21d142568751143a190426e86d10e1a131437390f90366055423f847d0ae612d437086e30b8e04fa3a2c285147a0d3c3738d188e6f049438682850da213143908a1d142e1b9c68d472d850a2872092c70d09da1b44262832713620ce4396834924be0c6c3d187a9093640743d089cd038a142c0928887014e10921b8ce4522b24a2c8dc85f50f210a16142832706e10a1614286d1034e0d441a9870d098a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130c2628ae6822f131425f8ade8227328462592a115d10176537805c81eb1fcc3ab40e3885e1482067c7f50ffa1c6c370404f809e2a4a048c0e725921a52033c0531e0d019654c875d195500be017832f0a06033c0f0405d8e122a3a02dd2cf153d013e5288a77259e2a82017c331005e0cbc5388a8d14964b3c54d403d89624baa017c32f0a06078422484f709161154247802f215a045c01e804f0b2e1dba027d219089213dc2458455091e197402d832f005e1204198803d0afa1a042cb85930b3601748f8806507ea103c027805101e60eb473b8f4f1f064544761406581ce12c48e8829080bb49bc071904d075a469a02dc449005e0cbc28181e109ee122c22b8ba70e7a063401ec4b10bc2039c856921b15ae0f3c1bc8038806f0f3420e9131081900be19785030686120402d81e1032a123c34292eb08ae11546e082df071a06f490c91ab031a044c01b80a300ca47c401e8f0106ca00bc32d85b90ade15a42aa8291046a01740488d4d1d920484747405d9fae39a475a913b1f3900f605182df071a08dc10281a500ba0f142d9865700ce024401e8ec28123060403a8490807b3b2c6a68e8f007a3a9a033c0671ee1019605192cd22320f0a02dc48106860cbc281805b031e07849758455091e0e340de806524b2411434491e10b26045c08980a3005d01969758455097203d485692cd022e028c021405b865e140c0f09219090211241a18331091e19cc197850300b617d4032842f0e9a316457b8cd7030e3362032c33100b6123c33984f7174e08ba02dc1bd25d6123c1c691f123c2465c08b8113006e028c017829500060ee40d2805b049606ec0338f151e9e3d6c76e80651e79019e7eb8fe31e0601947ce402f86ca00dc27b86c70f5a017401781bb00ce44743e087c521ee1c9c0bf8091028e351a033ce691e06019c6c841bb9d863ad474d81bb1a9908be1c690ed0cb2488c11786b700064b3475c8fcd1e92090478a4691832a3704848848e8903140c24083310e0512062818449091e0cc433986fe88930cbc0c7c503031e07821a1c32f0a06458c224834309023fb40f08b6724321daa240c50306861c04224832f03c2063c24786db23e10eb63b58b6686870cbc8b1850308920d0c0f08f212432063c7f68af3091e47c432e90ed0d4e0dec5dd41b1860606c21a1c503065e07840c78dc1065e458c281844903c212040c7876724322bcc1a18e6b034641fc6c98f9f091e197435583ad0d4d0d0e0c787672432458c1978af30d2219741a186a78f1a324c15a8c208903063c6e08155031e48642408eb70d221a9c3558f73034a3fac7f390df22023d12240c18f0ece48642408af30f160d0e24a834319420ad4614478b8f161e36275904d212d1e2e62b8af102be32fa1a1c4eb0a161fcc42586d51b420d0a3c2c3d101b600d23c1cf4505ce3dca3bfc3392581010e92783c300860f1a121cd7304863ca21d6c3ad1fcd1b1e8f8848b0892115c363455f8abe0a423b5c2b50eba125c612475d856a30ba3a6c42f192d1d2e19d87f324261ff238fc71f10091c2654f862b14e517862f385e100710f461e8803486870d0c6084117822e16be22b92ea8b5716ac2d78038891b1154246440f8e12103a39ec677091d136680e884b251613648dc4737857a2c62396c2b518651cae6a4883d108e40743d0873c8e4b19ec391c19518f51c8622a90f28e3b4bac366c1930d991c56957883c8e270ad4618471199361254646470d99d21254664470b856a2cb2375c44f09b62182368c42b21451b360c580348d8f02741e2462f83a20b622a9c1cd05b21bdc67686a1039a0b643178a950dd62c0426281d117fe33d45b885531f791a8619881cc8d3b0d0407e849721dd18be0eb82d8896f10c46604483a1d6461a087d0f92576177408742ed827e1b7a16cc1cd096e2a520fbc16b054d07d64258e450b0a4074330928905da05e416c81f503ee120a2f2c1470bbd12de19884b68bbf060c00bd0f7002d157e2f285df0071154e1a28dac839b073467942a18c5e05120e6ca95039a0a840ef84b78d8e2ffa150c1cd03be0a821a9c4d10a9e46e2150c2a1039a2a5425b81d306a632946788b7103b22c04268855319ea153c93b85a91901154e58083390aa6181c1708ee3061632022a9cb0106722a54668858b06221b321a9c1d3096e0a4c6528a1116e2076458084d106a633d493b854f190246e472292150cc2198c36286c30b86157c24344b7896e3292150c6a11529073667681cd152a1c2c386871103ae2c04368855319e20a84310869c8da3075c58092b516e21b4467a471183a20732386cc2b055e2ffa385c32303991b4627684c3068a36b436e812f02464b720e6c1cd0da20782370d29721c91b4654a86c7065e2ffa0e6ca950d421b1c5ff81cd194a33b45809069023633d415385f5030e1b361948c628d8f0aec65246a198560ad4652469d9ad22ffa332c6b104261ada325c76b2185174e8218d488aa72a540e8855309da2dc22a9c4c30a162c043fa8cf1201a40843f4832117c5120e23784828a67130c28590590fd514c6218900c8a5f482c8a590148a53498c8ae452189da1c7423b44fb8b0a183424344df8b86161430685d5090f17dc40d8486896f0af45e444518e8e4572003c00708a10fde00383f6858f001c1634355800e0d5200bc007002d) (ReplayFast.packedGroup 6 0x43fc0b3815122791ca61588ab88e1f0ab456346e3855a301a36fcc8906122f5236cc7630fb110ce01782d885ff136c21942a989de0d048658747203a212c945915902ee0bfc32e82a88d5f134435c82850a464af492f4699a2da04e42f046539b2a3fd41ce8d888aa31b64654410d88821122059c10d07a2076c05944ff800e1ca21e8c0e50bd213842a54227a03a1a648ac822701ee00cc1e84223909e1d542a841f582ca21320c6c4cb0ca505ee84e8272821b04340ed8ca8821b13fc0868c830d5e33ec60181d5160e05ec1968c6482f7088c67b830319da13bc510929d0b8a1e8c3d2817b10960b943a48787237209dc13a92a103ea1dcc66f410d8ff60634669810d0ff61abc67d8c0316ee49dc15b8bcc8d5f1fec0c6825119a513fe0e78b76821b043427f8560880f0ddc20345dd8dce4adc32090f92136177409f80390dbe16443574691828e05741fb463589ee1582087d2b7021d177e0ac85de8ac310f432a425189fa044412842ed8dce4adc1768561038243ec01c45618dce18d484d42ed8a82180c17642518c0e1dea0c6c34707b202ca066d285069102ce6698ca9039e2ddc0ea818d019a1584348827b144233e45838251099a49dc64192150d8a40ac19485d101663192348cb0719f2118c6014561831a1b3c06686ff0e1e1a4436c81d5160e133c67c8c2d237a0bcc36186c50dba40bc30d85cf07ce02fc0aa856124460a446328f0d05aa3d92348c1d5160e133c3488cf8819b32a40e7818d019a1b645bb8251979a0adc601832904a20c3c63246d98ff230b2066c1d5039e063405286d9019a2e3c5bb8b07190613bc267832918ca0c0c22386630b8906fe80e83f70389033619d81cf03aa300c5bb8b07019a13bc26781b50e8e40740e280f7080206fc64146d986621c3a103c5b1040e09ca33ac097006917ee33a85fa82c7058c0b680348cc705dc924452d889e14b214fc1c10dc5063665481d50cc61b645838cfb039e06345bb8cf919da0a7c7908cf6853f133c14f469199ee0a7e3058690831b352c0e7870316ee30b467c8ced2266320c34886b905820c0c11292cf0f46337c0c6829e8db32c1c3878cfb235e2ff42318cf88cc732a419886628d230ca463246638cc633b434886d919f6320c0e78b410dce300c67b830b23811a4634890a919f51fee60182ad18591b666018cfb20c61b623fcc2b1179907a60f381e90f311c3e60186d9985a0ab4654466383aa2c1a128ce2904a10bce3828746858f432c90e874685530a7436c40b385260c0c11282a90f46085480e82e505e6456405986630e1e0b1a3fbc0f72329088e11192c28fdf10fc1e147ed8a323dd2150c65f05411f8e0e5842086ab051c1aa47e18c460c4431847dd8676214c72286e10eaa4bb23edc17709d11f6626186c48fab0ab459247d1864644923e5d31b19cd1a5e28191ae8c2f0a1490a82e50502454a127c33b09d6093c30b831d0f4a212c810869725c5169e2d381448f932a247de8bf682c340e441e901d251605848ac452d89ba429c00f41fd8a5a07f23e3c1b302b7056c0ab83f68f7f10bc29947b9a3ea00e23dbc2b7172102a611080a925291ed6714808c8cf3044433c408d898202323d9ce292535141624a85048f6305dc98447af997a4a8462a479d90a20bf21f5c4c107d51e5e54d87eb14c51e56220822c8f27151c8658be88eaf10ac66446a19496432c5314645879a19122b2c04922050c8e3ab811f064500ee01d85be84c309842b245978d4a165a197c339065d19a601786a089cb1aa427245c586721712137c33504dd165e12a86688ac709542b14449884211242cb84048f230cdc19d8339165d1e3e19b833916591d3e0bb826a8b4f1d3c2d3478d898600b23c5c4c500591dae3b087a486e3213c3aa83708cf3110421044ab9e1a19e21f5c5330fd6176425583ea848f1104123475798321c9e1578bf08c8f18e4323803887af0f5c2e64323a21e0aec5ed402f864600ba384c19d04d51c0602983828d8f39bc1248e4a889313dc21088191df21122353cd9d025a37ba240c481091d196e32d85b88b8f171c2c886088d1310a411641f385a607ca29fc4f708320eb2115c22b0a7d19de2b492aa8cb7164c2474659878e0f0c2b690ba8c330684116408398a6020a29fc6850601120622a868880f701ec41c43d3889e09660ca92ea84a711541294197832e3a4a123c4f70842107c8b783d3048d094e33f8618848f165c86b424384860964240423d847a091c6b38253047634fc2338d6084a7354c2338d3c848f094c1238ed523123b3a11ec6590cb614fc11e8d6f08ce350232dcf2b0cb6391a32cc6591c7500ee33b803a8d2b1644927465b88ce3c9232ccee508ce3b7a32bc05325e1191621c85e123cd185698180628afb2dec8a98aaa843f14dc10f41ab8eaa40743a490210fe606aa254c6ab091d124687690fc88f7191423d448184823592224d0750c11103e347807f091d0fd630a92a6879f306423b8b50878b32ac24b8c9a8773328424b8cb283f7213c0fd885083df13740f743ada4e205aa1bcc17124fd0d962c983c686870ad415e8b86865f0cec19a8b46852b12545ad424b89521532017c329005d08be587849715fd06ee2178af6831f0ad4565418d82ee199a0c3c497005906063418300807f131401f417f969a2cc49508aa68243)) (q (ReplayFast.packedGroup 6 0xc2c55945ad83a2486416c452fa482129e2cd848e891704442ed43ad8bb613dc1e683ac813302649484481a5321fd2219c39b1f9d101e2588902863716b42d98038855f120424541078a0646b2019c4db079a042c0838033080e00d2141c4fd22c909ce2da82728183017c18d816d00be03045ff82af03b62a52071c4d90e8d03060b680c1098210cc071805f064e0a0c0ed802f805e1e5c82386a085ef0f6417b87492042292c865915314cd10ce02f816d0ef6076c0178a57055e2c92141c1d700bd071e52782831491030602f81db018106ee0808ce5093632ea080c497092a3312060c1c700be05b40eb80c102022be40f78af2820300bc54484ed241614843aa81bb0e921f22060c16d00be071c0eb8433065a463c01784ed094e49bc017834109da14bc2eb8a9b14c6223454e81ab038a070c07b81010bb6030424a8a828baf0d04276920b0a421d6c0d5842910a20bf4681452f868213b45258b0d241614843ad84290f39129e546852f15f910ce01784ed02da07b4193918f24de10cc25385d7151a14be2978bf88baf13b40d5834d08ee2a62253cce715361a7467f4433a4de2c2c57e84ed0506322c17fc49716110a0e1a68a4c838f017c0b6877b0506076c0e34295813e19d20e3cb6503ae1bac196802f03da2df40e382ff052a2daa17fc5db0ede10e493a926d15f62b5c25892eb21e606740d083c70d521f3c16e428383b600bc1418a55055e2c82141c32703ae00bc5bd918f164a2aac52b8d6916f218845b541c789d6295c59290111555030627684c30a120a0c06087f482c7131425f8aa880bf05b425383290ef605b4219805f065a058c0e38af905fe13b40d48337211e1c3c15882ad0dc62fdc5c286b9011a029480e87050d2210940e2850d18121b149068101052e05dc333931b0c3a0f2e1e587988a232bf424a8aec85ff0ab4175c3291649071e0ea81c680bf1dec0b6843302c60bac195805f06520cdc03886eb24de443c15684e117f21e1c5fa405f8a06017c0f042eb8652141a0e3c02f221d058e5a882ff192e175c0ea8ae502c632b4231851082c7325c2eb84c10682190c89981ef0c6231d464d8caf02c63234959842b092a0d7498881c705d63d822ebc02f0e4e29fa17fcb51068213b41958ae5098a1d2c2eb82ff038a03dc2ed918f191a326c3c3c4950f0d0bfe65684c50eaa40743a4902105fe1fcc40386c28baf00bc2eb8bf08e970cc45f8805f0bad11261ea85bc82c7110422480a70786042c08387ad02c60b72270c43d0e95017e038843d0c86138431a810b020e058c019803505ba017c8af4787a1de03dc31a4691907a211c80e87190386198c817461f8c3e110425c86908c631b9c8cc45d789da29fc2978ae4886705b421984a7994a0ab41948bfe886705b4253843303aa0cb43c385d70f3e1fe43fd849b0c611fee276918f07aa32dc663808d056240745da850d014a05dc86047f9868218c43ecc4ed092e126c6738cbb063a40740e2850d0fab03dc0bb87948f3f13b45858b09069a126c57e83d515d9175e1a084ed03521f54262878b1ffe35dc28481b7052e03fc08087f50ffa1d240da850f0082051c2eb830b05c633fc35c879e8fab2c2c58484c30f1a093c1858b0d18a6151a3c3c16d09da32b46558ae5069a326c3c3849b07aa32323c3c4c3136a0d04256c4ed1aee43bc28484ad0fe90f5622784f70882029c1e183730e3a0f54083841e8e97029c2ed83c30216041c3c34631855a0ca460245d783061d04236898d18a628e22a5c4c5097e2bf2288c32917e1129e3bd8b710ef605b421981d50a060cb43818b51066e2de45558b7b098a093c5be90a916860c2c0a286312326428492f87a50f52186c5b580bf0e921e84227902f02aa129c24d847f16b60dcc6ff871c894f02fc2e784a707ca2d9426d854a8a0f1f545a8416d82da303a256c74906a90fa63b8874681831d24060431b83b619a2113c4950a0d05b619083290fb20c6c3bd85030ff205b491783e90c92380435f86ff2446002460e416d8ff60c6c3ec877b0ff205b2081c33909da130c1828fff1aee040c288885d0fea1d2c03685d7204212b430e920c82db30643e88c2b184a13b403881d5159607fc8728bdb0672118c14282b71866308c80e9289170e143460980a502ee089c0b681a4850713b426181030a121fcc3fa82e50e920a0c36e47fb8ef62cb23fccb2d09da306419c87f9245e0fa470087d103aa02948608177038640745ed828515951fe659687d1184a30ac60c81d518a60ce427681a90d722f6c5658c13050a07fc872901d0a1a0b8c3cc828104fe46721bcc4c5067213b43f987f5203a1d241bc478786de00d2348c0a700850de628681c50a1e1a440da431b985e0c6c0ed86690ef61f6418d8b2d09da1e1c0eb8bdb0d7e2b2c23187f909360734611837918391fe68088a688f0f0d34612431b985e1dec3ec8b2d09da130c3c3895918322b2c19c831d069a407428681c506aa1d243a887a50fea212418d90e486ab01b41aa81b28f0f075421945df89da4074944850d038a497c22381790f0d03060da80c1036601042ef47d9865a30c2342c685091d1e1e02083f68f0703140618be08c8b04e4322477b839e0744219c4330fa11dce3c18eb685ff326c65282ff1959141e2188506801f10e4007826a8db31d2481086d882cf) (ReplayFast.packedGroup 6 0x4fe0e7862f24321dea09dc70f1595041e2298282820b0b2c0604039859600e4060410189fa158201cc5ad0072041c1958aaa8073040401c81eb245e082c0b8864925ca16b4281832d02e607bc0ed813b020a21140cd81670b7a16d491190870dfe17c409f866b038217320f7c5ad0a0606b489f81ee8073041c2d68631007207545554039820218c408385ad045600e45b981010c6208ac01c8209065a13140f781070b5a2dec231824f045e2dd2115c1070b5a2de4104832d0c6207bc08385ad098a07545a181450f4a1d2481087630af9082619681ef098a0d1c08385ad16522c9c127879683df0a04083c1010c62041c0f5884502760414917820b0c92076c2d68191065a066c0b385bd2446140c37f811104c50646375844880731e7401c413b814a4302090c83d108e407438c8646820f0404318810703aa0824090832d02760a9c08082cb0c6207541048121020e0cb409d845d19e608ac14f413b958e1e1c19c84ed059605c422e92010c363004361822b04de20f2083c121020e18c2090c2090596040431881d508ba07bc01c812102760644115829f054f0adc55c429f89860ce4276828504df0c74213422b82e21d4442486752419064615b8bd282770ce4276845d0f0e18f428681c5180e2b1c5f4893d170a0d543bb826e807301c40b88191032a39ec1159201034a19fc327813b013e04dc01c8035054e172c05e41218596040431881d503b607bc090844f09da05c422e8bf1195a0a7c41e8847203a1c6463a8ae5067a191e0e1831da03a1ae40d481c503d20d5214fc6c30fd6186c89e8c968413040431881d503b613b40b880a5053e0cb40828ca506721a5c10481a502ee143480e831c8413191c3d1901d04111a5e19c84ed0c7a08268ff850c820b08846668191041200d40828400853f18c4052810103aa13b40b881ef0f3a06940bb829f0672143480e87a30c7a191c18ec31d050a2c22323cc87028a33fa31ed01d0f4618f418e8c048c7b302c0a28bea853f18c40ed810103aa07bc2818703089e13b40b88121195a0a7c916847f227a0f54786429f8c36193c31e86c3107a40740e1928b067a31dc27c829e82e748bc105864902e601c431c86468cf30aec54d4647839607da301c2bb14ad17f605585b5078d177e0a28a988797130c25f8bfa820304040ea863085ff432c3a48b7d0fea124a140c5ad06422d420f3ca51160a1e54578403f898a00fc19c85df03ce0b920ffcd0117aa0c2c2008c8883f712fc17f84ed0a123ffc3fe82b701ee1c6c5848ab9080205142a34101865a0402083c1db19490406080869d02022b1c1e5810702021f24937829305960a041bc8a6317f20ce41a384ed0a0607ec1a68495180a30245fa91b90cba07fa24ec5b123950f2e080828117fe0d1c34b43b98e92408491d81b286f30ce435c84ed035214247ff8d770fea1d241ef837906a90a0608087c914c6076c5f84107980e04062d681071556041c080926f0b5a0a041e583b90fea46c45be43cb8b5a041c14087c914ae16b4231825116c90a0608385ad16f5041e1408b0b0502040493787c91536339c0ed84ed0a121fd43a481b5019206cc3f9901d052605641e585fd020e12722fec4ed0a121ff438d8fff056e03dc67f8bd3028a100464343cb89da14243fa8749036a1fcc1e5827f1a0648741728c86893b32d44df83f6879713b428487f50e9206cc0aa8cf30c7219cc11986030bfa070432392830d650a06080926f09da14243fa90210fe640740d487c905961ae436186c5093a292c57e81db0c3a2b9419c8fff0f1a1434140806d0795127627685090fea0ee681086c50e921d8a080c5ad02022aac08085ad16f604042d68b6b0b5a1f240808463092e125452b83b916e22d6c05386390cf211043e743b996d22d842458b5c845f09445b14101893a04043e4822f1622293c57f849516061f64577422f845e127408087c91496076c5728511161a2c04899854725f2122c57b422f820213b41dc822e893b040424e85110f3e2c0224ec10109da1f2408381c687732c241a68afc83ff029c24e86911be104063e4810107721fec0ff8ce7092a2a6c6798d03198e1f66088880083ff04041dc81ff193633a4401828483ff1f6427681ff0356125416581a9100a33046528cf5014e0ce4142850d06924564348806d0ffd201608884632266201428681770f2a1c3430b8c78900b32bc64b843d0a79200e30b921d18fd1ffe35c902b22a6187414083ca8ff71f2408083b903b62a6c0ed8a8d0fb3118c276849503f62a5417eca89153a2a0c21c834505f90ee628192b5077246bc67943b9a56a140c23183b9235e094466843b9951a125454a879f150504063fd90b30202044467f8497093633ac65e880119b904063ff8463064201c408883b906721f646728cd509c204021dccb6707722006220853c8fff13b4678834d19b51fee859810783b6041a3fcc4d903991f3e1e183c70ada072a3e4c11f0c611e7e31c86730466481c0e0479d84424b12256c4ed0a121fd40d486b9069a0f7c2564797820e2caa1fbd28b07ee45623c3c4c3098a2b223a5c4f7014602740b58e3922f603c2393d18f03991a762d68b248ceb186c9004643a2aa16541e346318b5a140c31844a7894e4552318c32b210116b60e785ac84c70a9c15185fd04c604fc35945d79562))) (q (q (ReplayFast.packedGroup 6 0x8be6448c7d19020fa43c9422b86720c0c0b191c119b1079e26284ed007231640f38c630a1610ac1ea8c50841b4774105cc7d08c6321a104ccb708c6331a0fdccb719920b1c63c41eb821a034c276802100722b1c56a8af704561304285842b15da0f54580410d8042043408bd18f17fd043608680d30042094408b417f99e2126c6604117822e0a4c8c78cf502c632042008157856e2f2208bc039231e318a086c159004103e697e884e81a704fc2248021027e00e45998b25155603245b290cb0e921e9415b8225163210045a1402d805a034c0ab8117067213b408685091aee1e2c3fa81770e92143c07c817e81a700b401080d3022f13142608af681a7034c27685090fea1ff43a4871b021a43940bf8225022d05fe01c8208821b092c10540d3827e00e4599826f164a2d9417f90cb0e921e941128b43070e2dc2016c0d303d605fc19c84ed0a1235dc3fa810d02ee1d24125802d0a1e03e61878155034a03e40528b8483d7131409d417f81a6055e09f844881a70084069817f02ad06ce1b583c282ff13140acd18f1601055e19c84ed0a121ff438d810d049608940168117861e03e45f4811388022e12086c03903ce2b52069c021027e03268c78b708043008464d80210192034c24a8ca5078a32341238f210219034e0698021022e04fc08940d3804204fc64d80d3092a32942ed8c8c81a7045c01c817f193613b428487f50e9200e457292a118910326010813f0192055c64d811700722b9406987490fea2d44276850b085232941e283711e0a32ba0abc0c90042045c09f803916a213b428487f50e92055c56f835517dd055e0108117027e0324089cb5109da14243fa874900722b94069c355082903260108c9b0192008408f813f092a044c0ab84ed092e0a4c01c8c4917e20f1495092cf0e8e32b480e82ed195e0d148ac80d32515055e5a4848b169d044e24a8adb09162b82064c2930042045c08f813f007207ac0bf84ed0a121fcc3fa901d0e92056462289a517de06d40d980c902ae044a0acc021022e00e409f817f09da14243fa87490fe640740f58293023e4a844b2850f036a05640ae811387ee0944089417f969a05fc140874916ae1fd41ac41eb80422b9201fc4c5067213b4950815f0e8e0bcc223901d007e0c3c28681c5057e01b4131877c82f70c448e04163844a00fc3d1415b858207aa07cc4c5067213b40d480390f1635dc28481770fe61fd43a481b3036a055416682d104fe06943cc80a5041a3442069c84b00da06a435d86d70daa1614069879901f20b9416290c881a709d413b80d281f306a435d82e50f320b0c0c14021804213b407c8af302c605ec0ad8bf717f24a843a38749203a1fd428686d102ee2ffc3ca8bf482b7008407c8af302c605ec19c811f03f6333c15b82ad23822f0c61283110606056c6728c7f0bf633a20fdcaf302c605ec27692a10e8e1d2480e87f5055a14342848177092a07ec60e8795185507ee19c816315e605ec15682b725421d243d2822509da1fd42858747203a143408f8509092a071414f842902e607ec1178607084107ee27687f50a1610a41b882c7190105ee01c8be509da00e40f385090a1610a462c8c5f08c6432c24b8c6d0e92318c63583710ce231ba0b1cac715e6082c12584ed0456142c2148afd092e2c04584853d080a19cc58640f98042058c07c81fb054e2fe426284ed00724a840b984950e921e943fa90e50a160c3c2148b85180a2fd4052817a854f00840b181fb01f20a9c23a8251084d11d6010816301f207ec153811f19d2056c213c2ad1849056e4fe84c5067213b414984270f461e9480e87490a1a07140d9815b0369109e15b8225178649dc63f42a7898a0f6419c84ed023e4a8424a87470e9240743d287f5055a14340e282250a160a7e03684370f9a098e398873f222508be3868c8917aa02a468041fb8072317c07c8495007231442ed8c6282f716d40bd905483cf131401c87f30fea40743a4850d036605dc0aa874503cd03e6262833909da00e43c58d770a1205dc3fa8749036605540d280a5041a05040f3831106060c3c95082d1178a2e7489980f883cf1edc5f241638042058c0f38ac3092a2b142ed8ac083cf079c128813a83cf2bf40108163045e08ac27684bf0a1610a409d8495067213b408f81fb04c61e8c80e884b0a1a05dc0f392e30dae19742fa87531601098e11282a70a2202a42a3422b8ffa1c6c11282b7045508be01c8ad1092a2b4c2ed8acc82c7098c1054021827e00e40108b3304de2dac9508173092a1d243d28b25053e089415b8b1916862d6c0548b78804304fc117802104de2dac09f92a1259e05cc3a48b7b0f4a08945bc872f0dce3c8459f4021845e058c5558b7d23621fd42248749084e0082224c5071659109e0b18aab16d64a843a487a50fea089415b850909264bec2008b46882b4a845ef4355a196143c195cc9502be310a104c20917c90a7e1568b2c85032a9c5988b4d259e05cc5aa825716a509be09f8aaa84c7152c125c33909da00b4181830f045508be01c8b32845704ec11584010a8d08ae1538aac841f11d40ba41998dce190410781990ae611fa105c03915a908268658c5883df1e9411241eb86061aba0cdc19b14d505ce95087490fea125c0b9419b866e0ab49608a6482e7092c20a417180722f920b3c2bb158d) (ReplayFast.packedGroup 6 0x136466d405b809e066c546404f802a075c0f3822709da013c02d81c703f64b3c0b98cfe83f7079c11384ed009e2c2c1a68b08838f00e456a9011092e31aa02dc1e70072013c11384ed033607ec02d81c6809f079c0cd8015045600540cd81e7044e013c11784bf048e3ef496787470ff2340a123c0150336079c113804f045e2c341238d490ff220f2123c1e7161508be25f803915aa3ef43a381cd03da1364637404f83ce066c00a804f045707b40e6404f8072066c0f3822714e2013c52592a10e8e136454a4227807204fc0f38b33027e2aac9678b7a841b13b4290900d159507ee539834d14e907ae57584b70d362d620f3c3270029066e0ed801482c713b431640818102190a080c4ed0902142201bce291075005600a8bf1002a04fc01b810102c6066c2178a7e833714cc1f584ed018e294a0b1c1e7002a32b2089c5d91959040e2768521069d00de00a8037192d005600a8103020200dc5fb8171067213b409d87f30ffa407438d81c5044a439407b8be9061e044c3e8413b8982142c2178a62820700540cd40d989f22e9c30f4015802a036409d82bb098204040f5803902c613b454c8311020617143a78a8c82c70aec53840158276040406c8039002a07ac15d8a710576130419c84ed02c61e8c3d4901d0f4214340e2850b02ee03dc3444163855a0adc1128a6914b61c942a24103867213b40b140d9806e040415d8a88806f07ac8c7813f002a0404081820d03d6079c53f84f903f6138c1e6828308aa089c9388439008600dc06c809c844f4a8c5a884ed1936089c64641fb8fe640741068103027e140c0f581fb03ce46bc1e7420d82062fc4106813f02062d5c080803903ce08ac6248cad195e130c285842905b2463c1b8846b193508ae0f3820d03f604fc0818b5700721fcc3fa901d2042482c6578c49136a32b41a784c31a9210a42188c9b06a23232106c13f02062d420fdc103020229fa081c1fb0205066e09f8b248207040c00a813f03360834592824704561e948108333045d091e592825702e22fe43958c06845f00e45f28c071a922fe2115c33902e24b04602420d827e040c0cd822b164a079c10684ed07961ce2106d01d0eb61e8c42890e5041a0c0c0b8422b8336040c09f87f30ffa1c6c5928103007208ac1128be48457212c081820d857a0c8c5c28c09041705ec5f4419b820604045314103857607ec081813b0202066c2768a990a9a2a320cdc33909da00e43f987fd203a1c6c0e280f7056e066c9608a7083f7463c0f5419b807229cc52e8225007229cc53e84010335040e15d810303d613e43398e85020607ac339810103ce19e42618101002a00e45388a8d0c561a343e8825b0e4615120fac7a3044907ae08082d882f30c0c2e24103820205e40f581e70d2604ec08083d90cf20b64276803914e22a340818d49092a20f442582fc83d7040454e41e7866600520bcd18f05b104ee080813f0c0504060ea801481eb327c0b98cb081a732d465092cf1895005609d80d3002a03dc09f810102f204445a884ed18320d040e287550e9203d2080c13b01a600e40f38c49195a4b3c08041e78276034c00a80f7027e00e45a88c4903ce04060808c9a83cf4a840b987471956407412b9159195d00ce21e8032837f0d141a08c1a833305b49508c16830f3fbc7d083e71bc904ee57280d3827e140c0f0813b002a03dc0c380d3022213b419c81c50eaa40743d181bf0e92131464e81710dc24a8496081e717f2301426e87490a1e055426281b50c82066423e844b17ee30241ee9048837f1d2486582ad1845034e27680f7067207143aa901d0f461d6c08881bf02220ce427680f7038a40743d1875502e21b8496081e701a630120f3c6e317b9034e27680f7067207143aa8749098a32740b892a10a1e05542148bf90066114c06941bf898a1d240da833921ca143c0d381bf055a09fc0b692a125820b3418f86bb07e630c461285dd186506260c481f4837f131436c4187802a04fc0888448827704fc8478015022204ea0bdce450bea3b8a0bccbf116a213b453f874d2019005609f8503002a078202dc17300b5056e19a815a82c70c440c341578e8e20f48fc40ff993a0a7497040a998b6126c626402d898a143c0da8155017e050c04b809f0342213401a402181fe13fa00ac02d09da005401080a9098a2fc40808c9721961d243fa850b08563234086c3d5194904068c78ca481eb2fc48658c9681a7190489e40cb896a0932054c01515c900b609f8b51002b008401c80d309da005409d84c5005a2f940548c09022e2fdc5ff838707aa2fa45fa82250856468a054c4c509da045c5fb8bff07aa1dc407a8bf4805b0084069801502760ce4016810103ce0ab46118c2b23820e1c1818c12805b00b41568c331846432c3a38771185500b68c782ad18550056069833909da00b4010811f00720a4c08681eb002a2f9449e8bf717fe02a4604838717d20c0c11285c50a6a1e8c0bc80cb037d02a601c8be50526058c5f48401170a0c3c39940158672079c0fd8015041a02a40ab838719a205ec678415799020f5463c40a9a456082410580a9070e055a106c38d09360834915817f070e3212106c5030419005619c84ed060617148e08177002a33420fdc1e7052608ac11782470802092c1ea81fa8497126c89982b717a1091e66882c719e9)) (q (ReplayFast.packedGroup 6 0x50c07281b7005e03d206ac13b01fe005405480a7098a0ce406a842506160ca406e40f5996a31dc81c833d0299037661e824f187d00de08b813b01fe005400880a9014e2e3c19481b9006e062407a842901b903d627684c50a1604fc3fa8c4b208232d201bc0d301ea311424b803681eb13143d980f48373131419c80d5084a0c4c5cb824f172906de07f817398de05c662482a1187503fe0ed81cf16f200540e780ff02e20ca459840ff8022352c08b813b02e200540e784c5065203fa0b8c1cf16a200446a58117027605cc00a8011039e02a405384c502e206dc0c4844101bb04440a182a3045203720dbc32f0fc22dfc2d38b4482e32dbc1278b6c8023076c0088cab002206e409d8171036e02a42208011014e045c0df8cd519fe16349678ce4837f0d0427684c5034e33fc35c808d203a10940a681c520560a5c16787988373041463541b7802230ba0b8c01102e1017e3fa91d90ff900460ed8105037206dc0b6805f068204ec05484c50022311c1ea8c45092e43bc3ea8d7680230d0405480a7027600542818425061606fc24b833118c60f540088c38837f0d040dd41b9836e073c06041b783b606e40db41bb898a04043318d76837302a409d8173014e03540df414d907a211c80e8719038a06e40da40d58672053202fc1db00bd007600e815880bf04ec00a805f020a31242628c6f049e0cc4636405f80be03540dd813b02e602a40dfc10d193506ee09d80a9014e053202fc1b700be073c59941b7827605cc05481cf03372dac1ea8b7082ff2dd41ea8b6e805f00540178fdd07860dc407a87ad05e100be65389ad005d0536188842481ff2cdc1278b38815302a46a5814d198a076c0a680ff020a314207fc13b01fe053408f817f191a03fc1a0813b09da0534262877f06221ea42e291e50f4205dc07b850b085208b4660417f89da13144a88c1506721dfc18887a50b8a497c8f287490f8d03fe07f814d8152352c0a641619892051461d414d83b605840a68cab027605fc0a68c6b022e30bc67f92cf02c633940df918f19e105fe0a68171839e2de20a6c14d02c30b2c02f414d893604ec0e78117029a0584624813b098a126c27685090fea40840eb4161898a13b428487fd0e36439419c8311095a31b20a6cb5116f61e3c0b08b328153076c0548cc901523314054801502761314646824f0662331a07fc1cf16b502a60ed80ff1a0203fc05481cf0276126c2628caf16fa3ffc276833901ee1e2c18981fe81ff076c07f413f89d613140a6403789d6131401b40ff815203fc09d81cf09d613145bc813f0a12142c0bf81bb231e06fa07fc0a9093613ac0e7813b098a14243f981171c522d441278b7a8153076c0548d010152045c09d849b039e32bc262879101fe06dc2568d0281ff1e4418881610f1613b45bd40a9822e04ec08f819b039e32ac2628b79015203fc0b6803902fe463c0dd40ff815213140078c2f007e00e40b88ce4815302a40df80fe833713ac09d84c5093614243f981e7039e05b4382819a83cf126c26284eb0a121ff438d87f520424b0c0ebd0391959071e1948c6e837f10ac66a419b89d614243fe871b16a2066c060c0c1166506de0828b3881ff13ac26280ff0a16033c61a40a982da131407f803908560414054419b8f224b020b0d2c1205a3b1a09dc1db0275056622b871c82770754572813b039e2aac08b8b0b0cde2c240b0815915ee352c565816308562bb406c8b0082c7130c35c833909da06a464e850b052e1fd43fe878120421c6c36182cf21c905663378b0909da056457e8d491602211c06c87a10a220c120b0c1cf155604ec08b8b0b0cde2c2426180150a061bfc5868161159603fc8de86c51a921b0c2e78afd0c3645b457b842b0e52488c5764161898613b409f850b0852044429e8b00827f38a43f9413b802a0ca456a411786620052085c4d1077104263ab8cd88133042404c410789b6041a06ac339037d016e0858634801f09ec007404f81aa37fa01cc337036d005609f800f002a075c0cd81e7164a13b401c813b0fea1d2417b915d158d00e60078bf7009e003c08b402f8fe20582007c04f00b613b40b1819b001e079c0179015201a10bc3a3901d039a09ac0bb819503860cf463e402f83ce066c00781cd002a075c0178a88801f058c027803903ce003c21c858d19e5058e0b1805b09da00540eb819b038e292c3df8af6838f0054027803903ae003c5804171a31e05fa01cc17100720054027813f038e0c9c0eb8209231e07aa0e3c19b150605c60b8805b0072066c02784ed08c61afc2988727151105c602d84ed007214c400a832703362a6a081d2b900c500e600a81d715da00e400a81d702c62b54261819b00b613b452588c10862040c106850b161a1fd495a834b1611058e00a81d7064e2c2a02dc19b002a013c0eb813f03ce2aac5bd84630e4e2d92027c04f17f207ec02d804f02c6013c0b84163958e05cc602405b83f6013c00a805b03da2ffa02dc04f00b605c46048ac7097e0d1427692a102c61d1c3a48177203a212c3fa81c50daa097c28580f70cba17d4214875317fd016e09f8b25009f00540eb8039009e071c02d8c5f03ce49bc57e90150ea2339c67288490fd1071e00a81d7038d07ee0eb8014838f013c0cd8015027e2a345b58afd202a1d1c80e81c708ee33a495a8c24838f) (ReplayFast.packedGroup 6 0x4ec02d874719364a840828c4880b71364652403f805e00de004810c805f002406084ed005e045c0828039006e312201ccc9708563232017c13b00220304004811709da00e460c8c97195e0d04017901d038605dc3338ca4807304ec0608009022e13b464b802f0ee23292017c4c50fe6142c046842b192100b61a2901d109607143fb8e448013030400880150a0600246a58111005a035400a80110222352c19c813b098a00bc0538441084a050c05f80bd036a1d1c1948e29037100be08b80151a9613b4194802f007204246818cc90a0a31ba01cc015065213b409d800f023e00fc7148c6d011a3162017c4ed0276333c67487b519cd00b600a80090222013c060802d01ca0f3421e84db028644c40d081a3012e027c0658153006900b600a81111a96013c19c813b098a00b40538441084a050c05f81b50e8e4074425850d02ee02ec0748099084202142fa82291c8a1b7a016c0150022352c14984ed0276131408f83310b7a00b4054805f0f4a142c872842902120dc46318e2901fd00b60168cd70856331a004c0c1005e01b401c8008803b007427040398276004405380dd071a005421e83d101ca0f6408f8039016a033c21b87d320f2016c967810b020a318c11180d918dd016e1c68693094500e609d8011001e047c6738141007e0414636400980da0054017843d079a0f440608339027613b40588009007213f402d81ab038a03dc20f405b802a10f400883d10162013c09d84ed098a041466d867300b63c7401a809f067202440a68632807333a496781c6801304ec0608015002200bc03683d10162033c26285030d9e0bcc8de80390dfe143c815861b08d2002465d40cf82da4b3c61240b589da04ec2628015023e327428580f700be033c0a18329056202945c840b18276131400a8cc719ce12540bf810080db0054017843d07a2030422e916d0b9e463c19c813b09da13140d38cf30d72454c291883d02420c3c07a901d029a1e640e280a5052e2e1a017c13b0182045c036802f19ae333c967810518b100be09d8015022e00bc05880a70022037419c84ed098a069c05a81410d7202340c8869101b240ac36283db0f36117c66d41419a06036467940dd867206ea05ac6cf032102c60588cd7199e4b3c1948c5881630414058406d818200bc08b813b002203741ea8cd1027600440608117005e03741ea80a7071a117419c84ed098a069c615806d19e61ae43b08121011a1d5481586c5084a14340e280b5052e1e6c3cc814b0c1e1134171877880db0f540538339027613b40d38cf30d721d840468755084a01b40e240dd8b7a037408480b118b213b466886290cce31f40bb817881630ce427681a70856331c6288c1d0d721d8405840dd81ba308c62c8cd70fba1e8c3b88cd081bb10ac6638c51183a1dac3ee40b1811a1d543d281c521ca01b614b80f50f3100be08b8015009e0ce409d84ed098a069c08f8c9d0a161fcc3fa87fd203a1d24810871b0a1a06d428790e500da051c02080b1005e050414b817f0d72058c815831d03d21e6430e846f05c60b22017c13b002213b4262850b01ba1fd43a4850f02aa1fcc80e850d02ee0ce42de80a9034a029404b809f006a06240178c6c82bf33a40af8c6e832304ec21483390022047c007819b014e06ec00a80bd0322041409d8339084a06e417981b70a1e333c0af8c58837331bc1878bd4836f10a419c813b09da131417981b50a1e02fc1ee814301ee07143aa9049056211845e14191832230ca0cdc105021213140c88039033610ac24a8cce833732ec01f8c50832305b401f8c2482ff339c0af832918d905063fa87490a1e05b402f815f184d03763f987f5203a1d2428682790a1d017e3fa87490a1e1fcc80e850d20420ce427684c500be40ac06e84690639037619c84c500be0de205ec20704e641541028382805b0044276813b098a327428580f70fe61fd480e87490a1a06d42878177017e05540d280bb013e050406e80bd0059037625c84b308f64b92019c4fd087a041c01981c90c021a62060c1cf01822d4206ac0e507a210f437f8143014a025c04f80a70342068c33287852052457c25881528183030409d8015039e045c5bd8b6b259e0372064cb43044a0372060c015002203040888d4b0a06032407283d1087a136c18381430dfe44c405286650c6e1f8a064c0150182352c0e780110276117406484eb25e605fc314833103222d1c5bf8b39015207ba064c503002a0044060813b0222352c0e784c50192029c2208143017e06d43a487510f4a212408b86ff16f640ac30d922301aa03761948b3281ab2df458c830f0e0d032609d8015098a035428587f501520cc45bd40c1802a0304064813b07a2073c0828b7b036e073c5b540c98182073c06440c1839e2d440e7813b01ba066c06041b7a59e2cca060cb6b259e03020cdc0dd0276073c008845d033602a42de87a5036e089459941b796e218a45a140ff8e8e20f4827850e81eb0b34167920881bb073c08b8b7a81ab2d942158b5a815300543a4902105e2143c8158f0d23a900de6468cad0a0a326a017c7fd00be1c6c1128349061e2e8a008c13b098a02a4053801101fe00bc2208d4b0222050c05f84210bea06d43a3884b1c8a3402017c1db0022352c00a8329022e00dc06a80ff09da04ec00a80110152029c26284410222)))) (q (q (q (ReplayFast.packedGroup 6 0x16c00f8a9b0de6007c54d80a71496003c54e86bb14fe0ce4088805b016a29ec54a80f326322a34087833114c5043e18182c104f903ce00f8a9b0222003c54e8a7f152a029c52584ef067205dc0ce81c30bde1d549688a8c816b007c54d80a71496003c54e8a7f016a2a34198810f14c62a2435082b705521d1c52d8a69203a481205ac01f1536029c525800f153a04449508747203a456407b8331016a096a00fc0a7149603cc53f400f952a003c54c803100b5003e54a8a7f0672044402d80a714961f8454d86e92152007c00741118072016c1968a9b022229fc0ec80f3149504460ef805a81e7049419c80f30d7e016c96787e1151a2a640888a9d09ea383453d82250f4a01140e6412589a200e409a833901e61afc3aa87a5026e070c0928a9d027e2a52092c347024904fe0bb90a914f61d9c2ef413789de2a740e690a914f63c842ef40f380b603cc54e86ed0de22a6453f81370f4a051453d8c53152904de02d80f3153a1bb454c84d10de229fc3058039026b1d2481086dd0d8a0a241948a6281e71afc02d80f30df204960888a8d259e00e453f832914c6096c3e8861724ee29ea088c11100b503ce54d805b153203cc546811182822a52079c759107a408442581250b5229ea072c0e500da06d437a816c81cb039465586f31959039637c86f719fd03360ef8c9681672a0c60e82b51919027e21f8134812f10ec26a8483233d013e29b9278803b13548c340098652076c0ea809701fe02cc0da80d900da010419b80390fc205b40048af5039e0374027813f259e05540b983d50c5200740b881a50d1a0bd4366861b0955025e0ed80b31a9604440ea81cf04f603740da80d900da00e40b1834501fe214c96780cd02e61dc40fa8170803b013c14a809f0d9a068c7494009809e00240a180e5003a027c05283290a76084404b843d026d025e14a8097014a150c29d85bb013e12bc27b83f922c206248aa80f302fd050e00e80e5087a050c2f08c4f0295050e0278009052a027c00e80e50a6e050c1fc916102ca114c28f4143887a00242578137826e1952004c01d01ca10f41e6814303b6044407f84f7029a052c2a09305249e496c2c882710011052e21e86990bc203940a58408829b0ca421e81db01fe13dc00e80b30a76150c09c814d0be61c0c0df85b720123fe46d283b302c1053607f845509ee19b4244401d809e007407f414b8ab60d8209fc0d515ea02cc81785010e9206dc3d2832901fe00e4967860b044a05cc0b6862902e104ee194803881ab02cc0da40cf877a014c8b040398072054c59940398296055c01c813b18c5007e22784d709e2007c29684bb0b92106c7424039819e29c40ab8c49029a055c01c80cf01aa418c63740d58d9e04fa01cc0d518c6055c624814b15aa07145f281c718de0cc463681410072317a0e3cc63006203520e2c0cf14e2055c15d8c48801300242a840b3801202ca0dfc00907f506ee00483fe8373002463441b780121e9a0dac00919f106ae004849e833700242504199801212920c8c009180505fe0048bc682f700245e641798012334a0b9c00919bd05c60048c8282db002467b4163801233ea0b0c0091985055e00481df18c90306060902282830d142778045109e1d548dc81c30cba1f6a09dc00918ca13c456a8c49028231ac37986ed18da31bc01c8c5f09a6113c8e1815680732b542688973019e29c41a982b50a9e39142c2813b18764854330902b22a6189c01c41538012074c632414b801207646324141819e00246248c65028231bc3748c6d14e2029c56a82bd1722052c705814d856a303a0a5c00918920ce46328c3b02c20c2c3d28c632326011462f414182e2312409d8a70827f31246378c6b14e205cc09dc2b5181e49dc15e8b90826b13bc222412184aa092476d41179ea63c6411d8f8481c303842008ccd02d5038677180e1044208141488e3f0ad2028413640e1822e0384053411788020a341108269021b02dc09a92c682171a0437241098ad238fa082cf9f0f76378a080c4d70de6146a066c009019a05ec1878315170503fe0ee80f5801233b206ec00916ed03660048b0681ab002463240cf8012077463240cb8012077405940c1a4f607f205ec60703ed02ee36d83d7083502d620087d08163023465540a98ba646e2053c1d90133018402d4091801247ea030c00900c1023615d8c04810b13cc25d406d801232a202fc0092449016e0048a9680830024616403f857a2f0a01cc5c3090d005630392288013002400a403785762c92019c713153500be565915d184500563348014805b463c57e40218b2a0c02008cabf17d9003e54682db14f500260ed8011002a140c00780211a96044406a800f0222352c00480c1027632bc01684410a7a3292016c039027d008601b8015001e044401080e509b60f3421e915f2262032c0a18377012e068c0d081530f0900860078d4b0012030409d8039027e32ba007c009002a00bc027800f003a3292007c015005e00b41ec8009018213b409d84c5001e047c01f80330d7213b40d387f30fea40743a48199205e1b741a0804103d2070c01081c4807f0f4465640338e221422016c015005e002409d80c1066210f4019916d0b9e32bc276802d107a454c656402f801204ec008802f007e045c02d805f01b2329202fc10501a5016e01f80090182) (ReplayFast.packedGroup 6 0x6d46964089813205340128009023e38e408c80e92302113c16c405781820b6202ac055162a2e645d79251175501565ea8ba116320a845e84025824a026405f822901ee0154214811f00120764012925d01e200540448417082213cc19482a5066247b495285370b360b6428c8515026e03fc571841317a10156114811f001202640ec8125004a497400a90d900aa016402b84f30466052c952808f01aa084c24482d8811f052c09282a5011e11fc01f823d17aa38b458c40258132009407381f0804b047c11482330012053c012818c81130af40448b51026632ba0c6c16b087646a4292818d01b9053e11980b7006a053c0424233809a4842117cd9d1b3e07146c84229813200240ec814d023e1bbc114422b9a6606d469a42298bf249ca113cdd71bca07746f14223844600e401f862517a1088e15e803f1956189401c422189e6195440e8a90829b047c1a1814c83e307c415e82b917e1084615283ed052100fe01f8c9a841b1dd43f342099c0e06620fec5810d3e07f2102c0d5025107fe352858103fb06648c281e083f749b41c441f797a2026415e8caa83eb014c03041ef83de07d47d381b51fd507d60df81b11f6507be7e98f9903223f220f6cfb903223fea0a6cba9029a003a0b4c1690c2a06940c88f3b04723bd20f5c38d0b3d07a61c685a283570e340d54199871a06620f3c38d06cd07861c690d0808b0eac02241dd87520112044c0890089076e216804483af126402241d5874e01120e9c3a5008907461af8044839f0ec402241c9874201120e3c39f008907161ce804483870e6c02241c1873201120dfc397008906e61ca8044836f0e4c02241b5872201120d8c38f0089069e1da8044834b0ebc022405f8b06017a05ec01b017905660158158819f15b4067410b89f2042a018c031001106461d18044831b124437685be82ff0b6419381cc82f719b424641798b2619320b9c2d1007105c60c78ae482db11640e5411d823a00220b2c74302c71354004416189a600220a7c151029d056e042800882af46d4004415389e60022087c10f1a49030e6a2812f1a3d02d605a80c2829b0af41598c18829711e41e4804482870f9490b413f89ae0022087c131025a373a06ec3c7021e0112059c0eb1b9a0f846e740a786ba01160228c8d0133077c00440938c0e1492022c04502220d1c05940458222011415d800e808b2fd40048099024a2d6c053813f023e0d1c16c8331065200240188cc501ba1e943a49021008a024c81587ae81bb037401c4045801200c46628339068e18ec63c83fd028a162c3d28045231e32e2053c0a7199104fe0538009027e077454240dd801208943bf80dc827f352c00740dd998a0bbc63c40a7826a0aec5fa813b026a044400481d915da04fc09280a718f22d6c15a8c1d24ee40ec5da40a7a59e029c004822501ba1e9209fc0a7027e04945af413f814e04d400481d915da0ad460f813f18f249dc15e8bb8827f029c0888009068e0c0c112818d05b21e8c33e8cbc826b044400740a7814e0022092c1d3001104460ee800881ff1ac41fa86b481eb076400440dd998232ec0228cc681b3031406640a783ba029a06ac4b125d1030e52380c7159d02d63c18a5e80db0dec76b806c814f0cc481f409983b22bb2036c63f0af101861bf836306f9017e8bf82491021016e110860502d5010695090470815003601c80c319fe18ac672400980c2003c06a81d501b2134402f8039037201b40068171066a0024291925f05120442004c1b900be00e4036805b001a05c4185830902da05ec052849d013201041568008813303d411986390381017e0dc80b500da069c006817101aa056c004405b82c602640dc81d501aa01b40e780dd001a05c406c8617001300240c8400d8372016c05380b501aa016c06e81b900da0ce40068039259e1f8407f81730c5205b202dd203039e003c02081d1056a01b2006c05f001e02d402d80dd026a049409f800d02c5016e02f805a824b017c00780d51096049209ac05f001e04d406a413f98a603d209ad01d024b0a14088c3290321029e05381e0821f043c0928111026a362a054cb1917aa2f0c0548bd28187188c3128ce6810b13541e680848023031c00880c315b904de2698434818f03140638ac68123074c0e8921900b60244036405b83a6073c02d4135824a0e646cd4125821e04441d783971b1904461d983b10865043e3298ff5076a0e7c7e240f39e6208fc08b40eb9ec63ddc1f18dd08013077400440cd82f204d40ee8c97001e03340888038819b0b2c07580cd02f103ae01c817903ba33440758cd502f2003c0ec8af705762fdc0e9833116ca335c19c87e081d703ac181913318f903ae0bc80eb19ae04d40878c9681d705e40ef80eb007205e464b813705de076463e8af701e60494667413782f204dc0ec8af6826f325c66c80eb00720cec1a487a5204235246678179008a3342075c13501d6325a09ac1df02f104960bc81b119ae043e1988bf70576043a075c0eb001e044615d832917ed03ce0798af6821f077400740f381e62d946688179021e335c0a0803119b1043e98c819d0bdd03ce0e9817881d707740bc40b583aa036200fc33b179d003e0078a5703a6016a007c05b03be044402d8a7f001e2a7427780a71496007c54c83110b8a03ac0c68a9502ee19742748a8c803f)) (q (ReplayFast.packedGroup 6 0x13dc107811106fa04c402e81ee8263052c1e985f3022206540988181008a0da4031812f03e600e2098c0090806035201ec00909ee00f428d412f9fe23e9c0ee8fea804316fc00e8020825740147f181c5201104a68028fe3036a3f02010c0eb004216da08fc1cf037e06446bf411588d241da079cf6b019e3d72075c5bf003a1702054c22300b902562038128810b17cc7e9406f81e63baa035c5bf003a1672025d07b03d501160ed80cc803b026402285b3015200742b7856d0ad215ac11b806b1f7e404c78f804b14b21d7c3d5806f1c56105c0428fdf201e099410e8f5880df08dc0428fdf04ca3d642c786bc80d702a400e80090b6615b4095811501d616c400e8045001215a42b591830b6615b42b7823704ca047c08c806f171a01ac3af8fe30f56085c04a82df05ce3f9475a91eb033e15d405c411f825e3d3a08ccf03036a3c5a08ac0eb01520074004843b0b6615a42b78237019a0f9c08c875f102e047c20b813104ca04f46e581151be904c62d9801d015215b40958008823304645c681b91c22371409e8d5c823f00742b785b3046e388c70881b9171a34ec3af82652172043c70940eb808a00742b6856b1f8215bc77b82d3015216c4004803908860ca400780b10d460eda022c5b3015200742b7856d0ad23d947c58eed046e2e343af881701d609946be80451f0503ae79981151f1a105c09840a9803a02a47bd85b10ad602a400e80090ada3eac7fc8fed262e11943518ce481730b74006401d8012146407580090ad615a4054856d0b6616c400e80e9014a003a00ec1370de2047c00e80b9028615d40bf4143819a07640a180a71f4e0ca40064143819a326c6728afd056a4574612874901c21e940a28c7e826f047c00e80b9026e03340a181d901e2031c6f38de91bae11943e54143819a3fa47cf80a70f9504de23f81a301d103ae2d880eb026e00e419683210df904de00485b3015215bc2b6856b026e14640318f79034607ca09bc0090a323d7c7b980451ae503ae00485b101d600e4099c32d080503ae2d9856b0ada15bc05480090a32018c16982d11f4e39b40d180ea82633dc47998eed00d63872095c12d025504be0da8f42825b04b40e380451f3904b66c881b51b0d04ae6ce83b7024f06e47eb411b8a32002208ccf03171a3f7a08ac5c3053616242fb410f80ee44d2074c0e91f3e36040e38f9281d7365c0228fea81d303a46c481b51b2503a602281b91f8502e63749182815316cc05480b3819a076c09a40a98ad215b4214808f803a0022042cda31fbe06e47df408181d6050c059403d832a00f203fc1f1001d015e71c87d0804b037428c822f004a071c0e48ffc807f1b6c3b740259b223f6c0d38fd68033170c2394015829a005401f8019022a009408f80a905b100fe042803f001213cc02b802500fe047c16c407f8cda0f1c2d585ff203100fe042801900ae0024012868b09e201fc040811501520d943f7808f0c260abc0c586cd033a00fc121810f210a0dcc16e80630446035c1688e6c8153028c0ac809c811f1a2c27883650fde0abc02c86cc80ff1a2c03c807f06ca0aba042c009087e0092040c2f9094d006600480190049015e004802500ae006621f801880af053408a8009004a015c08f81a105b213cc21f86cd21e61fbc8b7841d08aa0dd40e54057823e123c16c405580f2037201fc0090852009401f81b3007e10a400c80810172053405b812b023e046c11a805509a6047c02b4081807e10a400c812b023e043c004812509a6053402a8119022a03a402b403f885200640978131004a00fc047810f00121354040915f010a348c1b78429003204bc098814d015205ac0a88d20818705ac042816d0a49023e0a68429003202dc01f811f03e2039c04781270069023e2148119003100fe0128429011e02e4051812b023e053401f80c3024e05aa061ce19034637ec23384691c2a195c70d40b980120764012811f003204b4087408f8012076409781310852009408f808f003202040968d2d1a4604cc01f80a91a42067405c80c3078e11a43568d2e826704940958054825b436402c87ee80ab05340fb812d002a0152096c2bd061a31d2047c0250146047c0a6808f1c720274093c15905b1023e00481d9021a00940518429011d03fe39b8b508033053400c82a2815309041738ba0811f047c11040198012076400c859908410066004811f248245542738019044102260958123044d00960448025011e139c05492a501b902a60128089013207c404780a9054a053207bd06d001102a606e867721f9023e04c8089004a0024092811f03e2053404782a5248637f4198832901ee48446a784191d06005402982910422417c6b1816908fe0154359865d015200e2047c369248201f414880ad0662014c836821e811300940048099023e023c044906d03e2053407f82a506d249041488331043d03fe20b92428113002404c8025011e022401f81270a321a9c07f812d026503fe0e281b501fd04ce6bf81dd1b19049e004811f0426049c16c848f025a04cc23381b5033a350a099c5191b0d04b60968045038e3752093c5190d4d03fe6c2812d1bb5023e21d808f03e205342b98331043e38fc8f7408fa33e3c3414881f08113009404c8089029a490c0478127177e023c0e3812d1b51023e5df808f024608aa047cd271a52) (ReplayFast.packedGroup 6 0x3c402b40078222003c0d180ab014201840e980cd01560f6407780a5014208dc01380f503b6017c133826500c6078c04481d1014e020413d829122ea4b64963810d04221d7c3b280af054605d483c83310116385c72981a1000e3a7a045c08b1c4a3d1473582d105323032045c19b0d261a8c2f981ee810302ac07a8027046e028405283d901de076c02f82670112029c031802101e200a4081808122ea2f9c04c876517de41e4185819a81130f647af80891bae0a4406340899f46018c14381e325b24b1c0868211015e387c0ba8e5d008e07e40d0875f000e3aa202fc0ab03b60f64077802701ea02ec069805f00520774044405f81560f6407781db01a6024407a80270176029405092d90116017c1b48f5f0422018c0ba803905a2397202fc0270156076c7d18f9f1e6e155c7af86a500be0684754408b814a0f64078827b258e02bc96c80ab03b6028411b81d1014e07745b58e2501f603f406a8f4503ca160c10d876d0ed211b48ba8063040605d473581470115035696c83691ee60844031817502e639aa069c0ab07b203bc0ed8fe70156024e0498fa081770f64086806f030d024e0da8fc48113022470f406f812a07140ee8f92803b024c941809300de01c40168151003a034c2c980eb24960abc19680ba81a700740a884890262035200ec111012600b40a8816d01a6123c24481a108aa194416e8123003a16fc08582030fa1048e0a8848908aa45bc02140d382da01c42c980eb0b724afc05dc0ab03260f0c0a8848509ca0b743d680b92109024e037802702a2068c0ce92eb040a123c25884b908aa164c86d8213078615b42e6828a80df06546298131040900b6384818d089e009c0b5820f0aee00b41b9806f0df609ac2c981950d9a02ec309406f889e048a016c44f01a6048a013c151006600b4013844f07de4c3a013c0330016178c2f4816d02c6049408880f5079a01bc22a8ef90366009c0e585c7091e04ac0fd400b82a200cc0b1813d0016026408880f50dfa04bc2b485730bce052c8988117012635ac01083f0825f02640a8803302c604f400586fd025e0f340378455260a1782097c5ed209604da084c3c3078202ac42040b982c640f2019c1110066003a022c0d3003a12e434a403382a200cc09f86cb0279010619c915d0b161d1c6809289190900ce0168033001603d42f8810900823b5c022814b03460334871812f16120314113828f017101060208122821315a408485eb026f17249274123a5d6068406e40d382a203ac244406f879a058c89b404188aa12e401680330016054492783810082068403780ab042e045a020c3c706361962019c70902d500b60058151005a00cc0b0844f031a1b248a0403384ba449c09f813c805b15c400581690d92463c83087210ca1002e09a8031024a173c07a803301a600b401b8b7d1556467419d832901b2148c01c92cf06062dac5a1858d001500b601980d3026a0af42e7809901ea01040918ab902e249dc2a392150d8a1334264802d019901060698135057600cc2e7803101ea2c346048041026e140419481550182057a020c13501a60aec0188c09006603d458685cf031a33a4020813a824746748a981230e29034e01981350062054408081250132173c07a821d01a617c45a88ae5233607cc5f940d38062173c0a0918f01a6087c5a840d395d20ca4069421f83e62b920a0cc9916962b740a0850106520caa10ec135013200cc2e780f5035e2b92019c15102020264656813502a204040888033057a0aec5e98c0702a204040928b7b0062340c93b8c871c521e8c0f6c2250275074e227820e825f04bc0f681a503a63eca10bc5690cb5084e075848e84230ca40784095812a3e7c7ca81c11f59025604a8fc3036e3f9a04ac1b103a63f3a004c095001107d60fa8008840b0814004420fa30200220fdc1fb0011030e06180088127024c00440ed81da002206ac0d500110186030800880db01b40044097812e002204fc09f0011040608080088283050400441f78fda00220f9c319001107c625e800883bf0edc00441d9855600220dcc717001106ce2928008833f1bbc004418d864a00220c5c2e10011060619f800882db0c5c004416ba61600220b4d1a9001105668cf800882a313c4004414f8dd200220a6c43b0011050e3798008827b146c00441378a2e0022099c513001104ae0d083c6824341ec2d2411785d2002206fc385001100960128008803b16fc00e85b68107068411882fa80df15cc38040558042014621f800880430654004800b226600840ef843b022246fc1e9805100aa0ca419885f3001b0034095405581ea037c03f8e390c950146004811103be1f44198800922660f4c0ef81110fa20ca400681950012002c899802107a610ec08891bf065217cc095400b832a3704005403d808a003a005c055032a002434283d303be044400580a100a60144026906d007a01bc37e807f0522157c12e825280df065434181811e12020a02ec06f0242045a005c195004201540ca800b029501560ca805d101a19ec8f8822d00d6015202ec25900ba44cc629800902660352098c32d0df9017600481df02220174098833100fd04c6004825900ba115c0ef811106621f440b5840080bb06546e0819500420f4c12c8457006a002402e8423016e1bba02ec3d30be6096425880f50972))) (q (q (ReplayFast.packedGroup 6 0x347438ec1008e158a006c07500bd002600380050342000c13580cf034600240068f2b1caa3a847b48f7d0a5e051c03a858105be0062006c1a1000600142d78009013a02bc003826b019e0d6c0d1800d01e63cb472b8ea3238a14bc0a380751dce0b7c00bcf0b03c6011c00b400d8342000c002800725d6115413581a3001a3c9c72891c50a5e3b84899878905ba3dbc34f846905ae3182006c1a10222000c00280090776009c2d7809d000e09ac0d180990b02003429782df0046195c380855500523de47528e590b4201d484c40298b0207f403a80131c65008e1dd8022801b0eec7488f2900ea07f4798865707b206ea004c007000a0684001826b019e00842978f2b1e4e071479640078342001413580cf000e00340148009037e07140fb8f86801300a4006858f00ee001c0f281a10222000c002826b019e16bc0d18099077602740f080270f7a1f0483c81ab007a0024751403d8b1e01dc0f087c3101e0eec10a80cf03fa008c32b87010f5a01742aa81e88047008c0b24009815e033c72b814708d211b47c280470cae002401e8ee6805300342c78077000e06840888003000a16bc04c8049077602740f080270f821f1483c877503321a8c352817d077609ac06780291d89012600281110006014c0d1803a801b0014088800300a6068c006803b83ea48440cf400d801a001c00281a1000609ac06785af03460eec04e802700763ac475986a50b0609242ab8121033100ee05783bb03ca09ac067807305ce00ec73281471e1608243a086a308da3f64023865700123bf401ec0db1c0100ee352917f041a0662006c0070342044400180050b5e09ac029835b034602647288e9d01e6160c00683bb013a009c7b6855700263dbc014c6570012008e06d807e802711a434f804b035500362ad90291dc23dbc11f8356800f044400180050342068c0038f6900a6054400680ad00f6033c8148eaf1cc63f3c8808fd2801b1b047578ef11cc5001e0028053000606840d180770b1e09ac06780071d423aec124800d0776078401387c31d7a203c2ab81e8801b3aec750826b013200842ad90290382086416e8eb701ae046c35b4007800a068413580cf0b1e01dc0d1800707160b9c10a87c10f8a43dc3ba818322d6051c3634007800a068413580cf0b1e01dc7be80070776078401387c31efe203c2ab824503d1001e0678f7d03823dcc08d8f82800b000c0d0800d0046001c08d8013000a00ec01e81b71d860b9c0148f7c807b06840068013000a00f41738eae807b00347b4403b800a004c003811b004600340d081a30b5e0274057803b1d5e0b9c7b4403b83ca01dc2c781e10f7a00ec1738ec2807739547508049028e11b2002c007023600140068f4e8027001c08d8005001a3d3c003811b001a068476180070236008c0d181d3002600840b480cd014e31fa014c03b091d004e03981e5000e008c00681a103460efc2d7809d015e004c72a8e631cde163c0f0911b22fd004e02485e4800f06848f88027000a003400181a101ea04440478055022e0084003803d258e3dcc014801280ab068402a84a9040901562c880030342011432d80a325d6123c1168539040a12c436d853f0c11004e7a28fe70ee609245cd4005800606840028087045a000c0d080550a5d00160d181a1000614bc0cb8021013a02bc16f8023001a00147398f811d7e3f4403a8056800b0684001852f0346065c010809d05be008c00681d301ea0264088848f25d644cc32e867f0896004c0028f691caa01d42c3805f828e006688381e0802701fc1948331015217cc7604005815e001403a807f06520cc40548084800b0b7c02b8e630b0e07843de87c120ba1da487b8183002600140a4805f1c82159c53081e707b2131c0308e7508e215743eb85710c22006473840619c82186c16982dd040209ec07880b51b65017e40583c1023639da02bc049028e060c3a090f70e7611b43e085650a56078c0f08efb04c23f4a011c00d000606840d18f611d56397c0a3805700be14bc0108f95004601d47d881830b0e43dc3e081e08047017c00180870045017e0d08003001a3d8402b81a31cbe3aac0a38f3900e6060c87b87c1021e3e5202bceab05be0b9c2978f38804718640ef800d801a045c0d085af001a4bac258848f000603d404c811102a2164c1df813d0d56008c62986fd06621d2c0414023801a0efc0d0848f25d612c40a8813d0d5612e422a90db249d00360d0848f000600ec006811b0037006c0d2806e8037024c0df81911f2d00360d092eb0962054409e805f010207747ed40078036008c05640038006053404d80030142068401392eb0b5e101c01a80b7033d000e04d80a10156001c02b8035001a046c00186b50d6e008407a811100c20cc419680f11eae38e491f40618156044400380a10236003400186b50cba00c40d1806103a603d4092800f019a017c0538b6b15fa33a41a98ce680af06842d7400383420034003811b015602840d1806104ce123c35482dd04ca1a4c11b81290006015c7308ead03be3cf423482d500d1015e08c82d30071003605581a104260034050809b034203d404c81110b5e0cc402b8034801b068c05580a100c2074c03185f3000e046c00640638142026c07a8099022201c40314081836e06d47fe4063806a0ca402b405f9f3a077c0e28fba80af) (ReplayFast.packedGroup 6 0x1c2c09a40418222154a01dc111039900de0a981388067162c09a40319ad204d2017d15d0269008e0a9841c803704448df4019857604d200ac0c50269003608880f0800b04440338347004603d4002811b029a014400d81a1033a0b6402480530031001608883470062054c080800d005e00cc00a80cd000a2ae45ea81f317a5005601b8135068e0af400a8ab9243a114201bc135057a2f52017c00d00b600ec066803700ea04d406684ef056a01cc0208959005e06bc1a987510ba217542c28849090e1834815405b8e2604d201dc13500ea07cc0c7403382a604d4080800d006600ec02d806505763022032c13503e6059a02dc1350576301a01dc15300660404006805b1a06060493b87a30076321a02dc033001a016c0c081f324ee1e8c2a3803b8076439202dc11106720d1c586818b0076322489982d88067054c09a8101001a0ce4066803701c200cc5868c890b1600ee181813a806704440a98101019a0d1c02d803b02ee0b6439e817b000200cc10387b880b704d40c2915c806f04d400682bb026a2b1c6048bff01c64572006c0f502a604d4006814d02022dec0028b191556076415d87a5164a0ad45968329007208949678b4316d6062402d8400801b04d41a380f5155603fc00680510bf9003609a80cd056a2cb48ae87490f4a0d1c07f803700ca003403740658b7a0cc401c80e1044a2d0a020c33b0dae214c09d4023804603d45844023826a019c5bc80231a020ad4617806500d2033415e804124ee2f42034c34702d20cc437e4065811a04d2011c11100ce0d1c032802319fd019609a8067068e0194066875d057a181c5e88ee300d101961a3816900ca1b6c0d940678132044407a8cab00ce03340368caf006300c416c406d826a2b945a886cf068a13bc038813f0286037c8ae87b10035019e07a8ae516a2058c655814d02d206e407281f3195d00360a1813f01be01b40064003805a000c08d806680df0f640374071826a32b45728caf00e22d4203ac72d026901ce0c7813480e314a409a81af22ba26d46578b510ba217543a3875109de0d1442588490dae1b5427d902a80df04d48ae87490f4a03fc07080c8807704d4945875b10a21d5481084ef0d760ce40d483df00762c2a034c13522ba1d243d280b103da3212032c1350d7e1bf4784875c804707c4032400d81be006c0d080188013053401180690af603dc0888009001901a60b1814d037206cc03580dc8047008c0ac92db004a04440ac819f036602dc03c86070239019e0a980ed0035010e0288042803b026400e406382c60eb2006c3c1001900ae01580bc80c30144927405f829a44c2008c14d0d0d003e0888011001d01766f7801b034234c40e38de080b303fc771870a80af01441e34055990e17645f44053a0e21cd435b404b8222012c007404d868a027a014c16301bd006e088801b000205fa00dc01b005201346ce8ffd03923f5a026c029045e069c0e38fda80530064088817f04d600a2025cc09057632ba003c1110fa100160b48111029a058c11b80050d0e009c2a94005829a049408881b3033e012c0028233000e369a025c14d024a04440cf805900960374908807906da030c347404b8222067c0a680f521d601640b181250366054c2b6859102f242ec2dd86450372056c06185492062103c22d404982c20302002c3c30009000e024816f02a2000a024c15103a60ddc001c0031d09011e04c803d82220b6201dc4cd056a1b14361921f09be3682014c56d029a0dea011c163029a461a00dc01b004636440df8d988047073c0e38fcc80373fb46ce81c31fad00660968fb7024e367200bc1530279004e08d8027002615a4099811b070217ac06585528027046c00680670049003600d8094801300140928007809a058c0cf918700f21a3c2b480c2800b03a408f80e9000a360c0d88d8a800b03a40e181d51f29000e0a886cd090a02e2000c1a30342000c002826b25d616bc22a80070012000402483bb013a009c00680131df63cfc3608e630a5e011c16f91330ac61e247e94013800600140d0826b00920eec2d7809d004e00340008009000e4bac22a80cf0346004c29782df22661e2416e80171dfa38f477f86a50229005e00b8e651fb20b4401140178d4a165c12a8e6705a62e4a009cf411c923b44352909320fa0662006ce010f5a036c0b24001800a04440018053034600ec0d181a1000a000c13580cf000e0024000801700264bac22a85af091e03d404c83bb013a009c10280af00323d3474a8f4b0aae01d42c0800d03c21f0c40781eb061a07a200cc0191e8e3a5c014851d0a4e161c7a890db21c21a4c7a9819905aa11a40684029828e01d400685a10f7a1f0483c819903560c2c18689110bae057423640198d4a16040cc87df0fca42e440781e100ea3a642ab81ea802f392c7188e4d00ea07fc0e240138002068417d4001801206840888003000a4bac22a848f0cba09ac06785af00a6068c09291c500fa14bc0568e03006a0b7c3419133015e1e2416e8019002e1a942c081990fbe42e40f0800100ea00a42cb8e8d0ab2004a014ce2f0ac638da00bc0171cf2390c35182d3166a1c7c6384017802e3a2478c8075028e1a8c104401785a2005c76280238d4611a4630401980323aec7378f13002f01d40a38016803300647208e7504aa0b4c2bf40198b02)) (q (ReplayFast.packedGroup 5 0xcd41858534800f000c0038029007e0032001c00101320014005800300a2003c32f803d00422d0a001c00500020264005800f0cbe00f432e80031cf62cea001c00500e60264000803d005a2dac07a800b001e197c32e833b000600240084003800a02640008003001e002c01e80f50cbe19740088001002a39ec59e400380e60264000800f067600f40168b6b004e000c005865d0026002405f840702ca10248bb836f0d99004e04c80050002002c01e80f5001e197c32e80119cf62a92004c4cb0012497a005c00101322d4407a8001001617d455580110f4a1d240178b71019a05343b780028023001404c8001028a01645a1400b800a00040088019001e4b0c005401180220cec007401180021e8c42586d316f9003e0008b7c8013001404c800106160024024879d168500368b790f308aa123c0d080428007000c01a8046800700140008003016603d40928b6b03ae2aac0668015014e0412001c073013200040928163002e2d4400186fd00320cc45924003800a000407a812500062dac555816d16f61884967803100170bac01c400380e6000c0234009800204940364007a31e0022000c001013200f407a800b001a151c010863b000d0036002800b01ea0264572830b001a2c34277865f003d003600280f501322b9419c81f120c62c2c8c98afd231e00d4028801a801703d404c8068800f01345864001801600440038099007a01cc0a6804500020092003c099003a003419c8073000a0034007814f000e01bc00c806700563c240668c070a6a03ac032830b0c960152007d063000d00360d6800f0166003402e814f0026006c0388de6803b0014003806f0096007401180190542212c105401d800a06b40078c97099e03e48dc803d0cbe008463a401180160144008816d0132011c026804a802301cc0d68099002200340b486fd003a016c0ab8607000d0076008807300a243a402781088023014401d8027000a00ec04c815900a200740088339006e00cc1888038806f00645fb401d819a32b403880648017002c04c8331003a03340178751109200146569039027500d6039802c80471d1c01780cc803b001400e83110275007619c8033019900460398001003a015a005c16901320cc4039800b0dfa002400881b30012058c02f8037081900460398107079a053407380db004600d4035819f00f20092005c073079a05340b181bd06621bf403a8041001601842ed806300221b6c029407581ce0dbc07b40738d260016092800480e303340898bf080b3016409a406f822201fa036c0ff026901a60b8813480cf036409a4065835e04d202dc111012d014e088840e8093) (ReplayFast.packedGroup 1 0x24a000404c8b5101ea00045558099007a0004002800318a6001c0668b43002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29815 : (runProg 6 (evenMask 217) (s29815,get4 s29815 0) p29815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h24 h43 h56 h64 h76 h80 h92 h94 h99 h103 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29815 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R (R Z7826 u64 64) u108 108),(R u1 Z3 1)⟩,⟨Z908,(R (R Z4659 u56 56) u120 120),Z908,Z908⟩,⟨Z1968,(R Z5497 u43 43),Z1968,Z1968⟩,⟨(R u103 Z2830 103),(R Z7084 u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1099 24),(R Z4862 u43 43),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2187,(R (R (R Z5694 u43 43) u56 56) u120 120),Z2187,Z2187⟩,⟨Z3042,(R Z7309 u92 92),Z3042,Z3042⟩⟩,⟨⟨Z317,Z4254,Z317,Z317⟩,⟨(R (R Z1410 u89 89) u92 92),(R (R (R Z5179 u43 43) u56 56) u120 120),(R (R Z1410 u89 89) u92 92),(R (R Z1410 u89 89) u92 92)⟩,⟨(R u109 Z2424 109),(R (R Z5870 u56 56) u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3315 u120 120),(R Z7537 u99 99),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R (R Z535 u12 12) u43 43),Z4470,(R (R Z535 u12 12) u43 43),(R (R Z535 u12 12) u43 43)⟩,⟨Z1762,Z5317,Z1762,Z1762⟩,⟨(R u49 Z2578 49),Z6840,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3555,(R (R Z7714 u92 92) u108 108),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,(R (R Z4693 u56 56) u120 120),Z967,Z967⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5550,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2958,(R (R Z7138 u99 99) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u76 Z181 76),Z4128,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1193,Z4903,Z1193,Z1193⟩,⟨(R (R Z2265 u12 12) u43 43),Z5737,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3067,(R (R Z7346 u92 92) u108 108),Z3067,Z3067⟩⟩,⟨⟨Z354,Z4308,Z354,Z354⟩,⟨(R u94 (R u93 Z1527 93) 94),Z5213,(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,⟨(R u49 Z2493 49),Z6715,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3352,Z7564,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4519,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1828,(R (R Z5359 u56 56) u120 120),Z1828,Z1828⟩,⟨(R Z2650 u56 56),Z6876,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3613,Z7742,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z994 24),Z4724,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z2063 103),Z5598,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2984,(R Z7208 u108 108),Z2984,Z2984⟩⟩,⟨⟨Z255,(R (R Z4173 u56 56) u120 120),Z255,Z255⟩,⟨(R u29 Z1255 29),Z5092,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z5775 u43 43) u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3175,(R Z7380 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4356 u56 56) u120 120),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u29 Z1567 29),Z5253,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R Z6753 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3424,(R Z7599 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R Z746 u16 16),Z4548,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5398,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2680 u120 120),Z6951,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3647,(R Z7767 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z87,Z3987,Z87,Z87⟩,⟨Z1018,Z4803,Z1018,Z1018⟩,⟨Z2140,Z5635,Z2140,Z2140⟩,⟨Z3012,(R Z7256 u64 64),Z3012,Z3012⟩⟩,⟨⟨Z287,Z4211,Z287,Z287⟩,⟨Z1362,(R Z5142 u43 43),Z1362,Z1362⟩,⟨(R u109 Z2363 109),Z5844,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3260 u95 95) u125 125),(R (R Z7513 u92 92) u99 99),(R (R Z3260 u95 95) u125 125),(R (R Z3260 u95 95) u125 125)⟩⟩,⟨⟨(R Z483 u12 12),Z4422,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1727,Z5278,Z1727,Z1727⟩,⟨(R u49 Z2529 49),Z6808,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3489,(R (R Z7690 u92 92) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z827 80),Z4588,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1936,Z5434,Z1936,Z1936⟩,⟨Z2770,(R (R Z7008 u64 64) u99 99),Z2770,Z2770⟩,⟨Z3726,(R (R Z7793 u64 64) u99 99),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R Z7841 u64 64),(R u1 Z8 1)⟩,⟨Z923,Z4668,Z923,Z923⟩,⟨Z1973,(R (R Z5505 u56 56) u120 120),Z1973,Z1973⟩,⟨(R Z2835 u120 120),(R Z7088 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z160,(R Z4028 u43 43),Z160,Z160⟩,⟨(R u24 Z1111 24),(R (R Z4872 u56 56) u120 120),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5704 u56 56) u120 120),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3047,Z7314,Z3047,Z3047⟩⟩,⟨⟨Z332,Z4263,Z332,Z332⟩,⟨Z1418,(R (R Z5187 u56 56) u120 120),Z1418,Z1418⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6025 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3319,Z7541,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z541 76),(R Z4490 u43 43),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1789 u43 43),Z5340,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u49 Z2588 49),(R Z6848 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3566,(R Z7725 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3845,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,Z4700,Z979,Z979⟩,⟨Z2030,Z5571,Z2030,Z2030⟩,⟨Z2964,Z7165,Z2964,Z2964⟩⟩,⟨⟨Z186,Z4140,Z186,Z186⟩,⟨(R (R Z1199 u88 88) u95 95),Z5066,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u45 Z2302 45),(R (R Z5743 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3080,Z7354,Z3080,Z3080⟩⟩,⟨⟨Z360,Z4324,Z360,Z360⟩,⟨(R u94 (R u93 Z1531 93) 94),Z5220,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,⟨(R u49 Z2497 49),(R Z6722 u99 99),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3372,(R Z7580 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4527,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1832,(R (R Z5369 u56 56) u120 120),Z1832,Z1832⟩,⟨(R Z2654 u56 56),(R Z6892 u99 99),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3618,Z7746,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z998,Z4761,Z998,Z998⟩,⟨(R Z2082 u120 120),(R (R Z5604 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2988,(R Z7218 u99 99),Z2988,Z2988⟩⟩,⟨⟨Z264,Z4180,Z264,Z264⟩,⟨Z1278,Z5100,Z1278,Z1278⟩,⟨(R u45 Z2335 45),(R (R Z5785 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3195,(R Z7391 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z420 1),Z4368,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z5258,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),Z6766,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,(R Z7611 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u80 Z759 80),Z4563,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1870 u108 108),(R (R (R Z5404 u43 43) u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2713 113),Z6966,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3661,(R Z7773 u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3998,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4822 u56 56) u120 120),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2152,Z5645,Z2152,Z2152⟩,⟨(R Z3023 u43 43),(R (R Z7264 u64 64) u99 99),(R Z3023 u43 43),(R Z3023 u43 43)⟩⟩,⟨⟨Z293,Z4228,Z293,Z293⟩,⟨Z1369,Z5147,Z1369,Z1369⟩,⟨Z2382,(R (R Z5849 u56 56) u120 120),Z2382,Z2382⟩,⟨Z3293,(R Z7517 u92 92),Z3293,Z3293⟩⟩,⟨⟨(R u76 Z497 76),Z4428,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1737,(R Z5292 u43 43),Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z6812,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3496,(R (R (R Z7698 u92 92) u99 99) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4606 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1946,(R (R Z5450 u56 56) u120 120),Z1946,Z1946⟩,⟨Z2780,Z7013,Z2780,Z2780⟩,⟨Z3733,(R Z7798 u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,Z7846,(R u1 Z14 1)⟩,⟨Z933,(R (R (R Z4677 u43 43) u56 56) u120 120),Z933,Z933⟩,⟨(R u103 Z2007 103),Z5521,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2916,(R Z7094 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4035 u56 56) u120 120),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4887,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5715,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3051,(R Z7321 u92 92),Z3051,Z3051⟩⟩,⟨⟨(R u103 Z336 103),Z4269,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1426,Z5192,Z1426,Z1426⟩,⟨(R u80 Z2470 80),(R Z6375 u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3324,(R Z7545 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4499 u56 56) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1820,(R (R Z5348 u56 56) u120 120),Z1820,Z1820⟩,⟨(R u113 Z2602 113),(R (R Z6855 u64 64) u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3581,(R (R Z7732 u64 64) u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3855,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,(R (R Z4712 u56 56) u120 120),Z985,Z985⟩,⟨Z2048,(R (R Z5582 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2970,Z7175,Z2970,Z2970⟩⟩,⟨⟨(R u1 Z195 1),Z4147,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1206 24),Z5076,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2314 109),Z5750,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7364 u99 99),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u24 Z372 24),Z4332,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z5236,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,⟨(R u49 Z2502 49),(R Z6730 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3382,(R Z7585 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R Z693 u16 16),(R Z4531 u43 43),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1836,Z5373,Z1836,Z1836⟩,⟨Z2669,Z6909,Z2669,Z2669⟩,⟨Z3633,(R Z7750 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1002 24),Z4767,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 Z2115 109),(R (R Z5613 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2993,(R (R Z7239 u92 92) u99 99),Z2993,Z2993⟩⟩,⟨⟨Z272,Z4190,Z272,Z272⟩,⟨Z1321,Z5120,Z1321,Z1321⟩,⟨(R u45 Z2339 45),(R (R (R Z5803 u43 43) u56 56) u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3232 u64 64),(R Z7492 u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4381,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5264 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6795 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3458,Z7619,Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4572,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u109 Z1906 109),(R (R Z5412 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,(R Z6987 u92 92),Z2742,Z2742⟩,⟨Z3691,(R (R Z7778 u99 99) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4004,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4834 u56 56) u120 120),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2159,Z5651,Z2159,Z2159⟩,⟨Z3030,(R Z7273 u108 108),Z3030,Z3030⟩⟩,⟨⟨Z297,(R (R Z4238 u56 56) u120 120),Z297,Z297⟩,⟨Z1381,Z5156,Z1381,Z1381⟩,⟨(R u109 Z2409 109),(R (R (R Z5857 u43 43) u56 56) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3300,Z7523,Z3300,Z3300⟩⟩,⟨⟨(R u76 Z501 76),Z4452,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1752,(R (R (R Z5299 u43 43) u56 56) u120 120),Z1752,Z1752⟩,⟨(R u113 Z2553 113),(R (R Z6830 u92 92) u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3503,(R (R (R Z7704 u64 64) u92 92) u99 99),Z3503,Z3503⟩⟩,⟨⟨Z894,Z4615,Z894,Z894⟩,⟨Z1957,(R (R Z5460 u56 56) u120 120),Z1957,Z1957⟩,⟨(R Z2784 u120 120),Z7029,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3756,Z7805,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,(R Z4684 u43 43),Z958,Z958⟩,⟨(R u103 Z2019 103),(R (R Z5538 u56 56) u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2942 u89 89) u125 125),(R (R Z7121 u92 92) u108 108),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩,⟨⟨Z173,Z4044,Z173,Z173⟩,⟨(R u24 Z1154 24),(R (R Z4898 u56 56) u120 120),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2256,Z5724,Z2256,Z2256⟩,⟨Z3056,Z7327,Z3056,Z3056⟩⟩,⟨⟨(R u103 Z345 103),Z4294,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1439 u12 12),(R (R Z5204 u56 56) u120 120),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u80 Z2481 80),(R (R Z6599 u64 64) u99 99),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3337,Z7554,Z3337,Z3337⟩⟩,⟨⟨Z557,Z4511,Z557,Z557⟩,⟨Z1824,Z5352,Z1824,Z1824⟩,⟨(R u113 Z2614 113),(R Z6862 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3589,(R Z7738 u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z990 24),(R (R Z4717 u56 56) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u103 Z2057 103),Z5591,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2976,Z7202,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z227 65),Z4164,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1213 24),(R (R Z5084 u56 56) u120 120),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2322 109),Z5759,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7376 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z386,Z4344,Z386,Z386⟩,⟨(R u29 Z1556 29),Z5246,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),(R Z6741 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3412,(R Z7590 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u94 (R u80 Z713 80) 94),(R (R Z4539 u56 56) u120 120),(R u94 (R u80 Z713 80) 94),(R u94 (R u80 Z713 80) 94)⟩,⟨Z1856,Z5380,Z1856,Z1856⟩,⟨(R Z2676 u120 120),Z6927,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3641,Z7756,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3980,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1006 24),(R Z4793 u43 43),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 Z2128 109),(R (R Z5621 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2997,(R Z7245 u92 92),Z2997,Z2997⟩⟩,⟨⟨Z282,Z4204,Z282,Z282⟩,⟨(R Z1328 u30 30),(R (R Z5134 u56 56) u120 120),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 Z2359 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3237,Z7496,Z3237,Z3237⟩⟩,⟨⟨Z466,(R (R Z4405 u56 56) u120 120),Z466,Z466⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5271 u43 43),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6800,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R Z7626 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4579,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1924,Z5417,Z1924,Z1924⟩,⟨Z2754,(R Z6994 u108 108),Z2754,Z2754⟩,⟨Z3708,(R Z7784 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4014,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1065,(R Z4843 u43 43),Z1065,Z1065⟩,⟨(R Z2183 u108 108),(R (R Z5668 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3034,Z7280,Z3034,Z3034⟩⟩,⟨⟨Z302,Z4247,Z302,Z302⟩,⟨Z1406,Z5163,Z1406,Z1406⟩,⟨(R u109 Z2420 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3309,(R Z7531 u99 99),Z3309,Z3309⟩⟩,⟨⟨Z524,(R (R Z4456 u56 56) u120 120),Z524,Z524⟩,⟨Z1757,(R (R Z5307 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u113 Z2557 113),(R Z6834 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3522,(R Z7709 u92 92),Z3522,Z3522⟩⟩,⟨⟨Z904,(R Z4652 u43 43),Z904,Z904⟩,⟨Z1964,(R (R Z5490 u56 56) u120 120),Z1964,Z1964⟩,⟨(R Z2813 u39 39),Z7039,(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3762,(R Z7816 u64 64),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R (R Z7829 u64 64) u108 108),(R u1 Z4 1)⟩,⟨Z920,(R (R Z4660 u56 56) u120 120),Z920,Z920⟩,⟨Z1969,(R (R Z5499 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2831,Z7085,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z128 65),Z4024,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1105,(R (R Z4864 u56 56) u120 120),Z1105,Z1105⟩,⟨(R Z2188 u108 108),(R (R Z5698 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3044,(R Z7311 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R Z323 u39 39),Z4255,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1414,(R Z5181 u43 43),Z1414,Z1414⟩,⟨Z2435,(R (R Z5871 u56 56) u120 120),Z2435,Z2435⟩,⟨(R Z3316 u120 120),(R (R Z7538 u64 64) u99 99),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R (R Z536 u12 12) u43 43),Z4476,(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,⟨Z1763,Z5322,Z1763,Z1763⟩,⟨(R u49 Z2579 49),(R Z6841 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3560,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z968,(R (R Z4694 u56 56) u120 120),Z968,Z968⟩,⟨(R u103 Z2027 103),(R (R Z5555 u56 56) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2959,(R (R Z7144 u64 64) u99 99),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z182 76),Z4132,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),Z5057,(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z5738 u43 43),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3068,(R Z7347 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u24 Z356 24),Z4310,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u94 (R u93 Z1528 93) 94),Z5215,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,⟨(R u49 Z2494 49),Z6718,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3355,(R Z7565 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4520,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1829,Z5361,Z1829,Z1829⟩,⟨(R Z2651 u56 56),(R Z6877 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3614,Z7743,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z995 24),Z4727,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 Z2065 103),Z5599,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2985,Z7209,Z2985,Z2985⟩⟩,⟨⟨Z261,(R (R Z4174 u56 56) u120 120),Z261,Z261⟩,⟨(R u29 Z1260 29),Z5095,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2332 45),(R (R Z5779 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7382 u64 64) u108 108),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z402 u88 88),Z4360,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1568 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),(R Z6755 u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3427,(R (R Z7604 u64 64) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R Z747 u16 16),Z4550,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5399 u56 56) u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u49 Z2682 49),Z6954,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3649,(R (R Z7769 u99 99) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3990,Z88,Z88⟩,⟨Z1019,(R (R Z4809 u56 56) u120 120),Z1019,Z1019⟩,⟨Z2146,(R (R (R Z5639 u43 43) u56 56) u120 120),Z2146,Z2146⟩,⟨Z3017,(R (R Z7258 u99 99) u108 108),Z3017,Z3017⟩⟩,⟨⟨Z288,Z4216,Z288,Z288⟩,⟨Z1363,Z5143,Z1363,Z1363⟩,⟨(R u109 Z2364 109),Z5845,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3261 u95 95) u125 125),(R Z7514 u92 92),(R (R Z3261 u95 95) u125 125),(R (R Z3261 u95 95) u125 125)⟩⟩,⟨⟨(R u76 Z488 76),Z4423,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1733,(R Z5279 u43 43),Z1733,Z1733⟩,⟨(R u49 Z2530 49),(R Z6809 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3491,(R Z7692 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4596,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1937,(R Z5437 u43 43),Z1937,Z1937⟩,⟨Z2777,(R Z7009 u108 108),Z2777,Z2777⟩,⟨Z3729,(R (R Z7795 u64 64) u99 99),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R Z7842 u64 64),(R u1 Z9 1)⟩,⟨Z924,Z4671,Z924,Z924⟩,⟨Z1974,Z5506,Z1974,Z1974⟩,⟨Z2893,Z7089,Z2893,Z2893⟩⟩,⟨⟨(R Z162 u12 12),Z4032,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1114,(R Z4883 u43 43),Z1114,Z1114⟩,⟨(R (R Z2237 u99 99) u108 108),Z5710,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3048,Z7315,Z3048,Z3048⟩⟩,⟨⟨(R u103 Z333 103),Z4264,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1420,(R (R Z5188 u56 56) u120 120),Z1420,Z1420⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6027 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3320,Z7542,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z542 76),Z4496,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R Z1791 u39 39) u43 43),Z5341,(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨(R u49 Z2589 49),(R (R Z6849 u99 99) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3572,(R (R Z7726 u64 64) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,Z4706,Z980,Z980⟩,⟨Z2041,(R (R (R Z5573 u43 43) u56 56) u120 120),Z2041,Z2041⟩,⟨Z2965,(R Z7166 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z187 76),Z4142,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R Z1200 u85 85) u95 95),(R (R Z5069 u56 56) u120 120),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨(R u45 Z2303 45),(R (R Z5747 u56 56) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3083,(R Z7355 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u24 Z363 24),Z4326,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u94 (R u93 Z1532 93) 94),Z5221,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,⟨(R u49 Z2498 49),Z6723,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3373,(R (R Z7581 u92 92) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4528,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1833,Z5370,Z1833,Z1833⟩,⟨Z2662,Z6893,Z2662,Z2662⟩,⟨Z3619,(R Z7747 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,(R (R Z4764 u56 56) u120 120),Z999,Z999⟩,⟨Z2083,Z5607,Z2083,Z2083⟩,⟨Z2989,(R Z7220 u108 108),Z2989,Z2989⟩⟩,⟨⟨Z265,Z4184,Z265,Z265⟩,⟨Z1307,(R (R Z5111 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u45 Z2336 45),Z5788,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u94 Z3199 94),(R Z7396 u64 64),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u1 Z421 1),Z4372,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 (R u80 Z1648 80) 94),Z5259,(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,⟨(R u113 Z2516 113),(R Z6770 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3454,(R Z7612 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z4564,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R Z1894 u39 39),(R Z5406 u43 43),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2719 113),(R Z6970 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3675,(R Z7774 u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4000,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4823,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2156,(R (R Z5647 u56 56) u120 120),Z2156,Z2156⟩,⟨Z3026,(R Z7265 u108 108),Z3026,Z3026⟩⟩,⟨⟨Z294,(R Z4230 u43 43),Z294,Z294⟩,⟨Z1370,(R Z5151 u43 43),Z1370,Z1370⟩,⟨(R u45 Z2385 45),Z5852,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3294,(R Z7519 u92 92),Z3294,Z3294⟩⟩,⟨⟨(R u76 Z498 76),Z4431,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1749,(R (R Z5294 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2550 113),Z6813,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3498,(R (R Z7699 u92 92) u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4607 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1948,Z5452,Z1948,Z1948⟩,⟨(R Z2781 u120 120),(R Z7015 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3735,(R Z7800 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3811,(R Z7847 u64 64),(R u1 Z15 1)⟩,⟨Z934,(R (R (R Z4679 u43 43) u56 56) u120 120),Z934,Z934⟩,⟨(R u103 Z2011 103),(R (R Z5528 u56 56) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2921 113),(R Z7106 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4036 u56 56) u120 120),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1148,Z4888,Z1148,Z1148⟩,⟨(R Z2241 u99 99),Z5716,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3052,(R Z7323 u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u103 Z341 103),Z4270,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1431,Z5195,Z1431,Z1431⟩,⟨(R u80 Z2471 80),(R Z6535 u99 99),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3325,(R Z7546 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4500 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1821,Z5349,Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R Z6856 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3582,(R Z7733 u99 99),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3856,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R (R Z4714 u56 56) u120 120),Z986,Z986⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z5583 u56 56) u120 120),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2972,(R Z7177 u92 92),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z206 1),Z4152,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1207 24),Z5077,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2315 109),Z5751,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7365 u99 99),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R Z375 u16 16),Z4335,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u94 (R u93 Z1536 93) 94),(R (R Z5243 u56 56) u120 120),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,⟨(R u49 Z2504 49),Z6738,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3385,(R (R Z7587 u64 64) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4536,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1837,(R Z5376 u43 43),Z1837,Z1837⟩,⟨Z2670,(R Z6910 u108 108),Z2670,Z2670⟩,⟨Z3635,(R Z7751 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,Z4773,Z1003,Z1003⟩,⟨(R u109 Z2116 109),Z5614,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2994,(R Z7240 u92 92),Z2994,Z2994⟩⟩,⟨⟨Z273,Z4192,Z273,Z273⟩,⟨Z1322,(R Z5121 u43 43),Z1322,Z1322⟩,⟨(R u109 Z2356 109),(R (R Z5807 u56 56) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3233 u64 64),Z7493,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4387,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5265,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6796,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,Z7620,Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4574 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5413 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2743,(R (R Z6991 u64 64) u92 92),Z2743,Z2743⟩,⟨Z3692,(R (R Z7779 u99 99) u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4006,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4835,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2171,Z5653,Z2171,Z2171⟩,⟨Z3031,(R Z7274 u108 108),Z3031,Z3031⟩⟩,⟨⟨Z298,(R (R Z4239 u56 56) u120 120),Z298,Z298⟩,⟨Z1382,Z5158,Z1382,Z1382⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z5858 u43 43) u56 56) u120 120),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3302,(R Z7524 u108 108),Z3302,Z3302⟩⟩,⟨⟨Z505,(R (R Z4453 u56 56) u120 120),Z505,Z505⟩,⟨Z1753,(R Z5300 u43 43),Z1753,Z1753⟩,⟨(R u113 Z2554 113),(R Z6831 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3505,(R (R Z7705 u92 92) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z897,Z4616,Z897,Z897⟩,⟨Z1961,Z5463,Z1961,Z1961⟩,⟨(R Z2786 u120 120),(R Z7030 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3758,Z7809,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z959,(R Z4688 u43 43),Z959,Z959⟩,⟨(R u103 Z2023 103),Z5541,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2946,(R Z7125 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z175 76),Z4047,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1155 24),(R (R Z4899 u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2259,(R (R Z5734 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3061,(R Z7331 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u103 Z346 103),Z4296,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1475 29),Z5205,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2482 u108 108),(R (R Z6651 u64 64) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3339,(R Z7556 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z564,Z4512,Z564,Z564⟩,⟨Z1825,Z5354,Z1825,Z1825⟩,⟨(R u113 Z2616 113),(R Z6863 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3591,(R Z7739 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z991,(R (R Z4718 u56 56) u120 120),Z991,Z991⟩,⟨(R u103 Z2058 103),(R (R Z5594 u56 56) u120 120),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2978,(R Z7204 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z233 65),(R Z4167 u43 43),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1215 24),Z5085,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z5770 u56 56) u120 120),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7377 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z390 80),Z4350,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1557 29),Z5247,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),(R Z6747 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3413,Z7591,Z3413,Z3413⟩⟩,⟨⟨Z715,(R (R Z4540 u56 56) u120 120),Z715,Z715⟩,⟨Z1857,Z5385,Z1857,Z1857⟩,⟨(R Z2677 u120 120),(R Z6931 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3642,(R Z7758 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3984,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1007 24),(R (R Z4795 u56 56) u120 120),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2133,Z5622,Z2133,Z2133⟩,⟨Z2998,(R (R Z7247 u64 64) u92 92),Z2998,Z2998⟩⟩,⟨⟨Z283,Z4206,Z283,Z283⟩,⟨(R Z1330 u30 30),Z5138,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2360 109),(R (R (R Z5839 u43 43) u56 56) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3242,Z7498,Z3242,Z3242⟩⟩,⟨⟨Z476,(R (R Z4406 u56 56) u120 120),Z476,Z476⟩,⟨Z1712,(R (R Z5273 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6801,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3465,(R Z7631 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4580,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1927,(R (R Z5427 u56 56) u120 120),Z1927,Z1927⟩,⟨(R Z2757 u56 56),Z6995,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3710,(R (R Z7786 u64 64) u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4015,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R (R Z4845 u56 56) u120 120),Z1095,Z1095⟩,⟨(R Z2184 u108 108),Z5669,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3035,Z7285,Z3035,Z3035⟩⟩,⟨⟨Z305,Z4248,Z305,Z305⟩,⟨(R (R (R Z1407 u89 89) u92 92) u95 95),Z5173,(R (R (R Z1407 u89 89) u92 92) u95 95),(R (R (R Z1407 u89 89) u92 92) u95 95)⟩,⟨(R u109 Z2421 109),(R (R Z5865 u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3311 u120 120),(R (R Z7532 u99 99) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z529,Z4464,Z529,Z529⟩,⟨Z1759,(R (R Z5308 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2558 113),(R Z6836 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3525,(R (R Z7711 u64 64) u92 92),Z3525,Z3525⟩⟩,⟨⟨Z905,Z4656,Z905,Z905⟩,⟨Z1965,Z5492,Z1965,Z1965⟩,⟨(R u103 Z2827 103),(R Z7042 u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3763,(R Z7820 u108 108),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R (R Z7831 u64 64) u108 108),(R u1 Z5 1)⟩,⟨Z921,Z4663,Z921,Z921⟩,⟨Z1971,(R (R Z5503 u56 56) u120 120),Z1971,Z1971⟩,⟨(R u103 Z2832 103),(R Z7086 u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z139 u99 99),(R Z4026 u43 43),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u24 Z1107 24),Z4867,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2231,(R (R Z5702 u56 56) u120 120),Z2231,Z2231⟩,⟨Z3045,Z7312,Z3045,Z3045⟩⟩,⟨⟨Z329,Z4256,Z329,Z329⟩,⟨Z1415,(R Z5182 u43 43),Z1415,Z1415⟩,⟨(R Z2456 u64 64),Z5991,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3317,(R Z7539 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z537 u12 12) u43 43),Z4486,(R (R Z537 u12 12) u43 43),(R (R Z537 u12 12) u43 43)⟩,⟨(R (R Z1787 u39 39) u43 43),(R (R Z5323 u56 56) u120 120),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u49 Z2586 49),Z6842,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3561,(R Z7720 u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R (R Z4695 u56 56) u120 120),Z969,Z969⟩,⟨(R u103 (R Z2028 u99 99) 103),(R (R Z5568 u56 56) u120 120),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2962,(R Z7145 u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z184 76),Z4135,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),Z5061,(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,⟨(R (R Z2267 u12 12) u43 43),(R (R (R Z5739 u43 43) u56 56) u120 120),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3072,(R Z7350 u92 92),Z3072,Z3072⟩⟩,⟨⟨Z357,Z4312,Z357,Z357⟩,⟨(R u94 (R u93 Z1529 93) 94),(R (R Z5218 u56 56) u120 120),(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,⟨(R u49 Z2495 49),(R Z6720 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3357,(R Z7578 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4525,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1830,(R Z5367 u43 43),Z1830,Z1830⟩,⟨Z2652,(R Z6882 u64 64),Z2652,Z2652⟩,⟨Z3615,Z7744,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z996 24),Z4732,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2067,Z5601,Z2067,Z2067⟩,⟨Z2986,Z7210,Z2986,Z2986⟩⟩,⟨⟨Z262,(R (R Z4175 u56 56) u120 120),Z262,Z262⟩,⟨(R u29 Z1261 29),(R Z5096 u43 43),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2333 45),(R (R Z5783 u56 56) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7385,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z406,Z4362,Z406,Z406⟩,⟨(R u29 Z1569 29),Z5256,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z6756,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3430,(R Z7605 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R Z748 u16 16),Z4551,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5400,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u49 Z2687 49),(R Z6958 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3651,(R Z7770 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3991,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,Z4810,Z1025,Z1025⟩,⟨Z2150,(R (R Z5643 u56 56) u120 120),Z2150,Z2150⟩,⟨(R Z3020 u43 43),(R Z7259 u99 99),(R Z3020 u43 43),(R Z3020 u43 43)⟩⟩,⟨⟨Z289,Z4219,Z289,Z289⟩,⟨Z1365,(R (R Z5144 u56 56) u120 120),Z1365,Z1365⟩,⟨(R u109 Z2365 109),(R (R Z5847 u56 56) u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3263 u95 95) u125 125),(R (R Z7515 u92 92) u108 108),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R u76 Z489 76),Z4425,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1735,(R (R Z5281 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6810,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3493,(R (R Z7696 u64 64) u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4600 u43 43),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1940,(R (R Z5439 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2778,Z7010,Z2778,Z2778⟩,⟨Z3730,(R (R Z7796 u64 64) u99 99),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3797,Z7844,(R u1 Z11 1)⟩,⟨Z930,Z4672,Z930,Z930⟩,⟨Z1975,Z5514,Z1975,Z1975⟩,⟨(R u49 Z2895 49),Z7091,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4033 u56 56) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u94 Z1138 94),(R (R Z4885 u56 56) u120 120),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R Z2238 u108 108),(R (R Z5713 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3049,Z7317,Z3049,Z3049⟩⟩,⟨⟨Z334,Z4266,Z334,Z334⟩,⟨Z1422,(R (R Z5189 u56 56) u120 120),Z1422,Z1422⟩,⟨(R (R Z2460 u16 16) u64 64),Z6255,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3321,Z7543,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4497 u56 56) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1818,Z5343,Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R Z6850 u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3574,(R (R Z7729 u64 64) u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3852,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,(R (R Z4710 u56 56) u120 120),Z983,Z983⟩,⟨Z2043,(R (R Z5577 u56 56) u120 120),Z2043,Z2043⟩,⟨Z2968,(R Z7172 u64 64),Z2968,Z2968⟩⟩,⟨⟨Z190,Z4144,Z190,Z190⟩,⟨(R u24 Z1203 24),Z5073,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z2312 45),(R (R Z5748 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3089,(R Z7361 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u24 Z365 24),Z4328,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u94 (R u93 Z1533 93) 94),(R (R Z5231 u56 56) u120 120),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,⟨(R u49 Z2499 49),(R Z6724 u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3375,(R Z7582 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z671,(R Z4529 u43 43),Z671,Z671⟩,⟨Z1834,Z5371,Z1834,Z1834⟩,⟨Z2664,(R Z6894 u108 108),Z2664,Z2664⟩,⟨Z3620,(R Z7748 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1000 24),Z4765,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z2107 u43 43),Z5608,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨Z2991,Z7221,Z2991,Z2991⟩⟩,⟨⟨Z267,Z4187,Z267,Z267⟩,⟨Z1310,Z5117,Z1310,Z1310⟩,⟨(R u45 Z2337 45),Z5797,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3205 u125 125),(R Z7490 u92 92),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u65 Z434 65),Z4375,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5261,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6778 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3455,(R Z7613 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4567 u43 43),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5408 u56 56) u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2731 u85 85) u125 125),(R Z6982 u92 92),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩,⟨Z3689,(R (R Z7775 u64 64) u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4002,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1038 u88 88),Z4829,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2157,(R (R Z5648 u56 56) u120 120),Z2157,Z2157⟩,⟨Z3028,Z7269,Z3028,Z3028⟩⟩,⟨⟨Z295,(R Z4232 u43 43),Z295,Z295⟩,⟨Z1376,(R (R Z5153 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u45 Z2386 45),(R (R (R Z5853 u43 43) u56 56) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3296,(R (R Z7521 u64 64) u92 92),Z3296,Z3296⟩⟩,⟨⟨(R u76 Z499 76),Z4432,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1750,Z5296,Z1750,Z1750⟩,⟨(R u113 Z2551 113),(R Z6817 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3500,(R (R Z7700 u92 92) u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4608 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1951,Z5455,Z1951,Z1951⟩,⟨(R Z2782 u120 120),(R Z7017 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3739,(R (R Z7802 u64 64) u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3813,(R Z7848 u64 64),(R u1 Z16 1)⟩,⟨Z936,(R (R (R Z4680 u43 43) u56 56) u120 120),Z936,Z936⟩,⟨(R u103 Z2012 103),Z5532,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2927 113),(R Z7118 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z167 u12 12),Z4039,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u24 Z1149 24),(R (R (R Z4890 u43 43) u56 56) u120 120),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2253,Z5718,Z2253,Z2253⟩,⟨Z3054,(R Z7325 u108 108),Z3054,Z3054⟩⟩,⟨⟨(R u103 Z342 103),Z4280,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1437 u12 12),Z5197,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u80 Z2476 80),Z6563,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3328,(R Z7550 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z548 76),Z4508,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1822,Z5350,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z6857,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3585,(R (R Z7734 u99 99) u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3857,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,(R (R Z4715 u56 56) u120 120),Z988,Z988⟩,⟨(R Z2052 u39 39),Z5584,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2973,(R Z7181 u108 108),Z2973,Z2973⟩⟩,⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1209 24),(R Z5082 u43 43),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2318 109),Z5752,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R Z7369 u64 64) u99 99),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z380,Z4336,Z380,Z380⟩,⟨(R u29 Z1554 29),Z5244,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),(R Z6739 u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3390,(R Z7588 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4537 u56 56) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1838,(R (R Z5378 u56 56) u120 120),Z1838,Z1838⟩,⟨Z2674,Z6912,Z2674,Z2674⟩,⟨Z3637,(R Z7752 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3978,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,Z4775,Z1004,Z1004⟩,⟨(R u109 Z2121 109),Z5615,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2995,(R (R Z7241 u92 92) u108 108),Z2995,Z2995⟩⟩,⟨⟨Z276,Z4194,Z276,Z276⟩,⟨Z1323,(R (R Z5123 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u109 Z2357 109),(R (R Z5811 u56 56) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3234 u64 64),(R Z7494 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z459,Z4395,Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5266,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6798,Z2522,Z2522⟩,⟨Z3462,(R Z7622 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z4575 u56 56) u120 120),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5414 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2751,(R Z6992 u99 99),Z2751,Z2751⟩,⟨Z3706,(R (R Z7780 u99 99) u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4007,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1050 29),Z4836,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2180,(R (R Z5659 u56 56) u120 120),Z2180,Z2180⟩,⟨Z3032,(R Z7275 u108 108),Z3032,Z3032⟩⟩,⟨⟨Z299,(R (R Z4240 u56 56) u120 120),Z299,Z299⟩,⟨Z1383,Z5160,Z1383,Z1383⟩,⟨(R u109 Z2411 109),(R (R (R Z5859 u43 43) u56 56) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3303,Z7525,Z3303,Z3303⟩⟩,⟨⟨Z510,(R (R Z4454 u56 56) u120 120),Z510,Z510⟩,⟨Z1754,(R Z5302 u43 43),Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R (R Z6832 u92 92) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3506,(R Z7706 u92 92),Z3506,Z3506⟩⟩,⟨⟨Z900,Z4620,Z900,Z900⟩,⟨Z1962,(R (R Z5469 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2787,(R Z7033 u64 64),Z2787,Z2787⟩,⟨Z3759,Z7810,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,(R Z4691 u43 43),Z960,Z960⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R Z5547 u56 56) u120 120),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2952,(R (R Z7127 u64 64) u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z176 76),Z4124,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 Z1158 24),(R (R Z4900 u56 56) u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2263 u43 43),Z5735,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3062,(R (R Z7344 u92 92) u99 99),Z3062,Z3062⟩⟩,⟨⟨Z347,(R (R Z4298 u56 56) u120 120),Z347,Z347⟩,⟨(R u29 Z1476 29),Z5206,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2490 49),Z6713,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3341,Z7559,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4515,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1826,Z5356,Z1826,Z1826⟩,⟨Z2628,(R (R Z6868 u64 64) u108 108),Z2628,Z2628⟩,⟨Z3595,(R (R Z7740 u64 64) u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,(R (R Z4719 u56 56) u120 120),Z992,Z992⟩,⟨(R u103 Z2060 103),Z5596,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2982,(R Z7206 u99 99),Z2982,Z2982⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R Z4168 u43 43),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u24 Z1218 24),Z5087,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2329,Z5772,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7378 u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z392,(R (R Z4353 u56 56) u120 120),Z392,Z392⟩,⟨(R u29 Z1565 29),Z5249,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z6750,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3417,(R Z7596 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z724,Z4543,Z724,Z724⟩,⟨Z1860,(R (R Z5386 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2678,Z6946,Z2678,Z2678⟩,⟨Z3644,Z7761,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3985,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1008 24),Z4796,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨Z2999,Z7249,Z2999,Z2999⟩⟩,⟨⟨Z285,Z4208,Z285,Z285⟩,⟨(R (R Z1357 u89 89) u92 92),Z5139,(R (R Z1357 u89 89) u92 92),(R (R Z1357 u89 89) u92 92)⟩,⟨(R u109 Z2361 109),(R Z5841 u43 43),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3258 u125 125),(R Z7500 u64 64),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z477,(R (R Z4407 u56 56) u120 120),Z477,Z477⟩,⟨Z1723,Z5274,Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R Z6805 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3467,(R (R Z7688 u92 92) u99 99),Z3467,Z3467⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4584,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1928,Z5429,Z1928,Z1928⟩,⟨Z2768,(R Z7000 u64 64),Z2768,Z2768⟩,⟨Z3715,(R Z7789 u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4016,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1096 24),Z4846,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z2185 u108 108),(R (R Z5676 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3037,(R Z7291 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z308,Z4250,Z308,Z308⟩,⟨(R (R (R Z1408 u89 89) u92 92) u95 95),(R (R Z5174 u56 56) u120 120),(R (R (R Z1408 u89 89) u92 92) u95 95),(R (R (R Z1408 u89 89) u92 92) u95 95)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5866,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3312 u120 120),(R Z7533 u99 99),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R Z533 u12 12),Z4467,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1760,(R (R Z5309 u56 56) u120 120),Z1760,Z1760⟩,⟨Z2575,(R (R Z6838 u64 64) u92 92),Z2575,Z2575⟩,⟨Z3545,(R (R Z7712 u92 92) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z906,(R (R Z4657 u56 56) u120 120),Z906,Z906⟩,⟨Z1966,(R Z5494 u43 43),Z1966,Z1966⟩,⟨Z2828,Z7054,Z2828,Z2828⟩,⟨Z3764,(R (R Z7822 u64 64) u108 108),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3774,Z7835,(R u1 Z7 1)⟩,⟨Z922,Z4664,Z922,Z922⟩,⟨Z1972,(R (R Z5504 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u103 Z2833 103),Z7087,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z141,(R Z4027 u43 43),Z141,Z141⟩,⟨(R u24 Z1108 24),(R Z4870 u43 43),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2234,(R (R Z5703 u56 56) u120 120),Z2234,Z2234⟩,⟨Z3046,(R Z7313 u108 108),Z3046,Z3046⟩⟩,⟨⟨(R u103 Z330 103),Z4261,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1417,(R (R Z5183 u56 56) u120 120),Z1417,Z1417⟩,⟨(R Z2457 u16 16),(R Z5995 u99 99),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3318,Z7540,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z539 76),Z4487,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1788 u39 39),(R (R Z5336 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6847 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3564,(R (R Z7722 u64 64) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,(R (R Z4696 u56 56) u120 120),Z970,Z970⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5570,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2963,(R (R Z7157 u64 64) u108 108),Z2963,Z2963⟩⟩,⟨⟨(R u76 Z185 76),Z4136,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),Z5062,(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,⟨(R u45 Z2297 45),(R Z5741 u43 43),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3079,(R (R Z7352 u64 64) u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u24 Z359 24),Z4316,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u94 (R u93 Z1530 93) 94),Z5219,(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,⟨(R u49 Z2496 49),Z6721,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3359,(R (R Z7579 u92 92) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4526,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1831,Z5368,Z1831,Z1831⟩,⟨(R Z2653 u56 56),(R Z6883 u64 64),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3616,Z7745,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z997,Z4755,Z997,Z997⟩,⟨Z2069,(R Z5602 u43 43),Z2069,Z2069⟩,⟨Z2987,(R Z7216 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z263,(R (R Z4176 u56 56) u120 120),Z263,Z263⟩,⟨(R u29 Z1266 29),(R (R Z5098 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2334 45),(R (R Z5784 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3183 u30 30),Z7390,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u1 Z408 1),Z4364,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1606,Z5257,Z1606,Z1606⟩,⟨(R u113 Z2514 113),(R Z6763 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3451,Z7606,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z755 80),Z4556,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5403 u43 43),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u113 Z2708 113),Z6963,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3656,(R Z7771 u99 99),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3992,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1031,Z4811,Z1031,Z1031⟩,⟨Z2151,Z5644,Z2151,Z2151⟩,⟨Z3021,(R Z7262 u99 99),Z3021,Z3021⟩⟩,⟨⟨Z292,Z4220,Z292,Z292⟩,⟨Z1368,Z5146,Z1368,Z1368⟩,⟨Z2381,(R (R Z5848 u56 56) u120 120),Z2381,Z2381⟩,⟨Z3291,(R Z7516 u92 92),Z3291,Z3291⟩⟩,⟨⟨Z495,Z4427,Z495,Z495⟩,⟨Z1736,Z5282,Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z6811 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3495,(R (R Z7697 u92 92) u99 99),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4604,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1943,Z5447,Z1943,Z1943⟩,⟨Z2779,Z7011,Z2779,Z2779⟩,⟨Z3732,(R Z7797 u108 108),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R Z7845 u64 64),(R u1 Z12 1)⟩,⟨Z932,(R Z4676 u43 43),Z932,Z932⟩,⟨Z1976,(R (R Z5517 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u49 Z2901 49),Z7093,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z164,(R (R Z4034 u56 56) u120 120),Z164,Z164⟩,⟨Z1140,Z4886,Z1140,Z1140⟩,⟨(R (R Z2239 u99 99) u108 108),Z5714,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3050,(R Z7319 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R u103 Z335 103),Z4268,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1424,Z5190,Z1424,Z1424⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6367 u99 99),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3323,Z7544,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4498 u56 56) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1819,Z5347,Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z6853 u99 99),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3575,(R (R Z7731 u64 64) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,(R (R Z4711 u56 56) u120 120),Z984,Z984⟩,⟨Z2045,(R (R Z5581 u56 56) u120 120),Z2045,Z2045⟩,⟨Z2969,Z7174,Z2969,Z2969⟩⟩,⟨⟨Z194,Z4146,Z194,Z194⟩,⟨(R u24 Z1204 24),Z5075,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2313 109),(R (R Z5749 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3099 u108 108),(R (R Z7363 u99 99) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u24 Z369 24),Z4331,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u94 (R u93 Z1534 93) 94),Z5234,(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,⟨(R u49 Z2500 49),Z6728,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3378,(R Z7583 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4530 u43 43),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1835,Z5372,Z1835,Z1835⟩,⟨Z2668,(R Z6906 u92 92),Z2668,Z2668⟩,⟨Z3632,(R Z7749 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1001 24),Z4766,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z2110 109),Z5610,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2992,(R Z7238 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z270,Z4188,Z270,Z270⟩,⟨Z1311,Z5118,Z1311,Z1311⟩,⟨(R u45 Z2338 45),(R (R Z5798 u56 56) u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3211,Z7491,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z441 65),Z4378,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5262 u43 43),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z6793,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3456,(R (R Z7617 u64 64) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4568 u43 43),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u109 Z1905 109),Z5410,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R Z6984 u92 92),Z2734,Z2734⟩,⟨Z3690,(R (R Z7776 u99 99) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4003,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1039 u92 92),Z4831,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2158,(R (R Z5649 u56 56) u120 120),Z2158,Z2158⟩,⟨Z3029,(R Z7272 u108 108),Z3029,Z3029⟩⟩,⟨⟨Z296,Z4236,Z296,Z296⟩,⟨Z1380,Z5155,Z1380,Z1380⟩,⟨(R u45 Z2398 45),(R Z5854 u43 43),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3297,(R Z7522 u99 99),Z3297,Z3297⟩⟩,⟨⟨(R u76 Z500 76),(R Z4447 u43 43),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1751,Z5297,Z1751,Z1751⟩,⟨(R u113 Z2552 113),(R Z6829 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3501,(R (R Z7702 u92 92) u99 99),Z3501,Z3501⟩⟩,⟨⟨Z883,Z4612,Z883,Z883⟩,⟨Z1956,Z5457,Z1956,Z1956⟩,⟨(R Z2783 u120 120),(R (R Z7021 u64 64) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3741,Z7803,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R Z7852 u64 64),(R u1 Z18 1)⟩,⟨Z957,(R Z4683 u43 43),Z957,Z957⟩,⟨(R u103 Z2013 103),Z5535,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2933 113),(R Z7120 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z172 76),Z4043,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u24 Z1151 24),(R (R Z4894 u56 56) u120 120),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2254,(R (R Z5721 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3055,Z7326,Z3055,Z3055⟩⟩,⟨⟨(R u103 Z344 103),(R Z4292 u43 43),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1438 u12 12),(R Z5202 u43 43),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u80 Z2477 80),(R Z6595 u99 99),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3331,(R (R Z7551 u64 64) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z554,Z4510,Z554,Z554⟩,⟨Z1823,Z5351,Z1823,Z1823⟩,⟨(R u113 Z2612 113),Z6860,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3586,(R Z7735 u99 99),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z989,(R (R Z4716 u56 56) u120 120),Z989,Z989⟩,⟨(R (R Z2053 u39 39) u56 56),Z5588,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2975,Z7185,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z221 65),Z4156,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1212 24),Z5083,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2319 109),(R (R Z5757 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7370 u108 108),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u80 Z384 80),Z4343,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1555 29),Z5245,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6740,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3395,Z7589,Z3395,Z3395⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4538 u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1842,Z5379,Z1842,Z1842⟩,⟨(R Z2675 u120 120),Z6924,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3639,(R (R Z7753 u64 64) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3979,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,(R (R Z4780 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u109 Z2122 109),Z5616,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2996,(R Z7242 u92 92),Z2996,Z2996⟩⟩,⟨⟨Z277,Z4196,Z277,Z277⟩,⟨Z1327,Z5133,Z1327,Z1327⟩,⟨(R u109 Z2358 109),(R (R Z5812 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3235 u64 64),Z7495,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z465,(R Z4399 u43 43),Z465,Z465⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5267,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6799 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,Z7625,Z3463,Z3463⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4576 u56 56) u120 120),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u109 Z1917 109),Z5415,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2752,Z6993,Z2752,Z2752⟩,⟨Z3707,(R (R (R Z7781 u64 64) u99 99) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4010,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1051 29),Z4837,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2182,Z5662,Z2182,Z2182⟩,⟨Z3033,(R (R Z7277 u64 64) u108 108),Z3033,Z3033⟩⟩,⟨⟨Z300,Z4244,Z300,Z300⟩,⟨Z1386,(R (R Z5161 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5863 u56 56) u120 120),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3306,(R Z7530 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z512,(R (R Z4455 u56 56) u120 120),Z512,Z512⟩,⟨Z1756,(R (R Z5303 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z6833 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3517,(R Z7707 u92 92),Z3517,Z3517⟩⟩,⟨⟨Z901,(R Z4651 u43 43),Z901,Z901⟩,⟨Z1963,(R (R Z5477 u56 56) u120 120),Z1963,Z1963⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7035 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,⟨Z3761,(R Z7811 u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,(R Z4692 u43 43),Z962,Z962⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5549,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2953,Z7129,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z178 76),Z4126,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1160,Z4901,Z1160,Z1160⟩,⟨(R (R Z2264 u12 12) u43 43),Z5736,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3066,(R Z7345 u92 92),Z3066,Z3066⟩⟩,⟨⟨Z353,Z4306,Z353,Z353⟩,⟨(R (R u29 Z1483 29) u30 30),Z5207,(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨(R u49 Z2492 49),Z6714,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3351,(R Z7560 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z593 76),Z4516,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1827,Z5358,Z1827,Z1827⟩,⟨(R Z2649 u56 56),(R Z6873 u64 64),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3596,(R Z7741 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,(R (R Z4720 u56 56) u120 120),Z993,Z993⟩,⟨(R u103 Z2061 103),Z5597,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2983,Z7207,Z2983,Z2983⟩⟩,⟨⟨Z247,Z4172,Z247,Z247⟩,⟨(R (R u24 Z1224 24) u56 56),Z5091,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u45 Z2330 45),Z5773,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3158,(R Z7379 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4354 u56 56) u120 120),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1566 29),(R Z5252 u43 43),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z6751,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3422,(R (R Z7598 u99 99) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z745 u16 16),Z4545,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1863,(R Z5397 u43 43),Z1863,Z1863⟩,⟨(R Z2679 u120 120),(R Z6948 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3645,(R Z7762 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3986,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,Z4800,Z1009,Z1009⟩,⟨Z2139,(R (R Z5634 u56 56) u120 120),Z2139,Z2139⟩,⟨Z3006,(R Z7250 u108 108),Z3006,Z3006⟩⟩,⟨⟨Z286,Z4210,Z286,Z286⟩,⟨Z1360,Z5141,Z1360,Z1360⟩,⟨(R u109 Z2362 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R Z3259 u95 95) u125 125),(R Z7512 u92 92),(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩,⟨⟨Z478,Z4411,Z478,Z478⟩,⟨Z1725,Z5275,Z1725,Z1725⟩,⟨(R u49 Z2527 49),(R Z6807 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3488,(R Z7689 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4587,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1934,Z5432,Z1934,Z1934⟩,⟨Z2769,(R (R Z7002 u99 99) u108 108),Z2769,Z2769⟩,⟨Z3725,(R (R Z7790 u64 64) u99 99),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4022,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1098 24),(R (R Z4855 u56 56) u120 120),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z2186 u108 108),(R (R Z5689 u56 56) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3041,Z7307,Z3041,Z3041⟩⟩,⟨⟨Z314,Z4252,Z314,Z314⟩,⟨(R (R (R Z1409 u89 89) u92 92) u95 95),Z5176,(R (R (R Z1409 u89 89) u92 92) u95 95),(R (R (R Z1409 u89 89) u92 92) u95 95)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5869 u56 56) u120 120),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3314 u120 120),(R Z7536 u99 99),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R (R Z534 u12 12) u43 43),Z4468,(R (R Z534 u12 12) u43 43),(R (R Z534 u12 12) u43 43)⟩,⟨Z1761,Z5312,Z1761,Z1761⟩,⟨(R u49 Z2576 49),(R Z6839 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3553,(R (R Z7713 u92 92) u108 108),Z3553,Z3553⟩⟩,⟨⟨Z907,(R (R Z4658 u56 56) u120 120),Z907,Z907⟩,⟨Z1967,(R (R (R Z5495 u43 43) u56 56) u120 120),Z1967,Z1967⟩,⟨(R u103 Z2829 103),Z7082,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3765,(R Z7825 u108 108),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29815 ok29815)
