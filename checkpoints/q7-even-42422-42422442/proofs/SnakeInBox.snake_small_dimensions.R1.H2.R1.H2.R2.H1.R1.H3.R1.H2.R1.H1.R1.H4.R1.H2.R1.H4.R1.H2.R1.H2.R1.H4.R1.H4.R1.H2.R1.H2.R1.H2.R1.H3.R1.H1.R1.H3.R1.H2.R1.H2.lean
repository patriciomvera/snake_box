import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s33522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249067201) (lf 57349) (lf 57349)) (node (lf 3825410069) (lf 7822131139562495524888) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558581) (lf 131953610063926) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 1130534361507938372) (lf 15101304989) (lf 15101304989))) (node (node (lf 110510650499205) (lf 3457327) (lf 110510650499205) (lf 110510650499205)) (node (lf 6510092305) (lf 6715398554930970476572) (lf 6510092305) (lf 6510092305)) (node (lf 9371810785588483047582) (lf 747682759421771784) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443547845) (lf 9445561702846107680776) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956871) (lf 3178869) (lf 9731956871) (lf 9731956871)) (node (lf 130304812884109) (lf 8855355976573503766558) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 1130533258372415502) (lf 13758980235) (lf 13758980235)) (node (lf 13503521126143666995246) (lf 8707601875600417259542) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516071190675) (lf 1179664) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564863632) (lf 8855220876281263800364) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 117112149942421) (lf 1130537657895387172) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547861) (lf 882802289357127728) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 237595) (lf 7527046284777389129752) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 9371909865326282195008) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14967038111) (lf 138005219033168) (lf 14967038111) (lf 14967038111))) (node (node (lf 13624254603) (lf 3522875) (lf 13624254603) (lf 13624254603)) (node (lf 125355869642884) (lf 7379562406379015110684) (lf 125355869642884) (lf 125355869642884)) (node (lf 1153027620231119024) (lf 1098963530357309448) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1958119) (lf 792710505600253964) (lf 1958119) (lf 1958119))) (node (node (lf 26939175854089) (lf 3383707) (lf 26939175854089) (lf 26939175854089)) (node (lf 91277957943850287122169894) (lf 105564793733166) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871749) (lf 85222083919892) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946257) (lf 1098960780235767830) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822122132367603810436) (lf 8855220860888101011472) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987297813) (lf 112161729380396) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134423) (lf 1130534359494672422) (lf 14430134423) (lf 14430134423)) (node (lf 17114783959) (lf 9445615772429915291704) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11074183301) (lf 3178773) (lf 11074183301) (lf 11074183301)) (node (lf 990895282651873428) (lf 117657945423896) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9224227824150015983770) (lf 139651399532616) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 1108015261108060268) (lf 843877) (lf 843877))) (node (node (lf 95118293049483) (lf 3244369) (lf 95118293049483) (lf 95118293049483)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 1026937276964864197) (lf 828747552983023628) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638241481) (lf 9445561706144642564110) (lf 15638241481) (lf 15638241481))) (node (node (lf 97316511015053) (lf 6346382602065745772560) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715651750) (lf 117659958689846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1958031) (lf 1130504671606538262) (lf 1958031) (lf 1958031)) (node (lf 62129454063665) (lf 1044925280483409956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87421443301511) (lf 8855301925681393827856) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 109962840309806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054145634328) (lf 1130533260654116912) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17248886969) (lf 8707908145663846449220) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 11208351879) (lf 11208351879)) (node (lf 6509813789) (lf 98966515908636) (lf 6509813789) (lf 6509813789)) (node (lf 8523358271) (lf 139653010145376) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 9445372551661757775880) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980976582794) (lf 3178857) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 33538124849165) (lf 98966650126366) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028805) (lf 1153006726154289164) (lf 7047028805) (lf 7047028805)) (node (lf 110016382146554406048989228) (lf 7231916391796985692180) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 7379409277394614468624) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 1638472) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839167571) (lf 1130500274499485732) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 8560172046994641551398) (lf 1990771) (lf 1990771))) (node (node (lf 7896026205551422750854) (lf 117657408552976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 116560312827956) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 1130533261190987832) (lf 2056415) (lf 2056415)) (node (lf 115457138711704186634616894) (lf 9445831973799331790956) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 155655) (lf 17248821441) (lf 155655) (lf 155655)) (node (lf 3825410057) (lf 95667712540696) (lf 3825410057) (lf 3825410057)) (node (lf 1405158271937331224) (lf 7822338327135587500096) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1008927826794610844) (lf 1130538759554515012) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 7379382255801213173892) (lf 3309873) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10625756967207180632080) (lf 8855220867485170778140) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 70922862534705) (lf 828747552714588168) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892455) (lf 9445615746041636225032) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 3342709) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486540) (lf 123155906297886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 698140415546802196) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735783) (lf 7231916392896497319958) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136283283) (lf 7084324422609508073488) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 98967589650476) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364932) (lf 792724804284579878) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 1062946276331094064) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 2483134469) (lf 2483134469)) (node (lf 1269907) (lf 7822230218754297856024) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 9372026958916594040896) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 1130533264412213352) (lf 1843297) (lf 1843297))) (node (node (lf 42334217674763) (lf 3522881) (lf 42334217674763) (lf 42334217674763)) (node (lf 56628540203047) (lf 8855301932278463594524) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940565911115726917) (lf 1153006725885853704) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1892519) (lf 8560172032700990390284) (lf 1892519) (lf 1892519))) (node (node (lf 44533509398543) (lf 3506559) (lf 44533509398543) (lf 44533509398543)) (node (lf 131403519221931) (lf 117659421818926) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886822541) (lf 1062934734143586324) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913457) (lf 9445795897723312766998) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230220957885309060) (lf 8264952072126085890064) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322573477) (lf 139649520484396) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553951382) (lf 1130538757541249062) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 1098979471933440056) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1105927) (lf 3326229) (lf 1105927) (lf 1105927)) (node (lf 2080563215) (lf 86871887822876) (lf 2080563215) (lf 2080563215)) (node (lf 4094074925) (lf 117661435084876) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 1108016358136594459) (lf 942183) (lf 942183))) (node (node (lf 95117487743109) (lf 3211609) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611234443) (lf 9372026939125384740892) (lf 11611234443) (lf 11611234443)) (node (lf 1026937276964839556) (lf 85221547048972) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7449976939) (lf 1098956382189256718) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724123619464) (lf 7379400270195359711248) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737416622125) (lf 139650191573046) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388905489) (lf 137998776270870) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363565) (lf 1107975676206120996) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118207768879239) (lf 7896107262643771342864) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772796951) (lf 123156980039726) (lf 31339772796951) (lf 31339772796951)) (node (lf 778333) (lf 1130537658700693552) (lf 778333) (lf 778333)) (node (lf 135256306679992) (lf 9076861041537218084932) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1368199) (lf 3326245) (lf 1368199) (lf 1368199)) (node (lf 4362330129) (lf 117658213859356) (lf 4362330129) (lf 4362330129)) (node (lf 8523341871) (lf 138004682096667) (lf 8523341871) (lf 8523341871)) (node (lf 7315693637) (lf 675614716265152520) (lf 7315693637) (lf 7315693637))) (node (node (lf 25840603766799) (lf 3309929) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318390292645) (lf 9371765731446508404766) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416009) (lf 1130493675953225742) (lf 5436416009) (lf 5436416009)) (node (lf 132507057823917) (lf 9002803822876323872788) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 29139004465171) (lf 8855148803294062952464) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783057) (lf 1671244) (lf 106114751783057) (lf 106114751783057)) (node (lf 16309215443) (lf 1130511269615927332) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 1062940778772955174) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677910037) (lf 139647641436176) (lf 1677910037) (lf 1677910037)) (node (lf 135801968418983) (lf 131953475846196) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728667) (lf 1130538758749208632) (lf 1728667) (lf 1728667)) (lf 141304358887615)))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 1138821) (lf 1138821)) (node (lf 101715094446217) (lf 112160387203096) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 9371864829330008408128) (lf 106115288719513) (lf 106115288719513)) (node (lf 8523604055) (lf 138004279394384) (lf 8523604055) (lf 8523604055))) (node (node (lf 900803498022609028) (lf 3211577) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1315106069726666756) (lf 7822230220953321111580) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 141300197744817) (lf 85221278613512) (lf 141300197744817) (lf 141300197744817)) (node (lf 7986864231) (lf 9445777875628221857800) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745353871) (lf 3277175) (lf 11745353871) (lf 11745353871)) (node (lf 61026184060971) (lf 98967589650476) (lf 61026184060971) (lf 61026184060971)) (node (lf 51132727140421) (lf 747682760227078164) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718443) (lf 828744800177422358) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516071190661) (lf 8855211853688846254096) (lf 99516071190661) (lf 99516071190661)) (node (lf 1089971177462849682) (lf 8855301941074556616748) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9003002017000365523092) (lf 1130511269750145062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798732086116386390070) (lf 1153018270220681264) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 4630814725) (lf 4630814725)) (node (lf 4093878293) (lf 7379562404179991855128) (lf 4093878293) (lf 4093878293)) (node (lf 1564827) (lf 8855355999663247949896) (lf 1564827) (lf 1564827)) (node (lf 1056865) (lf 1108013062084804712) (lf 1056865) (lf 1056865))) (node (node (lf 42334217674757) (lf 3227973) (lf 42334217674757) (lf 42334217674757)) (node (lf 1324114369164140550) (lf 109961632350236) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 11953940565911115702276) (lf 1130484879725854732) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 13282160193960349040712) (lf 7231790287708884205582) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3288473613) (lf 83572547584016) (lf 3288473613) (lf 3288473613)) (node (lf 131404458762415) (lf 105565196386356) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062970472097464460) (lf 1130538756333289492) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 70926084186217) (lf 792723699739787300) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 47832447049751) (lf 7822239221555506102288) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025301) (lf 8855256906177794457646) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510272537) (lf 1130504673351368752) (lf 6510272537) (lf 6510272537)) (node (lf 16577896681) (lf 9445795916415010439224) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1543626759) (lf 3326231) (lf 1543626759) (lf 1543626759)) (node (lf 855771350710796430) (lf 7526983236581629083676) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 139651667968076) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 1153059509289091182) (lf 1925349) (lf 1925349))) (node (node (lf 112711552868493) (lf 3359067) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053937981860438154) (lf 105563719991326) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14430052487) (lf 1062934733606715404) (lf 14430052487) (lf 14430052487)) (node (lf 16040943787) (lf 738671708118220820) (lf 16040943787) (lf 16040943787))) (node (node (lf 96766755176584) (lf 8855139796094808195088) (lf 96766755176584) (lf 96766755176584)) (node (lf 62126769446959) (lf 123158187999296) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 1071941933532561430) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347177) (lf 9445795905419894161444) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100615985488007) (lf 7896125277042280857616) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508503) (lf 8264961099116549947444) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608356753915930) (lf 1153059505128341552) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 1099008059235991632) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9740205138888510980100) (lf 3260711) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362313753) (lf 139648446742556) (lf 4362313753) (lf 4362313753)) (node (lf 12953575583) (lf 698136016694919176) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 9445471630853560107016) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448974183116652550) (lf 3162479) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915728511141) (lf 8265006123018195828766) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490495625) (lf 828747553117241358) (lf 13490495625) (lf 13490495625)) (node (lf 8855504637150434525356) (lf 882786896194338836) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801155093) (lf 95667175669776) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607917) (lf 139652204838996) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 137999715794980) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 9003074048749571244070) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 7379400274593406222360) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 7822284278442500816950) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1153059505665212472) (lf 1810525) (lf 1810525)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 828746454143238280) (lf 131951596797976) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 116561118134336) (lf 12953526453) (lf 12953526453)) (node (lf 1843423) (lf 138004682096720) (lf 1843423) (lf 1843423))) (node (node (lf 5033287691) (lf 3391803) (lf 5033287691) (lf 5033287691)) (node (lf 125905692565637) (lf 7527091322972686172188) (lf 125905692565637) (lf 125905692565637)) (node (lf 869299194305118384) (lf 1062934733338279944) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577798375) (lf 9445804897225986129928) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140973581) (lf 3187075) (lf 1140973581) (lf 1140973581)) (node (lf 61026184060943) (lf 116559775957036) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 828747553519894548) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718383) (lf 8707745990788493377558) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108525670533) (lf 7084333429808762830864) (lf 117108525670533) (lf 117108525670533)) (node (lf 33538930286629) (lf 109962706092076) (lf 33538930286629) (lf 33538930286629)) (node (lf 6376054807) (lf 1130531060959739942) (lf 6376054807) (lf 6376054807)) (node (lf 17114783987) (lf 9445831940813982957616) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 13221568645) (lf 13221568645)) (node (lf 103914386137229) (lf 109961363914776) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056371) (lf 116561655005256) (lf 2056371) (lf 2056371)) (node (lf 140752589668572) (lf 1130534364192292972) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 81000834017446539126980612) (lf 3162443) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 126456052433063) (lf 7896161312436369653788) (lf 126456052433063) (lf 126456052433063)) (node (lf 125908377215173) (lf 747682759690207244) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175145191) (lf 738668409583337486) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435957257) (lf 7895891089861657165840) (lf 5435957257) (lf 5435957257)) (node (lf 131403384971407) (lf 1474612) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663119) (lf 1130493676490096662) (lf 1663119) (lf 1663119)) (node (lf 70926084186161) (lf 9445561718239270469668) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 84023517546408279848181766) (lf 7527136352371890192400) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6936804533563976614036) (lf 7822284274044454305838) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704851481) (lf 138000521101360) (lf 5704851481) (lf 5704851481)) (node (lf 16577798329) (lf 1062957271447371844) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 10134560903) (lf 3490077) (lf 10134560903) (lf 10134560903)) (node (lf 8191210140077751713934) (lf 86871887822876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 139652204838996) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 6493884492663606050824) (lf 1990891) (lf 1990891))) (node (node (lf 112711552966797) (lf 3318163) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 1294366) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 1098963530625744908) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 747678907372978196) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82814444134824463330082835) (lf 6346391609265000529936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62125695672337) (lf 116561655005256) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716473473078755400) (lf 1153059503383511062) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1153054011731837160) (lf 7231952430489609371686) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7895918115861830975622) (lf 8855391997673941401616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 105565196386356) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 138001057972280) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 1153055653616320592) (lf 2089087) (lf 2089087)))) (node (node (node (lf 84122371432583) (lf 3391789) (lf 84122371432583) (lf 84122371432583)) (node (lf 6510092317) (lf 7822194192156302082076) (lf 6510092317) (lf 6510092317)) (node (lf 17114325175) (lf 698140414741495816) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 792708306576998408) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387275) (lf 3342703) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304812916909) (lf 7527172388865490616350) (lf 130304812916909) (lf 130304812916909)) (node (lf 5167996939) (lf 137998239399950) (lf 5167996939) (lf 5167996939)) (node (lf 1957999) (lf 1107966880113098772) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371656237074) (lf 112159850332176) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1080969475564880044) (lf 1966192) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5704818709) (lf 1130533259848810532) (lf 5704818709) (lf 5704818709)) (node (lf 13724904574675183108148) (lf 8560118009296671146032) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3825410069) (lf 86871619387416) (lf 3825410069) (lf 3825410069)) (node (lf 9076626847213796245654) (lf 109963377180726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 1130531062973005892) (lf 6241820749) (lf 6241820749)) (lf 70927023611969))))) (node (node (node (node (node (lf 90117) (lf 141304358904001) (lf 90117) (lf 90117)) (node (lf 3825410057) (lf 8264852997332330070040) (lf 3825410057) (lf 3825410057)) (node (lf 35737953558553) (lf 139650191573046) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832804045) (lf 1098986071620747332) (lf 14832804045) (lf 14832804045))) (node (node (lf 110511187370117) (lf 3178801) (lf 110511187370117) (lf 110511187370117)) (node (lf 10625612833327407104016) (lf 7379481341585722294300) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 1581121) (lf 1130494775062216712) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 882780299124572168) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938927759) (lf 3195253) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936768500368374268044) (lf 112160789856286) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1925323) (lf 1071941932995690510) (lf 1925323) (lf 1925323)) (node (lf 13503584177088541540398) (lf 9445471638550141501462) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 117108257235091) (lf 139647641436176) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 1130538757407031332) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547829) (lf 8560172052492199690288) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 2483101701) (lf 2483101701)) (node (lf 253979) (lf 95667712540696) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 8855446067257749012544) (lf 1564861) (lf 1564861)) (node (lf 2089183) (lf 140747891277904) (lf 2089183) (lf 2089183))) (node (node (lf 11476787339) (lf 3350935) (lf 11476787339) (lf 11476787339)) (node (lf 125356406513796) (lf 7527136358968959959068) (lf 125356406513796) (lf 125356406513796)) (node (lf 1153027620096901296) (lf 1130537656016338952) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040911015) (lf 8707655913298387664908) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 3408255) (lf 44531361898505) (lf 44531361898505)) (node (lf 91277957943850287122169870) (lf 109962840309806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 137998642053140) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946225) (lf 1153003976569520150) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230220957885309074) (lf 95667175669776) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973740197) (lf 116559775957036) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577716439) (lf 1098969578946330662) (lf 16577716439) (lf 16577716439)) (node (lf 17114783927) (lf 1044936275599687736) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 13221666949) (lf 13221666949)) (node (lf 990895282651873420) (lf 8855446045267516456984) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 8265096220299510841420) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 1108015258960576620) (lf 876645) (lf 876645))) (node (node (lf 112710479093899) (lf 3293521) (lf 112710479093899) (lf 112710479093899)) (node (lf 3154485291) (lf 9371909845535072895004) (lf 3154485291) (lf 3154485291)) (node (lf 954875284611965060) (lf 1130504670935449612) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16175145161) (lf 882783597659455502) (lf 16175145161) (lf 16175145161))) (node (node (lf 97316511015049) (lf 6420169578360718196752) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959783715651726) (lf 123157516910646) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130856783528078) (lf 882790749182656534) (lf 130856783528078) (lf 130856783528078)) (node (lf 70926083956785) (lf 1062939679261327396) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 100615985504407) (lf 105562780467216) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 8855355985369596788782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549285556453179416) (lf 1071953478740197424) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 140753999134952) (lf 8781695121958818873412) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1171591) (lf 3227941) (lf 1171591) (lf 1171591)) (node (lf 2080579601) (lf 105563585773596) (lf 2080579601) (lf 2080579601)) (node (lf 4228309039) (lf 139654083887216) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 5534689829625983565832) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046286980775231620) (lf 3211625) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926403915789) (lf 7379517371482252951582) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899512329) (lf 1153059502712422412) (lf 4899512329) (lf 4899512329)) (node (lf 132507057873101) (lf 792714903646765076) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161207443) (lf 7526983229984559317008) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333661712) (lf 116561923440716) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14430150867) (lf 828752501791981604) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 8707745999584586399782) (lf 7986913395) (lf 7986913395))) (node (node (lf 1253401) (lf 9371909838938003128336) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 117659824472116) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 1071957876786708536) (lf 1826971) (lf 1826971)) (node (lf 115457138711704186097745982) (lf 9445840980998586548332) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 155659) (lf 1157564758318907584) (lf 155659) (lf 155659)) (node (lf 84122774184073) (lf 98966247473176) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405158271937314840) (lf 7896125303430559924288) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510338135) (lf 1153029267149291588) (lf 6510338135) (lf 6510338135))) (node (node (lf 900799099506311300) (lf 3408183) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351717) (lf 95667980976156) (lf 1351717) (lf 1351717)) (node (lf 8657575993) (lf 1130504670667014152) (lf 8657575993) (lf 8657575993)) (node (lf 7449944167) (lf 1044909887320621064) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480971) (lf 3162487) (lf 10671480971) (lf 10671480971)) (node (lf 8707709974640019669132) (lf 131951999451166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 1130485979774369812) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 8707655918795945803798) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321931657349) (lf 7379472327789397770256) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308936883) (lf 100067101294636) (lf 16308936883) (lf 16308936883)) (node (lf 990909030104334484) (lf 1130500274633703462) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975260727) (lf 1071953475720052784) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 4630618117) (lf 4630618117)) (node (lf 1269899) (lf 7896017195049270280216) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 139650862661696) (lf 2056381) (lf 2056381)) (node (lf 6510338129) (lf 1071984265065775208) (lf 6510338129) (lf 6510338129))) (node (node (lf 24740957921293) (lf 3547567) (lf 24740957921293) (lf 24740957921293)) (node (lf 1324087980348203014) (lf 105563585773596) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 11953868503918762827780) (lf 1153059502443986952) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1908841) (lf 1152998479011381260) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 3539327) (lf 1140957193) (lf 1140957193)) (node (lf 105015240155303) (lf 131953073193006) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062970472097464516) (lf 1130533258775068692) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 70926084202577) (lf 9445831926520331796502) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1237015) (lf 98965710602256) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 7084360467899201519662) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510272597) (lf 1153012774474874918) (lf 6510272597) (lf 6510272597)) (node (lf 140204310421687) (lf 1153022668267192376) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1006706695) (lf 3162391) (lf 1006706695) (lf 1006706695)) (node (lf 4228112399) (lf 6346391615862070296604) (lf 4228112399) (lf 4228112399)) (node (lf 4094074909) (lf 8855446073854818779212) (lf 4094074909) (lf 4094074909)) (node (lf 942187) (lf 1108016360619688046) (lf 942187) (lf 942187))) (node (node (lf 112709673787525) (lf 3277145) (lf 112709673787525) (lf 112709673787525)) (node (lf 15772000427) (lf 139648446742556) (lf 15772000427) (lf 15772000427)) (node (lf 1761481) (lf 137998105182220) (lf 1761481) (lf 1761481)) (node (lf 16040960235) (lf 1107963581578215438) (lf 16040960235) (lf 16040960235))) (node (node (lf 792713258540826760) (lf 7526974222785304559632) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 26941189365777) (lf 109964048269376) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192781) (lf 1044920335768289302) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 1153011673150914596) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118209782161559) (lf 8855337954478412857360) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638441930791) (lf 131953073193006) (lf 34638441930791) (lf 34638441930791)) (node (lf 778315) (lf 1107982275759226928) (lf 778315) (lf 778315)) (node (lf 140753999036600) (lf 9445795923012080205892) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1122313) (lf 3162407) (lf 1122313) (lf 1122313)) (node (lf 6509813777) (lf 123155772080156) (lf 6509813777) (lf 6509813777)) (node (lf 8523341855) (lf 138005219033115) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 9445408580458776805384) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603750411) (lf 3342697) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318390292621) (lf 7379562407478526738462) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 747682759824424974) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057627309) (lf 9076590799171296296980) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46731190509587) (lf 86871082516496) (lf 46731190509587) (lf 46731190509587)) (node (lf 132504104607919) (lf 117661971955796) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 90165322481691) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 1071947978161913894) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910025) (lf 5829873772398985314328) (lf 1677910025) (lf 1677910025)) (node (lf 135801968418967) (lf 139650057355316) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056395) (lf 1153022668266995739) (lf 2056395) (lf 2056395)) (lf 9445881521099734106334)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 828746454143238280) (lf 116558433779736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526455) (lf 7896161332227578953792) (lf 12953526455) (lf 12953526455)) (node (lf 6376054815) (lf 129752774836304) (lf 6376054815) (lf 6376054815))) (node (node (lf 1138699) (lf 3277113) (lf 1138699) (lf 1138699)) (node (lf 1315106070263537668) (lf 8264952078723155656732) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 106115557171377) (lf 137997836746760) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927719) (lf 9003074032256896827400) (lf 7449927719) (lf 7449927719))) (node (node (lf 6420178585566483398790) (lf 3309943) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 105564659515436) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 1130494775867523092) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 8707691947592964833302) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108257235077) (lf 94567664025616) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 105564659515436) (lf 1482805) (lf 1482805)) (node (lf 1098999269653250196) (lf 91269867634726) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798732086116386258998) (lf 9003074054247129382960) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 9463472261) (lf 9463472261)) (node (lf 6241361941) (lf 8265006119719660945432) (lf 6241361941) (lf 6241361941)) (node (lf 2056383) (lf 112163608428616) (lf 2056383) (lf 2056383)) (node (lf 8657838161) (lf 1130538761970434152) (lf 8657838161) (lf 8657838161))) (node (node (lf 42334217805837) (lf 3260741) (lf 42334217805837) (lf 42334217805837)) (node (lf 10847144912193109417990) (lf 9371846795140289593372) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747322053) (lf 698140415009931276) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621353597059760200) (lf 666610815545278478) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5435957261) (lf 7084234350616960499728) (lf 5435957261) (lf 5435957261)) (node (lf 131403519221903) (lf 109963242962996) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 1153006726691160084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695761) (lf 8707655926492527198244) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84022336846697872777953286) (lf 8855256889685120040976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996881045) (lf 100067235512366) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839069209) (lf 882802294390292528) (lf 5839069209) (lf 5839069209)) (node (lf 16577896633) (lf 9445804923614265196600) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2617368583) (lf 3375389) (lf 2617368583) (lf 2617368583)) (node (lf 999886538786652302) (lf 7822131141761518780444) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559197) (lf 8265105231896812109908) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 1130538762775740532) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049477) (lf 3440987) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 109961766567966) (lf 1417261) (lf 1417261)) (node (lf 1892567) (lf 1130533258238197772) (lf 1892567) (lf 1892567)) (node (lf 9224444023324234301610) (lf 6494001592850987663380) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 85771570872336) (lf 1204243) (lf 1204243)) (node (lf 62125695688721) (lf 131954281152576) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750363153) (lf 1098963531296833558) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057856689) (lf 792724799251415078) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118208171532423) (lf 8855355968876922372112) (lf 118208171532423) (lf 118208171532423)) (node (lf 30239992635415) (lf 7822284277342989189172) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827037) (lf 882806692436803640) (lf 1827037) (lf 1827037)) (node (lf 2089211) (lf 1108015258624950352) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9740205143286557491204) (lf 3309863) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6509797401) (lf 6715389547731715719196) (lf 6509797401) (lf 6509797401)) (node (lf 17114341567) (lf 1130481580922486792) (lf 17114341567) (lf 17114341567)) (node (lf 15906709733) (lf 7231871349203642138632) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961448981879765196806) (lf 3260783) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 97318390243469) (lf 8855301933377975222302) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012041) (lf 882790748645785614) (lf 15638012041) (lf 15638012041)) (node (lf 1080994218401956012) (lf 8560172037099036901396) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46732801187861) (lf 98965710602256) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 123159664394326) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933445) (lf 1044925283906158628) (lf 5704933445) (lf 5704933445)) (node (lf 1675403390463279188) (lf 9076861025044543668262) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1677910025) (lf 7526974227183351070744) (lf 1677910025) (lf 1677910025)) (node (lf 7010591510958326464662) (lf 7896071254737473241142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 107762542051396) (lf 6510321749) (lf 6510321749)) (lf 2105473)))) (node (node (node (node (lf 80273610948740) (lf 3318163) (lf 80273610948740) (lf 80273610948740)) (node (lf 101165338640520) (lf 1245208) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416622745) (lf 9371900858127027437632) (lf 12416622745) (lf 12416622745)) (node (lf 15101321375) (lf 134150821412944) (lf 15101321375) (lf 15101321375))) (node (node (lf 80396297311661228071944203) (lf 3440955) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 125906229436549) (lf 7822239228152575868956) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545776) (lf 1130533257969762312) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1908967) (lf 9445831918823750402056) (lf 1908967) (lf 1908967))) (node (node (lf 26939175854093) (lf 3219847) (lf 26939175854093) (lf 26939175854093)) (node (lf 25841409253391) (lf 131952938975276) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 1130504671472320532) (lf 59928551661581) (lf 59928551661581)) (node (lf 9372026984762366017710) (lf 9445615753738217619478) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136348821) (lf 7379481334988652527632) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638464533) (lf 9371846803936382615596) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986667543) (lf 1062940781927301158) (lf 7986667543) (lf 7986667543)) (node (lf 16577880279) (lf 9445840948013237714992) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 10000375941) (lf 10000375941)) (node (lf 121506572181645) (lf 7822338305145354944536) (lf 121506572181645) (lf 121506572181645)) (node (lf 1400987) (lf 8855446071655795523656) (lf 1400987) (lf 1400987)) (node (lf 140752589668572) (lf 1099008061853302892) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 86321394720907) (lf 3391821) (lf 86321394720907) (lf 86321394720907)) (node (lf 126455515504774) (lf 116558702215196) (lf 126455515504774) (lf 126455515504774)) (node (lf 117111478853765) (lf 1130494775330652172) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789404873) (lf 747675608838094862) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44533509398537) (lf 83572547584016) (lf 44533509398537) (lf 44533509398537)) (node (lf 131404458746023) (lf 105565330604086) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040681615) (lf 747682760361295894) (lf 16040681615) (lf 16040681615)) (node (lf 62129722499121) (lf 882795692287361060) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87421443301523) (lf 7822284257551779889168) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 7896071250339426730030) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510157849) (lf 1044931880975925296) (lf 6510157849) (lf 6510157849)) (node (lf 17248985321) (lf 1098986069003206724) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 11208302727) (lf 3211553) (lf 11208302727) (lf 11208302727)) (node (lf 2080612377) (lf 9371657643955939688476) (lf 2080612377) (lf 2080612377)) (node (lf 864795044384964764) (lf 131955757547606) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 133056612319460) (lf 630578719991365640) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 6346382602072256233604) (lf 3514795) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926672416805) (lf 94568603549726) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416069) (lf 1130537656284774412) (lf 5436416069) (lf 5436416069)) (node (lf 59930162339885) (lf 8707610881700160389140) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10134659219) (lf 6420178585559972954128) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446929) (lf 117661166649416) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396644407632368042000) (lf 747687708499165220) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1085498367919587504) (lf 828753596270444582) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7896026205551489900690) (lf 116557896908816) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730989123407855638) (lf 9371810779537410097204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 1044936279022436408) (lf 1810587) (lf 1810587)) (node (lf 70927023792239) (lf 9076861061328427384936) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 110510650499207) (lf 3457325) (lf 110510650499207) (lf 110510650499207)) (node (lf 4362280977) (lf 7895981168451274506268) (lf 4362280977) (lf 4362280977)) (node (lf 12819226783) (lf 1130485978969063432) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 9445525674049088651272) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956875) (lf 3375473) (lf 9731956875) (lf 9731956875)) (node (lf 130304007577741) (lf 8265042151815214858270) (lf 130304007577741) (lf 130304007577741)) (node (lf 1486246156249423882) (lf 1044920335231418382) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 69826572574767) (lf 9076861015148939018260) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83418980840614172431630340) (lf 116557896908816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1080961229026328720) (lf 2080894) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 7852433429) (lf 1071946881670430756) (lf 7852433429) (lf 7852433429)) (node (lf 1675403389523623988) (lf 8707691961886615994416) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 204821) (lf 6715326495137909162008) (lf 204821) (lf 204821)) (node (lf 9076653869361651826838) (lf 112162400469046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 1062957274601717828) (lf 6241820701) (lf 6241820701)) (lf 70926084087873))))) (node (node (node (node (node (lf 155653) (lf 17248952545) (lf 155653) (lf 155653)) (node (lf 204809) (lf 86871619387416) (lf 204809) (lf 204809)) (node (lf 11511056563710617616408) (lf 7822320312737077985344) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14832803997) (lf 1130537660042870852) (lf 14832803997) (lf 14832803997))) (node (node (lf 110511187435657) (lf 3211569) (lf 110511187435657) (lf 110511187435657)) (node (lf 10625756948515482959888) (lf 7527055294175667142684) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 4362575929) (lf 792718755695558664) (lf 4362575929) (lf 4362575929)) (node (lf 15369543845) (lf 8560172030501967134728) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671497359) (lf 3277173) (lf 10671497359) (lf 10671497359)) (node (lf 8707709976289488486564) (lf 116558836432926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663115) (lf 1130534357884059662) (lf 1663115) (lf 1663115)) (node (lf 140203907735787) (lf 7231871356900223533078) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516339626131) (lf 6420241635954756255760) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 7822230229749414133804) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 1153011674963247140) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 9445615768031868780592) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 4630585349) (lf 4630585349)) (node (lf 1286299) (lf 6715425574329711493144) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 123158187999296) (lf 1548467) (lf 1548467)) (node (lf 1826975) (lf 140754333728848) (lf 1826975) (lf 1826975))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1026919682631049348) (lf 7822284264148849655836) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1613893) (lf 1107970729612066824) (lf 1613893) (lf 1613893)) (node (lf 2023655) (lf 828739302619283468) (lf 2023655) (lf 2023655))) (node (node (lf 3288473615) (lf 3441023) (lf 3288473615) (lf 3288473615)) (node (lf 97318524510375) (lf 112161863598126) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629957) (lf 1044920335634071572) (lf 130306960629957) (lf 130306960629957)) (node (lf 70926084202601) (lf 9003074039953478221846) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7822230218758660702340) (lf 7084360451406527102992) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740181) (lf 117659287601196) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967038103) (lf 1130537658029604902) (lf 14967038103) (lf 14967038103)) (node (lf 16577781975) (lf 1062950674377605176) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221798021) (lf 3277077) (lf 13221798021) (lf 13221798021)) (node (lf 8117414155484147122316) (lf 131951596797976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 8855392030659290234956) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 1130538762238869612) (lf 942181) (lf 942181))) (node (node (lf 112711552835723) (lf 3342673) (lf 112711552835723) (lf 112711552835723)) (node (lf 7181033515) (lf 123155772080156) (lf 7181033515) (lf 7181033515)) (node (lf 1026932878649892996) (lf 882790748511567884) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992019110461640) (lf 8560172033800502018062) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 97316510998665) (lf 6715317483540607893520) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959233624260750) (lf 131953610063926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 1130511268676403222) (lf 53331750395977) (lf 53331750395977)) (node (lf 111225898279995991998988336) (lf 1071946878650286116) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118208171548823) (lf 9371810759746200797200) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 116559910174766) (lf 1499191) (lf 1499191)) (node (lf 1549291054145536024) (lf 1130534360165761072) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 1153056760913526968) (lf 9445777908613570691140) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 11208417415) (lf 11208417415)) (node (lf 4362330137) (lf 109961632350236) (lf 4362330137) (lf 4362330137)) (node (lf 8523341879) (lf 96767426125872) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 6789068426640514777096) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046286980976582788) (lf 3228009) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 90671650296583557193433100) (lf 7527091324072197799966) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259970569) (lf 698140415144149006) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057873069) (lf 8560081965106489327636) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7748434236364146507923) (lf 7822131135164449013776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524526737) (lf 123158993305676) (lf 97318524526737) (lf 97318524526737)) (node (lf 16309199059) (lf 1130504672546062372) (lf 16309199059) (lf 16309199059)) (node (lf 7852679251) (lf 9445615762534310641702) (lf 7852679251) (lf 7852679251))) (node (node (lf 13745439023113) (lf 123154966773776) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 9371909858729212428340) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 1130534360702631992) (lf 1728715) (lf 1728715)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1161938600137375748) (lf 3162371) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 101715094462613) (lf 105563317338136) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 8855355995265201438784) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523620447) (lf 1153059506470518852) (lf 8523620447) (lf 8523620447))) (node (node (lf 900803497552822404) (lf 3424567) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1315079681447600132) (lf 7084360458003596869660) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8657575985) (lf 882790748243132424) (lf 8657575985) (lf 8657575985)) (node (lf 7986815079) (lf 1098953083654373384) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222795) (lf 3211639) (lf 11745222795) (lf 11745222795)) (node (lf 8707709976289488437388) (lf 139648580960286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 738675560972320788) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114734831) (lf 9002803823975835500566) (lf 17114734831) (lf 17114734831))) (node (node (lf 99516339658901) (lf 7527046280379342618640) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388627) (lf 7822284272944942678060) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 1130504672680280102) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975031351) (lf 1098975073886928944) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 2483200005) (lf 2483200005)) (node (lf 1286173) (lf 8264952076524132401176) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 7822338331533634011208) (lf 1564851) (lf 1564851)) (node (lf 8657838161) (lf 1130534363923857512) (lf 8657838161) (lf 8657838161))) (node (node (lf 42333143965709) (lf 3178821) (lf 42333143965709) (lf 42333143965709)) (node (lf 1324114369164197927) (lf 9371810766343270563868) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 11953940561512800755716) (lf 698136016963354636) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 13282160193960349040712) (lf 9076861010750892507148) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 26939175837705) (lf 5756068777307456864272) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318524477583) (lf 1425454) (lf 97318524477583) (lf 97318524477583)) (node (lf 990904631520952460) (lf 1071941933398343700) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 70926084202545) (lf 747687703466000420) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 30238650327059) (lf 7084369458605781860368) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973625493) (lf 98967723868206) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167513) (lf 1153059504457252902) (lf 5839167513) (lf 5839167513)) (node (lf 9372058511608756486326) (lf 8781695115361749106744) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1543577607) (lf 3211543) (lf 1543577607) (lf 1543577607)) (node (lf 34636696838159) (lf 7084261378811794538524) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094009373) (lf 123158993305676) (lf 4094009373) (lf 4094009373)) (node (lf 1594336947366314084) (lf 1130538762373087342) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 95118293082253) (lf 3293529) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452171) (lf 95668115193886) (lf 11745452171) (lf 11745452171)) (node (lf 1892553) (lf 1044920335097200652) (lf 1892553) (lf 1892553)) (node (lf 15906726091) (lf 1152999578523009038) (lf 15906726091) (lf 15906726091))) (node (node (lf 96766755192972) (lf 7822122127965194256400) (lf 96766755192972) (lf 96766755192972)) (node (lf 62125695688749) (lf 112163071557696) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395921) (lf 1130531059885998102) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074417) (lf 8781695104366632828964) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100615985488019) (lf 109960827043856) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772698647) (lf 139649654702126) (lf 31339772698647) (lf 31339772698647)) (node (lf 778267) (lf 1130538758212337712) (lf 778267) (lf 778267)) (node (lf 140753864818872) (lf 9445831951809099235396) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 9739988966106397196292) (lf 3211559) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6510092319) (lf 131951865233436) (lf 6510092319) (lf 6510092319)) (node (lf 12953575607) (lf 698134917183275016) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 738665111048454152) (lf 7852564549) (lf 7852564549))) (node (node (lf 81604190059559036492267526) (lf 3195245) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304007577771) (lf 7527136360068471586846) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047028745) (lf 1130494775464869902) (lf 7047028745) (lf 7047028745)) (node (lf 1080994218402152652) (lf 7231952420594004721684) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 46732801122323) (lf 9371657637358869921808) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849681) (lf 123159530176596) (lf 132503030849681) (lf 132503030849681)) (node (lf 16309182611) (lf 90170356006948) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 1098969576328790054) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825410071) (lf 85772107743256) (lf 3825410071) (lf 3825410071)) (node (lf 105015642742935) (lf 7379562420672666271798) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 1153022670079524920) (lf 1663131) (lf 1663131)) (lf 9445881521099733975230)))) (node (node (node (node (lf 1138823) (lf 3227907) (lf 1138823) (lf 1138823)) (node (lf 84122707067016) (lf 117657945423896) (lf 84122707067016) (lf 84122707067016)) (node (lf 12416639129) (lf 8265096213702441074752) (lf 12416639129) (lf 12416639129)) (node (lf 8523603999) (lf 138004547862608) (lf 8523603999) (lf 8523603999))) (node (node (lf 1006739467) (lf 3309881) (lf 1006739467) (lf 1006739467)) (node (lf 99517413499013) (lf 98966515908636) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728433) (lf 1044920334828765192) (lf 141300197728433) (lf 141300197728433)) (node (lf 7986798631) (lf 9076861008551869251592) (lf 7986798631) (lf 7986798631))) (node (node (lf 1187857) (lf 3342711) (lf 1187857) (lf 1187857)) (node (lf 61026184060967) (lf 109962706092076) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 792718756500865044) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 9445561710542689075222) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136316053) (lf 9371720687753653223440) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579237) (lf 7527172396562072010796) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 137999850012710) (lf 1761367) (lf 1761367)) (node (lf 13798700558169410289718) (lf 9076861030542101807152) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10000343173) (lf 3260685) (lf 10000343173) (lf 10000343173)) (node (lf 33537050976269) (lf 105563317338136) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466539) (lf 8265096218100487585864) (lf 1466539) (lf 1466539)) (node (lf 140752589668572) (lf 1153059508886437992) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 80999653353768227677749252) (lf 3293509) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005875364007) (lf 7822338307344378200092) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 738675560435449868) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621357445551800392) (lf 8707529813608332689422) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 44533509398541) (lf 7379382255796850196496) (lf 44533509398541) (lf 44533509398541)) (node (lf 96218744414351) (lf 116560312827956) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097415308) (lf 1153059503249293332) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722695729) (lf 9445525689442251440164) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84023517438318590189256710) (lf 100065222246416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702859460773) (lf 7379562416274619760686) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510256201) (lf 1130511270421233712) (lf 6510256201) (lf 6510256201)) (node (lf 17249001705) (lf 9445831945212029468728) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 2617434119) (lf 3391773) (lf 2617434119) (lf 2617434119)) (node (lf 999903581552459926) (lf 8264852999531353325596) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058221) (lf 117661971955796) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 1153059509691744372) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093893) (lf 3490139) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 123155906297886) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761415) (lf 1071941932861472780) (lf 1761415) (lf 1761415)) (node (lf 1941613) (lf 6789149498030877360148) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 9371648630159615164432) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605713) (lf 1572928) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843385361) (lf 1107970730551590934) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347121) (lf 8707655927592038826022) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 118209782210711) (lf 112159850332176) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633258023) (lf 7896071253637961613364) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810643) (lf 1130511270958104632) (lf 1810643) (lf 1810643)) (node (lf 2056435) (lf 1153051255569743952) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9740205143287027277830) (lf 3326247) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4362313745) (lf 7084324429206577840156) (lf 4362313745) (lf 4362313745)) (node (lf 12819292335) (lf 698139315229851656) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 747672310303211528) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961448981879698046982) (lf 3285391) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130304007577765) (lf 105563719991326) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 1130511268139532302) (lf 128106595131529) (lf 128106595131529)) (node (lf 1067481769849749676) (lf 9445615752638705991700) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83417800140907063963435012) (lf 105562780467216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607889) (lf 1753174) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734814781461) (lf 1130531060825522212) (lf 46734814781461) (lf 46734814781461)) (node (lf 1675403390463279156) (lf 9445795906519405789222) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 3825410071) (lf 8264843990133075312664) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651925158) (lf 105565330604086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 138001863278660) (lf 6510321741) (lf 6510321741)) (lf 70927023743073)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 101165338624136) (lf 139648178307096) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953526425) (lf 8855401031261475225664) (lf 12953526425) (lf 12953526425)) (node (lf 1827031) (lf 138005084799056) (lf 1827031) (lf 1827031))) (node (node (lf 9597722763) (lf 3473723) (lf 9597722763) (lf 9597722763)) (node (lf 98967590576260) (lf 100066027552796) (lf 98967590576260) (lf 98967590576260)) (node (lf 1153027620231151800) (lf 1071941932593037320) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 7231790286609372577804) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898509) (lf 3416479) (lf 44531361898509) (lf 44531361898509)) (node (lf 34637770711055) (lf 1409068) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 882790749048438804) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974385) (lf 1044917583902015510) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 7527055287578597376016) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864357) (lf 7822338316140471222316) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 1130533259983028262) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 882806687403638840) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074117765) (lf 3260687) (lf 11074117765) (lf 11074117765)) (node (lf 846763051944411276) (lf 8265096191712208519192) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056363) (lf 123158724870216) (lf 2056363) (lf 2056363)) (node (lf 17181712606) (lf 1130537662727225452) (lf 17181712606) (lf 17181712606))) (node (node (lf 95117487743115) (lf 3457357) (lf 95117487743115) (lf 95117487743115)) (node (lf 126456052375686) (lf 9371900838335818137628) (lf 126456052375686) (lf 126456052375686)) (node (lf 125908377247941) (lf 792718755963994124) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257865) (lf 792711605111881742) (lf 15638257865) (lf 15638257865))) (node (node (lf 5436219409) (lf 5829873768000938803216) (lf 5436219409) (lf 5436219409)) (node (lf 131403384938639) (lf 109963377180726) (lf 131403384938639) (lf 131403384938639)) (node (lf 1958111) (lf 1130494776001740822) (lf 1958111) (lf 1958111)) (node (lf 70926084153425) (lf 8707745998485074772004) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 100615582834835) (lf 7896071233846752313360) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 8855301942174068244526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549291054145634376) (lf 1130531061630828592) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 17248985273) (lf 1107993268392165444) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1122439) (lf 3244321) (lf 1122439) (lf 1122439)) (node (lf 2080612369) (lf 94568469331996) (lf 2080612369) (lf 2080612369)) (node (lf 1564735) (lf 139652339056726) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 9445363544462503018504) (lf 1876069) (lf 1876069))) (node (node (lf 7526974222789667537028) (lf 3162467) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538393350157) (lf 95668115193886) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729796874309) (lf 1107970729880502284) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429734148749317144652) (lf 9002758786880050085908) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12013707411) (lf 6715326490739862650896) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 123158724870216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396716465226405969936) (lf 1130494776941264932) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1153054011731837104) (lf 9445561719338782097446) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7896026202252887867526) (lf 9371900831738748370960) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957927) (lf 7822338320538517733428) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 1130531062167699512) (lf 1827027) (lf 1827027)) (node (lf 115457138711704186634747998) (lf 9076870070726705397868) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 110511187370119) (lf 3506477) (lf 110511187370119) (lf 110511187370119)) (node (lf 6509764625) (lf 8855211860285916020764) (lf 6509764625) (lf 6509764625)) (node (lf 17114325167) (lf 738675560167014408) (lf 17114325167) (lf 17114325167)) (node (lf 15906676933) (lf 828737103596027912) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365063) (lf 3408241) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915460010125) (lf 8855337962174994251806) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679563) (lf 1130531059349127182) (lf 1679563) (lf 1679563)) (node (lf 69826438324271) (lf 6493992586751244533782) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 83418980840616371656237060) (lf 123154966773776) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8855301943827497320592) (lf 7084333445201925619756) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 64327135043605) (lf 1130534359360454692) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 8781478938181588418608) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759285257) (lf 7084261376612771282968) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 116560447045686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1130533261996294212) (lf 15101305045) (lf 15101305045)) (lf 17249067249))))) (node (node (node (node (node (lf 90119) (lf 17248952513) (lf 90119) (lf 90119)) (node (lf 466969) (lf 94568200896536) (lf 466969) (lf 466969)) (node (lf 1405154423445291032) (lf 109964048269376) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14832738461) (lf 1107993270875504708) (lf 14832738461) (lf 14832738461))) (node (node (lf 684626317392527492) (lf 3244337) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10625756967207314849808) (lf 7822203199355556839452) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 4362543153) (lf 1130500272620437512) (lf 4362543153) (lf 4362543153)) (node (lf 9003074085041038983332) (lf 8707745983091911983112) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11745239183) (lf 3309941) (lf 11745239183) (lf 11745239183)) (node (lf 8707655931444491223180) (lf 117658348077086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 1153059502846640142) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 747680006884605974) (lf 16175194347) (lf 16175194347))) (node (node (lf 117108525670547) (lf 6641602564839673528336) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 8855247897879028072492) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 1153059504323035172) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 1044931877553176624) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 1409392645) (lf 1409392645)) (node (lf 1302683) (lf 7379508360984463310872) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 131954281152576) (lf 1548459) (lf 1548459)) (node (lf 17114587295) (lf 1062977065811017832) (lf 17114587295) (lf 17114587295))) (node (node (lf 1155085) (lf 3473729) (lf 1155085) (lf 1155085)) (node (lf 1368103) (lf 8265006121918684200988) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 1130538755527983112) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 9445561705045130936332) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435957263) (lf 3473791) (lf 5435957263) (lf 5435957263)) (node (lf 97318524510351) (lf 116559910174766) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 1130531059751780372) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913489) (lf 9076861016248450646038) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957683957892) (lf 7822230214356251344912) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 9371909854331165917228) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650839) (lf 1107976778201088038) (lf 16577650839) (lf 16577650839)) (node (lf 16577781943) (lf 1071957873766563896) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7231862348606289805445) (lf 3293461) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1302559) (lf 139648178307096) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 116561923440716) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 1153059509154873452) (lf 876647) (lf 876647))) (node (node (lf 86321394720901) (lf 3424599) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745468587) (lf 131951865233436) (lf 11745468587) (lf 11745468587)) (node (lf 1026937276696404100) (lf 1130511268005314572) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1925227) (lf 1071934784022380558) (lf 1925227) (lf 1925227))) (node (node (lf 792713258540826760) (lf 7084252365015470014480) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1450033) (lf 1490998) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 85222218137622) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 1098968476817162276) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615582834823) (lf 7527172381168909221904) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772796967) (lf 117659421818926) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549291054011318296) (lf 1098975076504469552) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 140753999134904) (lf 9003074065242245660740) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 1237127) (lf 3309861) (lf 1237127) (lf 1237127)) (node (lf 6509813785) (lf 112160655638556) (lf 6509813785) (lf 6509813785)) (node (lf 4228243487) (lf 129752774959212) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 9445399573259522048008) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 3260777) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 100066161770526) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 738675560569667598) (lf 7047094345) (lf 7047094345)) (node (lf 132507057823949) (lf 8707655917696434176020) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1220629) (lf 8264852992934283558928) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 131955086458956) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 882795697320525860) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 1044926379995037734) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301653) (lf 131951059927056) (lf 31337759301653) (lf 31337759301653)) (node (lf 100617327796375) (lf 8855446060660679245876) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 1130537659237564472) (lf 2056403) (lf 2056403)) (lf 141304358953199)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 101715094462601) (lf 109961363914776) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 112163071557696) (lf 12416639157) (lf 12416639157)) (node (lf 6510338079) (lf 127553751547984) (lf 6510338079) (lf 6510338079))) (node (node (lf 900803498022609030) (lf 3178809) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1315106070263595045) (lf 7527082315773431414812) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 96718788228421268288241712) (lf 1130511267736879112) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047274535) (lf 1152996279988125704) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480967) (lf 3252619) (lf 10671480967) (lf 10671480967)) (node (lf 1433647) (lf 95669054717996) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 1130493676355878932) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194287) (lf 9445525681745670045718) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525703317) (lf 7822194185559232315408) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308953267) (lf 7896071249239915102252) (lf 16308953267) (lf 16308953267)) (node (lf 1098995421161226388) (lf 882796796832153638) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798732086116386390102) (lf 1107982273275887664) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4630683653) (lf 3522827) (lf 4630683653) (lf 4630683653)) (node (lf 1946329101) (lf 98966247473176) (lf 1946329101) (lf 1946329101)) (node (lf 1564843) (lf 8265060189303468556360) (lf 1564843) (lf 1564843)) (node (lf 794705) (lf 1130537662458789992) (lf 794705) (lf 794705))) (node (node (lf 42334217707533) (lf 3195205) (lf 42334217707533) (lf 42334217707533)) (node (lf 1324114368627269638) (lf 8265042150715703230492) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 11953940565910847266820) (lf 698139315498287116) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1621357445551800420) (lf 6789068429939049660430) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 44531361882121) (lf 5829855753602429288464) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403519221927) (lf 100067638165556) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062962225558880396) (lf 1130537656821645332) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856716849) (lf 8707610890496253411364) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830836371475) (lf 7527091316375616405520) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025317) (lf 7084369475098456277038) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510272585) (lf 828759098861748272) (lf 6510272585) (lf 6510272585)) (node (lf 17249001717) (lf 9076861034940148318264) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2617319431) (lf 3277079) (lf 2617319431) (lf 2617319431)) (node (lf 105014031999119) (lf 7379409283991684235292) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559221) (lf 131955086458956) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 1153052356893474926) (lf 1892581) (lf 1892581))) (node (node (lf 112710479126669) (lf 3342681) (lf 112710479126669) (lf 112710479126669)) (node (lf 15772016811) (lf 100066161770526) (lf 15772016811) (lf 15772016811)) (node (lf 1646727) (lf 1130531059214909452) (lf 1646727) (lf 1646727)) (node (lf 15906726059) (lf 9076861011850404134926) (lf 15906726059) (lf 15906726059))) (node (node (lf 96766755192968) (lf 8264843985735028801552) (lf 96766755192968) (lf 96766755192968)) (node (lf 35737416622097) (lf 116561118134336) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843418129) (lf 1062934734277804054) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363505) (lf 9076861023945032040484) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 118208171532435) (lf 7822338300747308433424) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508519) (lf 7822239241346715402292) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007691) (lf 1153018272033013808) (lf 1007691) (lf 1007691)) (node (lf 2056315) (lf 1153049056546455632) (lf 2056315) (lf 2056315)))) (node (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1946361873) (lf 1277980) (lf 1946361873) (lf 1946361873)) (node (lf 12953575599) (lf 1130480481410842632) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 8707601867903835865096) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961376916589078724614) (lf 3244397) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 95119232770189) (lf 7822284265248361283614) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012101) (lf 792718756098211854) (lf 15638012101) (lf 15638012101)) (node (lf 1080994218402152620) (lf 9445561709443177447444) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 46731190542357) (lf 94567664025616) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766673) (lf 1736788) (lf 106114751766673) (lf 106114751766673)) (node (lf 1089988771796639890) (lf 90168208523300) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9224480056519836713138) (lf 1153012772662542374) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 204823) (lf 7084252369413516525592) (lf 204823) (lf 204823)) (node (lf 135802505322663) (lf 7527136373262611120182) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956932425629850) (lf 1153022668267544632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099197104318)))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 1204359) (lf 1204359)) (node (lf 101165338640532) (lf 123155503644696) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288703129) (lf 8855392024062220468288) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321431) (lf 130852286480464) (lf 15101321431) (lf 15101321431))) (node (node (lf 2885804043) (lf 3359035) (lf 2885804043) (lf 2885804043)) (node (lf 125906229502117) (lf 7379517370382741323804) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695665) (lf 1130531058946473992) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040927463) (lf 9445795890026731372552) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (node (lf 61027123601455) (lf 112161729380396) (lf 61027123601455) (lf 61027123601455)) (node (lf 51132727140365) (lf 1130500273425743892) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 882787995705966614) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339626117) (lf 6715398548333900709904) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140480991253) (lf 8855337969871575646252) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151127) (lf 1044926383417786406) (lf 5839151127) (lf 5839151127)) (node (lf 13798732086115580952630) (lf 9445804919216218685488) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 11074084997) (lf 3326221) (lf 11074084997) (lf 11074084997)) (node (lf 85837127663780156267462668) (lf 7822320290746845429784) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 8855392028460266979400) (lf 1466523) (lf 1466523)) (node (lf 15101313244) (lf 1071986464089030764) (lf 15101313244) (lf 15101313244))) (node (node (lf 81000833945388945089052676) (lf 3342661) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100067236438150) (lf 112160655638556) (lf 100067236438150) (lf 100067236438150)) (node (lf 112713432342661) (lf 1130493675819008012) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621357445551784008) (lf 9002677718788222386190) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 3288473609) (lf 7822104113566684741648) (lf 3288473609) (lf 3288473609)) (node (lf 131403384971431) (lf 123157382692916) (lf 131403384971431) (lf 131403384971431)) (node (lf 1958091) (lf 738675561106538518) (lf 1958091) (lf 1958091)) (node (lf 70926084186193) (lf 828752496758816804) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 84023517546404981246148614) (lf 7379562399781945344016) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 7527136368864564609070) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510256153) (lf 96767425773616) (lf 6510256153) (lf 6510256153)) (node (lf 17249001657) (lf 1044942872669454404) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 9597689991) (lf 3473693) (lf 9597689991) (lf 9597689991)) (node (lf 999903581552459918) (lf 8855148809891132719132) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058205) (lf 131955623329876) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 1153059509825962102) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835717) (lf 3539291) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 131951999451166) (lf 24741897609229) (lf 24741897609229)) (node (lf 126458200129670) (lf 1130534357749841932) (lf 126458200129670) (lf 126458200129670)) (node (lf 59930564993069) (lf 7231871355800711905300) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 5570207763) (lf 86871082516496) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446957) (lf 112163608428616) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192721) (lf 1130538756467507222) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419314353) (lf 9445525690541763067942) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 6715326495144419672198) (lf 9371864802941729341456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 8855301945472603127860) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810635) (lf 101165472284728) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 1153052355081388112) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9740205143287027277828) (lf 3375405) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 6509797393) (lf 7527046286976412385308) (lf 6509797393) (lf 6509797393)) (node (lf 12819292319) (lf 1130484879457419272) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 9445480638052814864392) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365067) (lf 3309935) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915728511117) (lf 9371810767442782191646) (lf 103915728511117) (lf 103915728511117)) (node (lf 127556839309448) (lf 85221681266702) (lf 127556839309448) (lf 127556839309448)) (node (lf 1080994217999302828) (lf 1044916484390387732) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 83418980732527781374738436) (lf 109960827043856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864788446912544912) (lf 1835104) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7852433477) (lf 1062939682415673380) (lf 7852433477) (lf 7852433477)) (node (lf 1675403390463148084) (lf 828759093828583472) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 1677893641) (lf 85772107743256) (lf 1677893641) (lf 1677893641)) (node (lf 9076653869361651925142) (lf 7896107283534492270646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 1044942876092203076) (lf 6510321693) (lf 6510321693)) (lf 70927023743041)))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 1269787) (lf 6641602569237720039448) (lf 1269787) (lf 1269787)) (node (lf 864792845495992472) (lf 117660629778496) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 17114587351) (lf 135250333057104) (lf 17114587351) (lf 17114587351))) (node (node (lf 11476770955) (lf 3506491) (lf 11476770955) (lf 11476770955)) (node (lf 125356406571173) (lf 9371765730346996776988) (lf 125356406571173) (lf 125356406571173)) (node (lf 1153027620231151792) (lf 1130534357481406472) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577847527) (lf 738667310071709708) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140973577) (lf 3359103) (lf 1140973577) (lf 1140973577)) (node (lf 61026049777679) (lf 100067235512366) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939107644646129676) (lf 1130511268542185492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856946281) (lf 1062931982679932950) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6641530511650192507012) (lf 7822203192758487072784) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864341) (lf 8855355984270085161004) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650899) (lf 1071947981182058534) (lf 16577650899) (lf 16577650899)) (node (lf 17114783975) (lf 8707746009480191049784) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13221601413) (lf 3424531) (lf 13221601413) (lf 13221601413)) (node (lf 990878240020267148) (lf 116558433779736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056347) (lf 131954818023496) (lf 2056347) (lf 2056347)) (node (lf 17181712604) (lf 1108015258624950299) (lf 17181712604) (lf 17181712604))) (node (node (lf 112709673787531) (lf 3490125) (lf 112709673787531) (lf 112709673787531)) (node (lf 1035927981531652230) (lf 8855401011470265925660) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111747289221) (lf 1130500272888872972) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175145189) (lf 828740402130911246) (lf 16175145189) (lf 16175145189))) (node (node (lf 79724190736521) (lf 85771570872336) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010555477762724118670) (lf 112162400469046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1826959) (lf 792718756635082774) (lf 1826959) (lf 1826959)) (node (lf 70926084153393) (lf 9445615761434799013924) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 118207768879251) (lf 8265006115321614434320) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 105564793733166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792315561036808216) (lf 1062946279485440048) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16443580601) (lf 1153029265336959044) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10134610055) (lf 3178789) (lf 10134610055) (lf 10134610055)) (node (lf 4362330141) (lf 95667980976156) (lf 4362330141) (lf 4362330141)) (node (lf 4362592303) (lf 131956428636256) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 7231763262812585050120) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046280383705464964) (lf 3195235) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926672416781) (lf 8264952079822667284510) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 1130538755796418572) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429734148749317144620) (lf 6789194534027151147028) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14161191059) (lf 7084261372214724771856) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 131954818023496) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716473473078722576) (lf 792723704772952100) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1153054011731804336) (lf 882796791798988838) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7896026205551489900678) (lf 8855401004873196158992) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091735) (lf 112162266251316) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827019) (lf 1062950677531951160) (lf 1827019) (lf 1827019)) (node (lf 115457138711704186634747966) (lf 9076897092324469669996) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 84122371432581) (lf 3359023) (lf 84122371432581) (lf 84122371432581)) (node (lf 6510092313) (lf 94568469331996) (lf 6510092313) (lf 6510092313)) (node (lf 17114325151) (lf 1130493675550572552) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 8707691939896383438856) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387271) (lf 3482023) (lf 96216999387271) (lf 96216999387271)) (node (lf 130303739076749) (lf 109961766567966) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 1062934733740933134) (lf 15772262603) (lf 15772262603)) (node (lf 13503584177088541573222) (lf 738672807629848598) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 86321931657363) (lf 131951059927056) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080969475564880016) (lf 7379481350381815316524) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 134704470319301) (lf 1098968479434702884) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662517) (lf 9445561724836340236336) (lf 16443662517) (lf 16443662517))) (node (node (lf 1677893641) (lf 7379409281792660979736) (lf 1677893641) (lf 1677893641)) (node (lf 1515577) (lf 117659958689846) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 1071964473856475204) (lf 15101305037) (lf 15101305037)) (lf 17249067233))))))
set_option maxRecDepth 524288 in
private def p33522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a435484f109ae45ac8b6c1cb226d45ae6b69166a2d3158c2d451678c3a00e42d4808b0bca15ac2b181070036130c16680bf014945963b386810cb5458e2bc84aea2c313b4485884b0d1a166c3ca86450d6623a446c882b03e6457e02681b7000a01ca8aec3d92281456e011801f1d3d4566474807322af2364415515580b202328a9c6a507f7017426b43f987f210b41fd5151806604fc880514f80a209240da514d80a20254006514b879e0ac485e86b4a29321bc8a3c90f10754516009800f03ad450e15790cb00e545063478055056144fe0aa81e7079a0ac40db913d90e20f0e47a884e877f0f0c21283bea27717f489cc6170c6d44de034901aa26b071431085a88c77186431d51338c9a1e3c46f891b121940a6311870d0fd511f623e9028a2632ddc3fc8b7a83bf00cc043801501bd076e0ef801703b5067e0ad819ea25f201431e512d8bfa18da37bc01901863ffa379c6f70ca21bca43dc8ff10f544ae3d78f4a9d5f081c75751298d0a0a92893c5810bdd4496365871aa247027406d51218852108c30d8256a23f042c00d511d88ee11ec15f511b88ea0fca88cc15b03b1445e32786510e354456404863ca22719f429486f6a223189412b492786461f44493510f844e424c12a50fd914623aa43cd0fd10f1443633e900ca2171d3c3e6510980520b8c148510782b60692882c09d0225440e30e85eea203027406f50ff813a006a87ec91d1245401611390050bdd43ee35382bea11317f42ff84c88c7f0a0413e8a3484ab189412a426fa11209ba31ec63f0ba618f287cc601213943de49590f5884222ac450488d922e2232879c681099218142c38fe484df09bc4fa825d140509be131826f14a943c687890f3050209ac4fe50f3a1e2280c1348a32a1e3098c13e827b15e143be182830d05920372815c47b205543b61128242835306a4140827d04ee27ba875c61b0c6d43a6874827b04d209d44f550e9a1d227bc12e89fca1d3098c1378a4ca1cf14a437650e5813a0372871c22b044a0372870c5650edd437e48d8902a1bb0b2400d50db879e0ac286cc3131331435e2378498a1ab010c2c650d38666050c1bf50d190ca241647a8904a19f1a8c32d50cd8562432e4548822a1931a8c02d82baa18f01c4430c861218b246c41250c391ca221e4878886a1831ac485fc2af217b22a447048c391b2230a85dc919110542e648c8822a16f24fc1308956a16b379c1cd8d2ea16700e4263476b8cb61f543b585eea16325dc532827716b942be02184c6a15b246440650ab88be123a74ec02900623a72854c5db0bda14b2853c3cf1679293e5508a4f04ca27c2852c22f127d428e0958139026e3a82850c24912ad1da63ea8768a13f198c26e84ac947b07ec2bc8a3ca13b186431b47698ed217ba84dc39b0cca00b414950998cc613843595097880e42564358919111d424e0ad81a081cb189c23f87ee81c3038400880e49ff711dc7fd509188e61f4c3cc88010fd9423e1138254a11b11cc3f7508b84fa09dc4fb508984fa09dc13589ea98bf309462f87f718c106a60d489f504ea28ca0d4c26f04f62a9a0d1c1a3002606a2843c00b000a145405b44a3806e1a0c250c3af0545024625184230941023e048800f011d421602c808ea107010c2614813801a204c408503d800240f2840c677098141fe33c86c4a0fb1ca434586b4a0f7199414850798d520aea423c3e10579206e40d8846a0ef15fc2c185eea0eb1a7415d48198d161c9435a480f911e224c40788191216239c839c7950c8a1aca838c6030a6141be3c287c8a0db1a6c26b506b870e0fd2834c0430b0e06921dac681008a0bc41da82a4a0cf41244485065873e3d1a82dc8191196170a004c0090002416c2035039844a40e2831c15b03b941860e58a0e8fe31f4c3f8505f91ea224a82ec0450035416e0bd90511121416633e85250981415e33e85250991415630185eea0a7413c35950519236210a478c91911e1341640d89069a07341468185eea09f4124471504d8d0a0114262504b91b222d2824c91b10c1411e2ca85c2a08b15e451b486982ba110240ec81d10d1410e11580a4a0830cac1928440a07f403c257503d8b864044257503b91ea232a81cc5ef0856091281bc01903c140d60b081d6a067056c0eb4fe78c023f9a818c111068540be22c8240833306640c3801aa05b060c0c9801a84831814120502b8c4a089c0888256a02b089480a50298fa6188c38c87eea04f1aa415f502588a6127a811c451093920ce4878832a04322cc80fc8f5108923be48788eea03b246c457501b8d520af280cc0010cd21b84256901791de243c458481f903e231a80ac60708a6090a809c8b511b2219a808c8af123623227f4c6071fd1403e457891b11c5403636586ee91f723ec3a2491f858e0d0247dc91f124223ea805c19d097e164a7f6c4171fd9402606a824290ab247442a5007888e2e62802c16304a9400e1c382c708aa1102800c457031a3f927ffc243047e115c0d24ffd832a08727fdc227038609527fcc681098d3fde42f88a9923221aa410c92b091e208445448dd901e237432649278fc6249c440c8ff110121fe490887e9feb056c00d4ff3844e095a7f8c5630b193fbe490891e9fdb113c24c4feb8c9a238448c88dc9fd3089406c8fe788b2090a120c225031e09027f2c2250481) (ReplayFast.packedGroup 6 0x16a42bc8563146d2b8e77f8f3709ae18746b68217006a022c1218f2d23e2469c8db81431d72094c1248ae284870aec89b84750f520fdc2d48425070e0e342ea8563034e006c05d8242a37f1a5403b87630f2a46fc43a51f18f520fe28f7c20b0119164e00e803922e23cea2c7c58f0baa164a8f6c579005e170c46488cd123623644578913095e19143ca51eb803a00e401a8f3b1da219b41cf857d095e34143bc51e982aa15e40db85c310a2228c46751e7806a02328f2ced11e6e3d1c1df839f144d478e0fd8ed0a3c300ac0aa8579045e05da0fcc03503f23b428efc605047d46de79b8f31090e2cf48db8b4aa3bb441475c50bba17621aa8dbc46d07e6109424c516f805e15e40aa84af036e22b4823c91910951e5e7a08d711ada1e5c823865d0d3645bc1048f370f7e3d1c0ff866d236e3b4479d8e9f008613bc263811709ae16142c08eb90c3a14e42f751b78cce19b47a191251e7545be34d90470cba46dc3df8f470cce19b47a18f3b09de449474f812d22de3cc28dbcf3723a21a6c8238641023e04dc75c8f31236e46d4796807310562364439807705623d248d387b109ae3d1c277866d1e7547361e682b0a1b700fc86d51a989fa150a8b7c7530d89411e82391b723523cdc3df8f47040a47440398825105a246c45188af119e45ba8dbc04f0096473479651a9a3a20824039882b11b221cc8db8f4900ee46a479651b7905a228c4678825123622bc8e887b11e8e45be8b79171236d47468e8915aa34f0f3c1e691a71e91476e8bd8072a3b31b2437051d78762068a12ac255220947567688155036d474e01d8ff4a3a31a6c6b88d6d003a00940108f3b1da219dc27784c5098e149c29184d70b02440a8e7c677007e13bc26284c70a4e006c2b385eea39b3ae48dac32d20e946a68239075065a047c75c51258ce600fc27790db8a521312823c1371e611e5e7a090470f2d0c9e31885c485db0c9c17680a305a1411e322864121b63d0c8238f49236a3cb402791cd1e6e1f043df8f4b1e8e1a6c8d4866d105a20ac79d88a311b213bc48a887309ae0abc2ca830f0f1e1f643ed8f450e8e44928e6c04f079e0ac44358919104646e61048074a36b411c32e91b523723cda8dac69d00d60ffc10480751056236444a91b50d86135c50782bd2397072c10d51b58d3a197415e86c5078a13bc2048f3b236a1eec3368f46a39314842f750478cba1a643dc87b11e6e3d1c104866d00ea3cec41688a3119e13bc82351c78f32196a86dc6450c82199c3348f471e761ec43df8f491e6e082403a882d1056228c46c891510e613bc8e38f2d009e436a8e3c69d09ae16548e2c795078a0af28e1c3e907de11028e0c4ef0d8946e63df8f470d3a0af442384151dfe07cc8dc8f3b09de135c8d1861d22d228da8dcc1f3009a46e28dfc8a31229193648d88df0c9946f6012857722e21dcc682cd05116924063b98795120246ee48c890aa37300948b890c500dd46de33b8f3aa15f006407147979e821e5c33990af1e6e1efc7a391b71e5a013c8d48825105a246c45188af119e08148b751b78f723d2434d88471dfe0af40f9859b082a28542658a0ea15f19cc1048075104a20b4415891b1146236445788cf10e642bc796804f22de3d1c3d880771e9145be34d904709de3cec012916ea08f135c8d19046a15f1a6c85782bca34715c48d150af841201d441588d9112a209448d88af0d3619cc1e28409215e1b142778f3b004a46d425785770f763d1a8dac48b1e9546ce18a831323633d142a08eb8a35f013c03bc69521b501d603a800100ed46b61f182bca0c7083483151a1890e1022857c7510ea63d2c2448f308f2f3d043cb8f2d009e468479b91a9104a246c48187b90f7e3d247a387630ee615c42bb857b1e7642bc76851ab862a3cc28d4c69b1ae235b403a807103e607fc00e802522b63bfc7688f3b09de19dc26384c509ae158c2c285230b4a17ba8d0c04f0d36082403a88251056246c46c88af120621cc44a91a9079a0f3c77f8f490b4e46828d4c2b1080e192434a8f490f623d1c1cf87731da215c42bb8f3b215f13bc33b90aea34f169c77f47978d361e5c79b88471dfe0af402681f3078a0f8c03a8f49105a166c45188cf122a17143c987c1082a104c7a587f914191e5e7a18797226d468e2bb857b1e7642bc7685061859e11023cbc2090d360f143cb8eff07ce0fb48d18f3b09de418426b51a58a82053a8d1c209004a468c03b90c5a18a22ba8d1c2091ae235b401284af095a15e403b85710a363b444158e9f02b6236401d88950036101c04f8393088208e611c81a68f2f0f14104804d00ea2094416882b1046246c45188d9123222bc4678895109610248d18f490b36171413681b88f271e5c3248792a3471a6c3d491a18f62135c7a384ef1e76467e0129170a33b092475c519b8d3a211a8ccc73909120d82866c1f1079a433403a519786260aba8cac4151429464e1979074a323464402e8e6ca323047c0318eb8a31f11fc313908ea31b23a4359518ba12e45028c4c68f079a450485e917ca30f0bdc1758440a30b0ec40d251838bbe14aa8c0c6590e3545fe17d80df0a0e14a479d8025095945f632f86b2a2f70084768815b22b6007408f90ff1d7145e617b91778472448a8bac315055d45ce347864ca2e319b48b7c577095d42ce27890b2a2d7)) (q (ReplayFast.packedGroup 6 0x3d1c33b8f3b0aee3cdc1218f2d0d36164c26c84ff00ba135c8d385950b4e1ed477f87731e951e4e1218f2d12063d2434a8f371e821a6c2c984d909fe017426b91a70b2a1e4c3dd8f470ec61e5448888f510e20ac415680531d7215047a283151e621d5c362479384863cb44818f490d2a3cdc7a0869b0b26136427f805d09ae469c7a58a2b1da200d4516879305620ab402a80531dfe3ae4105854101123d140a191aa945b081c79b4a2b9e96090c79689031e921a542c984d91e821a6c27f805d09ae187479b91a70b2a35c41008a291dfe1e4c15880531d7215047a287eb0fb62d240e58a1c8f27240c7a48f3704863cb47a0869b0b26136427f805d09ae469c2ca887510d6228c48c8915111e1e4c20487db09123d149088f309453015489f490b8c061632481c59309b23d043d88f4723463cdc34d84ff00ba135c2d38eff03ea090c79680550f6a3d2c8d385950ee61a4c7a285411d724844798831309120aac84a840891e73d1c79b8ed1077e163c1cf8bce8ee707d402a82b110ea228c46786310b811c0e18a91b089ff090c7968f370b2613647a08e6d009e1dcc00780671dfe0f3427f8f490d2a166c2718703227e3cec7a38ed10cee161c26344ff8ee6003c7368f410d36164c26c8d711ada138c79d8677098e131430188f30b3e168c3cd85ef09fe196a479c773001e3d04736859309c63cec33b84d9098e131430187b11e8e1ed47a58f3700ce3bfc0f882431e5a0f346b88d6d09fa23cc29e86350bde160476883bf04320e7c51685af145523ce0278f450d260ac44358919111e122c20447739cda090c7968f371e821a6c2c984d91ae235b426b82090b2a469c30e87731e8e1c0c7a485a70b3e1ea42718f3b0cee212476883bf04320e7c51248498086131c2628585241d1dce79b82431e5a3d0434d859309b2135c8d385951cda4744104804f0f7619d43d88f4b1e92138c03b8f3b10ea21ac4518919119e2454411888f0f2601b420487db0ff23d142e085410ae23ae42638117007e3a7a381c04f237d090e79b8f410d36164c26c8d6d00d2135c2ca877305760af41e287a91e921c0c7a3876304863b441df8201073e212401c916b011921267688f471e7615dc2c7920d145224240e588a31dfe21248db424380d2135c30e8035011a022c10582428e070c3c7a0869b0b2613643dd86751e961b1438e870f1e8a1a443ed87930e06244447a88f28ee73d0434d859309b201a426b85951e6e39b410491d109c63cec33b90591e8e468c90a8f490ec6242c8c985410a6e3cc475c804b024201b4412882d1046246c45189191206245441c90d501e20c3c15f83c50f2a19043b950d58b2613647a0869b00d2135c30e8d711ada024c04a91ce92173cdc7369059242a485c7a48f450d223d1c3b18f410b26138c79d867700d2082434d84d909ae16543ca89151146214448585630b42131c77f8043009a4752485cf491e8a1a447a0869b0b26136403484d70b2a3d1c3b187951216246444784e31e7619dc30e90d51e8201a410491b523423cc290acf410b2601a426c869b237b135c8ccc7a9226d41667a0859309c63cec33b806923a23cdc10484d90d36135c30e8d711ada1eec3d88f4b1e9248548c985410a6e3cc475c804b024246f403683c507a220ac15f8eff11b20c3c38985a11112433c2f791990efa41647a152159e821ec47a487bb1e96164c2718f3b0cee3d1490a9217878a44da8e7d1cf1d3d48563ed86911e8201a434d859309b2135c2ca8793122223d447990750d8a0c3c38e8702a427122420451bd9e8201a48e88209232615047988eb9091204848de50d58a86175c27e84c521aa4202486c6910d921e54326890ca37b01b48de8408a4231d34362483b90de243c41d91fe91db246c476520f89fa17ba906c66d0afa1de284bc3cf212e01da905c0f12413246441c520785be19a428d91d8a40b42ec1af52038e0221d445188f8a403045408d808900663a7a8ffc24901e547f616f851b017147ee00581b2a3f3041c04748979242225c21051bda37a224a8fac84f237b23d441445939e82164c024806900ce01740318f2d1dfe39b475c91bd0f721efc7a48f4703e60f6434a859b0ec61e54488891511ea228c438882910a20acc0db81b9000a03a403751bd80d23cb40318eb900ba39b40338eff00923cdc0f883cd237a0aac43589191046047c03a51bd80ce01740348f2d1cda3cdc02480631d723bfc0f891f50d2a3d243d891f91e8e0f348f98f310d263d143a686490c821a6c18791bd0f46133c59e51bd80ba39b40078d711ada1c6c3288503099e14f48de8f3b098a131c3019126a3f33d1c7368eff1e6e07c4768821923ef0efc1cf8a0aa3eb047c86651f382420c4c03a91e5a1960aaa8dbc15503d215e4017817aa04307fc2bd85c2986b04dc03a4ae38ce61b2c3a386f0920f06340714797a04247822c9c7971cda3d0434d84f309ae187457187c10f721efc7a48f470ec630d4107808d007200d42c98f3b1da222d42bc866d11b2241c3b94c359e963bfc2d485d50ac618d461a808d007200d479d8ed10af207a451b4c3584223b442bd863118692b8e2798f3715c6023401a8ed1040228e2571c69b09e6135c5718f37039644dc79691a716792b8e79b869b09e6135c30e8eff15c6023401c80351e763b440f391e50f62) (ReplayFast.packedGroup 6 0x3cc477f804d0f563d243288f2d0d1e43341e691b32312045443a886b1e86228c48c88eb1046223c35a807308121c748ad889589060bec1c047ab8b36457a328c0690d5239b477f804d1e6e0824328807300ea1cc68ad811506023cc47368d6d023e3ae41969105223a0952328c2430d5601a435484d709ee39b479b820906023cc46b88d6d105a20ac45188d911d6225410d87e70c821a2c35b8f450e3a0cbc29e853721f60f143d584070e360e4c32886cb1e861cc47a587af1e8e0e7c7688043224e068c0d284c90c0e057c2f747e7905a228c475912a8f57090c3d587e70e223d2c86787310cfa3d0a893c585224d44ae12186b322fa19847a18f4722ca1b2c7a28819225545ee039807522f6047c02f8eb8a2bf0f440f885931146457a2c9c68d0b2546ce34791cc85db1b3c17640e9a322091c07491dca3630cbc89951ad822e01c2899c06507e243ea180ce6d040a0c0261ac68f056221d4451859391d6245483943019cda0c0461a824309da1654899859321ff090c276913721fa0f1487f8eff114607cc8afc82d10a2457a87fc91511d6090c1e283e31e921a348394c359cda0c042ca824309da3cdc1048c351dfe169c7a491ad226e3cb48d390fea35b090c2ca8f37186a3bfc2d38f490d1a082427683c521cd43fe34690e7901e468261ac24309da013461a90e71e5930d6104824309da44dc61a83c5041220ac46c889523411c0e0268a3d23ea28b2180c2431cda13b4180913321fe3bfc87e8f2d0d1e1c0c43a886b114624644758823147a3b44106815b232b42643598f3b0cc23d1c1d89068a1ff44cc12184ed03e642e42c9cf2d0e06164c435470384861a3c15790d50e0542e689b83e31e92166c8ca4a3d804228f2832c7bd1e950c061218e6d09da1aac79b820921fe13dc180804320ca3bfc033815b2172013c0258f2d1d721aa415d810d003542e60ad8067048642e47a4868d235a3cb41e7914b23e61ca48d851ad80861aa415d801b061e024c0868c351d72208c090920aa173019c4698f2d217245868ed8074a173090c416882b11462364475887320fa43548d850658412090c276804d235a3cb489b9065078a3d2461a90b922c146b6026824309da439e3478137219941963528243226e01a415d83c5061e30d4416882b1046228c46c891911d6225441c907d20ca10247a28641067a1c3c38986b71d721cd41ad80f11e86025433e90e71d3d4196121907d0d663d14330871322ca3d1a180c2430d5643fc27b8e6d1e6e08242768ed120ca019c180804f00963cb475c91370d520aec19e83c523573d148d1d07d22d7239c47a889323410c060338021048635c46b68073105a20ac41188a311b224644758873107241f47a286a10a823ae409090d51e5a44dc15d88d307da0f9c187870f066e3d2407884410d1a02548be8e9f1e860c0488950659cda3b4401082430d5643fc27b8f37041213b477f8219009a2854039859b105a20ac7a488a311b223ac439889520fa45ac7a285411d7204848328f2d0d1e4332832c6a5226e0aec1e28713080e459483250ff9cda3cdc104824309da2d6c8d58eff00ce43fc26b8ed10d520084796804f234546ae12184ed0b3601347a486a509ae01a40318f2d1d721a3c09090cca1ff39b412184ed068e056c09b8977029e054402f803b21fd468e1218073105a20ac45188d911d621cc83e916b1e8a464e35084d6a2d7090c03480631e5a435475c48d387e244da463c5d1118e245c4695133809e01347968eff21fb0f8489b50d58d1e465a82cc03b0035028605085ee9e83198c34587290d612f3e35391ac947b07dc0394a2ba17220e2486c6cb0dd9240641690fd0d61212687e882c8b2724644118c3488271cd435842439e82164c26c82430f821efc7a5890d1dfe019c2098e6d143a083c768808d00723cec2c7863d0c6228f2209c2431e821ee42c984d90d36243477f80670f82138c79d86770d8a135c2ca87bf1e8e3d243b184130d2a3d2c4248f310e9a1d4c7a28f430d921f6c333913290933d041218d6d1ae2164c26c869b121a3bfc03384e31e76135c2d0861d0cee212476881ff23a2104c02785950f7e3d1c3dc8f490ec61a543e08f4b120201b4416882b1146236448a88730f1e465c3ed91b0921b090c7a087bf1e8e1ee47a4876308261a542c984d900aa166c1ec8795122a228c4288a2d1da22434736805d143924365158f3104863d043dc8f4908260f643df8f470ec6166c34d859309b2138c79d86770d8a1d343a98f451e86199c4864a2d82aa07a40db4a2b882601541218f410f723d2434a83d90f7e3d1c3b1859b0f2a244447a887123660aca50ec21123cd240e865806c92033d0433b859309b235c46b68121025a3ae474f8539007e17bc3c9c52709891dce29f85ee89ff019c2d384d688273cb41218f410d36164c26c87bf1e8e01a415e83e309ae18744238eff082639b420a85a9011a158c01c80351e763b442bb81e91425104e1218f410d3601a415e83e30b26136426b861d108e3bfc15d87c1082a104c2d48f4b08fa07cc2ea8a1d141a18d43fc8a1684873d042c984d90d3613fc02e84d71e6e090c79691a70ee61a547a487a9168d1dce7a087930cea3d1c33b8f3b0aee197479b82431e5a1a6c2c984d909fe017426b91a70b2a1dcc7a4876312011dce7a087930cea))) (q (q (ReplayFast.packedGroup 6 0x3a487f8f4900b6090c3c78f4b0f7a3d1c33087630d5a1e5439483c520ca3d123c7c0e900b6090c39f878f0d5a3d1432286a32389444e1c981a4a1ff016c5e750bf9dfe03a46b681431d72094485cc24913f141de4518874a0cb1a8c15e4e6d82260ddc882837f01461d541854c35a0fa0c5485f48df845e02da193c7bd064e3d2a44ac4fd0a61224e0a18eb890870c5439490c08f1f1c943ed86ad0c8a1e3a415cf371da247dc7a348198d96196a408c02f2132403c39847e780b602323d5c0770f2342f43594769a23a094237bd04711c112ce30e85a887bb025474f430187c61a9c15c42ed857a0aec1ee9040836b181c37b40e99cda090c27680a59cda1e44796804f04861e44796868f014a39b43f38ed101d23bfc2d085a5036a3cec3b488e911b220ac102917a836b090c10284b281d339b417687911e5a090c34783011e6207cc2598f3b01d21acc35a917d0cc21c747a18f472226456c3d5807281d3090c73680a50f223cb434781f30b2a2384474891911b2212c435882b055e01cc03a830f000a456c08a80e903691f9e73680a505da1e4479682430d1e16540ff8a3d105a228c46788eb122a40842e286b30d6a3d1c32287e71dfe169c7a4878f0fea41923f3ce6d014a0bb43c88f2d048628f441688a30b2a233c8108f470f5720ac46c887322ba1ecc7a4479185da02942ca90ff1cd91cc6331916285db02942ca83011e6239b41218f3704120bb4024804f009a012c7968eff1d721aa42d3832d1e920afc1e281d50b26228c4168075022a04ac8828e9e85db3cdc73682090486029417687310b42169c2d28f490d1a12cc79d876911d22364415917a8ed3010c1218d711ada1acc8be865d0cc23d0c7a385870992415c8e447319e6e090c0528e6d1dfe1eac7a4873109a201a479691a70f522cf2398c0a504863cdc7368eff0f563d24352820906023cc439887690d161a3c7a28f2d065e1ea415f4769848612cc8958f3a8e63090c7368eff0f563d24352820911c223a448c88d910d620ac8d9807300ea1cc479642ed9e6e39b412180a50b2a3b4451e882d1056228c46c887305da169c7a480770b261b3e90b8f2c8ca3202c7a542ed814a16547368f370412090c7688a3d10462464425882b11b221cc1808f311dfe1eac8d9870302aa3d2479683c5036a01a487d832d233902967368243014a19443678f490d1a0bb4106815b00ce43f48318f2d078a013c1588875114623ac8ca42ed8ca2029473690fd1e5a013c1808f31048639b476881ff0d9e3d2434684b31e7628f441688a311d61acc8be8f430d6a1c743308f4722263a7c41588d910e6029432890fd1e5a0abc18782b1078a209448d88431022019c0108d711ada1da40ee81db02a605840b18625001a025475c8539049e17bc2c182ec8ed33a7c7368ed100420c047988d711ada08bc3b4841d06fd1da60338149020a14fc29c81e10026054c0b181770bde15c482b46cf8ca202941f286cf1da2019c83146cf814a194473682430d4a019c3d988471e8e3cb4330868f009e1acc4248a3c8ca339b41218eff009a194479686cf1e92166c1ec8c348d9f3bfc73681f3014a194479686cf00ea46441218eff0d4a02943288f2d0d1e39b402681f309663cec3678073003a456c03a912b11c224644359141078a1ecc7a38661055e0c3c471891b115e237c352811506023cc473682431ada047c75c854104aa441404e8f4508fe45fc3d68f430ec21b248b946cf84861a3c416882b1146236447588730d6645743308f490f663d1a328ce6d03e642e4052ce6d04863cdc104865100ce0294796868f009e1da47a486a50d9d1da6736804f04861a3c10483011e6201dc1e7914b10ea21ac38e88a3123223ac411888f22fa01cc03a84091e86456c08a88948d9f090c25987e71e7512ce01291592131029632880671cda3cdc104824306023cc43558d711ada1aa426b84f722be3d2434680a500963ae4196853f0a720afc1f683e709663b440ad8043224e006c176809d11d23a7c366c8d9025620ac03a44b38ca21aa403383011e6239b4052804b1d720cb415f83e707da0f1429c853f0486457c7a4868d0d56135c27b8f37041235c46b6800905da239c47488f511b2224c415840700ea0e7c0958f471d3e1a043b4803f0a4e1322176c2431ae235b4359917d0d6a19847a1871d1e8e0bb43b484410a4a0be437940099ae235b42b88009073e41dc7a340a58ca239b479b820922f6090c8af8f490d1a1aac32880670d52135c27b8e6d06023cc46b88d6d104a20b448d88a3106223ac359917d0d6a19743308f430e3a3d1c8898e9f025612cc8ad815b0086161c00d90570992024c282850701721da4169853f0dde1b3c05244b39cda0c0479882431e6e082432880670d52135c35584f722be20b44518f490d1a245447586b30c8a45f47a186b50e3a1e443308f471e8a20647a591131d3e04ac32e88cf1ae235b4768821d045e12cc4988067029214fc29c81050ed2076400990568967444c25986cd23be1bcc1b7892c8f230cbc36582bf0e360f143ec87908ed31da42f781630add444e17d91128d9b15c42c1857f0966171c37686290d9a202c31185eea2bf090c355865100ce1aa426b84f71cda3cdc10483011e6244cc8d8832d1e8a3ae4345804b0fcf1f9c8b046519cda3cdc10482430602) (ReplayFast.packedGroup 6 0x109c18641b98bae150a058c0930d5203a402d80f50162136426b85951dfe090c2708f3b00720c9c1598eb9049206e442788f5107a016c15d808b061e045407943d380721a0485984c50b0615fc90742b381d203d4058824309c23cec01c80930d52136402d82b305750c9e90b809285f31c3c3ad423182ce085a07aceff03de090c77f80f500a23ae404980e900b61aa415d832d1e620cf47a2872921fe3d242cd868d046247e426c84f11e76198c81e86ad0aee239c7a388f511960c9a118c09301d23bfc07a9137078a016c35482bb00a23ae487f8f490b360844768879704620ace083808a8463090c34680e909b213c48f68f3a81eb3bfc0f78eff01d2024c87f8f490b3644dc1e2805b0d520aec18780f50486170426c84f11e7647a47688035010e1a3433182311d720acc79882490372213c42888f51146239c48a878e8567045407481451d3e092404a81b901da213c47a883c846303a4049805b1dfe090c196833d01f23cc47a2801b0e52054c35686f7036d03d604980e9226e0f1402d86a9057643fc7a48eff0b3635b412182111da2125479d84f122ce135a049ceff03de3bfc79682f904861a3c07480f509b213c479d866301261e448a040939dfe3cb417c82b31d72090c02a80e901ea13c479d866309b21a3c1ec8f4901263cc41898791055d024e0748eff1e5a0be41188ed1006a024c07a84f11e76136402e8087028a1ecc3db8e9f1e8e3d2c01585770c6245c480885c6856703a41188ed1006a024c121805501ea13c479d866309b2017434782b3113d0bee25791710ae246147a342b38286021a118c05501d203d42788f3b09b2090c3478d6f1ad605542bc912b005e22d445688af1166236448c891b11ea21cc406884b1192211400691b702ee08c475c8099012e0bec15980eb03650bee22583d307ae108445088ab11ae170c2e385990b2e17dc2e842338286044a118c05501d203d42788f3b04861364049866300ba1a3c44f80e902861e5c04340938486015407480f509e23cec33184d90d1e35bc6b582110106021476881550af244ac01788b5115a22cc46c891911ea23a4406884b108a00348f0817701263a7c11682330462036c4078eb9109a3d0c17d889f9e6215044218f44909b090c347824301d213c479d866309b215047a2883b8e3e1ab2407c0550492453c04c8097036616642cb83d307ae0f762e88421113e235207ac0e900aa090c34780f5101e0844768815507ba3cc4426883a91270154516913d2281213602a8313229e44f415743dd81d2203c1088ed10f2e01741ee889301151e5e0748039006620ac79d87971d3d0f760aa805501ea03a402e8249229e2134427891b11ea22bc41e83dd105703a4121801d00723cec398c4e10e610f760458115028a0f74077480f81d2015402e82430d1e203c798882b10773ae42a08f450e520c541578875114623ac47c88398e02190c357482b848603a402a805d0d1e4804189883b055d203e0748243011a023c01c81431e763ae4270880e8b8303d4074805d048628740468ed100723cec24ac66309c245ba195c7290d5d0be60748eff1e5a015402e82430d1e3cdc05883cd09b24504436887510d621c448d88a3123223d441888cf111e213c0fa84e10812101c79d8393007203d489f81b9036e3b440a98005001609a4136825f0b8215c426181a70a0e02dc00d80c31d3d03d607a80e881633bfc07482431e6e07d40588f2d0d1e0f348a088751146233c47590990d663cec32e84f1216615c42e180f58b2a166c8a98f48816303a402e86a9016244dc15d832f065a03d426b861d0a8617943d485a881eb20ac05886a901d2017415d832d1d720cac1879137078a3bfc79b81f5010602142788f3b05f23d241fb859b071a006c04982490372213c47a883d01e90be612186630d5203a402e82bb065e3d14345832d1d720c941879137078a3bfc0fa8d711ada470c17c86ad11c22464124883885f3090c38e871f0e4a3d0c7a582f9092a0e0241cc839109647ec07a482b81d201744158f3b007213c4046482b81621aa4074805d05760cb475c832b1dfe3cdc0fa882b217e021a415ceff101f03a4121801d006a00cc7688e9f02aa1cc48a690ad115902c63548eff1e6e07d412180e900ba3cc405884d70b2a203c7a4868d07a2439a407c6a901d201748de40b181623cdc79886a91dfe07d4074805d010a44dc15d83c508ea0fbc7a2833d1d723bfc6b6853d04b2164e09290a087df468c12140b184863cdc77f81f501d202c4346859b07a2203c2c9840711460e4c4288a2d036e3b440a98035034a15c42e188cb119a23d446c88e7122641ca058cf371dfe07d40588a0e830f025407840b19e6e3d241218f310d523bfc0fa80e900ba1aac2788f3b22b2020489b82bb07de1e74083915b0f5e3d1c41585771426457c7a283430e5241f416382cf059a28644718a070cb6006c3ad891b0dce061c4578a1101c645c40588e9ea2bf3ae47a4913707de3bfc6b6853d04b242e28adcf3104861aac7a5873f14321c3c3af515981d213c479d8f371e623bfc0fa91590f5e3d1c89b82430cc603a402e83c522b61acc32491eb010d456e77f81f522d5456679b8f311e96122431e80910c6228ca895c02f0e61436e33e90daa00711d480150658072023242cc8590842227e46d889e8f1f)) (q (ReplayFast.packedGroup 6 0xf5a487c55f121e1ad248ec09500562472058c0f1016212aa7f3c6610d6523ce01588f29e9b1d0435a4f4b8cda12ba7a4c0390cee13127a3c9f91466285a7a2c05d01193d0e45482aa9e7709244fd4f3784a211dc23d82b695a7280c5694f3188e20942796c47704a13bfe1c481649da315e448b4eb980b6022a74fc6a3057a006c74ec38d02c9247648e88f29ae319042564d6f8bbe18da6b6c32f219135ae28a802b11e6156c59ec817116129961e68b3c946f131426186810b191ade47086b58d6e190435a4a338c36094a516c5871ff1284e02e906c8a0314048214a038c4a094a4fac515095927c633989218e8e1b1248ec7971159246e80788fe923342f447f491791fe198c017903e9227014c86a49118d1e0aba487c8c311d123fe33186b091f30c7c2af82af20ee2312079c05306260abc8a480f291eb1d043978f4c91e7145484f48eb8cc21ada46dc67d098923660ad889c91af141400d48d596ba22fc53246dd91da1b72468c36d0d89233e05d801a919b202404848cb8c363fca460c7ff0c7922fe300823e917b03c48a482ae917718bc5ae48b9a13a18640dc48b5865e22be35182ba9157180453248a38c4a11fc7f948a1a03e003244fca331406097c4fa489d83b2077423b86251fe5226e35484d681d703ac40943d389e20f4a44cc68f229521d61128ffe90871a3c42144138cbe104a3d5c68f0f551da6113876890d7013c84b485d83f647822bfc0330afd214602590d4909f1a5c908484d8e46481a425c04f232d211e0a09178908b180c805483f8c0e402211bc221046d1f7e3e887de8fcb1f443f247e18fa21f823eec7d10fb91f8e3e887e2907b1384895409b9156026a406c8db101920e646d88be906f228c41b482d914620b2418c8ff1179056648b81588fdb24743f6482f923a22ea407c921101d20ae47a8910902f243c4604815921e2172408c91b106113ee48c84fa8f2f24643cb45d191ae1742407c8d10ba1203646a85d089f722e427d4421913610823f7c89d08411fb644c842082b320fc0ac409b905e026a006c81700191fae40a800c8f2f20340064791844a477a3c7c60121d51dbe3ea90e08e4b19ac88447198fa640a237bc02d1d391b4e3e9908c8d9f019442346518d3a41fa2e1c2251fcd059611481648b831f543b745a58fa61faa2ccc7d30fd9165e3e987ee847b089411e423f844a08fa122c225048913fe3eb86d284a7089c1294259844e0962128c22704a10c3635284fe85f701948cd424380c246d2072c7d301c907e6034902681d310d421783f4812706ec00d40098012024c87e81f91e6d02c690488ac8013090c07480b109e23cec33184d91e5a1a3c00481e31022426476888e3123622bc0fc8f3705f6000418683d68aff051404341f9840e0022058c00901d2024c02c80b11e6e28748f140b18012078c074809300b207e40464009848602c400485970afe02c404986a909fe03a402c84d70b4a43f412186ab1ada35c41e987c88b2f024c35480e900b245b426b40f581ee006a004c0b1001203d479b80e90126083c02c8d6d0486023450e803900663b4479d8e9f0af213841178a3723be27c22bfcf3b09c2283a24ac20f00b2419207ac09304863cb434780e900b203d40468039006a3cec768832789c2204207ac0930b4a169c6b680e9048635c419383d31e76138407a432787fe090c35587c8801302c4074809300b2135c3508f450c9e454c7a482431e5a1a3c00484e11e7600e426284fd064e3ae42a18053063e186431183df1e6e0f3c03b887510d6228c48c88eb11f2223c204848310721c74392865087e3190c38043df80b2083c046432781d2024c02c84d70c9e00e426284fd2166180c8a982430d5635b46b8853f07a617bc0b1801b01f6022410787c8801302c4074809300b2135c3508f4522a63d24121868f1ada002475c805307be3cdc1e787ab229601dc193871d0e4a21ac30c86231e962464447880b090610221efc059041e023400981dd03b20f7c8884009816203a4049805909ae1a847a2864f22a63d24121868f0a7e14e419383f11e6e0f3c3d586b311c6238448d8919115e21ac15683151e62050c0048089006a20ac7684009812603a410580f51da23cec00490b287e3083c50743279ada03a41218d710cc2198c7a383d31e75095e1079084816303a404980591ada02c479686a9064e00d40ad820b0036132c88c911d0c4a042c12b432781d202c479686a9064e090c2788f3b09b23b442bc912b115e246c46485c30b2a204479d8ed10af2024c07482430d1a1a2c7a48f4521fe44cc1f8871911e61d9c3d642fb8126056c07480350486198c17d40b189b203a42788f3b01ea024c02c84cb016200d40ad911903ba11dc31280e9012601646b68087020a095a1ebc68f0f220ac2058c4d901d213c479d82430d1e02c2193c6cf061b03a42788f3b09b2132c121868f078a03a4049805901ea07740ad80b081eb090c347809301d2082c058c8111da1024e77f80f51e6e07b407a8f371dfe02c4074809300a23ae435483071e620c3402d84d70c3a15047a2832707ad0fbe07d801a87af090c394868b1ada03a46b883d71e760f4c7a3866122d61aba1ebc24309c20fba186c327048603d479b80e91dfe02c426c809300a23ae435483071e6215048d5430780b60cb415d42b3860e) (q (ReplayFast.packedGroup 6 0x9c0bb41b38ce20a4480984ae82ef015c05380a91f2a022c01c80371f923d3c15982d904aa04c44c54027814e009c2788fc91fa614bc48e4027815204c47ca400d81523e5408d81770792003402e8035010e039c0548f9500fa084479b82511f5e121c7b9847b08e24362006c24701523e5408d80951e4e3bec0aa81e9004e014400687eb0786451c0d980ed078a0c3c18981f91ee50f261e48f268b271a7433c82bd05760a8c80182a0879302a42c98f9484631a141514177811e02a47ca811b01ce029c79381771df600d41088faf090e0924420895f01221fcc11882dd88a2126416ac42f061108c60548f9502363c9c124848712be18c47a780e71c7e390c11882dd05aa0f247f6829c87931174237846d08e6256c4ae896d06320f2487b87de908309441298a3308e218844db89bf0b5e26f2318c11b01ce029c14582d9056608c64c48f3112b105de0f180a91f2a046c04a8f2700a205540138231045e05dc7a782d9016a12c641987ea82ef3c9c0aa84a31fbe15ec4508176815302a47e94491a1aa3c9a054c8410151049e34282a0816f049c84b40a989623dcc6b68fdd00b6124477d80a91d5a00cc0a2808b09e213cc7e48fdb1fa61a2c3938ed081533f4c31784911df608bc0548ecf1fa604742588f73004e0254053805b016e141c28a8fc9007213c4261889b0f2244ec55744b190ba18c408a8fd3028a3ab42488efb045e18bc25888d48c6318c47ed84f3117d290e17982a0917f22fc02c885d01523b3c04580331d5a04644bb48bf8c623f6c42e84911df6017434d84f3117e135c7e4861d0af216a42b18b588c631a3c42e80a91d9e124477d86311e9e00dc1938fc90d0a0a8417982f112cf3ab477d823d02324292318c68f00a60d1c71f8e43005a19944b3907b05260b4c22483970d66238445482b1055e118c187831f06360dec7ee88970e9e21dc7f1863d1fa60b9c318813312f9259e347905290bb3f4c420c4d90152139c26d8fdb1f92017483686771e92213c30e91a8892300d42488f27041601640438115028a3f4c756862f011a12c67e984d909e213cc7e48d6b1fb512467e9803509223f6c258881b80ba4412258c62f01523b3c12481ab028a0174279906d0c3a16a450185d50bca42742988afb1e92136c7e444918c5e02a4767824903de139c24881ab015201742588f731ada1aa479b8fdd05761c9c1b6881b09962bf240dc05d1136021445c8a428963017425884f10afd12c615381ab143a29947d7449189ce18bc0548ecf024e09240d5803500ba02a404584f10afe3dcc6b68f3712cd095626d8fd28153050c02b84911df609547ed82431ee622fc7e4802f0af240f401b80331e9e3ab433884f3011e078c0548faf07360a4c432901f045e05f2054c6710af200bc12b8f2702aa015442e88411036407c3cb886711660a4405484b0a07b050c02b808b09b240f245fc03909ea022a12ac2551d5a124477d81431fa604cc117862f127e22fc4be44918286015c01a808b09b2124481ec14300ae40f4889cfdb220b13cc0454b4187fe0fe41e68b40a07b40f4344868f060e3dca81ec255207a3f4a532c3f914c90956019814300ae022c12a849189e23f2212ad1051e9e015c0198143011613647e98255169a12447b98689060d441602b80330286022c26c8fd3013a0bcc06f82a10c9e12d41838fc9169a3dca869c18d08ae181c7f244918062199435888e3203a412425682910a0e0b4c8a842558e823e5402b87271fba0ccc09f91050e7a3f8c38e809d0066390404390d30922024c12a50878cca1aca5a6c68f169a40f409f80872226421c47f511391c6238480e88a9107a3bec108820b1f5e20dc79350878e4e15047ee503d894a3ab4297851512361d047ca8143026625e25a6c037006a00cc7a78efb1d5a23cc48d88b70e4e1cf43a0881d1fba3f8c7ca909b0666050c81e8fae8aff3f4c7e48ecf0afe02040198ead0a5e047448ec51512f115fe7e98fc91d9e24647ca80530cc61a3c48e8faf1ff20c9c35983cd1df6238c793820b203a23cc2bf8eac942300c425782930ae2444a48ececf1fa6247410780850c5e049c793897d049228cc4ab49198d1e246248ecfc91fa615fc0438ead0a5e0454317891d0a2a23cc5088b65116218f44198497210e09c45a64535904a208c82488a905260a4415782b108920e5c16184630fda222c1ed452f8a5e175c29a44ab805e12aa8a5c6a9020e0aea457c6eb0eb50cf619e88aea293006c0e681129237246c47941e782aa079c0d9441188221262058c0950a2a02c289fc387077144f635382baa2671ab43ca882b11cd44ae2ee85e50a85447680786b4a223059400d510991c61ab2873c3190e0143862c384c88cab1954376409f8da2027c16850d580a247fa85fc1bd003542f680786aca15b11c424f50a1902e425e317855ea11b1b0c4bf50858f8218f2487c741121d41ce289909ea0cb427c59ecb3d0ab9259e45c8966895715e4255503f805e049c04a851511bd40f624b874f06fd2476029891ca053109c87650278cbe1ccc35648c58cfa132241bc0552365156e45888170c5e156a05bc55b016e20dc4624f478c5e3d1a50ac5ab0b6e2852808c3d90b36224a805c619225940262fe858a9233244c3a089188d6f244c3a088a90d6d06be0d788129fff198c3594ff98cc6) (ReplayFast.packedGroup 6 0x1b141b9897689271a6c36241178cf2003474a80991d5a007c150800f09263dcc5a68116908f0e1c1fb44938cf20a840208efb008a3f240068e9501323ab400f8b4d20050bde833840681e3003474a804f00963dcc1218ece81333f4c0068e9501323ebc17b8f730d3a090c767804b02460eac1048075104a208c80e920900d241d418780f10006211c7ef91711f9219dc2778492908f003474a8123041201d441388171fba02dc3dd872b1fc5124e4688976875700342748e9485ef3f740068e95009e1a4c17b8ecf02460c7c157886f228e03c400184e904990bde7ee869302823ebc0068e950272080c2748931013a003474a804f1f5e433403a8f271046017c45482af061e044c10e81bb20b102667e98fdd001a3a545a680990926125c7f1872b027218cc4ec8f73009e0bdc7678141211a25da17bc69311f102667e98b4d1c8a390404c82f707563dcc34e82ec8757003474a8fd3169a02641798f4f00460b4c0278847001a3a54011882520920a4433787bf1fbd026604c83ab15a627645158f7295a7003474a801d00460a847a74a2b9fba1a4c0068e95009e0934767814106ee0c3c157887322ae211e09c807087572d3404c8fdd001a3a547228e410c9e19e47a7802305da3dcc1268ecf02821afc1c04099801a3a5404c83ab1e9e008c4238f7304860bec0348ecf1e4e41d4569804b02460c3c0398a2b21a9211e7ee800d1d2a013c349824d1d9e050442383771df60c3c81e9142849b1a4c0278123063e06de03890cb055d0266221800d1d2a003c00e803f007a00ec7e48f4f1df619c434d903d01323dcc02790c300e50266338800d1d2a38fc721824320ea0af417d8ecf061e0f14793804b024605540398825104640748248813208e014425684af0526026404b81b70c2609342888575072e0f72861c825203a458a852c4e31f91414e0068e95025a1cbc28a855ca007003474a9003025e3f4a801d03d001a3a54027900300dd40f600681ff1d29400e412901d1fa63d1e28a84aa9e63025418f80f0822f003474a824320ea3b3c187804b012a045c569806f2416208a569c00d1d2a2b4c6b5c00d1d2a0bec1048fae969b003474a8afb89d23f4a569c1eb1e4d2abe032859287570bc41d5829c94cb13bc2624a0785d211024ecc69d1c8a3904176c06905d926fe40b855c937b14542978b16921f14545ab4631a17a12b22bfc02905b20a421e9c02f07360a4a12ac055239905de34182a28153413c35a400d9c8a390412a8f4f006e01741e981771ee644dc00686a90576400c15086830f9200340bb8f73081e44da006c1771ee602a47ca83d31fb63f4c3a0890f00ba09547a78037001a045414e82a305a6193c15d830f05170d7c86186b482ef0a2c27883d31fb6243c02e81770afd0be62e985a8851702a47ca805d07a63f6c013890f16be1d6c3508f950eb60be42a082bb1d9e0a2c7b943d3921e017412a8f4f006e00347228e410cf213cc50982a3054202347e983d31f9224745ab85151d5a02f400d862f030218c45ae491d81a214ba1e9c61d006e0f4a487c05d04aa3d3c01b8e451c82136404688d51fb619e450982a30c3a3f4c26d8fc907a7413426383d30c0606547f848d589ce3f4a202c1bf02c90a2e1898b22850f19e41504255801a02a47ca828b04aa101409f8ead05660b6414348bfa0924422143c039015213c42a088bf0cee3d2414384c6917f3e547e98fdd0e5e3f6c42dc75b09ce2e5a202cfd3080a3c9c12a862f09e2016445f885b1fb522fe006811501523e54273890e90bb43f47d7485b8072391472086771e921fae263860309fa41b4259c5632205101612a8039035613c42028fdb0cee131c50985630965101612a8ecf1fa613c412481ab09ce2b4a143c603112901460289209208e47ec07642559f920954202800d050e02147e98631117510161438211080918c67e48efb0af22d642fe858b0793177431b4287850e3c9c7e981ef079110167e982871e4e3ebc0fa8fc9001a02a47ca84db07920214243862f169623345ae43c9850e3c9c00680a9079204fc76782491e8d0f267e4828b1f2a3ab4159852f05b2145451042879f92003408a80a91f2a016431887eb1d5a04fc7678fd309b618bc42e8faf090e081c1e4885b11222104143822d048e228477d820b08092286018867122c60e6c45b881d052510160cf903307260f1420243c9806219c480e904922c612bc1498efb0ae20e4c1e4910690bb083c7e48fd309b6016442e90fd1ee521760548f9512323f6c279808c9083121c10382888fd702a47ca80310ce20b6414888672096095425685151fa518c6145800d01523e5401a803300fe3bec75682b305b207ec50343c98416083c7d7839b1df500360548f95001a007401c8037006a00cc7e48f4f1df63ab42bc82d904aa06ca006c00d00b202a47ca83c309b213c42798fc91fb63f4c3a086b511c6407441e8efb0416021a1e1c0590115009e3a08fd2801b0034756803300ba444c0138ecf01523e547e9874109ce1ad40548f950e82239440b80b6804f0034756803300ae022c0138f7302ef136402b84f109e63f247ed8b4d1fa5009e02b800d1d5a00cc043808b013a02a47ca833d1fba13c427986a9226e006c7e48fdb1fa61d6c15d8475071a1ca41fb82111df6059409e85790ace2762006c00d1d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ebc8298f4f004619948278071104a40748248a1120060a4c7e48fdf072641a2829c04107660a7422c819e8ed301a43b4504f801a3a5401d80431d5a3f2449584e510ce455c04c4fdd80821a0c1db82a28ed33c9c0068e9500061a8c767876903d642e24efc9cb0996277a569c03f098524ae332857e92031a1402284c8866b000c387833490bb221c1af4335866a000a168c6d105a1160e00184f9865e0cd635180690575058e332868b0e5222fc2bf409b82c6026600f804b2359000e04c915711d2026c0018fdb1fba1ad43938fd28133026c04c8ead001a3a5418bc12b0623081403a423b808a131a0bac01f0d1604bc393890100e1026e0068e95000613b47ed409980063f6c0068e9509da003474a8175009a013c7938f7321fa003474a8175009e3dcc354804b1d9e013479380490136000c7ed80991e9e19945698fdd0d1639147208faf04763e54394913705761ac423a83e7066a238c47484412092455c83d909b00ea0b4c77d8115007645da11dc00d1d2a05d40258ecf013a013c7b9804d1e4e01240018fdb01323d3c3328fdd0d16050419681f9229200fc01d8fd31f923bec39388ff209e0f4a0bac09b00063f6c04c8f4f0cca2b4c7ee868b001a3a540b1807282a7141c256409b80063f6c04c8f4f0cca3f7434581530136058e8ab918c82a7003474a804d009e3c9c7b9820310b9026e569800d1d2a43540384099801a3a5411d8efb01363b3c0258a3d01363b3c7ee80031fb61a2c4119157013223c44748f950e521ac432190e68137026c01e8063013a006c0a9823b1df62b4c0068e951c8a390429c83111f2a0bcc8809123045a181c29587732252058c1c98f27009a07940398175203e20a2188cfdd00063f6c7e98727001a3a541a3813b220d026e01e8063013a006c073823b1df62b4c0538fdd00063f6c345800d1d2a3914720811502823f4c7ca872703ee01d48ab88e911fe1ac47e4865d0cc23f7c04d804d1e4e058c3b985270b06132204dcfdd00063f6c393868b001a3a5477d81f700ea455c47486b10c86209c40b882311e220940a98e3f10261c042ae855f0dfe0c5c18884f90c5618cc3f0809b125508ee01e8ad31fba000c7ed868b001a3a548898ecf013a018c00d815b1e4e013486a807122ae23a411d8fd30e4e23fc3588fc90cc2414c7ef423b801a3a5401e91131d9e018c04e801b02b63c9c0268ad321aa01c4413881702be000c7ed8fdd1c8a39043b98fd304761c9c2ae850721c9435686a8fd2a22700f4569914322263e528a1c00d1d2a012c7ee80031fb61a2c3948319024201c44139157110e23a41af88ff0d620b4c7e4866122520edc7ef5113801a3a540258ad30132047c0384099807a455c4748098a1430c7c4884ad3801a3a5401180251e9e3f243428fd32142435488982f315a5444e7ee80031fb63f4c39391078eb625fa86ac00d02723a52850cfd300063f6c00e800d1d2a008c7a780251f92008477d90531fbe198408a8fdd0d161c9c35890a111c9414e3428587076e132406882a481333f740018fdb0d160bcc150865d0d65000e0068e9501323e5409b80029ad719c48b148d1808a164a246c0431459000e00180991f2a3f740068e951c8a39040318fd30e5e1234000804d009e3c9c7b98d6b09d201d4412882721aa407482488171f9223447a78593007a414c75648d19fa6003474a84e900c623e44688ead1df602748e9448d9fa6003474a84e9091940f616c835e891b3f7404c8f95001a3a542468efb004240f40368823115212447b98827102e209482480031fa61cbc0318e451c8243547e490531d5a23447a7803d0b2523460068e95004219c414983d30742234286ac827102e20948248fd300c63914720867709de41b429c855d0a0e42048268a6509663d3c01f85831d5a3f7c337857e891b000c7e98063001a3a547228e410756123400e8023004a007c7a78fc91d5a19e427784c7209a41b42c28523096512360068e9500e2208c41388a9110e1232846c67714c912367ee80991f2a12447b9800300c61a6c24682ba8ee714e43b944918d2645d2246c0991f2a3f747e9872f061e0d84243848d1f5e1f047f1400381323e547ee800d1d2a3b3c18c812100063ebc86a88a9241242347b982fb0921440e2ae90d9902e209a86ac0031f5e43340068e9501323e54090804b10462d3403850cd801a3a5400e802300423d3c77d90678cf22bee1d682a28007003474a80991f2a04847ee906700060824866882315f601d2866c00d1d2a048418c804b24154236349884aa0070e74801506781323e547ee8319001a3a54090804b20b2209c44390670e5e3f4a833c48706c141660068e95041201b2487c50701e319c4256409981323ebc0068e951fa613a407887c11fc618b431e8b5c81330264756800d1d2a3f4c09780f109d225dc48786770d361b143ab83751fc6122c5a550038cde0a4a515c39b1665243e7e98ead001a3a547e4852f09be243a08bc20500e503c608b8f4f1fa613640068e9501323ab400f80f1025e01c4412901d11f227662778fc891f319c44fa4117822e3f4a468cfdf0f7e3eba08bc8d11f922d3408b800d1d2a0264756801f01e23f7409785150a5e01c44bc882506e640745b384ad0e5619b47f187bb1fbd23465a681170cf20264756800d1d2a1a6c7e9812f09de) (ReplayFast.packedGroup 6 0x3ebc0068e951d9e012c77d802103fa03bc08a806d104622a415883c7055e0c7418d91971f2a20a482f88252092426c7a781571f9201143428fd3013e102c1c980b50549027e0068e951d9e3bec0b48faf004e3dcc077804b004207f408a806d104622a415891971f2a2094824909b1e9e055c7e48fd309d61a1402283c7055e0c7418d830f22ae23a400186f91c7e39147208e430d6a1acc39e86611fc602d47ef82a5076a0ea40f380a7013e110424287e90fde1fb443d892305ca1f7c5d441e7801a0524077415782d23ebc0068e951df60084767804b03fa03bc08a806d22ae23a41ae411f8fd21202075c823208e22a441283cd02aa0aac07581e681df003474a8ecf023e3bec0ab80ef0906003474a81691f5e07f40108ecf009601b4414905f046a3d3c2058393073e3f7c1b0c683053d0d762728ffe846b20a482f800d1d2a07f41cd840a82af3f4c16980ef09063bec0068e9502d23ebc0fe80271ee60084767804b024601b4413888702ae3e54189835c82af3bec0068e95004205a47d782d31d9e012c0fe812300da209482485011e9e03bc22882f312cd03be77d800d1d2a05a47d781fd004e3dcc0108ecf00960d843208fd3024601b4412882322ae412445488e9232e0abc1588f95061e0c6c18e83c701de0df416980b50a023d3a077c003001a3a5438e874d1fb613ac35a40b5801a3a5477d802102d23ebc767804b03fa048c03688292076208c9048825102238fc72182d305e63ab404a80b9016a204c28385150a16145c11a815702d63f2487a904d0ba2136407786130c1e16fa280c39b05190d867e98efb001a3a540b48faf03fa009c7b980211d9e012c001812300da208c41391571152221c47485010e3a0d847ca874d1fb61a3c27586b086c31c740138f731d9e000c48983131fb60d843a584891fc514060068e9509d205a47d7800d1d2a3bec0108ecf009607f4091806d104a164c7ed80030d2e40748b185008b27003474a8efb0042009c7b981691f5e3b3c02581fd024601b48ab88e90d1e13ac359416982d23bea028c0511d9d05a60068e951d9e047c0b48fdb004e3dcc347800d1d2a0084767804b11aa01c48ab88e91ffe3f242c1c6b3066b197433286611e9e3f7c02284a084771a1411d4169801a3a540108ecf00962d343e087bf1fc63f7c0ff857b00a201bc414903b0b8e18b47e94051801a047c74a4027801a3a54767804b0b063e540908335004e3f6c0b48faf219a0bec3df8f271fbe014477d81e506763d3c32884d900de209480e917113b10cee33783a100da21841494051804e3f6c0b48faf066a000c351833b1e9e0144280c2fd1f910cee020906685fb19dc8e04051804e3f6c0b48faf219a003474a8ecf0b063e54090804b00a2219c8ab84e300e101460138fdb02d23ebc3df8fdf0cde0bec79390cd001a3a5414881eb00a20cd42c18f95000628641a68a090676009c7ed81691f5e0bec79380511d9e094485c416980a2009c7ed800d1d2a3b3c2c18f950242012c0b48f4f004641644128827203a20542c98f2703e21da417e8fc907260e6c3388efb066e14040d14593801a3a54101859291a319c4508459382d23d3c76780030d46160c7ca80271fb60bf41cd8efb02b601940068e950046012c0909059104a41248018fdf1052417c02887bb1fc6484c1e282bf2066077419d83ed8c423fca0b4c00d1d2a160c7ca8051004e3f6c19a8ecf0242000c351804b1c8a390432884ef1f92009482c88251052204482f83ed00ca2abc15e803d00820f147568efb012a07f450c8409080e204c1ab816901690fb60138fdb001a3a542c18f9500a23b3c0908e451c823c9c0f8893100d2164c01e814a80a3009c7ed833500a20fb47e447698cee0bf41cd839d1df63f7c2c3804309de131a1f6c67700061a8c8e0405183c6003474a8ecf0b063e54090804b004a01447ef806d104a4074271917080a3014401383ed1fb514061168249090e0a0a1f6c00d0f7e086a1f3c14f01c10cde0068e95004a15c427184ae80a3000c351806500a20af217ec00d1d2a008c090804b00da209482490031fbe20a482f87bb1fc608e6244840a80a3003474a85831f2a009c7ed82fb1f5e01940f18ecf0242012c7228e41078a014417e8f4f0b26007411c42fd801a3a540258023047301b4414905f080d01461f383ed00ca000c3518e451c8201442208337057501460de83c5001a3a542c18f95004e3f6c0f18ecf0242012c0288fc9004a01b4414905f05f63ebc0f191a080a3109c1c980271fb60bec7d780651c8a390433b88d11e9e0e741cd8fdf1df6010c2c38239003614042644027801a3a5476785831f2a048400186a311aa009c0f18075104620a482f806905760af418783c500a23c9c36791a11f5d08e601d823880a309240284027801a3a542c180030d46391472087691df6413c7a7802700ca1b3c15d82bd1f5e0cec19b83e703fa11040068e951d9e3e540908931028e121c01e82fd141a113c14e4027801a3a542c18f950ed23bec19a8f2703ca009c50c504f91aa003474a8ecf0096160c7ca81210ed23bec0108071104a412419a80030d46199484d82931f5e0e847ef86cf1e4e079450c873f0f7a3f8a3b4c8d5001a3a542c18f951d9e048400186a300963914720876900ca056c15d82bd06760cdc1f083e70882)) (q (ReplayFast.packedGroup 6 0x400c1ce82f68637012c090806c85cb07f41e9886100e90b860189003202645c216bc05f1fe90a262bf812d218d05760ae839085071994011882510464124454907b0526244422482c3001908d6011812d218e24aa0f3c20902b304ac03a400d8d1e013c48881590561000e0068541000505661c28463064622043f7411f8d1e19943a086b0813f008451e90c50e61026e2be8f4a80a3018419e40278d1e1aca006c1e7001a3a54767804b01363f24012805100e2455c4748027013e3ffc7ed409f801a3a54767804b03ce026c7e4802500a201c404f8825203a047a013c09f03ce003474a8ecf0096026c7e4802500a201c4412901d004e3dcc3478fdb023f003474a80250f7e0b5a04fc1e7001a3a54767804b01363f24012805100e2208c45488252092407404f8167004e3dcc0018e3f1c863ebc11a811f05060f141fc83f5071a0ac4155839503560e0c1c386410d1e0c3c189831b063a12bc7ed80671f2a15c43a6837f034a0cd402085731d5a3d3c04a829307320562141c11f05120a0c1728ff30c4a0b92141c28903c601440f3800d1d2a3b3c025809b1f9200940388827102a209480e91711fbe0d7404f815b066e0b8414188292076019c7e9862f050a1714123859503c10e5604f81e7001a3a54767804b01363f24012805100e2209480e91711fbe0d7419b82e103c6056c11a88231152009c7b98003055647cc7fc830f1f2a3f6c033874d06fe052419ac03b119e069a144c00d04363ebc0138f731e4e0f340068e9503e2047c76782511e75047e7d7800d1d2a3b3c0138f73023e080c19a82891e4e0f341248a0313f50a2608f800d1d2a3ebc1018335013e056c0f38ecf0096026c7e4802500a201c4414903b00ce0a240ee4335801a3a547d78203023e079c767804b01363f24012805100e220a481d809f004e0fe423b815b00ce0764144c5950756171208fc00d0436078c11a8faf03ce003474a8ecf0096026c7e4802500a201c44138815104a407404f80271ee6056c8b88fdf06ba0b8419b83ab05060a24142848b048e3f8c08f83c51ff21eec7ed4283813e08b41e381a6823f000c144884109163e547f18331023d08d67d781e7001a3a54767804b01363f24012805100e2209c40a8483040608d422e83b505050b9604f815b00ce075a141c00d1d2a079c767804b01363f24012805100e2209480e828305af45c47ef42838906027c19a82e103ce003474a8ecf0096026c7e4802500a201c4412901d06ba12bc25685f9013e0cdc1018827102a412471f8e4305220a4c224839505ca0a0c144860f04923c9c0ad81a7007615cc756850d05ae0f72172c2d305c2003474a809b1f9200940f38ecf009601440388825203a0d742568507013e0cdc1e380b3034e42bc75642e186ba079c0068e951d9e012c04d8fc9004a0144038882520920b9404f423585c208d2172c39305c90f1e0068e9501363f2401281e71d9e012c0288071104a40742569049013e010401d8f4f1d5a02cc14842e19f5e0b840138f731d9e0f1c79383f904a20f341248ace878f079c0068e951d9e012c04d8fc9004a014403888252092407404f815b22e23f7c1ae8fdd066e3d3c1498393034e00ec0a442e1801a3a547d782030906079c767804b01363f24012805100e2209c40a83b4846b027c028823502b606ac0068e951f5e080c24181e71d9e012c04d8fc9004a01c4414905f104e2054412901d22e23f7c1ae84af08120b841dac22d05120eae3178fd286bb026c7e4809f0ce20cd67ee8f4e85c3009c7b983c70796026c7e485730ae2079c0068e951d9e012c012805100e220a482f88252092027c0b38e3f1c86102c1c981a7008200ec7a78ead05220b5c170809502b310840ac881285cb0a4c1db8f4e846b3ebc0138f731d9e3c9c1fc8251079a09244ae41e7801a3a5404d90a482d306b440940ef8cca008c347804b104a208c82488a920f60a4c428891105620e14224831b063a03ae44b887705cd026e767800d1d2a3f4c09183ab013600341888e948137009c7b9800d1d2a3b3c025882322ae22a4474809b1fb61a3c27680eb05620cd40b48fae8137026c756809f0086000c7228e410cee13bc53284c70a4614f489340eba2ae23a40138f73001a3a5434784ed0d65026e04f8043004e3dcc767800d1d2a03ac7ed868f01de28b47ef866109da026a077c0271ee6003474a80eb1fb61a3c76784d90132208c454804b0562455c474816901de3eba0b4c0271ee61a3c04f8043079a3c9c359815b0cba19943308f4f1fbe0edc2c382a512023fa40d340ef804e3dcc0068e951d9e03ac7ed868f0132455c474858281d719dc04f804314ca13f404f8677008613bc263858514ca029c298409f804e3dcc0068e951d9e012c0018e451c823bec01081691f5e07f4077811500da2094075901d1e4e027c32086890d1e3f6c03380b51f9219dc27791930a7a14dc2d085ef03ce48440a541e7807e1e4a05ac02109c6458a04fcecf001a3a5402580271ee63bec01081691f5e07f4077811500da208c4548825203a465c15782b11f2a0c6c18e83c7013e3f247e984df1142458c2558f4f0cba145405a8ead02af00f4150409f804e3dcc0068e9502d23ebc77d80211d9e012c0fe80ef022a01b441188a9232e3e5404f8fdb0cee000c3a686972381027e0138f7302d2) (ReplayFast.packedGroup 6 0x1c8c39d8e16911310ec21886df06823dcc21483090bda08a42ed822b20ba14cc4449019827604b46644889808208ac114905d061e00741139019215e1c8c852906705be0d7c442888911da455c426806d1a3a078c0f281fd1a86374c85cc3e122894296391822b045241740388825104e407444390a4a15f33546ff904f85be405280cc22b04524174003904f203201d44128827203a204444390af19aa47f46ff50af8e4642961af82df198a32bc33480b4a03308ac114905d214a013480c90fd041242ba80cc7230d9232cc80c8d42a15f1c8c3648cc11ba6406616f851b203142960268d2d1aa207f487e8de2a09f001c833904f1bfe137c70b5067998a137c664504f8e460b7c1af888510223f1405c5033803a3a5465a8d7b025a1c8c1af8885111223b44089157109a359c0218d0d1fea01b400380b90a3200227fac229044e078c0fe81e51ac634dc7edc3e103ad1b7e7b9842908760c247ed8e9520661c8c82790670dbe31f40968ff51fbe356a7facfdb085210ec1848f7320661c8c74a8ff4a0d321240384ff59fea2c6a36fd067085210ec1848f731fb640cc3648e950e4619ac392886311de1b7a833c42908760c247b98fdb20661c8c74a842908760c247f18b1b19723fd67fa82baa09f10a421d83091ee63f6c8198e95209e32d433580390e461b2400e90670521413e2ed85ed1ee600e4299842908760c247ed90330e461b2474a904f0cd61c94833c86311de41667e286e0a0a70c6408d835ea09f00e480a8d66a0673a5481950478072411a819ccd50bda08942ed8a5d206634b402190478a6640546ff5033845e33527edcf73085210ec18485ed045208942ed822b20ba01042998fdb1bfe3354696851b05be3fae1178a769fb7176c2f6822b045241742998f73006e10a421d83090d921c8c7f58c6d1fb641e465c4feb85be3fac80ac51b162d3fd634e875a9fd70b7c7f190791b1d3f8e18a8b0e9fbf0c54349804f06be42ec1574fdb862a1a4c0279203055d3a567ed8e9519a13f6e16c82df1aed340e68183190626367a681c5ed0bc6176c2f48ceb062a340a7e9cd8f062633ca7e4d0cb00e13f167e285190a2633127e2ccc90a3637ca45fc8bf20f53ebe83d8f95a092238c3574f73845208ac00d4e9585b632d2373c2811d291b8e37186e70cb53d3e33e867b0b1112de25b84f68db709e413f892c8daf073c0e9801a8b8b1b6c36b85c49e9711dc31081d5211d3cee23b81c304a13c9e31081c504a53bee31081c5211d074623b81d104a13b3e06a82449d5b251c130895e9d2b09dc1358a4c9d2313f42994e4589be137474848819f7e3a242758fc48b8b3fac35842dd85ba2bfc2e28881180d390e31185989c7f19643c34c338f42187c2cc4bc18c3a06fc2d44a39831e1e424b3c457147122ae3fe87a10e311fa611b80a702911e4e30090008b8b0b7457f90f912ce301a16ecaff0b8a0b7488a841d0fd21e4c04847e98fd230fc1ba89cc8e6315ac0b242dd95fe0b744558730969b00d40454a11883a2842455caff05ba273412e88ab21391da62278417093918561a682c30db202cc17342dd8b8a2bfc16e91150c2a1da420e845306d22f02575c50520850da623783690931185657588010c292bae20e8aeb08e61274229876895d7107404883690c2a2c8a51cc18d047918563b489ff1882119c30a8a3917312abe2a58586947330f461987f50db228e2527c67f054128e62a58a1291fb11bc47e46578cae4602518c2c301d528b61f080652065284e1a685928b8b2bfc2e288091472099c61e45c594262bfc51c82670b8a2d7250cc4190939284e51c8aff04b62ac2508c453093927fe067901491fb0da47f648d585860d3417348cd8e1e041c2a146e58a0a2352236c6e90dca196a208c46d08211d1620e88cc85bb0b7457f45838b0e1d142e5858311f918ee22c80cd047a05fc0c583990bae01e400d90dd0c7627ee0a1904293b317fc31b48fb819223ea4b3c25f1561257637d87e291f702f400d48d581f6410a465c67d098d22061368c3c85bb0b741368c3d05ba09a412f89cd105e2ac216ec2dd180d21860ca858c8b8718042e18fe5007603040bf801a908301841a1482f88b220ba2b3c56702c920be30083988fcb107424c463b819a08f441783088b8b180431d457f883a127216ec57f0b8a1f9416e836f0e6330f413589cc85bb1fa461e82611562114424c842f139a1cc4066823d05ba20be181818b0fdf19fc15147e984d630f23f2c41d0afd1e4e4038c3e8ed330f41308ab08e7b134c32d4731987a27341308ab1031a1946066823c8c270dc42fcc8070ba3107404845c58afe20242c285c5083a02441b789cc8b8b097455845bf832a0ef22c9c6fb0b0d0d76329835c8b0b1804404863a8aff28e40f1825b04ce15fc2c985848b431bac06883088b2730f445583991561161e47d87e28b0b098c4e64583905e14722bfc45108b2293c2bf827104be27fa2bfca3104b62baa210c7d10f1a0e1421043ab88f60eaa2b9c3c10a2f10d4182450d8ac61622245c19b1fc912163ed8e0a884343dc3f243dd8f1a1f821e5c6170c710f1e22485f901660ed60b982368757040c4654399819a43b21cac30305961bb21c1c04311b50d7632c86ec867b010414e429f8cf20a7a19bc6710afd0cd633c803705410c8e2798a12863b))) (q (q (ReplayFast.packedGroup 6 0x78c0f981ff196632bc021819e8e7f1ad43a08cc8862f0c5c096822b0452417439f915711d21ad43a080088e7f007c114822702b201c40f1820903e6013c6b18d371fb6356a18bc92b02c6219c824915711c6288435a41e983b21b7c18b882522ae407447486b503d2426218bc8dd0e7e0c5c80e88e30d6a3d04510c7411992385c04c854119ed0c5e0128663107a12bc8b8857114420c5c6604a21945a04b40ac807103c6288402782251b46475c6884a21944228b61128caf19b20ec40d181e3041a01cc0268cb294430894113815903c607cc5108a2d03460ec46a94a21a1fa342246ec73f18da322446e868d0d1e32945e78c8091bb00ac3318229044a1acc19388e318ea407482484af22e20cdc2b88ca118fa0ec402081a68e7f198c11482250e7e1acc19388e311d2407482491570d2231b463a802b066e12bc8b88c7d0ae2328402083b7034d1cfe39f882511c61a4440cc6b50e82324239fc22904564074824883d03d21ad447491570d2231b463a833718fa010400d4691841214d603a8159027633220f4c68f0d1a1a2c331871d0e821cfc6488025233e12b42838e1b0cf607a44868e4a83d319ec3b387af1c9e36ac36590ce83b31b7c65e86911b7607646d781e9190a007c276820902b220948ab901d209223a429a8db30cc645c484c89cf1b8e1a243458dcb0cf61d9c40c8dc28a6b08a411588dd003507a60ec85351b5e10a4218849903d114d63488dbb185a21320f4c20704520894115822703d243a400d8081126107a6114822b0106006a0eccf7303b21a446dd8cbd0bc617a40f48d89179e372c87e8d3f0b5214d426c889a8a6b288455a89ce83d3288400e81e307fe319465e821f0d1e2e8469f820f041a321468a84ed009e056404f91571b6623a402289cf0a6a357a0ecc6911b7608a411381e903b2089c6168c2f89960b720f4c1e91ee530b62738db683d334fc3488dbb03d236245d0cba109da138464280391b652e863478a21197a1acc55ac8e311d240748ab8ab5190a07cc0ac41e99a7e36ec5d08039006a43fc55a8db31a2a372c45984e10af207a42cd905a974336ec69f85e30bd232145d08bcf0b5213dc44d4ba1809a13b4510801d008a010c6af8d15147a20948ab904911d20a4c1d08dc7139e1ecc6e54ab5807200d46d9883d1a29288633186651b6601146af49cf8d1a1aca46ec0450086357c84d8d148e5701c48ab88e91fcd1a46114822b00362e846d989cf190a138c00e86df0ce632f46db90a90a2a1a6c34886c78e8e2432348ca211b6619cc21b85e91b861b0c39587bb0f6a371c2e08dcb0cda45c43b1865b0d2222b436388dc8e5736dc2f185db1b9e18d4316872b189528866db86730bc6176c36287511b9e18d43168c2e939f2e846d98037006a3454214843b060632f411285db0bd215e42c58db72152145426d8a21156a30b40558081139d2d8e2c5857916c53a561e78b2e974313bc01c8c851b6e13a442646df9ee61b7c6df8cbd17423a546d94fc58e3e1aba74ac039190a3a542748db69d2b00e464280431a2a07fc0228d5f0d9b1b343924ba18dbe32f46df8f73003a17b411285db0bd21294334851b0a662e841718d5f006e01046428d150b16138c0ff80b50af222dc55a882d015601bc4e7804f009636248a58cee9743176c2f684a50a661b7c65e8dbf0a3610a421d8309174128861128a77006a08bc68a49bd826a14544c6484d844e0b7236fc6df1ee6288464c8037085210ec184884d1bf6334474a89bd1c25288636f8f73109a37ec00e8cd11f8a35dc0208dfb09c634a45108825203a34a46fd84ab0a2a384a7e2c33710ce412c7e288f91c253f1626f8e12909b334400e80450072010c74a8d77193234a44268a20973b01340f2806c944307fc0ac84e91c252136668882520920a4449585010cde389c6ef87bf1c751b7e7b9842908760c242f685db0dbe213416f9015007214cc5108081209e37cc7e28135131928862ed8039006a17b4299884d05be288428d8b951fd6136c6904a218bd2176c01c80350b160b7c6f98fc5026a2e545ce898d0b7201fc5105015885210ec1848f730dbe40544265033812a046c05c501585be10a421d83090bda176c2988c910a3204d480a4feb844a3faa426c5ed0bb631b401c8037006a14cc74a8fc5195e33142ed85e90b1615e45ce46df909a3dcc00e82290456332439d813b0dbe41746628fc50cd2137c59e84ac8dbf2134664813b0e7601ac36f8f73003a10a421d8309044a3a5465a866b2066218c433888722ae0d8c2a08cad02960c6c1388940a0673a541488cb48d9b1b34433501582a22632444d0c500e1213616f842908760c2458e46df88761b7c1878f73003a10a41848889109a405482382db0cd60a4443188ef2066327401c8dfea067411c33582db0d921c8c370905900723f1280ac42908760c24187884d0bda176c2528533202a40cc82ccc6d026a3242819c037026232d280ac669003a0b6c148886311de40cc80a8cd4a06719a425286c90e464162426c01d20661c8c4268c6d007200dc6628e95196a19a41af829120cf4124442484d8e460b7c1af888511da41244268725208f411c022803918f9411e64680371acd40ce2f685db19aa327416f9046911310ec21886df06820c3c7b9801d11123a54819866b0522218c443901906be) (ReplayFast.packedGroup 6 0x6c00e8ccd1c1e0cdc6b980411a4a145426f901921fa376c0fe888283cb01340f2872c82d707640ac8317192a40647078ccd045608a4144801b003a17b411285db02d614b46fb8515066e35cc0208d2500a2052c117894a866f137c19b416b8dbe1b2c0ac8317199a08ac114801b03b210ec214867d20ba0c0c6b982d90dea010c6928c952032333400e82250a0e12fc2a0814b19f6263c4a0804b012a40cc0b584b0862f0a2436f831707e319cc36587470d5217b42ed82fd0a5a1bb218bc6df045608a4144801b003a07642f6843b0bc610c42ed85e907e214b418b90fd20f244dc5e783430b5241b48a584ab203212146a38e1f0b3607cc20a8938890b13642f185e90b5210c43f886911bfe381c6a1872f0b36277c4f1875109091a462f185e90b52136421885e30fe21a4466e8e4b1aaa1454397804d03e61cb62ae90d900dd1a4626c86910a2a3354659872f0b36277c4f187510fb63382348c9d10b36354439786c313a512ae2f185e90b5217b42ed852d18da32446468c7920b2329428a859b13a10c5e1f8831710e60d8e27184e91be50c5e42686c303b2287c80c85ed0bb60fc429684290bc610c418b849b0c6a12ac1b18dd71bc6374c6f685150e5e18b46254363a372089441388870d22385c711872d09120d8a348c6910e5e1d0c7274691904e221c11283630912382c28a8b6686c72aa460680b306c512ae2ed85e30c6a332466a8cc119c21cbc244862d18450c5e50f83f1045608a400d801d03b20c5c6608cc50d22209480e91710f76336218bca1f07e208ac114801b003a076418b8df31bae1a44412901d22e21eec70d431783b2287c80c85ed0bb60fc4296822b04520a2400d84ab1bfe1cbc18b914b12fd12ae28a801d03b22d9c3978de30d22209480e88f9095635ec0208d2c943f21342f685db07e214b414481d918da324464e8c8d026a1cbc28a86c313a6452c0a5499586061bca4c3c7a907ed220e881853487e30fc4321473f84123462321c4ef10990fc60ec86df051210a421d822b0452417418183f120321cfc2f185ed09de150c44d822b0452006c021905d003a10a421b84e90012348416c81ff0c860bec1dc8dd70736261c50f8107039607e2321c1ff0bc617a46a385a9009a0cec3d88e1a87e3178c2f684ef0a86226c1158229003612943548c6d19223274823813505b241e489b82fd020e1d4445587a9195226543ed8ca485130764114822b051231b46488c81026a28843218c9d062a1a4c397887320ba31f401482d906be2214441904911e20fc414848739922136c646464394421364439869b0c8528861448c9118da17b411485db0bd208ac510905d003614b464680410a2a2d8c63a4a218dbe21cc51087470d9619cc2f6843b0852176c1818ca10a5a1bc2510c289190231b443981d9087608a4214843104560d0464e831514424174277830318fa0b645bf4a21992231b42f685db0a5a323428a8b248d8f19cc21b85e90d96196c3df87b90b810a260ec901910e61b7c33985ed0bb60a2465c804f18ca28842968ba100e2208c45484910d8e3352510cc65051232e402781d9203208a4115905d1736288466a807121961242632c2890e7f13a46644289851221cc34d873e973721cc34d8c650dbd1cfe26c85ed0876178c218822b044e190c1a0873f0a8527c66f98d670e5e40f2481c04f12061242321c9f10dbd0a260ec901910e61b7c33985ed0bb60a2429686c7003e08a41158643003601045cd804f00e22094411901d1152124470b8dff1e8e34b25cdc643045608a400d80411b26367c6c78d110e5e145488186ff83fe01d2321c01f0c86364c6c78d5b066f0cdc80988f88c87007c0278071104a208c82488a9092235ec19b8dfe8513076480c88730dbe10ec11484290bc610c4115905d09de0c0c6508289009e01346c98d9f1ab634ec39782d9061a2e5c3f88da70ea22e6c3ed8daa851308ac114905d003e01c4411882711e2221c40b8d371b26367c6ad872f05b20a242af8363172e190c32087510dfe1fe46d54d37803e01c441188a9045608a482e84911af60b6458a4ca18d3631963a382fc90e705640ec843b045210a41158ccd192a383c6cb812d10e638ac6328df720ba0c0c6b982d9033e25ba632c8731c56013c096801f0a2a137c03888251046407445484ad0c822066425881890e7013c096801f045208ac3978315092221bc439888722ae0d7c03882d909be35cc82e8df6985b19cc32a86c49743007c0128cc4930b261455a8989069a270255ac34906a226424c2c98513420d5c4cc4a2d9fee0aba510c023003e32d240cc54119f5056636f88190d9605640ec843b045210a411588dd0cfa41741818a2118da31f416c80291256218c419854118e240cc28386f4944313b40ac481982b208a4115881920ba237646e84e509d637ca46ecc9109ba323240cc15903b208ac11384ed18da327463e8c910e520b64495813510c6221c829835f18e20c3c39fc15102250c5e6ff843b08620d0c6798319165507a683488fe833f15040a5415983b208a411581e902b231b4646905d18fa24ac82488e3103105660ec819f198a056435a87411be50566096801f11d2455c0ac8071041207cc0278dd31a8643f46c7419f83b208a4112822b20ba0c5c65a866500461cfc47188e92092455c14985350726)) (q (ReplayFast.packedGroup 6 0x6b4633821f1aee0cdc71384eb0cca15f46cd804f02ea01c411a82828afb06b467f80a700c21b7c1968484866f35dc19b8dfb0c8608cc29ac4e919310cde1198c99003e04bc0d68cff09be0cdc47c8dbf116e090c4168d9b09f3013c0384233835a33fc2f685db014e14c402b82330dbe0ccc19681431c6e366c27c8dfb0a2a15f47138535220915f634987270ab7137448d4535806a34a427c8dfb0bb617a45b141ad8a6a06b464c84f91bf6145408e84d909e6389c2ad88f28a6b17b42ed80a70a6206b464c85e301ce13e46fd851500ba1b7c2a18229085210dc2f4822b003600d401b8d291aee14d4713884f0cea38ec1e08591074215f45ee45358a2a13745ab44f980ba14d2154c22f1a5106b605381ad055201a404042a9835a039c2f685e309f2150a0d6c4e90132432c04a811d0096366c0d68e370e86353c00f85ed0bb6029c2988431086e0264412882322ae407407688e9062636fc35082a90562450434a8e2700061d343dc83f305fa2cfc28a8dfa855317b42ed80a70a620f3415483d91bbe000c3dc8e2711e637ec3cb90871aed1e5e2ed85e9008a1a1448084a189420a8c1d6858c8e87366c00f804b09d202644128823203a1e5c45482b1078a1d0a3cbc6410d1e1a547138e41061a13bc4fa8dfa8e8708a41138067185e07820d6c31f0d2622f2076d20911520aac07681ad0f2d1cb6189899c846708ac113805704661b7a381c65f0d6107a646e81e91be51bc6112822716a229ac12f8ad48a0318b44be44b19b6e385c2488d92890b01a483c43f190f6229a18bc11913010a262f685e30a8507f6495906706bd07961898b0e83b30c54902849082d719cc34b8920824b0204092806318e1056612f893e82570f3458f41258102019c63c8c8500d23204189843101ce10ec19f80e70232089c0a3824912b5046e33986c48233020408d8cbd02560464642805719dd046e09b8131024a31b402b8cac81031b7c0b581e50102046c1f88e0e82370564114822b090a020466481d902d607940288cf702361a8c15d830f02b214d46f986df0d9617b42ed852d087610a411285e9060612c4004892b1ee62c5c43180350e06221c58a8289094e1bc458c867b0b2102060ec81fd02d617b42ed81590a6a14b40f286a3057601440408135087608a4214822b003600dc01a83030a020c5c47988b1116e20cc40e892b19ce40fc6864317806e089418b8703162914063a084dd0e1e0c5c58d41fd8dbe05ac2f685db02b214d429681e507e20764040843b045210a41158df70a2a006c01b8035060635cc69282d91fd502060b581e50dbe02041f88ccc810307640b581e500a20564114822b090a14d466284dd0e8232b409482290456006c29a8cc5006a32bc0408bcf19ba1a347684081806a32bc65a8429086e33041dc839b166602044b941e583ca17b42ed815902d614d429681d9087608a42148225045607f42808cc91c2e383c394907900360c3c01b8303001224ac52e8b1710c602b442e450182b208a4115848503b205640b581e503fa17b42ed85350a5a10ec214843106063dcc01a9079061e0d0c28081350e5a041c4de472d9bee359c6ff89f120ce24aa280cccd198a137428041fd83fa12c429a83170e5a137466682d91ae51cb629a8317045208ac00d801d006a140409a82d90a2a35cc47a90648a03333466a8caf0e821a2c76841e582b205ac21d84310d3a0aec15e81e5068512c666482d900110c5e2808cc483cb10c421b832309e647e420a81cb130d05ae0ac843b086208ac11381e502d60c5c1a08113045208ac00d8225044e01fc5668a5f04b6282218bc54103c905ae0f284b1062e05640ec874302d607640ac8317096210a421d83030e5a17b42ed884d062a356c16c85350a5a20446c7484d8bda176c6bd82d90a6a14b46ff88118a2a2c5a3a1c5410e5a1d0c6ad83151af51d0e29a87431b2e363c6cf84dd02c51d0e18a8dff1c5613743a0868f12351cb665c831519a90796214843b09620c0c18b815903b21b7c39687431a060794408884d1256219c825853511e63f4a426ccfb0626365a408cd5b0626339a3a1c31703b21cb4218843b067e10a4258830302b21b7c2f685db0a6a14b43a18811161e0b646b384dd1ae520462f685e310211d0e18b81d90e5a04d4218843b067e10a4258830302b217b411482250bb608ac29687430035204657185428e871c0c591472d887610a42588303062e05640ec86df0bda08a42f185db045632e46568543003600e42968cc50e5a2b8c48c8ccc8e5b17b42ed852d198a2b8c26e8ccc8e070204348c93f12f202cc4b74535845208ac01c801a82d71b7c3658429087612c4181867302d5140616c8d66896307f40ac44ab887610c41158227022615041a0431782b208a41158317090b00dc00d4317999205640ec843b08520c0c00482d91ee6089401a8d21045e2972144c71d06be0b6400481fd806e3dca05cc8110171079633986cb02d71d1c377415982b20764114822b0512006c00e8317199a3254707901902d638ac39781e520ba010c6b98d2505b213a40ff8535104a209c82488870a020d7c6ed830f03f20f141f083e31a9638c42cd870283cb07640ac83171c1e05ac715872f192a4064666822b04520a2400d801d1bee137c28a83371ae6010469281fd03ca352a0fec22b0452) (q (ReplayFast.packedGroup 6 0x348400e809f012e082403a8825104e4074824881701e20a4428382d315c634b4397909681db37cc69080091142375a06dc0a5001e020401e803b007e00746c78d111ab619c46c9813b21861bfa052c00f010200fc1b1409f813e13b404f8301012e136486d84e31bed027e04f81211b2e013c1808dbb014a37dc0128097044a08ac0a9800f00c6036c0768cfb00e235cc412882305fe407445480e3232e141c6b84153813e0c04114822b02a635cc01e801a82a70c04090809f1b2e36ec02780a51bee009406d8071104622a42488e2b104a4074035822503ee03c41698507234a0382090c09f060236ec0528df7044e03ac01d803d1a4a35cc33880db05ca04846ed804d1a9642e40f182348243027c1808dbb014a37dc075803d1ae619c401d8d25004a047e861807081db02946fb8671004a089411580db00e207dc41282d3203a054c07140db8276383a052c097044a08ac01f852901c6438c16982ff1ae602940758d96814b008c08a804f00e22094411904911520a442488641103238aa04fc30100d6025c112822b01b6027c00e80250046142407182ff0149027e06d8301013e03b408f83e681db0c0406d809f01da047e075803f1be503b606d809f023e08a411580ed20ba002470b8db71b26199418b40ed9b66363c0f4804f1b6633cc09080711b66340c076411f809201a419b409f81b6047c04f8049066f018c6db83371b25027e08f80db013e0f9e6c9804f1b6e150419bccf702423f24428409f823e198c25280db06020cdc6c4804f1ee600ec04f8d14866f07a46818337009603b4090807081db208c8ab88a911d22444076433799d6385c18bc04f108507a603584ab1c2e045434587291b26013c0f4411f81b60c04075803b023e36dc69083171c2e1a2c3948ed0862f15046db8171824233da08fc30101d600ec06d8d2101d60c0401d803d0cc6047c06d806b012e089437f8825203a412418b81710a82002483d82d307cd05c670b8f411b6d047e007822711c623a480e904922ae12bc0388075009a078c08f8d0921721cfa08fcff502e20a4a06dc0db060200fc035822709ee0b7206dc3370602025c114822b01d615d4283852901b6047c2be8071104a208c80e88a90a6a427c6c788510036018c268411f86020cdc2ba80db01d6047c2c840db812e089411581150276036c28890130a6916462be8070823f025c2948507104a455c80e88e90a6a427c08f8d8e8afb08a4115857c8aeb0cdc1808229044a08ac07190e305a604542ba907b10ce455c038857d8092006a2bad0e3022a025c115822501c60bfc16980eb1abe356c3a0804f0d1e07640388d7b1046455c45488e910a223fc2be43378602025c112822b000200740128023072e03ac09d87410aea14a407182d305fe356c0ec83370d6e15f62a084d08aeb092c6b343178a0e0c5c28445358a0e14a46db909f1b65144604b82d305fe41ec6af4397844a08ac1cb45098a5237ca19bc225045637fc19b8d7a89a308941158cf3066e339a1cbc01d004a008c6d98d5f066f14a417f80e286671a3c0278c34862f198c2564301810201ac031814b062d07ae3498491055e0c7c67740ed9b2e367c7a08d8e813333dc6a38cc91b26026400f8095062603b204cc075013207aa0edc40f0836076a125c03d04950bee21d8431060221045e742339b9e178c3df8dcb05f634fc2ed85e900d203ac04085a9007e00ec6db82330b3618b431a858918a50c6e2bb8be082eb01040ba42e7808a05d2154c10702910a16682920c83d707ac65942838396085a08dc7530d3a046a125c67f05fe0a82119cd150af236ca10fc03702e906b63a98673092505d617a8a4e80fb01f400d40ed81da208a0b6c3cd063903be18981f1079a479418d40979c2603bc0ba8cd1012e00fc089c2290456017400d40ef993213a404b817519a200fc0758d9b193205b40898cff0096048c0d68d770046319c10f8071049a03bc71b8e270d421d3417e416d822606b40ba8cd1087610a4182814f046503ae114822b00d2006a04bc1ad1aee37ec33880310bb617b4295811319fe05d46688c67043e08941158283022a0aa464c84df009601c40fb8825104e0b4c80e9049102a038c07884af052600ec2888509089234a42ba839702e205cc0b68813012e053c1a380eb05ce092c43b82850c56203a154c43b085208941158033028a0c1407142838bb617b42958dfb022633fc0d68d7702ea334411990e305a600cc64c812309be012c0fbc6710062431c1484113835a35dc0ba8cd10bda176c115822703ee36fc0a0823305a6018c14181131bf614ac1878333065a00c433890e31c6e366c01986931932013c5168290850705d4668803f045208ac031801a83ef08a41158063003606b46bb817519a210ec2148347060a08cc09f8c99022a00fc01d8dfb1a52137c33881f7046b01d4412901d016908ce2f682250bb608ac07080db007e14aa0d6c17519a208a4115803d0036019c6a7806319fe017464c8049035a08d46cd817519a210ec218822704660bcc6df833f06262b3459184d1165207cc0d891f2835b14d402e81ac846b01a40d64233807a17b411285db0456038c093852a835b05d4668803d1ee505d60ba81ad19fe17b42ed80a70a6208a4112822b00c641746fd851514ce006c02082a882eb08cc64c801f025e) (ReplayFast.packedGroup 6 0x36e27180da8b9b1a3c38142ed8d520bb22e2c4dd123110c62708ff8836b00440da426388d2257208cc605086103ae3458118816b03ac05a409f84c6027a2e1c661139d025e33780968b4b0d3c55a45a18ad62f022ccc2810db516460108b9c8afb0dcc2d04579809e42820d9c031036515d601791628a6b014c8cb43dd88ca0f72115c623045503c601880f085fb1a6c17e452589c6467a04dc02f01350e6622c83988917181424545218cf20a8a28bc225107d144622982408a13189421b411f8d02047a093c045024d13d627a8f488a0301a444d44d1808a44a2259c4711df512c630d86388957413486d830289373f94876809d03310f7630883dc88771b642e2443788f6044412c443183361e142c6442988b2170a1f3c0cd12cd0f562ec824487a71e8c1fb41d583aa3cb21cbcfef0fc61f7c2e683d5112d0d8e08281488677189419bc1051fe50c0623086fb06a2161a17dc62708fe1662172c78510c10a260e1847707e508e638680e4846b3fcc16e423388aa145c1dd422b8e2a1e7c2d241eb8c0e43b20f4c7110cb506be3bf865a830f1e7c8e3417388fe189c07285990e12471a0b8c18521b905ae29085250bdd05a62bd83a102f5054e02789108297198c85e919e824b407482488d0823f010c87041198cbe20ea089c3230c3a13cc33b90b31e92180c2b1920e816b19dc2778a6500d21faa052c60309fa12ca04fc25b04ce253a04bc3a1052502561e683d6803b025c2f6843b0bc610c405a80a5012a007404f8c91014a049404b9125191a136c64280b518e204a4075824b007631f463a88a102a63222052c01d013e324464a84e7190a1d0405a8c710252049404b8225045602940758c81062624644898c8d10de14a444380e305a60d7a052cc91192a139c6428741024a176c2f4800f007e00ec64684f718ea162c48c80a50af2320461b89170d1a1a2c6528c9d0e1e0f8c87d40ef8cc6138442140b580c6007404f81250bc6176c1138c910c6e18bc05a8c8d09b60b7427b8429086205cc37840b5845208ac01f801a813f027c08940998ce20262052cc89024a10a421b803b007a31d41dc8a2b18f9027e00780330101026601880a480eb00c43388290803b007404f80970bda10ec2f1843101d601d40408063012b0cfc05a854280eb01d426c809721b60d8a03ac01d045208ac00d8095013e025c892801d01d601d421d84310092018c19f80b50496026205ac69b0ce602d204cc11f01de02646f984b1004a3f22077c225045635ec6ff802303ee01c4169882501c640744874099844a08ac397809905a6038c28380ef092226fc43740ef9ab6363c011888901e102660ec8d5b03ee363a04ac01d00ea020408c809902d6012404b809f0ce601ac21d84310d3603ac033806314ca0cfc0a58ba100e220940f48095197232cc65680ef1981025621b843107e6089c0b88d8f1a7633ac28a809512c605a44d74171835e05c46a1818719c907a604b86c7051106be6e98cf1030f14543964171886210dc1ff83cd01de0fcc6798515135d026602480eb00ce018c04c416b8102046403a801d012e027c339806b087610c40b5869b01d6018c19f814b1336340c05ac6cb0e8e1c6c05a865a82d742a4277809e823f04ec0b840b58bc610c421b85e90f3216643dd85c0814b12b4809829080eb01d426c80a500c633bc00e80eb1b12013c04f809702d6370c0f5831f10de451c05a8119030e32f205ad1251b66137c6db4075814a018c677801d01d6019c69f8d89009e01ac11381f3016a046465e8075003e0254412814b09aa133c4e481af12c102d605280671a7e07cc218801d01d610ec031833f1b12013c04f869b012e19cc2f18397224a01cc6d9882510464074454917103d6371c6e186cb0e8e1c6c32d87670f761662052cf73003b003c040803f014a36cc271800f010200ec0528d15007a357c01f8db3013e00740f488a11b5d0076052800f010200fc6d9803d1abe19c401d8d15003a027c04b8d891b6e013c05a8dc3049a33bc2558115023d07a63e08bcf046505ce24f87c10931048613c826d13d503b613089ee816b003c0908080814b003c040809f014a013c34d803d007600fc00e80970ce60d8c07680b51a1a348409d807103ee209441182d3203a22a407884910a0e2b8c69640b5807e0d8c0278a3d104a208c80e88a9092202d401e80970ce235ec090c6730d961d1c37680d70ddd03b61b1804f012e34746b38df303fe04ec51e89030676208c6ff8e0311521b2c32d87671c0e1a54425854119e5036e0ff9044814b036c052809f0d36003c040803d007600fc04b85e30862176c2f4858b024204ec6f98d2101da15e436382fb0f82165c70b8e1f1c461f6c5b84121813e003c040803d014a036c01f801d0242054c0ff8075104a20a480e904920be05cc6e98d6b1ac505ce0078081007e00ec01e80ed0bd2176c2c5801d02e6359c2bc809b1afe1eec21485e30862176c24d86351b0a12243168c1482e70e6c0b790031c061eec11c8e0a82df19c41e941538bd2176c0078081007e00ec2c5869b012e10ec11284310d8e44dc2428343229625ec49f816f02e624c420689728243027c0078081014a036c04b803b0d3610ec2f184310bb634840908d190d8e12143e083431a6618d48a585008243003c040803d0076343401f8d1d0ce2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2420247038e0615724dbc3ad18e125264a489b704ee2a824a4c28104f22522657cca9195b25d413b8a6299530a0413c893e969725dc591834f16951bc622a86f095a32b441368ca584f22922650c5f70be62aea64ec03302992b462b98ad08fbf00ec3ef49fd84da15ce1308a62824311542b940ed824203b409089fd04e62932090c27f024103b613380ec993319f426046db8cfa1b6a32cc6f50cb215ba64ac0350fbe0232648c191008d2e5628d8b94991b0844107911092f3017401b808a928f00dc42649338322060441d45998aa615144bc41a98c5216640d4894704e624ca37fc455007e010c37f408180c61a940408c8d09ad225e87782b3060a00ec44b4c8d8b3e1dca63ecea10a363e02373c6e71d5a09e4136893c962725bc5894c71a09a0ebc2c74b218f3e1102589cb2118fa2c4a4b7cc7112dd07ae06781ea990b32144ba8c8984d62b42642c26d12af0a044ab4c818a9a2d5a63ec34b12e925c6066815092bf18a4878895f12e131e6122801b18eb17540b2495f84ce09fc4af4971925e09b4499496f92de25c2638c355069e2c3a00cc015003125be1a4896e98db04147934c67802e003c0d34c65820a3cea625c4fd01a241c243cc8d510f2098a61ac4770675308e08288a2982b40b410e43e587ca2ca219bc62508e20cda606ce3f0dd92d461c287ec96132c245a843e987d2410247bc45311ed2c261348b0882c305842204bc1806608725d0cb43166e10045a84ac581a61db60c5823c82c30fac0b043e585f6114c24e847f0c4e423c1f2805f1146039411287d302c211041689187047a30cc8314131a146396c0988e78872300dc043416182c20e422fdcac504ea30921c8c76d07210ed622585fb07692e760ad8250973719ec3c340d58c0e062c06a482190420f725bfc7850b7d28b61618a2c8aff11c42bf40d581aa08fa5b8c79b0f4a1b8a5b1c4a71f3924e641d893900351dae352876a8fdb0b0c22487ec9653114c8564b19a01a1b2c53245178c4a181c28b84fd200a1e72575c67f0dd92b8e3d09168909711e442541b98ba606e22b6c56d0b812b5656a81350276397256aceab025a3a3a55ac47120451f9623887e481bb00cc06e4a658c9e1c6a062c0c50dad290e1c683f6947b1be41a243398d36196a168c33905a128b623186fb0c221082515c3030cfe2882192c03d0a4103a619280e8944300dc1514a1f839612148f84a138ac644d2504c6990f5908c6022823091bb004c00b808682ef0c24182803d02ed1dee2ef852c8eef00f401d83b88c8b1dec322877681bf27d446e80de940f003c0d049f5802a003c06f49f180663ae24f7c45713d527464e88037077127ae0c6815712cd1e5e01d879693c719ec37749df859a2baa4e8c3b9137e0a8215ac3870f061dfc15a49c98fae418215ec2bd00ca0cfa43dc03b007a0efa15ec2bd06850b4605182d09033181c22b88188f3b189443d462b8916115c112860721a6145c0da879d0c551cf62a185030e79055e4df8157077126fe1dc86830779220e31288829073115c0cb83bf007a08f20eec06703b9147641c851c90ff1fcc11c432188d221fc190458388e6160a4dec8010ed1266e2388ff292c3180c295495d8f061dfc316495b8c4a3fea488c911227a0fda4a7c80706f5162e2f385d90b15160e40188328a9f153c1a984690df6160a49cc1c114051c5e47788e4857b1c5c15e833e893b11c424e49218d461c6a48dc83b140515a62b4879b0efe1f6a48cc46d122f13fc32d4911870e0fca487c62500bf423c02f8ff287ab11540cb80d304790e8e22a83a305e60eb41ea48ff92460f72353c56f0bdd165e311822b03d2165a144c6570d3d01860e1806105110aee312908f0e0a3fca030c3f70d4e0aec030825091f30e1c3d183f491ef11cc24e48f5852e08ca46ec01303b9234602d82bc918715dc7d048bd8c22098a444c2c708f6222206cc0d90c0e2252453c1dd11370e240ad83b8912f10d41e048898e1e40c2441c42d071221ee41d8ff290ef071410b48738f0a06541df469f8d3e1eb20d7c841035e0efa321c4550c860ee2382c1bb107505ce072870502e50b3e16784fe90671c34419417d8c4646a20bcc05700be0852002c17d000a05e2430c1c50a1121762f8900090a31f5c1658440872f115414b878307750c861cb832081270704049484d80ae022a425c7f30f46390a420c2970f060efa41fc03d01bd159e0dd85669077043c88f48338c46165a1e1c3c3042d20a614a8191077d209e7b78f23079a3eaa40cc1971d9d205643d88569027019415d48118c1217ba407d0170dc11fae0c2819700351f8e093858e8fbf060400d47db87161702142c28501351e9e1dd83bd00820a8227fc50309fd1e7e1c4801a8f3b061400d4797807a0f023b3c03f09ed0a1e01e82868e8743b47f2803b22011cfe17f83c08e5b1ff411c470985e60f02381c8c311ed1bfe32183c08de31104165865a8dbf1dbc32d43a388aa0e8c50346db807e132200cc01903b90ade02d82b68d8f189c23f87f08937181424d46b7807a290a245c457091519be033801a8c77049c150803709ed0ad632d863b056a0fd2321c435061519061d3830a8c771e743d3865a8c5b1c1c385865a8c57115c7f245ed8c3a150a2f4c4691425178e1f3863a86031fdc1804169805a05a20a5c4ed0295) (ReplayFast.packedGroup 6 0x3141a287850e9e1d243db8171108a14dc4b084bd0c5a220c3b741718dce26dc0cd40c582961d2c062801d0232048428440c58f7a007408c814b02421d3c22a87490c4a05c41d18ff3140610bc0338309018a464a0b8c01d0296106c3db840f0f7a046409087490e96189417682cb0c5a0e2c2b4856d03ba094a090c74f08aa1d24383874b0c4a089c27b84cb099e14dc4ae826f02e21f2411982970c5a1dac3ea838b077a449c0908527061210bc5ce90dc82e31d3c3a4895d0f6e106c0b8812109721c14316417184de12d43168a03110615b444e412184de115448083b7060a05c4090414b803a18948d48119029607543aa87570312067429c834e833b18942a185e503121ef43db841b05da1f6c165819c83ab00740c48119003a189421d814b100e07521a7c2cb069e134c5ac85ab16b5134e2da85af16d50d3e2b484d305710b2e3c182ca83ab222431291a903aa14fc3378b4b0b6a2c9c5a7834f12f519be75e8f871cf23d4c7c584ed0e7d10ee35c86bf0f6a1eec2a185e50fb60ae20cdc19b02410bb613784c285970a5c34342b98cb60b2c48c424592ea06be13f8930833b1cf425b414b8c4a46a422a84cd0d86150c27b84cb099e17942818505035e24040a5875505da1ef4207826f0f3e0f04831825282971d6c0a5819c835f1e14122824e833b1ba448084c9008606ba0a5c7bd0f6e1f6c23641198232052c00e819d0e960ae41a2d06f0c4a1bfa15cc19d0e9e1c2c387874b0e92052c3c28807003a046420787b705722c4c1a287070e161e14312853712c212f47f9842d0dbd0d1629f8f891f1e3e1c73c8f8d1ea61a543b184ed087506760a5801d031318943c285430a0a093c0ce81890cde280a08cc14b003a201c31287850d86132c2678245049e150c27b84b9195e04642b2862c849f17942eb858c848b06540c4889d1405052e00e8245068a1d2431285430a0646a43a8814b0dea1e0c33f87c9049e0c3412843458e9218942a1850323521d4437a867d09ed091600e8625068a091237fc30d04a50d164cd902b06ed0bb648082ed0efe1e0c32d42ed8c4a0bb2122c807195e052c00e8457068a1d6c1228509940625741d2c30d0f910d1635f87bb0e961e9c1c586fe848b201c1228cae85db3fcc127c42d08460eea122c14b003a1b0c3ad86590d86115c4ae889683ab07e40ea8500836b013c44c414b82960074312899b083606a20a5c625044e007422b88070f7a052c3a783772352150c284847b0bae17ac28282ed00ce0d143f58435078220fc122414b88361edc3e087bd100e115c113801d0e3a280c8158897029606d4033824e82972c4c1d2862f1f1e3e1c7c68e791f021a340a548978c4a3fcc2168a0309ee132c267812711b20f0221dcb5708762c5239fc31f16451c161c5876e8dcf26dc1dbc455112d00762a0801c849f115c303881881b3113c86b401d803a0364403848b1ffa06a20b1c4eb02c5027e314809e81b3106c00e848b100e06a200ec807049e0074373895e803b093c403873f01b2043c085824f003a201c0d4845507aa1b6c3cf891708aa0bcc1db424f900e106c4af801d01b21ef420d8807049d0e8e06b826f0a5d093e087810b035211541ea879f049e1fac1e0424f844e0e8c127870481b3036441cc41b100e1cfe10e818d195d0366403895f021e042c39f8807003a03643ad81a908aa0f5436d879f1072245e3f583b89073092c1dbc3b704790366087810b0d721ed43dd875104660a5436d80d88e7f201c4af87c10f7a201c00e810b021e1d6c0d483d50f3e1fac22a873f04791c16179870490331fac7f245998aa615142cc4659831a087200ec01d100e196420d86e7843a06343734659883624cc10e42038cfe1bd206dc6a516e2135a00ec80712be007408788070c5606a200ec80712be007406d8539100e0444085810f06ee2c4c32c853f1cf23e1c7bb8f81040613945074659900e1eec32c88390db5036e403895f0f82201c00e81110216043c1bb8b130eb632bc64c87eb0a7e036a382c4570fd61e7c63c46ff8d721afc3dd87510f4e10d448b44058ad610120d0c1a1216d1a9e35486e28cb31d4484080e1026225242cc854518fa3e222ccc94b04f226e229fc599190225da29cd04d0982420c34083be81b73b8c73c80db1f010e961d284c2896f285451f85b118a909be02286fe813f09bc04f862904de24bc139893c813f027c130892c834309dc1358a4881b31154085879f072e0ef40d0856d01b1007600e8807195d0366887842f1231007600e875700c612dc29f84f7100e115c3aa80d9022204341b3879f13d6257a06cc45706ee14e406c90f28a7f1d5c03184b7100e1d5420d87bd09ee14e4088895e8a73115c1bb80d9120239b408587eb11060f0225bc4f7074b115c0cb803f0479007629f85390c520e9432c88070d86106c3ad86d5003a12dc10d87050dcd04c609890a3026604f472c4659900e0e940d444b78996004c36184f7096e19f430486a70856115432c85ee8d4f004c36184b70c121a9c022804310321ef41e04819802612dc02180450c120ee4353c43907161a9a36dc4570f3e1fac1de43a58db6115c361875b09ee415c33e84c90a5243b2051c457044a018c11e90ed074a176422080a30fd51b6e40c819708ae1b0c3ad84f70db608f2550c77701c5032e065801a880b)) (q (ReplayFast.packedGroup 6 0x1b43da87b10f721b0433c86730ede01d4448904906461ea43d087db02da1a64468830d09b6159c7d283cd1e5e19147b8416d8d3201b43da87b10f72197436086790ce619dc29f870b0ede01d4448904906461ea446887a1061a05b42b687370ff105b60b682551e7d05b626d816c84ab3e847e68f85073a0b6c147407580da1dbc385853f0cee19cc33c86c10cba1ee43d886990f6a0c3419187a90f4223442df84db04aa242440e80748b7f0c342df87db0ada1dd67cf8f190e730f347b145bf9f423f3479f8f1b0eea3d922b6c7370e723e0212ac69900da0c8c3d488d10f421b04186876f0e1614fc33986790cba1ee43d887b509b6095442f80758ace01d40b687db0e721f741e68f5282db0024018866f052501d63b784db0d3201b419187a911a21b04186870b0cee19cc33c87b90f621ed40b6856d1ea216fc1ab80748adb0c342b645678fc6159c7898f250c8a3c023f1cf2b1e2a191478145678e721f8c3ee42558ede136c34c806d06461ea446887a10d820c34385853f0ce619e43dc87b10f6a22a412a85670ff31ce43ee87db1ea60f343f1cf0d07463bf23edcb3b0fee2d222b3c69900da0c8c3d488d10d820c34385853f0ce619e43dc87b10f6a159c7ab8f0f0fba3cd47cc877583ea0f341ce84068acf0c347b78f23061a01544138b3b06a20aaa12ac8a90ede136c34c806d06461ea446886c1061a1c2c33b86730cf219743dc87b10f6a05b43ba8fb11ea2159c7ba8fe11e520e743bc864904a905b63ee8f331f263c2c7aa803103ea05b23bac6c1061a19cc33c87b90f6215b60048fa51fa23c7c1ce84890ad91916018900280db1dbc385853f0cee19cc35f86790d8219743dc87b10f6a1914036877509b63a340048e7d074700c42bb839d0746400a3bac7b50f621ee432e86c10cf21afc33b853f0e161dbc339864500da3a2439b8e8280db13a427180091f763e741048023073a0a4c18e885f10ca219c1e288a9120a455c3ba8649061a44dc7af8255009e3c6c03682af0e720454187837f1e11191632284e31f3e3cf47e3830d0412008c78c831d078a0f3489b8f628c8b39fc7498e6f1d0e15dc1ce80310c8a434414943818ede1c2c29f86770ce61afc3dc87b10fc60e040a287db0a5e303a3f1c53f0cee19cc3f18c0f123a14bc019881a8fc71dbc385853f0cee19cc3dc87b10fb7151c3ed8fa51f3a306428d858f1d4a00d40a2881a8fbb3dfc7bd87371eed1f6e2a38b628f2f3ea42bb8f9c8edf1b045b0474b91863ed239fc275158d1c4e3fc8c628e171afc5bc470784be2c2a382c27714ad024624e809108a20dea37fc5fd0b1218d62ee86348dcf3f442bb8fb88aa7154c4e5854513a5154e2a9854d1861159e2b38fe08dbf319c5a646db8aa2155c4e3466f80123f641ce8faa8bcb46642804017802e281a2dfcfe11f623d447e5839d0062400c432830d20be3ca42b6c1f50815159e2bb8fca8a7f1b0488a853e8a1b17f4286453f96c22ddc2d785bb0b6a2dd450d8b6f0966144429ccad90a6f0984537443b8db22c721d1d0d10c890db64ff8a6f066e098456c43458bfe460c31a426f8022003c0418c1483370e1c20685be81471f4416190f704c500761d187fd003a066c1a2845704de125c1b6874f081e028c05d8141037210ea051c149020a1204051426f803a46941a287c10f7a00741d1875b04de031c05d824b029e04041db4527881e23e2284c14513e112c60c18566812f17f4258402d805a025a086c10d13bd0b3e38982ce823b008c00440b1823a02c2210c465084112f60d58b40876f115c3f5879f07810e8e1d1801d033612f21d1c01d100e066c1d1810501d90e8e00e83b70e9e0d14403819b0f7a0524076862507460cec2a1842d084614143cb80e289a711945d74345803a0d141b98971003a066c1a284bd86e6201c07684b9820a053a25ac7dd16f50d3e33a88f4868b0d143a7819b003a05440a78105020203ec14d80c70536257436d429b853627e41398a48868b00741a2837503360d3c082810101f605040768457080b1fac11e434f803a0d140a48375033610141d1834e880b05240dc840508ae02ec21dc43b1406019c40c443b96aa09fc13689f8880b03b4312833b0a8610b4211850515410d1600e814f01f604040a883b708ae031c067879f068a055a1dbc807003a053c082819b01d90e8e312810523510d3e06780ec868b1fac550429b84c2099c4f642978a861414071419b8836007432c819b020a201c568426f82a200720eec1950f0a1f8c137419b83361d3c1a2419b803a201c14b819b020a05044b38ad08337007414b8373100e06e4800834f037244ac172841b074607542658539033615a40ee861d19220a6c39e43a3837240041d18c6515a10e8e0dc90010836052410e821b0322060403380e303c214143128542869f46a43128ad0852f0a5c403801d068a04148698ad0868b053c00e4297803a0a5c1f38807029e041456842cb83220a541dc4297883600740a8814f013a08740c8890684df106c4394233802a003c07141dd883618742b481d50e7a066c3c1887a83ab0604202419d8c1a183c4b6419b8bda135446b41898bc217ac2a1401d907200720b8c06709ad052e354865a82432f142d58bc6823316ac60f40c5960e16ac582401d803a201c4af401d829604643a5801d0242) (ReplayFast.packedGroup 6 0x17842ec876b0d420aac726871f00050aae10c86a1055638e46d0865f009e13b43d542ab8e3e1c9c70a42a58a3612b214fc65f1f890a3e27084e71be90a1e076889f050e099412d8aa6850f2bc41388a5484ab10f4219834108720fd47108db91b2a376470c83cf0e520c545d888af20de0a92127c7270d42371210cc7d70faa1a1432d41ff8cce15dc28984a883671ad483e87411c31060e3eb87d50306196c34486a11ffe41f470041838cfe1a0c0c1868f1b3a369439a88ea8307104c7f38e3c82f7014c189816882eb279c36c89d482d7114c11e41698d1e43020aac45106e2127a08ed08f05b9044e23f89bc81b713f482a40b5990a2c244be408180b200d48f7406b8f6a002c0358081008600e43d887b9008a02d41df84d9061a0864505866f09d23a6c1ce8e70816b08241008e66810301ac26c800b0f721ec43da8081006a00dc19185e50f52136418683bf01b6136c05a8f3e81b719bc4138b2e816b163c7e68ef5073a01be2bd8b3480d71ed4037806b0103020474484db1d1d020627484e31f7d01ae26c816d098a1ed434c800b00de1b1404084e90412036c03585290e8e38947c88ad51d563f5c05a801f12063dba035c0db02da002c3dc87b10f6a1a643628e2500d63e443ae830d016a150479188271ede101c766804d111e0c4c7a140db82da131c26286030d321b1400587b90f621ed43a98e251fb2225418680b5026e209c08e831d001102060b684c7098a180c34c86c500161ec43da8e9b195602d41868e771cd607d402a83cd010206b43a688951d3204dc3498e71073a101c84a82b081031ed465580b51cee0c34735805502da131c26286030d321b1438e8e7b010244943a386eb1cba2b5474c8a4f03b20b6473840818f6a39dc0058e7b061a39ac1e6805502da1a64362871d1d2e1d742a08e611d1e22541898129055621bc443835f05a60b6c1438e7080df05b434c84d90d8a01bc191881b0f36168c316813f0e7901be40d816d0d321364362805d011a0c8c3cd830d00de1ee43da80db022605542a080fb225e085c3ae86e30cb6006c3eb817f0c1202020aac14d0227136419185a3109e050c39e40db903605b402e808d0646167c3d8858f0b12060c06d884f028606e206dc3ef029901be0b6869909b21b1426384c50c0601bc02e80db112901be26c881b02da131405f816d098a131c30187b100ba0c8c046902d1fe101ae1c982a30cdd002e3dc87b51be237b4005806b00de13a47d5406b8f6a1ee46f8800b1bda01ac037c1131d0101ae3da87b902ea3c540f9806b001637b46f8816d0f621a6427781ff098e42340378fab02463b0403180a509ad01be3da87b91be2002c3d8806b02ea3c540f984ef03fe02d47ae8fab0f6a1a643d887b902da002c0ba84ef00d63c540f981ff211a055428384c71bda37c403785290a463ec489385a309ae018c29e8ec11f661a4c39086c9063e1c0c380406f801605b427787b50f621ee403581751e2a07cc0ff84c70d3242340aa85810c0601346f68df11d4e225400f816b00de168c41184d72412018c29e8ec11e623eca0aac06b1e2a07cc0ff84c70c063ed40d9804d1bda0864777890b049e3fc449a802102aa177426b806f0ed6018c412912b20a21b2c0bd816918960e4c2688f3883ff3ed40218045077e08647778f390742289a0d9c5710af6131c0218eee82eb002c277830c826f0bcc093400b8f721ed41478e8100163dfc09b87b50f723e843d88fb5051e3a0429288b7105a009412a84f91eba05d402682ae82eb0d14037400b8f6a1ee47d087b11f6a0a3c7408525116e20b4012825500163c540f9804d00e5002e3da87b91f563e843d88fb5051e3a0429288b7105a009412a816d0d321e240d5830d0d86234c7ae804f00163ecc2a08ec1024601c2005c04f1f563e847da8525116e20b445989052076407c45688a9004a19b43a58def1bda37ac37c869303663ce414f83930ef2192c3b087650cb6002c777817500820ecc1d384ff054210bc428400b83fe4084002817b0b8e01bc2fb800b0c16153427d88c70b390a7e7d5874b1f42148414f832500820bd4753852f0b1e3ec428a872118890d160f982af91a63c520d9c02503660abc03882d3061e04541bd428f84aa1ed43d887b90e963e847da8fab051e1654191428f851e18bc2de428f8cda232480e84a922e2144c28a80311f623a9c1258f3884ab1ee43da8fa109b63eaa0b6c16d00da1dbc385853f0cee19cc33c86c10f721ec434c87b5061a0c8c3d487a111a2095426d800900620a3c1a288271e463f640fa831c868b1f6c1d18f21079a3db2147c76f0f6a1ee433986770a7e1c2c0b686c1061a01b419187a90f421a64468825509b61ec47d58797051e01d4036913107010a3e37f8b6e84ab09541478345079a3e7439b8fa0868b1f6c7df85510a8e2d0c1a28b3e851f3d9439b8f5e84ab3c6c39b8f1682db01b4385853f0cee19cc36087b90d3205b412a8f9f061a0c8c78c87a90f42234439c87da84ab1dbc26d816d00da1c2c29f86730d821ee434c830d06461ea43d088d10fb63e947b483cd1e3d05b63b786770ce61ed47e584db1fa901d633b86730cf21ee43d887b500ea2244824816d04aa3ec47a88fcb0c8a3f8212ac16d0d3201b43dc86c10ce619dc29f870b06461ea446887a1061a1f6c3ba853f0e16))) (q (q (ReplayFast.packedGroup 6 0x654356868f03fe3672294c28504aa1f5c3ea824b0cfe1c0c32d871d0d121a842ad8cd687231f5c3ea8dfd1c0219fc077c6a10cb502de1428255032a1c9c05b8dfd049619fc37f8203198e052c6da82d31b2204d418a828a816f1a2c1428727032a198c35688e3203a23cc41e80b70d6a3f742df40b7832a1a2c14287270cc61ab4471901d11e6239440b805d006e09548b88001016e092c33f86ff029632fc0778cba816f10ac2ec8cd3010e02dc68042a58bb2179c2c58fdd0b110a86037828504aa1f5c21e87d5086638a46fc824b0cfe1bfc667814b0cb636f428a8d990d4238b41a08315164901be14282550fae1f542ec85e705420a940378df91c5a144c350865b0d0638bc2c485770bc2176431b862f188501be2948e010faa1f5c350865b0d06381414287330cbe017401b8255032a10f42f585d90bce16243248d910d1e1ab4473903b0dba36d43498dd523123514037820b02b60e440ef89fb003501be6ea842b0872347c4df839f00dd1a4e14281950d26347c317857b03f6171a36ec7330cbe05ec2a08cf48c931f543eb86a10cb61a0c70282850e66197c02e8195226e35b41e2866d21fa2f3c6a28e090d1a1d8c2cd91328c7722d4196c32d031114a6142851309530a1412a85e10bb218dc3178b6483ff12143878c44834b18ec0ff402f8faa1f5c350865b0d060954347802f07fe442c5b3402f8faa1f5c350865b0d060a140ca802f217a427a017c195005e00ac85e8195095215c42bb8cdb1a5e1d2c0a281a4854b0a1412a8195191e144c27b8b5685430a140ca82a1192e323c34582a5190e14a4637863b11e514a637c8255007a0622152c2850542323c28987210df21b5412a83470eb6313a150c2850e421be436a8255032a00dc15282a1068e1d6c1f783470cbe017439086f9087a10ac21985d90a52021c1a18cf5090a05ec6c84087827e02748728087003605fc7f24529868e1b5421e842b0612331c28c82df173d0a86152868b050a1c843648255032a0a8434185290c9203ac47088e511e2205c36e8cf5007a331c28c81330ab91b76380830f063e12146c84649854a1924142463ba03a18ea324c5130cbe1c84364819501d61b7447145298e421be436a85d90bce36d43ad8dc90a261d4a150c2a5006e0a1439086f90daa09540ca87d70faa196c150852905e636d43ad8513099a30c2294c03705420b4c32f8285032a1924663851901d61c5c2944649806e0a84169868b0cbe0a140ca85130a5223b431dc8e3204d0a9601b82850e421b2436a81951bf219a4289863b1b7a192415086b705a60a9466746498d0638bc1428df90a2609542ec85e70c9118ee6fc86f904aa17642f383470eb618ec3418e2f0ea716242bb8c448c77065412a8c31068e1be4219814b0c76366448f83151785168e2c485a28e9b013c0b4474b9baa379c41e8fdd1a350cf61d6833c8e8f0c3c18a848519051ce62438b4e89f3431427c41b7825a013c0db4737a2e2403c84c466f8d521b3c2c842858cde0a12391c8e3004d19be2688e111bea1f5c3ea86831fba196c6918689064d080e3eb82028c9316242bb8c46850b38746fa85d90bce1624337409b8cc6026c142901d0c924422152c80f05491c2e17981df028a0a7480080e08e071f5c57546ff8fae19fc17a86f48cdb36d421584330cda3752375c22f14dd1ae635c865a8d6b38f41258cda83bf0bcc0a281de8d2710ac2ec83ad042206940d1814521d919be2bb8b6e8cdb1264333c48716a90a9601582a48c9701c4412901d0a491916040811c8bbb144c28a85bf9a56092c65845bd9c5e168e2bb8c388b3f44c45aa41a5806e0eb410888dd034916462f08433023916061fa90a68afb0f3c5a3453d9b321e2421984391bba0fd41e78b44865f1f5c3e9832f1241148e0208afa89ff1f5c3ea865a89b3081443542558bd61764296824b0a55087e297904c832b13642f585d909fe14f429189790a7e065410f81450a624134147419589b213fc29e85230a7e0a3c26c84ff0a7a148c29f803700ba023426887d70bd610fc2f085d90bce1a141188219216641340a5876b0d4206542c684a309ce09522b6c3151655159e2738db88a7f00dc02e808d12f2134421e842b086637e4093868504620864859904d07ce052c350819501a215f46cc8e2d1a4e333c2978dbd06820c54708872f045e2a2229ec4ff09a213642768df9209a14bc1a2c4d10d0a052c6cc8345024d14be2f585d905ce04dc29845298d921c7c370452389a20cac64b4521879e0804203449f993e320c21e84330682127c643451b8e52014c0ec44ff89c2134427dc4db1c21134633c8338893f0c5458f44918e661ac447188e9203a455c2098db51a3e351409d859088270094839414b8fae1f540a543ef8a26313a1d9c6b5074636e483e8e1887471d043938dc4862304ec27582190d42368483e88e922ae0c42195c4e71925093e10c824f0cc20e8c6e484eb1e99093e19584eb0d621d04127432b9b721a841958e18874f36e448984911c32150467c43a38cc238721c0c6b1109213e21a2c2d30432013c6de86a11c5a0d1466782ff1c523844391813b03b10d1610c86a11c5a0b4c0278dbd025a07643978e1086731f5c3ea8338807b00f4179814122010c9600f802119610abe6ce8003009e13b444c42ab84321a143eb85eb087e) (ReplayFast.packedGroup 6 0x48e300863881d700cc3b340d98e7614d432386e0816f0f3c18a82ac810f016c50e40718096048c275807080df041416e40698cca1ac2028d01b08ea41d2022c75b05662e5a017c13f041e021402d8f3705b900963658a650dd9008601884ae800b1a948b24003804a1a1411882190726000c0108dd9000a15c435487d70bd610fc2f085d91b2a42cc3b58c9309b23882002c003000a134470840058006009410c80050d423862002c003004237640178fdd1a460804355802504620e4c09381950fa61be40028db90766239c82f903b0816171c24184890c5238944058785115e2402002c003004237640178fdd1a46080401282310726065409b82e71996385407588e320a208bc002402f8006009410c8689032a38747f38003004a086411883931c3a198447190df0ef21d8c3528e208043000c012823104321a1409385d90bce0ebc2918e1d0b1a348c480857b0a5e36e42688e110d42386439488af18ad000e01282190d4a000c01780210d5600948378230800700bc00180250d0a17642f384a300a100be00180250d0a42ca015c637101500860018025094a13c429f400380560094034800309a20d141738e28800700bc0128045004a1a140a5806900060c446c54003804a086435083a3046201a4342814b004217842ec87d70bd610fc3b5802f075e00ac3448195009e000c038915711d2093a034c0250056049c1698219032a326c12582e709a21a846378c87192e0e8c64f81350e8e0a2a017c02504321a143eb85eb087e178421985d90872021c0178c8b02961dac3508c8307ea329c1e7849e805f009410c86a9010e00941a28087004200ac05b824b0d56008401282190d12049c1698685032a1f5c2f5843f0bc217643b586a1074601bc03480d91b6237940178d8c81b303646c581b311d2455c0f340d9809e22646e681d91c9902de012812705a608646e08de11b3a1a84155804f03b238e2043c02b004a1a143eb85eb087e17842ec82e719363784268814b0ed638a415582ae808b14bc0228900804300ac09d812f1b82092c65f40038d5600943428195004201a412580031a5622642918de080d300943428195003e0c94291806e8057009410c86850daa00ac03484d1010e325c3998c87087a10cc0a586a119061d6c64f83410ad902c60498164810f009409386d5087a10ac0348309004a049c278897901a24132034c4d1004a14bc48082310d0a1f5c2f5843f0bc21764043402b8daa009410c82310d0a1f5c2f5843f0bc217640158069043e14bc35d8901010f01143b5906e80df333c65d8cdf036a330a034c02504321344350875a805700940348345004a08c41c982190a5e2404022806f0e42021c350802a810f1a5c34c869d1c9a379426c8da080df00942978901008a01a434284d10fae17ac21f85e10bb2052c3b5853d1c6501a63998069032a2d7a034c025099a0862022c0250d0a01142ec85e709410146291858c80571ccc3908e2c804b021c24280690c76021c0a5865d00a213440158285032a01bc6fc8dbd004a144c256813b0e762cf2037c05100560a140ca873300de19b4142802b1b6a04ec0288733010e052c32e8485061e44dc0ca90fd07c63824346828b09220b4c19e408780a213440158285032a021c05887330cbe02dc6da8d9102f6013c67a88430a82380205bc28500a2065401584d1010e02c43998413203a238c2e681831b1502c66fc8dbd1b3200943348513027613e4256408780a213440158285032a021c6fc8d99004a19a4289804f095a22dc416807109a200ac1428255024604bc67e803d199d021e028802b050a09540ca87d70fa61ccc32f80871b2217343a688e111ca0c3c45488170952146466386b7007a193c67a85790246380438d874f0abe3834314859f06ea2602043c19500560144142873300df4474209405189a200ac1428255032a1f5c3ea84a900de37f471480250a2a198c66980871c721a8432d86831c7a01446ce868f009e026c6e0803d1a02048c395409b8d1e04ec3a0838080a301bc3ea87d7010e38e4350865b0d0638f40158dfd004a0a140ca8069116a01446e08d010276012c325408780de1344714802b050a10f421986f90e4e021c6ce8485013637043ad83430276041c4bf409b80de021c6ce84850df20cb2043c06f050a12a46fe851519a6134471486630056009412a8195009e09344218d01007a3702037c4a909a200ac1428255032a1f54125867f0dfe1c0c101846d02961a840378515199e335c65f8cbb0cc60c5a037c67f0296095437f84d1005606546fc83911b6a0ccc6c8402f862a06da015c4d1050a095403782a10056326c647824b0e0614a4637871d0d16156a015c28504aa06543eb87d50856176401b805d016e0e4415285291c721a8432d86831c7a15dc0158cd3010e3404058802f1b8204a42e28d9d090a0c3c04d829d05a60a2a04dcdc1032a0e4c04d8d2b075a378406c8738805f02dc1c885290056334c05887d50fae38e4350865b0d0638f4331805d006e0a1412a8195116a05140ef82f31b3a0a74070802f0726063404d85dc816300dc14282550bb21d043858dc0805702dc1c885290faa1f5c71c86a10cb61a0c71e8577054a198c02e828504aa06543e9802b0a2a23cc80e88e303fe1c743a0871b1b82150418788b51a02367402980b083ff)) (q (ReplayFast.packedGroup 6 0x7f200fc347087a10cc1a0801f0006320c6ae8da102c632ea00fc0030d1e012c0268c7f1afa32dc2758315003e06da026c66505b2016c637404b962a2c3c2758315193d01260018d751c22325c6678e2d1b3204ec16c8fde805f000c21e842b0606436c127402180d6000c3ea8075004235d47088df9005e0b4c04c8c9709be04ec0fb8049009601340278cfd1a9a36642a083e10d520afc716846d020e1cbc4e54099887a0d1c215800306060b4c6ba867100620a44433904b0132084469384db0ae9026601985e108660174044813f09b608d2017c06b004237e470884db00d600846fc80031aea384403a80050fae17642f3809b1c5a1cbc05b802f0dea141c04c80f11162205c3de8e2f0b1215dc3978807180a0d542ae402f80d617642f3867b005d02de3eb85d90bce1bbc4f18f4f1c5e15dc61b409b8fae17642f38749201a278c017cf4f0b79008603a8347000a000c3eb802f001237d401880211c321a2c394809b051e095428386f50cf61cdc70e409b800600246fa803105a641ec82488e3051e3d02010cdf5000600243eb87490042324c272809b05a61bcc4f185071c3a03c480e88e30b8602a63db8e20813713943a48003001200c43eb809920f6141c43386ed209619ec2928e1c80430084001843d0bd610ac2ec852d1329008602e843d0bc210cc2f3812501360cfc28090ff0041026e01984390bce04fc04e8c8d011100be0028075005e13745b0405780760b5a017c741000635a433280a905a60b64663802f1b22015c647805b89d6008c04d40579b22000c6b4866508561764019828f02f633d402b813f0112448c1088fe4805f000c6b480a905b2331c05b8c8f0066016c75c808d051e00ba05bc5e1086613ac28082dd046a3d2c08881f88153000c6b48741016e323c2758023015241ea05bc43d068e10ac00180b7060600cc08b8e010256364402e808b022a04fc28d8cf4825700cc21c85e7010e016c75c83df02ca23ea08bc43d068e10ac00183030066179c3a48125022e1a8c367808700b63ae405e8e9e824b1f5c3e986a10e35045e1a3843d0866150419f40b7851e2c5203ac06b00ea37e414780031ad237f416d843d068e10ac1828b1480eb17642f5852b068e01ac002800300ea19a40928687016e04ac39a811700120a140188fae822f04ac00184dd022e06946c0412b800610f41a3842b060a1f5c3ea8d751c220b6c289873b173e03bc3ad40b78fae1f5405b41258f7a001208bc7350cd200c416d88be80eb385471484dd0f7a38a400187d70faa1a1c71e8075016f1a2432d4075800635e4018873680d71f04002405985be32da010d0fd0b51001602c8e570bc210cc21c85e700d638340028d590b52166c2808dad07fa0f645fb84e109c638d41918caa800b01ac706800509b63892002c0591cae01ac0028e350d361f5c3ea865b1c1a17642f386750b463952002c0031b0e38343388031000a1f5434684e10e6e0c9c84c8e551a6a238c1d8815b041a40740928021007615c45cd82e280d702dc34d8e3500d6016405b86a90d3601d46d68117035a32aa03ace571c6a36b46ac859b07b2224c03a87c2816f016472b80031b0e17842f380b71c6a199409589cf11c222a41538d590b5245742808dac854f016405b812b000a06b465581170d9e36b208bc0031b0e395c71a8665139e008c4749157009e045a0d6c495000904ae05b806b1c6902de3eb87d5016d016600283ff00b2002c71a405980b201ae2738e2480b30c342c840058006361c6f88005195601ac71a866500b20c346ac84ed009a02542f28dac80b301640358e570f8a38d46f880031b0e00146558dad235e0b9c43684e52092383484d8075891a34d202cc059226d01ae03587c70cea0ce2035c7d70faa1a640b6865a80b301ac02c8501086610e44c3830d0f9501ae02c814b1be2000c6c380051956008c33a86771caa383480188672096149202cc43308720fd418683f2800b37c421e8433087206b46e8800500ae016c02c8d07067e36b46ac83f3062604aa002c0751b5a00143e582a70295001603a8dad061201ac03a8dad06121f5c71a84e11c1a00143e643098866178408e814b061a1f2c153c6750f8d02de33b865a80eb06b405b8d5900aa37c41e687d70faa0a9c352830900ea196a184c7d71c6a1f3421891651c190a9e6ac82a71be217842f38e570b52166c25e40b79be206b46e880b710e220ac1868e570d2a0f3c3e587d70faa41b434d85950f2a1d8c72a86750cb502de1868e570d2a02dc29a8e510a82341a0d6c1ad16c10b9e21984390f1216020d6ce25035a136c70641ad9c4a0b9c2f585d9007213d440d81ad028a14c2173c4e71c690b8e7068e470006361c21e85eb08561764671830b0a660b8c5ca415f82be40142118fe483fb0b640fe406d8d3201b436240cb8de619f429640bf817e032a157c0c7119d0ab64fc8a0d04be27b2155c1031e750a961a984690b250a862388154814711a4051429d8db217a2142c00300120b6c6dc424f887a093a12ac663006218c2127c00306090936042814e84973914440421f88a61262101c473040508662a9854b0db5080e4008a1083ff129c7c241e78f7e163a0efc47f1df506d61c3847907a506ce042821c832b11c450c418388f2149a09bc5ff213904be23883ec82530dd42fc41278c36) (q (ReplayFast.packedGroup 6 0x13a44bb80311b32008c1738e32806317ac2f0814b090a19ec4668e290e762d7a014c00d1bba001421984390052325c0188d99004638cc1fa857c804736640018d75004637741868d4d03e20f343d7831d1c5d00c62f084330062047401d8c96808b138c6fc403b89d23842018cc9700ca0c340a5803109c600ea018cddd006200ee6fc86810f9100c610480031aea178421988a105c2349c717815b0cf638a43668ccf0076006c04e8234805300340148031005a000c6ba8ddd1b32455401a80391a4e37e41cd816f10ca417c18685211c6500c601480031aea00346ee8005085610e46a6804507260eec1dc848d006a37e43f386710062366402a829310be22a403b87af1c6501166a68029000635d40068ddd0bd6178421985d9087201141ce839b1c5e349c24680351bf21f9c1f98d99079a01740448143028a384467e8259199e14b4124851515c90116014800d005a35346ee843308720fcc6cc83cd03da2892016cd6d008900a60068e11000635d46ee842b0bc210cc2ec84390052082c1dc8d271fca18dc1cd862f152608bc1868ccf1c6614246cc83f5079e2f42014c005001a38440018d751bba17ac21585d9087200a43aa874f1c5206240108035007200cc1dc8d271fca37e42958ccf073608bc2898a8e805310cc2f0811d211e35340068e11000635d46ee842b0bb210e427d8df90c6e085c317848d077638bc1ce8adf17ce09242aa8cfd028626a2010c1431099007e66790db1c51003600280a9001a1ef403a400d8052001400f802100d6021c02d80a9005a01a402783ff00061f3c006802711c6238447490491152455c0a984630f6e360c6358023052641ec03983850fda222c0f983da801b02a4002801f004201ac043805b005201a4391806f0152001400f802100d6021c02d802900d21a3c824800d0c9901be02d802d0fa61e2c620400d800a007c010806b010e016c054802900d21f4c620868f00061f3c35988e111d222a48ab81530dfa0b1470c8d7d18d2008c149907b00e21124006406980061f4c6ae8d951b42362c33280230e4e1a2c24b806911c6239482488170f6e41ec6d482d300de19343648d9d0eaa1bcc40585070c521562037c7630f7a3692016c0290152016c002806b003e00840438003005a35f46d08665009e0f5a016c0290152016c0028003016e013c037802d0f6e360a05bc0a90d1600a402d8021003e001400187d70bd617646ae8d951b16008c393806911c623a4824915720f601c416980b719761c9405c8d9c816f0084676801f1b163654014805b028204e44bb406f8d16000c02782b1115223842e1802d0f7a3602016c66507ad00a603780a900b60014035801f0042021c0018c871926320c64f8c7f0e4e199405b8c73000631fc347806911c64124014809d11c222a43db8ca722ba31ec3de8ca3005a015c63b4029800631fc3eb85eb0bb231bc014872520f6326c16980b98eaa032c377406f80b60014035801f010e17ac2f0806f0a8502de18f805302d101be2f08433023a01bc12b40a980d6016c70885e10bb218dc45d405b800a01ac00f80a91b7a125c70885eb0bc217643e984db09d237e464b805d007218dc02d40a9800a01ac00f8567010e125c2f0843300b20a3c04d803907be423c05a81430311016e405808b143a1d540a2805a813717842ec8636810f021c6de8db90133139c5b040878bc217643e984970e9e00aa03ac0030cca19846c0405989da0caa010c01f00d6001401080590e9e0cba02ccdbd1b72139c337402180d6007c3378021008b0cb424240218ace36f200fc06b000a1f5c2ec85e7068e0084017801f0072016433e90db1196236c37785070e3a1d240228075010e1ef42c6407580ea333c2738cca80eb0d1c21e84330682000c03a80990012139c6ba409980520b6404c8e111b3204d418a81d906be001c05c88848133012c16c8fe280eb000c7168d7d1b421994495868f1f290116010801f0072011202dc5310099016600f805d0042007c01c85eb0bb210e42f383df143a022c0b2804d017e14c2026c5d90bce28da025c4e71b2901162f0843307be047200fc02100d60014001801f008a01340258d7505b638a2026c00318fe0b6c64d404b800a01ac010801f008a0d1c02484eb16c101261428e14808b007c00180450092002470a8c930cca008c39a907b2092238c357868d0151012609e8045068e00bc00f87410092150442d4049808a0d1c017801f0092012c6398347087a10cc19f81e51905012e2428741061e139c14540498e820d1c275813b172e262c8d2875a808b011400f80031aea38447148c970e7619ac09d80230522217c43188a911de221c1af830f0096141c8ec8e2d0a8233f406c8048809700fc1a3802f0856130c0258cfd00c6027424d80e280970c3c1898049890a3662022c01f068e00bc2f585d90a62012c0228e111c52325c667873b0a3204ec5cf898d033e1d6a022c01f00960d1c0178003009201140268c6e808b1d041a384eb02760112026c74100960d1c001813509ce0112025c003009601646bc404b85b60b646694045808a067c4c54049868e000c0048e151926332c39a812d125607f442f830f115201242428d948093013c1d3401f868e00bc00187d70faa19f486d86ef0dea1c743a486a70092007c0048c93199638646ca812d062a) (ReplayFast.packedGroup 6 0x103c0da41118cf2288206fc4491459006600c80de81e311d415a40ef8c3a1cf206cc6110841032e64c82ec817318b415c40b78ce60d3a054c41b16fd026e3fe8172812b0e3c2e0408d88e62004619408b871a06f488d408988460cea043c60d0549020620a8a1e80fb041445c4075863e0c647a940738fa20b0c37d832080e321641e3406f83f608141038e6480db07ec10281ef1cc501a630f8ae280b30e6c84d820105ed015e0ba899280ab0e1c20683bc80a70414501404f88f6040c128404d869242aa025cff300be126a024c41b042d011638a81e880771fdc5aa4031a0061d8c42f91bb0f2900be041807c805b027402b402b9fe600a621190ec804f2d543fd8b7880471b2c0774021887210ac00183b90f0d007e31185030e22150a006c03900ba13c426b90b3014a1312003c039098500165b0801f051e003400f800509ce001c3b88003087210ac1dd86ab0296140433e8021004601640168049001236e470c8031005e1cd43e48b870f521c3c0fc4021829619f401184e700b21c7c37c814b0cfa001c3b88003087210ac1dd86ab005a00bc02480090eb600c45c3400789ce052c70e8681051d001600f800500b22d82002c007000a00843aa800d003e10ac2f084330bb218dc0138591046a02040a18fe52161009e21e85eb0bb20a3c01c802700ba022c0468143028a410c298902d0985009e01c85eb0bb2013429881450786023a010c00d0006007c002800716c2008404084330856126438e80270052013c2438d611b16345c332868f1f2a426a014c003087210ac1dc843316762cc41fa87af0075009e215800d0866126400f800516aa0f1421585d91fca000c21c83b908661264027840114c2201413c8ba0804310cc21584990bc210e41f9908f0042013c02583cd09ce3522010c5e10bb22cec567826d0c6e2d0a003c00d000a001c21585e1086617643e984990055001e00f800d000a00840038665005202043d780271b523634689868d21364124471804b0d65009e0148081000e1a3c022805500721a048aa84c703c6009c027c4e71bb1009e2b88665004e239c81d85c70c5e3762022c439086600a404087af07ea001c022804f00a600e48aa806909ce348a034c43305760b72029cd1f09c22fe2027c3cf0f5e34c2022c665213608041cd88652092417c4718407004e0f3c27387af1c4100a621980070bc201146c68d3d03ea00a4689848d00a63642014d09b0736219482f84070f5e00a2022c007008a35040278d1b0f5e40446f440559a360c9c6ea404f8bc210cc24680531ba901162f08433008a013c685848d1a8a014e270811c809f426c100839b10ca417c20387af079e355a022c66500aa20dc04a886d09ce412484d828f091a348a003c0031aba1a3c6b287d3009e34e40408d0f04020c9c6b48039009a141c3d78d83079e011443888e7106a0ac4000800700a633a42a08d7d053e35e486d8cb7001204cc46f4045a0be0114204404f8d1e000c1e68055086235a42468d0f14521ebc2cd8d828043007c006800300ea00846b28d5d009e00ec0408d3900aa02542738008809f000c6b28d5d009e34e40fa83cd2315013e35583a48043003400f86ab074a0082022c483026e202a010c00d003e10cc2f0811d00ba10e4001842b07761f5c2f585d90fa60a3c01c80210d421c6c0188045009e443429881450115013e14788db00b6008a022c365011500c6273806880430a3c01c86ab0bd61f248a980210bd9008e2738e14803f003400285e10bce007c01887bb0f6a008c01d80810089008e006801f009e00143ab80310f76000c21c842b077617642f3806d0cee00e427a84c70b1a020401185e10866423c2f585d90fa614c431b81451016023c288806e8047178421985d90eae1eec2f386770072131c2c68081211e13d421c800308560eec3eb87d3004618dc7f4880b06de01be0d08b3680db007c002804f0eae00c43da800d0f7601b403785e70bb21624001843908560eec5f0406f887210cc1fa800308560eec03785771bce369474a8e5280df10e421983f51baa364474a8e0880db000c21c842b077610f42f585e1086617642f3869d0a12234408d86c506160fdc33b80810b1214cc01d903900b637f4669806d0aee38f2036cb85152202cc5ee405b97be2e2436c8be88063007c002804f0eae0034001842b0bb210e42f3805b191631fc03687bb0776328c1ce80310d3a1b1433b85890636323a018cca7191610cc21c80311905016e00f804f000a003402d806b89d22d8202dc00300121d5c17e87570f76000c21c842b077601b42f0843300b601ac7028e5309c608d412182e71b4901ae1ce8b3880d337641ce8e1c80cb138c5b0405b96c237542718c8a809f0014006801f086610ac24c87d50fae1f4c04d880b0d7e1ae2022c5a9064500ee001803b1aca36041cf8d0e807742d41ce83a11a3500a61e88da880471d44377401f801a00140148023000635d46ee85e10866007c01d8b3307361914693403b803e008c001842b0bc210cc21c86450771007e0018d751bba011400f839d073638bc01d8d26808b000c215843907760ee401dc48d0075007e00f803b89f637e2018c3f51d29008e0018d751bba10ac21c8c9700460eec717839d1666011400fcdbd000635d40178b1105b60b6400f4023992e37746de8e110276))))) (q (q (q (ReplayFast.packedGroup 6 0xd94163804e8053033407a802903820b6219ec10100350c06285850f06010ce619d8053085e06ec0e0809311f61b9219ac46110410cce02981050376070447d8146855705040dc404f855611ec027432f80f2006a196c0851ff90c2623c906b108e0c243f841818302064400d42c985921b92195c3530269036616180d8864f014c0828067232606e2026c8d507e20132173c0af0db221e42e4854e85b73edc2718e8a857b0b6c21a82e6855b189c23f918f00be229a128d02b179907e60fc8c5c830718a42cf41178f46045c0c183090d8d08fe1568984839b0d4453e41b584fa270a0b4c0a10b622dd2081c4771fe609442e98168809f040c15e804e82d306d40b481cd055e21d40a38035047d01ee080807b029d0c964b687f512d10c8607c80ff00350c7e56587f5158d0c761338adc8637152c14e4319944609f44d140a19436028413e8980862f09f44b540a181420cdc50d826715b10c564fb827712750c4619b8a0485ef11a43e88b5080eb0bdc03a8ebd062a3aea184c6a310250c1636c8ada85fb039c4cd42f79f163dac1898ec685e32c042a88af885b3437416c41ef802607ba0bec18b02f90ab617b811505e1008e32b8022848b115415640db8faa036a043c7f5010d07f61628c5e83a7113c0fe41a589ce06920cbc5f70bea2a12038c2c300e10286050827f04da281412280a104fe0a0449d81050676014c211842f039e074c0cb4245814209fc13c89f6809b111c02640a1814228d41338af4814328d413e8245020a0cec0298423085e073c0e980a1032f0abc372823d0dae00d40a440a1946a09cc555402b8c0a188405080c7005506163108185032e031c05d80f50dae094a0cbc621030a065c01486d701ea052a038c44d04420e14038419788ae065c11e42f993a6275c37d899c85ef0bdc5de835916f90bde1a9834b1721052e7f9842f029600aa178c35b0b4a0d545c04023a22e008a176c03909910ba682684ab06090b9e33d83c085cb3e1c2708f8082db1e940b686c485c72de43fa8b7a85c3193c32a42df845221a216dc39505650b6600d804b20850b5e27684e11d050b362da8c40858b0b143fd8712858b30ac3fa8c26857f2fc45f784a717d90ae63c186bf0f9901260e28f2712660122065c4c10d02032a043c557010d0ad602181a68563175417c42ad886a1902118c7ef04610a9e1e087b307710a66230846909a5095e0e986d721ba410a0dfc2990565052e2eb9042818307240df404b8182095a020c04b008209840a589528083052c020429f84ee2962149c5630c060b92020c04112d506fe0df801a850b2c343fa8b0a809701040a5804b03b324ec133896a8097012c288814b13b601040e8c5b5185d0576135827d1409052e020812f84d62b62025c0410096270c084c26d12d5034e1408af480970a046448041844e18847a5828508b23fa4025847b058e3fcc84781090dae034c1ea823d029601042ec8303061611041b3835d02b9012e1428293025e012a0aac9e90fea279a025c621009605542db89da82ab12cc49d412f852611c4259828504fa07443f98155025e0f9452387f51489074613e829303a212cc0468a4683a309f414981d1050904be0ec812e83a31884238908f039e04bc25981d10c1a039c22c8a451446155c04386fb06a61b5409a82c11076034c0b5804106150a4e14f829304890a7e149863e83b306140ec4293850a057c148cefb085a3c9c0e2810b127205f4398428b9df610b40e284b112350a16142828b04ee0a3e1408aaa8517254c142827913850a16259908b04b324fc139893084af034c00d425588e208364038a10808b1e042cb80450419093e300815f08b210a47f2801502f9057e22c8ac481ab1f9420e894f093902c606085d5016224e2061c62501aa181c0af8a03018600aa118c2310a65092e20e88010121090e17482f1088108d623882bb045f062c069816a841b1ebc3634205921e18aa0fec473100228620fcc7f518b5067e400819e83ef20042e8413987aa40044b3818d0baa03040498139085a059449c40c38186024a0f8c6c320d907be157876c812b025432d4069838a01a20f6c24108463bea044c089048105e604e821502f200cc00d41eb831a07544b382af039201e410a40a18c42158c302822504a63fcc01586d7086602820f4c2c30269057e085815e83cb1164328419588e6200c0ca41d987aa20ea0e8c80706e22ca20c2c56b039e061477f41c7837a071c1574029805203d607e80f4836f3cec0da80f4833311c415d4169836a11dc30282511fe607342ef82af02d206620dac0fd03a106660cc87908097114c238804a835b01748c9411d900e04720cfc11d07c906561ba9024831311fc15d417d82fe24e20bdc6010c6d05d60b3821c82e702140a4416f80c641b20b4c2af2052410a0b1c05d09e628720afc62509fa181c41d815f086610ac84782d71fc9057e112815f0bdd054e166904282971164876413d9372252c12f8962827708f411f84230273174c847413588d2249a099c45703d504b6440824b1f9e139474740cf819e181c3128105005504ae815833706f10446386817c8173044419a867906461a6c27986c50ad202e206dc56501b500a612982510ba600a2092c2ad15b2096c1328a6281e3103c07840218faa008208ec44f0329046e2fe83ca822f) (ReplayFast.packedGroup 6 0x7a2040c0a1082e113c0408155033a0dbc24c842d015202840ea826103a22aea0cec0a1082e05540ea808104c22b1c050841702aa07540408261011a29fc05081d504c20c7c233802f15950556040826b011a279c13581550082141c02b860f0a96264c2f489e88103113c0508417033a02041b78499085a02a410640818142023456d825308c611a40408ae884a70a1458581f1805e2c320cec04104fe02340f8819d064a1fd413b8a5a833b07c42a5825304ee06744ac829d12d909fe02080a10bea259c13f80a7011a2c2c586896b060a153a149c04102ae028213fc7f3082e23dc14242539496296c52b8469005d087e0c4821f014209ac1308253156e105c0ea89d484a7434c29b423584d609844a94213859a31620eac1d5031a259c05d80c7055e030403c8212843f00640508b030526083626582dd040b16d458241f18e0a25a20f4c29f12d5071e1b780d102a20b240dac07f065d06a6016821a83370c5c50241898032066c00c818904da028465281eb12ad06260c48af482231ff4088870d0e3208ac080879903e21b8c3ac419b960e09b460f41898142098413589c303d62aaa0b0c6fb03d10486068835480932eb4010c0210032012456e826104d62a2c4d1851103d604820abc44f08360634106816b085a055a09cc38708ae06344b381c70689045e1ba8fed085a105c22789ea8227087c0a289eb0426019c3cf404995ba09b45df402194460c7400cc049003200840898117066e05845dd841b0b5e16ac5da832d1771044e024801900422eb45df811304ee268a089c1391515008602480190226008208bc3371755044e19b8bbe8043006418c401da31e06ec313847f00be228c3e98227033e2004848841d0da6305429d82048033006419b8188803300644b9801d004200640248113033606a408b419b8fe606d40cd841d156906d63f982a117b1044e00e8021003201240898bd903531144400857e822700645f5801d008200840248019036a044c5ba860b083a06a422884710c4a066402f8ff30022039c5f48557054a1bec11a86d5065609bc60a82c1128e00cc18542358b5609dc54841a9804200740248019008208d4089cbd50352044a0dac01d00420064024861317b106a681785ab17a5007600c801d1355066e5eb87f517b5044e13b8a8c803b00840c480190336044c20e837b0039066e010818908e2006410681128313006408bc04917b1044e13b8a94804300641a7401d88e2087a00cc01d08fe0cec00e80190226006400e8049195a106c0c689671782062200cc01d184600740e9801d0c4e11fc3e982270352228c8c7805f08ae145c08580a10fd608f400c811707aa220c59082ef055a0edc15387bd05f500663138021003106160b48a348043103c3d18308803b012401e8021066e106c0b0801d18420b2c0ee85ab1835007600e8629101600740b0841b03360b2c05f81b5030908162b78810836b0074162418588d206142d58c17181200bc5c6418588d23074605802f171d04762348aa914ea2a8c3fa802f869a0e0200ec41b04a60414312833b00a60b2c05f842d08460d2c3bb80e302ae14141058543003a0ae44ae87a68043012401e8021030a00bc13b89e8805f11c43b484b316ea182c3f98fed068e047420d846904ee06d40cc80110026064414a821d005e00cc32186d512fe1bec2c3855113990616024803d0042012406bc277138500860c28139159604e423884b3082e089c31481b501ae06643128013032220a47f988410efe1e14010856f0c121dca06bc11d082e06640c8829501ae190c36a8953010e2b1a0dac11d08e20dec7f64139882e4004869818d12ce04e42e9835f133506165558139031a259c20d81851782220a0c2c41b13dd00f613f803d02d2061201ec04904fe00f451a81b5007b10640b489f701420814238821f089e18944cd908f00be042c3f5816b007a44fc453420588e2081213fc1e5009209cc19b8a3483cb08b41398314814b0294265800481cb116c072404980920e2c13f8279152a070608286250676014c21181bb03820abc0f7814b127100a60f2839902be05fc2eb802886970cec217805306c61b941a5438b84fe0d3a1c0c60d0df61b64557434f82d228ba0cdc1dd08aa066a0e6c349039909fe1a78049070209e413f818500910b2e22a833b067210b4165438188aa0cec19c842d03220a5420d83b8869f012413c8381069d02fe63680be8703094c0b081dd158216ac55d40bf820a189402981bb038202fa1a7c27904fe06164fb8185091628fc2d58a4084a740044b380c70176094a0b0c34f03220d3c0e2807f042902fe05f91a902e6464a024c2811356058414080491952115c120837196ea16ac4ed419b88361e14054819b0f9a1f1c1c58a0886cf27741ee89b086bf454410e416184fe0a0449d40e5844e1f4c23f80e505f6228c0b0918e85b706f452142d18026003c0f0416185a205820c3c1431145007e3fe801f030e1c6216bc35f05ae0b6a1afc4db09ce13a4742435d8b7216cc62942a39fba0a8c03f821c86ab02140a8435386de10421a7cf2703aa03d2129c0930baa174c8478253085a03f407a87df02c90d2e03f8092868b2744109417582ea08da1a1c2f712450d0620a91ca867f113430a4333869a28c2026c44700990b6619c807f06650b1e08f84f6809f)) (q (ReplayFast.packedGroup 6 0xb9c54540bf8032182c53b8a8515320d6437d82c302ae04d417e8aa281231894040860b00aa40ac7fd80190122088422589e901a602fc4c889a1010e26ca05fc05503d6152c81586d9017d034e4c682f9133a03644d7409192aa25444a0894b0636250a040c0c3010202444ad805503a102fe30585e913450246040860b00aa024423886252056256c7f98945153e29cc6008a8101ce0d640b0409180aa031a040d02b0032024401e8055010210740cc826f0c5216bc858408184f2088404082771382262406f8998812300f430180550c4a40ac00c80c708e210740cc805f002212fc0448c1500663a440488b190f5e297c538816b14d902260c984bf0b1d01566118c6501a62e2c05f80d301aa0154632827920562fec5d98469005e30040948bf480ab00f4044902b00aa2a7206ac0d304a20c3c02a8c0281a70354069813b04f200f40448c6d14f5034e05f80d5023a18341068465007a04cc1108279205605d417b89230fc21e2450980d282eb31b45e3413381aa00f40448132823b035408e8c6d174d047601e80d5023a05d41288179025230aa0bac03d01aa09e408ec08918da2b0a06ac03d0112035453f8279066e2e4a06ac17507ba248c3e8803d011203541878019070a118c22487ed0336088408e81291555047601e808901aa118c1878019070a05d41ee89230fa21fb41108449033602fc19b811c82eb2ea401e808901aa05d40bc812904f230aa0bcc30f003211241c28463017e09e419b85f70442304461480b30db2152c19f833310fa173c28e417581122b2a06ad02b170640ac05f8197151609441ee820d04f211248158385124a223449188550f1a119405f8053066e06ac5db80d507b602cc04283ff02e9015620a805482d71e3437d8e4901be29720abc445031209e40e6413b974a12cc5c940d7888a062206ac5af176900f681580d7007a04ec22980d48277055c09d82811831055e09d80d713b504ee2d58b75007a046679381c50522004c0c581790275035e0e0803c81a7307c04fc18d1891015623b809e807b00f402a80d304ee276a02ac05503be00f406982770b562782069d02b00aa00f406380718b06092a02ac03d004201c402a8abb044209dc13c89a7137612cc4f0902b023101c601e80d701a640ac4ad801904ee01c425989e1089608844da89a313d207ac232838507ba0b0c3e890f680e309e413b8021010226244d289b90fa218948158ffb133226b414c807081a7034c2d5816b1555034e069803d9846055c0db8279007a0cdc6368c12807b06dc13c815703860cdc110802117a640ac61a8bb917e200f447f41c3866e306a0dbc157157a31b455c81b7066e2a920dbc021152229e4224902b186a2a1c54d819b86920626200833482af035c0ab8279066e06220c6cbc7174a11a4094802f18b5062601085ab03121f440c6902b067631b461a845d18162e3c5dd807117e5063600c886117a906262d58c6d184105ae2598ac082af16ac099cc6d14d1035e05f8a6f04ee035c13c81330b06270a099c0f1138504664cf895b13ba26c41a1836681af29bc13b8221017e035c25989e1205600640f589e91346256c04389b481af09e406b40f1a056092a05dc0bb1539034e1408952818f0a3c4a9409f8386086c030807f071a06da043c2f711fd00f65c682f717e1008601085f70be617d406380d3007a021c2458133013e09f41338964813f28041358936810f031c01e8629050e0e4c0c4844f010e027a069c16913e6122c51d403d872600f4063c1dd03aa00860108169023228140108393007900861c9820d004102ee56083dd15950086069802112ce031c05d818d08ae106c078865882732c2c2a58b0280430464010811681c70b44119903701c5045e6528af481a7008408c811701a625aa08bc39304190206040895504f22712040c27705022ab2010c393004206248158393004206242278081010f10641b44081804204640cd405594f209dc4c740218726083404090d302320e4c56d8b0300aa23f409c8021022e2b9c585846303a607c202ac08121a604645818adb031a05ac20b844f072625ac2a681d302ae2c34585860d060a0d64043802108de01544f58ae7043a10d42329151226e28f42c34081872608340e9841702320e4c0f488fd02520774010808115b62c2c52c8b0d040a182c161834d089a098c37d82dd026a248c0d9808501ce21540b387e8841b40ac00c41eb94fe09dc4c9411984da099c1068a35043e122c106826d1832087c106822503d609b408c422584da09ac4e1421f93fa0836133826b0726113c20c820d03120da449d420d841a10641238393031a087c47e81b3010216bc16e421f84d62602106c44f048e0e4c20c820d03120da404f420d84c2077455d8393046a23f42d5808083ab217465040f180f21e7c4e84055831a115c112838708ea03c402a4139881a04e20e8c277136902960528b7481e327240784189810200640c4826102d227dc2ca848b096d06760b4893a831305a450241558ca6193c3d6411396161fec57a40818102062400c8b0704ce098413589e1022629041f38ac082272c1c133826104d627845208ac1082e113c089842d13d5044e4b380c70176063420b844f022502060c480490032087c050808102aa04a4020826b04c202840ab895282ab028409480190526) (q (ReplayFast.packedGroup 6 0x3a00ad0f90027002c612400f96ee002e007803900160a040d7800b0502003c009827912a600540058281001e004c084400b801600640f2801d066e002c139801914690076116829a8033002c007827700262602005c01914de002c13e8a1a80170454007800b205e010400a826b01890066007801912a62aac009801e8033007400c819d0032003c005851100820dc200ec00f0072270a00ac00f002a002a00cc039001f006400782e2802b009c0bf817d003a0054025402782be0aec2168459047a02c47f2400f8032003c0c1401d8c4a062c0bf817d1076052a007c00f04fa286c00e8255025e003a00ec087001f003c4c04019803a0064013401d803a067c0078029007a09f418a403d801e0962014c01d0032003c078401d803a00a4101815c8053003c0d0401d801e068410181d88033160c43f8629016a003e007801d05c5003e00c800f02520282007c01d001e07e40078019025200a200ec01d06da006200ec019011a003c00e802982d2290200ec0190fe618a410185d10a720234451818701ee007200cc027030621fc00c800f04da22ac5834019801e22ac60f400f8032003c29c4019866e006400780290c5207f41308c23022500a655587fb158d006600c8129001e007e537826104e60c4200cc6290b3e006400f8247001e03b200fc0190fe6012411c8a0480330064136800f0ae600663f9847d0fe6003c00c800f022d006600c804f07260392007c029001e0b8c1018027001f00a40948183007a003c6118169140a09b400781950309003e611803f1846065457a81950fe6212c38688330846090400f87f304561c64319800e803f090404284cf0d86011c0f788c50eb1003e2ca82dd061a454c26b800f0202130c00f86bf00c239a478e84e51e2d018612481b1057e3b0a02fc1bd1d3900e600980298092286a009c02904c2002c041836f08a200e404087e515fe002c041836f08a21f94102800b010600e4301836f08a2107424c842d012210bc0688303038e13f400982308073002c041836f00721074010c24d00420d5201cc02904c2002c041836f08a21f9416e820501061074005836f08a204a402f81f70fca018424c842f00aa0224174842d012200e403c82b7205a163c3c082a302ee0c0c012813f00ea2b3201cc08300160dbc22887e500aa107410d8c15039200e2041c02904c2020c038800a8107020c57a409188aa02a2044c2f10a8a152c57e408384f200a2040c36f024101c619c80c9069500a6005802906e629bc2f18970809f0dcc04d88a3231e03f407b86e90376024c47d81be805300a4005845106de29bc2f180cd047a08bc0a3817f00aa0cf2014cb55005200fe1368ad88053002c0148a6300160ce408280c902e60b641a38c6d186a308c014803f009e2b2455f80d71801013e005803f0052013c53485af152e2acc541835101ad01a62dd835c8007000c121405f88a20d4a02ac0bd059101260f18168808b073c12b403f809e0062005c00b04c200fa005c04500161444537400b80162e8c00585b5173216ac2658ba48017002c4c0826b007d002e0228129001500be0d4821c804302140d481b28017008462b800b008a01541018021083a27fc229836900be01c462c402196f216ac02a8045083a01a404289ff08a60da410180210092088c307808108d6020c1a08449165a028c017838517f5020e02a804513fe01a42d58453083a0da404f8081808a080c2658c5c8093011402a89ff0406114c20e83690016017a010c00b0042016c024805f0c1e020431785e88103132c5f24069801601a462b800b008a015410189ff08a610741b4806900be084c038c46b188e00bc5e240698b6a0b7202fcb03161a183402f4061883a0da202fc507161a04e4585829d15b9015629b803e808f1b0c27b404596aa09b401fc00b15b100f64558110807316bc5834011878e205419f400b802240ac005805500e10046005872d0022002c23f8055007a00e410c8045031e228c51c82bb22a200fc07581e704390116008805501c200f401c82190042002c23f88a3021e042c81682bb0106011201cc055007a002c008902b047e0df423f86270072063c451805f14720aec7c8810b22a200fc2c787bd182900e601e805500160044815837d047e00e2022c4bb0b1e0d8402340398de601a45ba80e108fe0aec7c485af00ae25240418130802300f400582270c4e036c23f804508fe022415d400b80220204030803d002201545ba81ed0996002c2cc8948801700f4008805516ea07b431081c522d2135426588611e4e042c4a4902d042a085c145803907fe2c4c1bb800b05c902062598b7480c3004401e822701490046030803d0122015451c89f5048210942588423031e1444040902b0f3a004401f8033182a163c3df877d0f021ef41bb862d0ebd0246061806180c2021e13b8a6e80c3018402a899280c301540408091130611c402a841d0bf2201c1b5849d00321094030893f044226d404389a2812301544e1805504f2031a040c03d0c5202040488511101602fc37980d30502309a069c2811726155c7ea86d90502303a05fc0910102015405f89e700aa264c02a803d00ae28e405382410886144430588792056256c00c823f133206244cb40bf80aa27a2048c09104ee2b1c5658081012240ac00c86251ff6015405f81eb0892) (ReplayFast.packedGroup 6 0x2aa412e8af2811b2bb412e8aa280cf445489786bd0d8218f43da87bb010a1f0410d81b302b6008400186f306f240ac02884cb059e019c04a81e080df18f43f98085043606cc0ad81670042000c05888c1225e13dc03384a51202010c08f801b09921f243c485a702aa186484e80fb21f20fac2a185f10292069c1dd86f9014e00742218a6f16d208dc42988571fde20c428f85cb096900b6016806e811308740378a1a810f3eb47d1872f1ef10136104804c805f00bc0a8407385ae13dc01e40718a8e00f202ac07100aa3dda038c7410e523e9a036c73b07dd01563938f7c809b07d47344049894e00f602491150079012660382dd009201340398c3e809b0054558827513990126897803c807f175431a402b84ca2d5200ecb7908762da2000c695000100667938019038a086c10b810b099624cc087902d023231b436f4019896631b40e280190562427408c804d003900663db863d023231b400e84b30099004e22a82b3057a0c0a005d02b007e041419b80a5009201b4009871d0fb21fdc37d880b1f2e195c038801918da0cdc009871d00da02943fb87d91016012437d8f97222e195c08280710032024c082802b019e132c04684c1001607fc02a401980321f64048869f0f1a3e6a038c06d066e3cec081809280db000c38e812a807f308c01f40699e2207cc73e405580e6022200bc01714a209c457640518baa0f22023c7f7159501160a181ad037100e616e8547010e09c412d8af2802f099400b400386de000c5aa401784b62a8a001c00f105e025c1b781250006050c00788b9012e04dc50d8619225a02c4417814506e60d940c3805306764484012842f061600dc0228271158216b455d4003812e286c023863d0ffe011c84e863d026e0144001837306ca005c3e08c2d0156124a00bc047213a00e40348619225a176c2ec85d50006014409b80cb00aa0b5c00b807d05b9005e1b9836f012e44b400b845506ca1a842a091930e36052436880c91642424c51985a90f521202023c06906de011a034c051007201543f58003105e122c26a8069007900e602884550ca201b403780510072000c03889b705ea312a038c07108aa025c3c283c1070e019c81a407188aa0cec082842d02921e14384403980da01bc0288003012e0dbc0618039019604dc0688363050d00e622a800300aa025c1b9836f017e03240598c2311061b5c1e0807101421efc0fe8038818701bc001809706de0bcc11d80bf82920414059c2dd050e421416b40a1881e1ef41e0842d07120cec0ed84d503ad014604b836f001e20bc30c912d00a1000e04b836f0006003c4178619225a286c028c1a300de107c61a81248007025c22a80a1105e186484e81370c7a44b42ed8a1b01660e1c2078c3500de005c2659119017e0eec480800309ee01443da83f8817f1eec16340b3812e0284417836f0166052408281248167028484e85db0bb2230431e845500aa0dcc1b2836f01920bac17981410556445c267908911f62c8427b84810f82226c50140a188aa015404b836f014203340494047802609c402340a1829204140808405050d025e050809706de003c050882f099602ca04bc41b012d0286007836f16aa0284417804a8143028456c40bd816a02de2fe800e816b427400740b3803e2d52058c5d71add02be158909c815b17fc3bd89d88157445c4208397016e0aac12240a98f26286a052c01306a20122049c013008e09c404940a18142003a051d043036901ce61180a3143602a40528c410fee00f40278c3508be0d4480380ab091e22945fc8073173102ae0528c3508062fe2054c03d105e2ac413880a5866e301a051cc6d00e200f2050cc6d00e1013e19b804f14362d541d590f904e22a2a027c71d18da013c038c3272139013e0388105066e0eac027409f827e00ba045c22901160fa416d409b803e107a04bc0550366133c0c0407782da1682018c6a9060d00061e7876300621e54000891520ee01da005c00b1899024e0058a168123002c5b9408d80162db2044c00b1875021e554826514ad020e4b68a5b04ea2bda040c09d027e0372030c06100eb29740578a6680c302ac0568b1680b7108c16a404d801617ea024c00b1791011e0058a6a803f002c5bb80119182011c537801f0092012c5f58b0d18ca0eac0208c03179a3144200801101661b6462c804d0fe6025a025c25f14dd01268978c62803f011c53780490fee012c12f8be3160e31941d5804117fe2f1c62484010166007a025c7f7088e44bc308825f0c3204dc84e912d0be2016c02583ab15b1012e1ab87f701ae012c6328bfb17fa00445d9405b85a62b84030805b075602cc43c8bac80c304dc5ef4049a25e316c223912f04be18f43f98b0b17d231941d58c0103362f2a023ca6f008e097c5d28071160d011e0238ba914de011c038825f1619011e0238a6f225e01241d5810500e24274193804f86f20932024c1370092097c56d40498092097c570900b213a17c4025cb030fee18443e8822115ba2c1445e8561124624a4406885506020ed2024c365020e22e4126814f00f2464a023c04700e244bc58d404794de44bc38340418bfe43aa01fc00b18c100f60058c3c8073002c0968b5c805343e40074015802a009e3c7800e803f1b64026401d8016279200cc00b1685005600a898104d22b6200ac0150b0a)))) (q (q (ReplayFast.packedGroup 6 0x2647b08323008600a402c81fb1dad016601a816321263d640fa8f04807b01540258a1b1ebe00f47b38323008600a40658ed9006a058c8498f5b03ea3c1a02ac0551ebe019473a405580d201ac7394045808a01ba028cef1007a3bda022c04b000632743f340438086038a011cf830e5e3f0a002c0b30046011417083fb000a023a022c04501120e0c6168072808b1f0403980bd1931008e37980dd014602fc03f802300a602fc02280550096012450d404580a21ed42d480448047028c05482e1017e01fc37980dd02e2001450d80230093025c0694023a056008c03e40398846016a00bc039002d0116001832302de053a009c013010609a412e8aac80871eec07040378f6a013a008c0111f3900ce03480991f8214647544011807a3e8a002c0b501b2001402180c7002201cc019805d09962d32018c9e70e7e2d4a009c09312d9004602780b3016a022c2658c2c800b013c04287bb006e031c02780d9010a1ebc33d8071008a025443b80b50116019c019802903c602bc05985690de62434008809101b200141698393099603bc05580810012004c37b8031051a219482f805900ea012413a80c880b33e747de8f5f079e101a008c029018e00cc06c8877000a02d404589d5099603bc0088049010200247db8f9d1de23ef40098059079e00c47af4037810a19ec0278071008a025410b8877050602d404585db006e0ea406080af016602942b486f305c2029c17f810d090102160388045012a085c1df80b90b4e1f22038c045016a022c02780b300e213cc6164075800a0334024807480e3013c0598045012a085c05a808b01b2169c3e480711819011605a808b01b201142658c9880f31f040274045843a011402740438086415a03bc355013a053a02ac003000e01ca025c0bf0067033c042804b00ee000c0a6854101d201fc00380df012a00cc0018b790cce015203bc00300960534042832301f606d406780768097021403c80db2326025404f8f2701da037c5aa804b15b1036e04a809f01b5037e00180de801f4024007403f807e003a076c17b001d02b6056800e80a3014400740e993b2003a020c041001d0396091800e80fb01f400740e38236003a070c50d001d037e3a2800e81bb20bc00740db9172003a06cd13b001d031e30b800e817f186400740b3900a003a058c61b001d02a63ff800e81472024007408d8c02003a045c5ff001d0036350800c80ff44b400740718ce619ec3e4406f8006053a033c67d05d90046038801113cd017e04889e6806700cc034803d1f0d00ce7c080991f0500ae093800e803f000c25c401d80060542008c0ab0166313a000cebf1d763b240008eca800b0234019400380060014057802a800b001401480d914b10016001827101a9000e00781371436004400e800f0c7a1fcc058801f005202bc001912f082a028422d805f000a050c07c80ff182a036a002c4750292054c04281b5000a022a02fc00f028a402c06d401f8052017c0a28341003e035202fc0af001e18f43ab80a108ea003c058863d082a1ed407482db0552050c051401d8022286c00e8079028a050c007800300a202c403381b50302017a033c40d070e410c0a9842f084e27441058910803b286c008800f01521034007821b011206440e58ffd003a019c277806e80cf003c03384f6803b14040078003003a135c30c80c70d4a03ec85f83f8803b018c05f4011801e43e403f84cb00fe00740078a1b210a003c057912f0142004489d807315a60aa203fc01d143602bc20d809b16a901163e08072803b286c02284cb0052003c89780af014244ec89c863d0bb201fc04480dd21061eec00186f301b200745b480d514de097c5828ad700e21b9a03fc00f016202bc0018143028a01fc03c8153117206d406083310652037c10b40dd8112420c0394045943603640018045028a086c01480e2808b286c06e80850089037e64a845b05bd011600780452139037650d80af001e44bc05080d904360224168815b06420522063c149018e0a5a06dc21b011201cc0ad82b481b3003c89780af2056028206ac0af16a9034e58280d184b60994552400795a6001c0a8402d827e00b2066caa500922a8a048c09104d20332067d12f001d033613a8a56819707ec50d40c994a209a44a540c78d42150426b80bf84660522057d115001d025620e801080b710bc515805a811b023404a8964811b097405f4075827a09d40464033954a294c134894c8023004401980578052015c057807502b102be52c827512d5015e4e1807500ae2932008c00f0052106c057801116a902be007820f0c7a1edc05740c3826e003a05fc27515dd01d6134825d1555015e13a8af48067003c10782110c3628cc8478423018600cc300824f026e1d0a019c211041e003c061861b211e11ec2178423225e02845aa8075006e00cc181813712de1bcc06280570dd63b9a03ac00f041e084405f405780ae09d403a40c58de6007475140c38c36423c2168a3300fe03d40288164817f186c847842d213a31d448d403d89c200f2059c549007902ae2aa803c810f16cc01e405580aa021a008c4830021007e241801e801b13fc006404f8c7a003a005c04f0015029e27f86f080d3136c01e404d809a01a2052c8c1001d02861bc800306fd025e2dc803c812b253412f89ba8127255412f89c48123) (ReplayFast.packedGroup 4 0x160578003009600041aa800f029e013c03b800501d6018c00d8029083610543db80d50b42026a003c04b000e02bc02b400780a6030c00a80b1086e02bc06780a1012a085c5018081211e24cc01c823f000e0312008c0af0075003e001802100010016002800300f20082004c003234a13cc002400780c21a42000c0bf0002000c03f80e9000d00160028001018613d2002c001003a02d405b808b15a50006002869b019e013c0118a1b010e005c002800f0f761ed43e0802d20fe00240088045000100b602780231436005c037801d005a0132011c0050006012c03787c1005d005e002800f019e000c034806b007e397c2a0807d015e00a402780c30f82005c0178a1a8023013c0258a1b017a00a408280a30091001600780cf000601cc008806901323b1409f8541009e02b401180050066313a008c0730096286c02e820703f6004450e8050801f039c001814f007e00d4021800f0096286c0018ee3040201e47bb400f807e00d402180370096286c04b81fb0096286c01e81151df21a540078029015e03440794043806a00fc0258a1b03f6014201fc03f006b00d40258f44807f0264034804b143600fc0fd8ef2807f012c50d82070085003e2c7800f0f7600fa021c0690096286c03c81fb1dd900f6073804500aa012c50d803d00d2)) (q (ReplayFast.packedGroup 3 0x286c1ad827500322dd4308895b00321f6405a80b7011a02ec54e8abb124a1e3406b8561103e2a5420d800703561672003c007043500265558047158d001600080af019e017c008801280072604000c0bf01da02bc0028125008201f400080a5015e033c0028a1b004e40ac11380030012009488b801f00a630d408284cb00f64324006828911b200540058a8904e2309a00ac005143607ec02780cf000a286c00180170f7a005400d801d06263b6c76b806d1db1007675a8eb100da3aca00dc0031dce3bac7728ee31dc23b4c34a81a4802f3abc00b8313040e3b7a00bc2071da900567748eb706263b72007c0bf01c9) (q (ReplayFast.packedGroup 1 0x22001c275000500060578007016a0004067808d0061001e00180b5011a001c5aa8275014a2b2a003c003016a02345aa827504d229640018b5504f6) (ReplayFast.packedGroup 0 0x6a80010fe6000c00780a50009000e00080a5015e1fcc0158003019e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33522 : (runProg 6 (evenMask 217) (s33522,get4 s33522 0) p33522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h80 h84 h99 h103 h104 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4305 u20 20) u62 62) u84 84) u126 126)
  have u81 := (R (R (R (R Z4306 u20 20) u62 62) u84 84) u126 126)
  have u33 := (R (R (R (R Z4307 u20 20) u62 62) u84 84) u126 126)
  have u97 := (R (R (R (R Z4308 u20 20) u62 62) u84 84) u126 126)
  have good : Claims4 f s33522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3297 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u44 Z581 44),Z4930,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1414,(R (R Z5703 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u109 Z2359 109),Z6556,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z180,Z3540,Z180,Z180⟩,⟨(R u16 Z797 16),Z5103,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1604,Z5978,Z1604,Z1604⟩,⟨(R u113 Z2556 113),Z6838,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3842,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1141,Z5281,Z1141,Z1141⟩,⟨(R u109 Z1906 109),Z6152,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2810 u39 39),Z7315,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z488,(R (R (R (R Z4797 u20 20) u62 62) u84 84) u126 126),Z488,Z488⟩,⟨(R Z1253 u84 84),Z5427,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2171,Z6392,Z2171,Z2171⟩,⟨(R u124 Z2986 124),(R Z7644 u104 104),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4957,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),Z5742,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2421 109),(R Z6624 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3596,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z932 u81 81) u84 84),Z5138,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1657 u80 80),Z6018,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z6974 u104 104),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z359,Z3881,Z359,Z359⟩,⟨Z1170,(R (R Z5329 u20 20) u84 84),Z1170,Z1170⟩,⟨Z1956,(R Z6202 u104 104),Z1956,Z1956⟩,⟨Z2843,(R Z7374 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z507,Z4822,Z507,Z507⟩,⟨Z1327,(R (R Z5479 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u99 Z2230 99),Z6436,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u124 Z3031 124),Z7696,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z720 u80 80),(R (R Z5045 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5788 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z6682,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z281,Z3691,Z281,Z281⟩,⟨Z1042,(R (R Z5181 u62 62) u126 126),Z1042,Z1042⟩,⟨(R Z1759 u97 97),Z6058,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u124 Z2668 124),Z7127,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z382,Z4753,Z382,Z382⟩,⟨Z1196,(R (R Z5357 u20 20) u84 84),Z1196,Z1196⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6252,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2859,(R Z7540 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z543,Z4855,Z543,Z543⟩,⟨Z1358,(R (R Z5549 u62 62) u126 126),Z1358,Z1358⟩,⟨(R (R u44 Z2265 44) u60 60),Z6476,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 Z3096 124),Z7754,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u16 Z781 16),(R (R Z5075 u20 20) u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1557 29),(R (R Z5868 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),Z6747,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z297,Z3793,Z297,Z297⟩,⟨Z1112,(R (R Z5245 u62 62) u126 126),Z1112,Z1112⟩,⟨(R u44 Z1832 44),Z6098,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2757,Z7228,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),Z4774,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1226 u20 20),(R (R (R (R Z5380 u20 20) u62 62) u84 84) u126 126),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u45 Z2084 45),Z6356,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,Z7591,Z2893,Z2893⟩⟩,⟨⟨Z564,(R (R Z4892 u62 62) u126 126),Z564,Z564⟩,⟨Z1394,(R (R Z5636 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u109 Z2320 109),Z6516,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3234,Z7847,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3309 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u44 Z585 44),(R (R Z4938 u20 20) u84 84),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5718,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2381 u126 126),Z6564,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z189,Z3550,Z189,Z189⟩,⟨(R u16 Z803 16),Z5111,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨Z1624,Z5986,Z1624,Z1624⟩,⟨Z2575,Z6847,Z2575,Z2575⟩⟩,⟨⟨Z340,Z3849,Z340,Z340⟩,⟨Z1145,(R (R Z5305 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1925,Z6170,Z1925,Z1925⟩,⟨Z2818,Z7333,Z2818,Z2818⟩⟩,⟨⟨Z495,Z4802,Z495,Z495⟩,⟨(R u93 Z1286 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2183 u108 108),Z6402,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2999,(R Z7662 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4984,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5749,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,Z6656,Z2435,Z2435⟩⟩,⟨⟨Z257,Z3619,Z257,Z257⟩,⟨Z954,Z5144,Z954,Z954⟩,⟨(R Z1733 u33 33),Z6026,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6995,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z363,Z3885,Z363,Z363⟩,⟨Z1178,(R (R Z5334 u20 20) u84 84),Z1178,Z1178⟩,⟨Z1969,Z6214,Z1969,Z1969⟩,⟨Z2847,Z7391,Z2847,Z2847⟩⟩,⟨⟨Z511,Z4833,Z511,Z511⟩,⟨Z1342,(R (R Z5508 u62 62) u126 126),Z1342,Z1342⟩,⟨(R Z2238 u108 108),Z6444,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3035 124),(R Z7709 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z88,Z3420,Z88,Z88⟩,⟨(R u16 Z729 16),(R (R Z5057 u20 20) u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1505 29),(R (R Z5805 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),Z6693,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z285,Z3726,Z285,Z285⟩,⟨(R u93 Z1076 93),Z5189,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1763 u97 97),(R Z6070 u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2682 49),(R Z7149 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4758,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1203,(R (R Z5362 u20 20) u84 84),Z1203,Z1203⟩,⟨Z2043,(R Z6264 u104 104),Z2043,Z2043⟩,⟨Z2868,(R Z7544 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z547,Z4862,Z547,Z547⟩,⟨Z1363,(R (R Z5579 u62 62) u126 126),Z1363,Z1363⟩,⟨(R u45 Z2297 45),Z6484,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7761,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3496,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u16 Z785 16),(R (R Z5082 u20 20) u84 84),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1568 29),Z5938,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2528 49),(R Z6771 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z308,Z3799,Z308,Z308⟩,⟨Z1122,Z5257,Z1122,Z1122⟩,⟨(R u44 Z1836 44),Z6116,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2773,Z7235,Z2773,Z2773⟩⟩,⟨⟨Z465,Z4780,Z465,Z465⟩,⟨Z1235,(R (R (R (R Z5388 u20 20) u62 62) u84 84) u126 126),Z1235,Z1235⟩,⟨(R u109 Z2121 109),Z6364,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),(R Z7607 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4903 u62 62) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1401,(R (R Z5648 u62 62) u126 126),Z1401,Z1401⟩,⟨(R u109 Z2324 109),Z6528,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z605,(R (R Z4943 u20 20) u84 84),Z605,Z605⟩,⟨Z1445,Z5724,Z1445,Z1445⟩,⟨(R u45 Z2394 45),(R Z6608 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3582,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R Z906 u17 17) u20 20),Z5120,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1641,(R Z5998 u104 104),Z1641,Z1641⟩,⟨(R u49 Z2586 49),Z6873,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3855,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1152,(R (R Z5314 u20 20) u84 84),Z1152,Z1152⟩,⟨Z1935,Z6182,Z1935,Z1935⟩,⟨(R u103 Z2827 103),(R Z7345 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z499,Z4809,Z499,Z499⟩,⟨(R Z1304 u81 81),Z5460,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2187,Z6412,Z2187,Z2187⟩,⟨(R Z3021 u60 60),(R Z7666 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u16 Z683 16),Z5002,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1491 93),Z5757,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6666,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨Z266,Z3635,Z266,Z266⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5155 u62 62) u126 126),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1737 u33 33),Z6036,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R Z2651 u20 20),Z7043,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4735 u20 20) u84 84),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1183,(R (R Z5341 u20 20) u84 84),Z1183,Z1183⟩,⟨(R Z1974 u104 104),Z6228,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2851,(R Z7504 u104 104),Z2851,Z2851⟩⟩,⟨⟨Z531,Z4842,Z531,Z531⟩,⟨Z1349,Z5528,Z1349,Z1349⟩,⟨(R u44 Z2249 44),Z6452,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3080 124),Z7726,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3430,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z771 u80 80),Z5064,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5816 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z6700,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z289,Z3733,Z289,Z289⟩,⟨(R Z1091 u81 81),(R (R Z5197 u20 20) u84 84),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u99 Z1800 99),Z6082,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2720 113),(R Z7207 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4764,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1210,(R (R Z5368 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2047,Z6278,Z2047,Z2047⟩,⟨Z2877,Z7560,Z2877,Z2877⟩⟩,⟨⟨Z555,Z4870,Z555,Z555⟩,⟨Z1370,Z5593,Z1370,Z1370⟩,⟨(R u45 Z2312 45),Z6492,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7809 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3503,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u16 Z789 16),(R (R Z5087 u20 20) u84 84),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1582 93),Z5958,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2532 49),Z6805,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3818,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1132,Z5263,Z1132,Z1132⟩,⟨(R u99 Z1848 99),Z6126,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2783,(R Z7249 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z475,(R (R Z4785 u20 20) u84 84),Z475,Z475⟩,⟨Z1242,(R (R Z5402 u20 20) u84 84),Z1242,Z1242⟩,⟨Z2136,(R Z6372 u104 104),Z2136,Z2136⟩,⟨Z2946,Z7624,Z2946,Z2946⟩⟩,⟨⟨Z573,Z4911,Z573,Z573⟩,⟨Z1406,Z5656,Z1406,Z1406⟩,⟨Z2329,Z6532,Z2329,Z2329⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3324,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z615 u108 108),(R (R Z4948 u20 20) u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u124 Z1452 124),(R (R Z5736 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6616 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3591,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z928,Z5129,Z928,Z928⟩,⟨(R Z1653 u80 80),Z6010,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2603 113),Z6880,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3866,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1158,(R (R Z5320 u20 20) u84 84),Z1158,Z1158⟩,⟨Z1940,Z6190,Z1940,Z1940⟩,⟨(R u103 Z2833 103),Z7357,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z503,Z4815,Z503,Z503⟩,⟨Z1318,(R (R Z5471 u62 62) u126 126),Z1318,Z1318⟩,⟨(R u44 Z2196 44),Z6428,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u124 Z3026 124),Z7686,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z714,(R (R Z5019 u62 62) u126 126),Z714,Z714⟩,⟨(R u93 Z1495 93),(R (R Z5772 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6676,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z270,Z3661,Z270,Z270⟩,⟨(R (R Z984 u81 81) u84 84),Z5172,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1752,Z6050,Z1752,Z1752⟩,⟨(R u124 Z2659 124),(R Z7087 u104 104),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u16 Z371 16),Z4745,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1190,(R (R (R (R Z5350 u20 20) u62 62) u84 84) u126 126),Z1190,Z1190⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6240,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2855,Z7521,Z2855,Z2855⟩⟩,⟨⟨Z537,Z4850,Z537,Z537⟩,⟨Z1354,Z5535,Z1354,Z1354⟩,⟨(R u44 Z2257 44),(R Z6464 u104 104),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 Z3087 124),(R Z7743 u104 104),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3456,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z776,(R (R Z5071 u62 62) u126 126),Z776,Z776⟩,⟨(R u93 Z1534 93),(R (R Z5852 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),Z6719,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z293,Z3756,Z293,Z293⟩,⟨Z1107,(R (R (R (R Z5206 u20 20) u62 62) u84 84) u126 126),Z1107,Z1107⟩,⟨Z1818,Z6090,Z1818,Z1818⟩,⟨Z2750,(R Z7219 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z429,Z4769,Z429,Z429⟩,⟨Z1217,(R (R Z5375 u20 20) u84 84),Z1217,Z1217⟩,⟨(R Z2051 u39 39),Z6292,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2887 u104 104),Z7578,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z560,Z4885,Z560,Z560⟩,⟨Z1380,(R (R Z5606 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R Z6504 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,(R Z7816 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z172,Z3528,Z172,Z172⟩,⟨(R u16 Z793 16),Z5095,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1592 93),Z5966,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),(R Z6821 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z329,Z3825,Z329,Z329⟩,⟨Z1136,Z5268,Z1136,Z1136⟩,⟨(R u45 Z1880 45),(R Z6140 u104 104),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2787,(R Z7270 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z482,(R (R Z4790 u20 20) u84 84),Z482,Z482⟩,⟨(R Z1249 u84 84),(R (R (R (R Z5413 u20 20) u62 62) u84 84) u126 126),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u44 Z2151 44),Z6384,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2970 u60 60),Z7637,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4921 u20 20) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1410,(R (R Z5670 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u45 Z2334 45),Z6548,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3299,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z582 16),Z4932,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1419,(R (R Z5707 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u109 Z2360 109),Z6558,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z182,Z3545,Z182,Z182⟩,⟨(R u16 Z798 16),Z5105,(R u16 Z798 16),(R u16 Z798 16)⟩,⟨Z1606,Z5980,Z1606,Z1606⟩,⟨(R u113 Z2557 113),(R Z6840 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z334,Z3843,Z334,Z334⟩,⟨Z1142,(R (R Z5283 u62 62) u126 126),Z1142,Z1142⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6154,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2812 u39 39),Z7319,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z489,(R (R Z4798 u20 20) u84 84),Z489,Z489⟩,⟨Z1254,(R (R Z5429 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2179,Z6396,Z2179,Z2179⟩,⟨(R u124 Z2987 124),Z7646,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4977 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),Z5743,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6626 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z933 u81 81) u84 84),Z5139,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1658 u80 80),Z6020,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2614 113),Z6977,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z3882,Z360,Z360⟩,⟨Z1172,(R (R Z5330 u20 20) u84 84),Z1172,Z1172⟩,⟨Z1957,(R Z6204 u104 104),Z1957,Z1957⟩,⟨Z2844,(R Z7376 u104 104),Z2844,Z2844⟩⟩,⟨⟨Z508,(R (R Z4824 u62 62) u126 126),Z508,Z508⟩,⟨Z1335,(R (R Z5492 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u99 Z2232 99),Z6438,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u124 Z3032 124),(R Z7706 u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z721 u80 80),Z5047,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1500,Z5797,Z1500,Z1500⟩,⟨(R u49 Z2491 49),Z6683,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z282,Z3694,Z282,Z282⟩,⟨(R u29 Z1044 29),Z5182,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1760 u97 97),Z6060,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u124 Z2671 124),(R Z7129 u104 104),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z385,Z4754,Z385,Z385⟩,⟨Z1198,(R (R Z5358 u20 20) u84 84),Z1198,Z1198⟩,⟨(R (R u103 Z2027 103) u104 104),Z6254,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2860,(R Z7541 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z544,(R (R Z4857 u62 62) u126 126),Z544,Z544⟩,⟨Z1359,Z5555,Z1359,Z1359⟩,⟨(R (R u44 Z2266 44) u60 60),Z6478,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7755,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3491,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u16 Z782 16),(R (R Z5077 u20 20) u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u29 Z1564 29),(R (R Z5871 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),Z6748,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z298,Z3794,Z298,Z298⟩,⟨Z1114,Z5248,Z1114,Z1114⟩,⟨(R u44 Z1833 44),Z6100,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2763,(R Z7230 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z447 65),Z4775,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1227 u20 20),(R (R Z5383 u20 20) u84 84),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 Z2110 109),Z6358,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),Z7592,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z565,Z4893,Z565,Z565⟩,⟨Z1395,(R (R Z5641 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u109 Z2321 109),Z6518,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3235,Z7848,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3314 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z593,(R (R Z4939 u20 20) u84 84),Z593,Z593⟩,⟨(R (R Z1439 u20 20) u60 60),Z5719,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2383 45),Z6566,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3574,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z883,(R (R Z5113 u62 62) u126 126),Z883,Z883⟩,⟨(R u16 Z1625 16),Z5988,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2576 49),(R Z6857 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3850,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1146,(R (R Z5308 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1928,Z6172,Z1928,Z1928⟩,⟨(R u103 Z2819 103),Z7338,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z496,Z4803,Z496,Z496⟩,⟨(R u93 Z1287 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2184 u108 108),Z6404,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3012,(R Z7663 u104 104),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4985,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5752 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u16 Z2444 16),Z6658,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z261,Z3620,Z261,Z261⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5146 u62 62) u126 126),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1734 u33 33),Z6028,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2628,(R Z7015 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z364 16),Z3886,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1179,(R (R Z5336 u20 20) u84 84),Z1179,Z1179⟩,⟨(R Z1971 u104 104),Z6216,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2848,Z7396,Z2848,Z2848⟩⟩,⟨⟨Z512,(R (R Z4836 u62 62) u126 126),Z512,Z512⟩,⟨Z1344,Z5510,Z1344,Z1344⟩,⟨(R u44 Z2243 44),Z6446,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3038,(R Z7711 u104 104),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3422,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u16 Z732 16),Z5058,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u29 Z1506 29),Z5807,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2499 49),Z6694,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z286,Z3729,Z286,Z286⟩,⟨(R u93 Z1077 93),(R (R Z5192 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z6072 u104 104),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2708 113),(R Z7150 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z402 u104 104),Z4759,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1204,(R (R Z5363 u20 20) u84 84),Z1204,Z1204⟩,⟨Z2044,Z6270,Z2044,Z2044⟩,⟨Z2871,(R Z7545 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z548,Z4864,Z548,Z548⟩,⟨Z1365,(R (R Z5582 u62 62) u126 126),Z1365,Z1365⟩,⟨(R u45 Z2303 45),Z6486,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7762,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z141,Z3498,Z141,Z141⟩,⟨(R u16 Z786 16),(R (R Z5083 u20 20) u84 84),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1569 29),Z5946,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2529 49),Z6778,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z314,Z3800,Z314,Z314⟩,⟨Z1124,Z5258,Z1124,Z1124⟩,⟨Z1837,Z6118,Z1837,Z1837⟩,⟨Z2776,Z7236,Z2776,Z2776⟩⟩,⟨⟨Z466,(R (R Z4782 u62 62) u126 126),Z466,Z466⟩,⟨Z1236,(R (R Z5397 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u109 Z2122 109),(R Z6369 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),(R Z7608 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z570 16),Z4904,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1402,(R (R Z5652 u62 62) u126 126),Z1402,Z1402⟩,⟨(R u109 Z2325 109),Z6529,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z612 u80 80),(R (R Z4945 u20 20) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1446 124),Z5732,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2395 45),(R Z6610 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z194,Z3585,Z194,Z194⟩,⟨(R (R Z907 u17 17) u20 20),Z5122,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1643,(R Z6000 u104 104),Z1643,Z1643⟩,⟨(R u49 Z2588 49),Z6875,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z347,Z3856,Z347,Z347⟩,⟨Z1154,(R (R Z5316 u20 20) u84 84),Z1154,Z1154⟩,⟨Z1936,Z6184,Z1936,Z1936⟩,⟨(R u103 Z2829 103),Z7348,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z500,(R (R Z4811 u62 62) u126 126),Z500,Z500⟩,⟨Z1307,(R (R Z5462 u62 62) u126 126),Z1307,Z1307⟩,⟨(R Z2188 u108 108),(R Z6418 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3022 u60 60),Z7679,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u16 Z684 16),Z5007,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1492 93),(R (R Z5759 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u16 Z2455 16),Z6668,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z267,Z3637,Z267,Z267⟩,⟨(R Z962 u17 17),Z5156,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1749,Z6038,Z1749,Z1749⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7045 u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u16 Z368 16),Z4740,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1184,(R (R Z5342 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1975,Z6230,Z1975,Z1975⟩,⟨Z2852,Z7507,Z2852,Z2852⟩⟩,⟨⟨Z533,Z4845,Z533,Z533⟩,⟨Z1350,(R (R Z5530 u62 62) u126 126),Z1350,Z1350⟩,⟨(R u44 Z2251 44),Z6454,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3082 124),Z7729,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z772 u80 80),Z5066,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1529 93),Z5838,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z6704,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z290,Z3737,Z290,Z290⟩,⟨Z1095,(R (R Z5198 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6084,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2731,Z7215,Z2731,Z2731⟩⟩,⟨⟨Z406,(R (R Z4766 u62 62) u126 126),Z406,Z406⟩,⟨Z1211,(R (R Z5369 u20 20) u84 84),Z1211,Z1211⟩,⟨Z2048,Z6282,Z2048,Z2048⟩,⟨Z2879,(R Z7570 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z556,Z4872,Z556,Z556⟩,⟨Z1374,Z5601,Z1374,Z1374⟩,⟨(R u109 Z2313 109),Z6494,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7810 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3505,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u16 Z790 16),Z5090,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1583 93),Z5960,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2549 113),Z6808,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3822,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1133,Z5264,Z1133,Z1133⟩,⟨(R u99 Z1854 99),Z6130,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2784 u126 126),Z7251,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z478,(R (R Z4786 u20 20) u84 84),Z478,Z478⟩,⟨Z1243,(R (R Z5403 u20 20) u84 84),Z1243,Z1243⟩,⟨(R u44 Z2138 44),Z6378,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z2967 u60 60) u62 62),Z7625,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u44 Z574 44),Z4912,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1407,Z5657,Z1407,Z1407⟩,⟨(R u45 Z2330 45),(R Z6538 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3264⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3326,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z616 u80 80) u108 108),(R (R (R (R Z4950 u20 20) u62 62) u84 84) u126 126),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u124 Z1455 124),Z5737,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2412 109),(R Z6618 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z218,Z3593,Z218,Z218⟩,⟨Z929,Z5131,Z929,Z929⟩,⟨Z1654,Z6012,Z1654,Z1654⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6882,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z356,Z3868,Z356,Z356⟩,⟨Z1160,(R (R Z5323 u20 20) u84 84),Z1160,Z1160⟩,⟨Z1943,Z6192,Z1943,Z1943⟩,⟨Z2835,Z7361,Z2835,Z2835⟩⟩,⟨⟨Z504,Z4816,Z504,Z504⟩,⟨Z1321,Z5472,Z1321,Z1321⟩,⟨(R u44 Z2199 44),Z6430,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3028 124),Z7687,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z715,Z5022,Z715,Z715⟩,⟨(R u93 Z1496 93),Z5779,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6678,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z275,Z3672,Z275,Z275⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5176 u62 62) u126 126),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1753,Z6052,Z1753,Z1753⟩,⟨Z2660,(R Z7099 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z372,(R (R Z4749 u62 62) u126 126),Z372,Z372⟩,⟨Z1192,(R (R Z5352 u20 20) u84 84),Z1192,Z1192⟩,⟨(R u103 Z2019 103),Z6242,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2856,(R Z7523 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z539,Z4852,Z539,Z539⟩,⟨Z1355,Z5536,Z1355,Z1355⟩,⟨(R u44 Z2260 44),Z6470,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3089 124),(R Z7745 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3470,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u16 Z778 16),Z5072,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1552 u126 126),(R (R Z5858 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6723 u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z294,Z3763,Z294,Z294⟩,⟨Z1108,(R (R Z5220 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u44 Z1829 44),Z6092,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2753,Z7222,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z434 65),Z4770,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1221,(R (R Z5376 u20 20) u84 84),Z1221,Z1221⟩,⟨(R Z2052 u39 39),Z6350,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2889 u104 104),(R Z7580 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z561,(R (R Z4887 u62 62) u126 126),Z561,Z561⟩,⟨Z1383,Z5607,Z1383,Z1383⟩,⟨(R u109 Z2317 109),Z6510,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3216,Z7835,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z174,Z3531,Z174,Z174⟩,⟨(R u16 Z794 16),Z5096,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1593 93),Z5968,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),Z6828,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3826,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1137,Z5272,Z1137,Z1137⟩,⟨(R (R Z1894 u33 33) u39 39),Z6146,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2796,Z7285,Z2796,Z2796⟩⟩,⟨⟨Z483,(R (R Z4792 u20 20) u84 84),Z483,Z483⟩,⟨(R Z1250 u84 84),(R (R (R (R Z5417 u20 20) u62 62) u84 84) u126 126),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u44 Z2152 44),Z6386,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7638,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4925,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1411,(R (R Z5678 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u45 Z2336 45),Z6550,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3307 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u44 (R u16 Z583 16) 44),(R (R Z4935 u62 62) u126 126),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R Z1434 u20 20),Z5710,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2362 109),Z6560,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z185,Z3546,Z185,Z185⟩,⟨(R u16 Z799 16),Z5106,(R u16 Z799 16),(R u16 Z799 16)⟩,⟨(R u16 Z1618 16),Z5982,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3847,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1143,(R (R Z5296 u62 62) u126 126),Z1143,Z1143⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6156,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2815,Z7322,Z2815,Z2815⟩⟩,⟨⟨Z491,Z4799,Z491,Z491⟩,⟨(R u29 Z1255 29),Z5436,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,Z6398,Z2180,Z2180⟩,⟨(R u124 Z2988 124),Z7651,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4979,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6628 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z244,Z3614,Z244,Z244⟩,⟨(R Z934 u81 81),Z5141,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1712,Z6022,Z1712,Z1712⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6984 u104 104),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3883,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1175,(R (R Z5331 u20 20) u84 84),Z1175,Z1175⟩,⟨Z1967,Z6210,Z1967,Z1967⟩,⟨Z2845,Z7389,Z2845,Z2845⟩⟩,⟨⟨Z509,Z4827,Z509,Z509⟩,⟨Z1336,(R (R Z5497 u62 62) u126 126),Z1336,Z1336⟩,⟨(R u99 Z2233 99),Z6440,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u124 Z3033 124),(R Z7707 u104 104),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z722,(R (R Z5052 u62 62) u126 126),Z722,Z722⟩,⟨(R u29 Z1501 29),Z5798,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),Z6684,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z283,Z3696,Z283,Z283⟩,⟨(R u29 Z1057 29),(R (R Z5185 u62 62) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1761 u97 97),Z6062,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R Z2677 u84 84),Z7131,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z391,Z4756,Z391,Z391⟩,⟨Z1200,(R (R Z5359 u20 20) u84 84),Z1200,Z1200⟩,⟨Z2041,Z6256,Z2041,Z2041⟩,⟨Z2864,(R Z7542 u104 104),Z2864,Z2864⟩⟩,⟨⟨Z545,Z4858,Z545,Z545⟩,⟨Z1360,(R (R Z5570 u62 62) u126 126),Z1360,Z1360⟩,⟨(R (R u44 Z2267 44) u60 60),Z6480,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u124 Z3100 124),Z7758,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u16 Z783 16),(R (R Z5078 u20 20) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1566 29),Z5907,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2526 49),Z6753,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z299,Z3795,Z299,Z299⟩,⟨Z1116,Z5249,Z1116,Z1116⟩,⟨Z1834,Z6106,Z1834,Z1834⟩,⟨Z2764,Z7232,Z2764,Z2764⟩⟩,⟨⟨Z455,Z4777,Z455,Z455⟩,⟨Z1230,(R (R Z5385 u20 20) u84 84),Z1230,Z1230⟩,⟨(R u109 Z2115 109),Z6360,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2901 49),Z7596,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z567,(R (R Z4896 u62 62) u126 126),Z567,Z567⟩,⟨Z1396,Z5642,Z1396,Z1396⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3317,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z594,(R (R Z4941 u20 20) u84 84),Z594,Z594⟩,⟨Z1442,Z5721,Z1442,Z1442⟩,⟨(R u45 Z2385 45),Z6568,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3575,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z904 u17 17) u20 20),Z5116,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u16 Z1626 16),Z5990,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2577 49),(R Z6860 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3852,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1147,(R (R Z5312 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1931,Z6178,Z1931,Z1931⟩,⟨(R u103 Z2821 103),Z7340,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z497,Z4804,Z497,Z497⟩,⟨(R u93 Z1292 93),Z5457,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2185 u108 108),Z6408,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,(R Z7664 u104 104),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z671,Z4986,Z671,Z671⟩,⟨(R u93 Z1489 93),Z5754,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2452 44),Z6660,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z262,Z3632,Z262,Z262⟩,⟨(R (R Z958 u17 17) u20 20),Z5147,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1735 u33 33),Z6030,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2649 u60 60),Z7029,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z365,Z4733,Z365,Z365⟩,⟨Z1180,(R (R (R (R Z5338 u20 20) u62 62) u84 84) u126 126),Z1180,Z1180⟩,⟨(R Z1972 u104 104),Z6218,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2849,(R Z7493 u104 104),Z2849,Z2849⟩⟩,⟨⟨Z524,Z4838,Z524,Z524⟩,⟨Z1347,(R (R Z5519 u62 62) u126 126),Z1347,Z1347⟩,⟨(R u44 Z2246 44),Z6448,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3051,Z7719,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3424,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z741,Z5062,Z741,Z741⟩,⟨(R u29 Z1508 29),(R (R Z5809 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6696,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z287,Z3730,Z287,Z287⟩,⟨(R u93 Z1082 93),(R (R Z5194 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6078,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2713 113),(R Z7151 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4761,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1205,(R (R Z5364 u20 20) u84 84),Z1205,Z1205⟩,⟨Z2045,Z6272,Z2045,Z2045⟩,⟨Z2873,Z7553,Z2873,Z2873⟩⟩,⟨⟨Z550,(R (R Z4866 u62 62) u126 126),Z550,Z550⟩,⟨Z1368,(R (R Z5586 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u45 Z2305 45),Z6488,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7767,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3500,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u16 Z787 16),(R (R Z5084 u20 20) u84 84),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1580 93),Z5954,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),(R Z6798 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z321,Z3811,Z321,Z321⟩,⟨Z1125,Z5259,Z1125,Z1125⟩,⟨(R u44 Z1838 44),Z6120,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2781 u126 126),Z7238,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z469,Z4783,Z469,Z469⟩,⟨Z1237,(R (R Z5398 u20 20) u84 84),Z1237,Z1237⟩,⟨(R u109 Z2128 109),(R Z6370 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),(R Z7609 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4905 u20 20) u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1403,Z5653,Z1403,Z1403⟩,⟨(R u109 Z2326 109),Z6530,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3321,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z4946 u20 20) u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 Z1449 124),Z5733,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2398 45),(R Z6612 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3586,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z926,(R (R Z5125 u62 62) u126 126),Z926,Z926⟩,⟨Z1647,Z6006,Z1647,Z1647⟩,⟨(R u49 Z2590 49),Z6876,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z353,Z3857,Z353,Z353⟩,⟨Z1155,(R (R Z5317 u20 20) u84 84),Z1155,Z1155⟩,⟨Z1937,Z6186,Z1937,Z1937⟩,⟨(R u103 Z2830 103),Z7352,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z501,Z4812,Z501,Z501⟩,⟨Z1309,Z5464,Z1309,Z1309⟩,⟨Z2189,(R Z6420 u104 104),Z2189,Z2189⟩,⟨(R Z3023 u60 60),Z7680,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3376,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z688,(R (R Z5010 u62 62) u126 126),Z688,Z688⟩,⟨(R u93 Z1493 93),Z5769,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6672,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z268,Z3639,Z268,Z268⟩,⟨Z980,Z5158,Z980,Z980⟩,⟨Z1750,Z6046,Z1750,Z1750⟩,⟨(R (R Z2653 u20 20) u60 60),Z7048,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z369,Z4741,Z369,Z369⟩,⟨Z1186,(R (R Z5345 u20 20) u84 84),Z1186,Z1186⟩,⟨(R Z1976 u104 104),Z6232,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2853,Z7511,Z2853,Z2853⟩⟩,⟨⟨Z534,(R (R Z4847 u62 62) u126 126),Z534,Z534⟩,⟨Z1351,Z5532,Z1351,Z1351⟩,⟨(R u44 Z2253 44),Z6456,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3083 124),Z7731,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3452,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z773 u80 80),Z5068,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5841 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z6708,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z291,Z3739,Z291,Z291⟩,⟨Z1098,(R (R Z5203 u20 20) u84 84),Z1098,Z1098⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6086,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2734,Z7216,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z4767,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1215,(R (R (R (R Z5371 u20 20) u62 62) u84 84) u126 126),Z1215,Z1215⟩,⟨Z2049,Z6286,Z2049,Z2049⟩,⟨Z2881,Z7573,Z2881,Z2881⟩⟩,⟨⟨Z557,(R (R Z4874 u62 62) u126 126),Z557,Z557⟩,⟨Z1375,Z5602,Z1375,Z1375⟩,⟨(R u109 Z2314 109),Z6496,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7811 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3506,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u16 Z791 16),Z5091,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1590 93),Z5962,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),(R Z6810 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3823,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1134,(R (R Z5266 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1860,Z6132,Z1860,Z1860⟩,⟨(R Z2785 u126 126),Z7256,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z480,(R (R Z4788 u20 20) u84 84),Z480,Z480⟩,⟨Z1247,(R (R (R (R Z5406 u20 20) u62 62) u84 84) u126 126),Z1247,Z1247⟩,⟨Z2145,Z6380,Z2145,Z2145⟩,⟨(R (R Z2968 u60 60) u62 62),Z7626,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u44 Z575 44),Z4916,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1408,(R (R Z5661 u62 62) u126 126),Z1408,Z1408⟩,⟨(R u45 Z2331 45),(R Z6540 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3272⟩⟩⟩,⟨⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨(R (R Z617 u80 80) u108 108),(R (R Z4951 u20 20) u84 84),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u124 Z1458 124),Z5739,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6620 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3594,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5136 u62 62) u126 126),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1655 u80 80),Z6014,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2605 113),Z6907,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z357,Z3875,Z357,Z357⟩,⟨Z1165,(R (R (R (R Z5325 u20 20) u62 62) u84 84) u126 126),Z1165,Z1165⟩,⟨Z1948,Z6194,Z1948,Z1948⟩,⟨Z2840,(R Z7371 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z505,Z4817,Z505,Z505⟩,⟨Z1322,Z5474,Z1322,Z1322⟩,⟨(R Z2215 u35 35),Z6432,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u124 Z3029 124),(R Z7689 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3386,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z718 u80 80),Z5037,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6680,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩⟩,⟨⟨Z276,Z3675,Z276,Z276⟩,⟨(R (R Z986 u81 81) u84 84),Z5177,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1755,Z6054,Z1755,Z1755⟩,⟨(R u124 Z2662 124),(R Z7110 u104 104),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 Z373 16),Z4751,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1193,(R (R Z5353 u20 20) u84 84),Z1193,Z1193⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6244,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2857,Z7526,Z2857,Z2857⟩⟩,⟨⟨Z541,Z4853,Z541,Z541⟩,⟨Z1356,Z5538,Z1356,Z1356⟩,⟨(R (R u44 Z2263 44) u60 60),Z6472,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3091 124),(R Z7746 u104 104),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3471,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u16 Z779 16),(R (R Z5073 u20 20) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1553,(R (R Z5862 u62 62) u126 126),Z1553,Z1553⟩,⟨Z2522,Z6730,Z2522,Z2522⟩⟩,⟨⟨Z295,Z3765,Z295,Z295⟩,⟨Z1109,(R (R Z5233 u62 62) u126 126),Z1109,Z1109⟩,⟨Z1830,Z6094,Z1830,Z1830⟩,⟨(R Z2755 u62 62),Z7224,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4772,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1222 u20 20),(R (R Z5377 u20 20) u84 84),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2053 u39 39),Z6352,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2890 u104 104),Z7587,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z562,Z4888,Z562,Z562⟩,⟨Z1388,Z5618,Z1388,Z1388⟩,⟨(R u109 Z2318 109),Z6512,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3232,Z7844,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z176,Z3533,Z176,Z176⟩,⟨(R u16 Z795 16),Z5098,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1594 93),Z5974,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2554 113),(R Z6831 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z331,Z3827,Z331,Z331⟩,⟨Z1138,Z5273,Z1138,Z1138⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6148,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2802,Z7308,Z2802,Z2802⟩⟩,⟨⟨Z485,(R (R Z4794 u20 20) u84 84),Z485,Z485⟩,⟨Z1251,Z5420,Z1251,Z1251⟩,⟨Z2156,Z6388,Z2156,Z2156⟩,⟨(R u124 Z2975 124),Z7639,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z579,Z4926,Z579,Z579⟩,⟨Z1412,(R (R Z5691 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u109 Z2356 109),Z6552,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3308 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u44 (R u16 Z584 16) 44),(R (R Z4937 u20 20) u84 84),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5715 u62 62) u126 126),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2364 109),Z6562,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3547,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u16 Z802 16),Z5108,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u16 Z1623 16),Z5984,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2574,Z6843,Z2574,Z2574⟩⟩,⟨⟨(R u103 Z336 103),Z3848,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1144,(R (R Z5301 u62 62) u126 126),Z1144,Z1144⟩,⟨Z1924,Z6168,Z1924,Z1924⟩,⟨(R u103 Z2816 103),(R Z7324 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z492,Z4800,Z492,Z492⟩,⟨(R u93 Z1281 93),Z5439,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,Z6400,Z2182,Z2182⟩,⟨(R Z2997 u126 126),(R Z7661 u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4981,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5748 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2424 109),Z6654,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z247,Z3617,Z247,Z247⟩,⟨Z936,Z5143,Z936,Z936⟩,⟨Z1723,Z6024,Z1723,Z1723⟩,⟨(R u113 Z2616 113),Z6991,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3884,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1177,(R (R Z5333 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1968,Z6212,Z1968,Z1968⟩,⟨Z2846,Z7390,Z2846,Z2846⟩⟩,⟨⟨Z510,Z4831,Z510,Z510⟩,⟨Z1341,Z5498,Z1341,Z1341⟩,⟨(R u99 Z2235 99),Z6442,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u124 Z3034 124),(R Z7708 u104 104),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨Z87,Z3418,Z87,Z87⟩,⟨Z724,(R (R Z5056 u62 62) u126 126),Z724,Z724⟩,⟨(R u29 Z1502 29),(R (R Z5800 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2495 49),Z6688,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z284,Z3719,Z284,Z284⟩,⟨(R u93 Z1070 93),(R (R Z5188 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1762 u97 97),Z6064,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2681,(R Z7148 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R Z400 u80 80),Z4757,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1201,(R (R (R (R Z5361 u20 20) u62 62) u84 84) u126 126),Z1201,Z1201⟩,⟨Z2042,(R Z6262 u104 104),Z2042,Z2042⟩,⟨Z2867,(R Z7543 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z546,Z4859,Z546,Z546⟩,⟨Z1362,(R (R Z5575 u62 62) u126 126),Z1362,Z1362⟩,⟨(R (R u44 Z2268 44) u60 60),Z6482,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7760,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3495,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u16 Z784 16),(R (R Z5079 u20 20) u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1567 29),Z5935,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),Z6763,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,Z3797,Z300,Z300⟩,⟨Z1119,(R (R Z5256 u62 62) u126 126),Z1119,Z1119⟩,⟨(R u44 Z1835 44),Z6114,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2772,Z7233,Z2772,Z2772⟩⟩,⟨⟨Z459,Z4779,Z459,Z459⟩,⟨Z1231,(R (R Z5386 u20 20) u84 84),Z1231,Z1231⟩,⟨(R u109 Z2116 109),Z6362,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),(R Z7606 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z568,(R (R Z4899 u62 62) u126 126),Z568,Z568⟩,⟨Z1400,Z5643,Z1400,Z1400⟩,⟨(R u109 Z2323 109),Z6524,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z599,(R (R Z4942 u20 20) u84 84),Z599,Z599⟩,⟨(R u124 Z1443 124),(R (R Z5723 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2386 45),(R Z6606 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3581,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z905 u17 17) u20 20),Z5118,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1628,Z5992,Z1628,Z1628⟩,⟨(R u49 Z2579 49),(R Z6862 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3854,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1148,(R (R Z5313 u20 20) u84 84),Z1148,Z1148⟩,⟨Z1934,Z6180,Z1934,Z1934⟩,⟨(R u103 Z2823 103),Z7342,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z498,Z4806,Z498,Z498⟩,⟨(R u93 Z1293 93),Z5458,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2186 u108 108),Z6410,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3020 u60 60),(R Z7665 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3370,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u16 Z682 16),(R (R Z4989 u62 62) u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1490 93),Z5756,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6664,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z263,Z3633,Z263,Z263⟩,⟨(R (R Z959 u17 17) u20 20),Z5152,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1736 u33 33),Z6034,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7042,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z366,Z4734,Z366,Z366⟩,⟨Z1181,(R (R Z5340 u20 20) u84 84),Z1181,Z1181⟩,⟨(R Z1973 u104 104),Z6224,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2850,Z7496,Z2850,Z2850⟩⟩,⟨⟨Z525,Z4840,Z525,Z525⟩,⟨Z1348,Z5521,Z1348,Z1348⟩,⟨(R u44 Z2247 44),Z6450,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3079 124),Z7725,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3427,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z767,Z5063,Z767,Z767⟩,⟨(R u93 Z1527 93),(R (R Z5812 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z6698,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z288,Z3732,Z288,Z288⟩,⟨(R u93 Z1083 93),(R (R Z5196 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6080,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2714 113),Z7165,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4763,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1209,(R (R Z5366 u20 20) u84 84),Z1209,Z1209⟩,⟨Z2046,Z6274,Z2046,Z2046⟩,⟨Z2875,Z7559,Z2875,Z2875⟩⟩,⟨⟨Z551,Z4869,Z551,Z551⟩,⟨Z1369,Z5591,Z1369,Z1369⟩,⟨(R u45 Z2309 45),Z6490,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3105,(R Z7807 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z163,Z3501,Z163,Z163⟩,⟨(R u16 Z788 16),(R (R (R (R Z5086 u20 20) u62 62) u84 84) u126 126),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1581 93),Z5956,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),Z6801,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3813,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1127,Z5261,Z1127,Z1127⟩,⟨(R u99 Z1847 99),Z6122,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2782 u126 126),Z7247,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z472,(R (R Z4784 u20 20) u84 84),Z472,Z472⟩,⟨Z1241,(R (R (R (R Z5401 u20 20) u62 62) u84 84) u126 126),Z1241,Z1241⟩,⟨(R Z2133 u97 97),(R Z6371 u104 104),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2942,(R Z7611 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4910,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1404,Z5654,Z1404,Z1404⟩,⟨(R u109 Z2328 109),Z6531,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z4947 u20 20) u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1451,Z5734,Z1451,Z1451⟩,⟨(R u109 Z2409 109),(R Z6614 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3589,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z927,Z5128,Z927,Z927⟩,⟨Z1650,Z6008,Z1650,Z1650⟩,⟨(R u113 Z2602 113),Z6877,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,Z3861,Z354,Z354⟩,⟨Z1157,(R (R Z5318 u20 20) u84 84),Z1157,Z1157⟩,⟨Z1939,Z6188,Z1939,Z1939⟩,⟨(R u103 Z2832 103),(R Z7354 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z502,Z4814,Z502,Z502⟩,⟨Z1315,Z5469,Z1315,Z1315⟩,⟨(R u44 Z2193 44),Z6426,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3024 u60 60),Z7684,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3380,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z696,Z5014,Z696,Z696⟩,⟨(R u93 Z1494 93),Z5770,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6674,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩⟩,⟨⟨Z269,Z3641,Z269,Z269⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5163 u62 62) u126 126),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1751,Z6048,Z1751,Z1751⟩,⟨(R (R Z2654 u20 20) u60 60),Z7050,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u16 Z370 16),Z4744,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1187,(R (R Z5347 u20 20) u84 84),Z1187,Z1187⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6238,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2854,(R Z7514 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z536,Z4849,Z536,Z536⟩,⟨Z1353,Z5533,Z1353,Z1353⟩,⟨(R u44 Z2255 44),(R Z6462 u104 104),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3085 124),(R Z7742 u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3455,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z774 u80 80),Z5069,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5848 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),Z6712,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z292,Z3741,Z292,Z292⟩,⟨Z1101,(R (R Z5204 u20 20) u84 84),Z1101,Z1101⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6088,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2744,Z7217,Z2744,Z2744⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4768 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1216,(R (R Z5373 u20 20) u84 84),Z1216,Z1216⟩,⟨Z2050,Z6288,Z2050,Z2050⟩,⟨Z2884,Z7577,Z2884,Z2884⟩⟩,⟨⟨Z559,Z4875,Z559,Z559⟩,⟨Z1377,Z5604,Z1377,Z1377⟩,⟨(R u109 Z2315 109),(R Z6502 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7814 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3527,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u16 Z792 16),Z5093,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1591 93),Z5964,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),Z6817,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z328,Z3824,Z328,Z328⟩,⟨Z1135,Z5267,Z1135,Z1135⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6138 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2786 u126 126),(R Z7266 u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z481,(R (R Z4789 u20 20) u84 84),Z481,Z481⟩,⟨(R Z1248 u84 84),(R (R (R (R Z5410 u20 20) u62 62) u84 84) u126 126),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u44 Z2150 44),Z6382,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7635 u104 104),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4919 u62 62) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1409,Z5666,Z1409,Z1409⟩,⟨(R u45 Z2333 45),Z6546,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3273⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3333,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z618,Z4953,Z618,Z618⟩,⟨(R Z1460 u84 84),(R (R Z5741 u62 62) u126 126),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2420 109),(R Z6622 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3595,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z931 u81 81) u84 84),Z5137,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1656 u80 80),Z6016,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2612 113),(R Z6951 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3880,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1167,(R (R Z5328 u20 20) u84 84),Z1167,Z1167⟩,⟨Z1949,Z6196,Z1949,Z1949⟩,⟨Z2841,(R Z7372 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z506,Z4819,Z506,Z506⟩,⟨Z1323,Z5477,Z1323,Z1323⟩,⟨(R u99 Z2229 99),Z6434,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u124 Z3030 124),Z7692,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3405,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z719 u80 80),(R (R Z5040 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5784 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6681,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩⟩,⟨⟨Z277,Z3677,Z277,Z277⟩,⟨(R Z988 u81 81),Z5179,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1756,Z6056,Z1756,Z1756⟩,⟨(R u124 Z2665 124),(R Z7120 u104 104),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z380,(R (R Z4752 u20 20) u84 84),Z380,Z380⟩,⟨Z1195,(R (R Z5354 u20 20) u84 84),Z1195,Z1195⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6246,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2858,Z7530,Z2858,Z2858⟩⟩,⟨⟨Z542,Z4854,Z542,Z542⟩,⟨Z1357,(R (R Z5540 u62 62) u126 126),Z1357,Z1357⟩,⟨(R u44 Z2264 44),Z6474,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u124 Z3093 124),(R Z7747 u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u16 Z780 16),(R (R Z5074 u20 20) u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1555 29),(R (R Z5864 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),Z6738,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z296,Z3767,Z296,Z296⟩,⟨Z1111,Z5242,Z1111,Z1111⟩,⟨Z1831,Z6096,Z1831,Z1831⟩,⟨(R Z2756 u62 62),Z7227,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4773,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1224 u20 20),(R (R Z5378 u20 20) u84 84),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2055 u39 39),Z6354,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2891 u104 104),(R Z7589 u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z563,Z4890,Z563,Z563⟩,⟨Z1392,(R (R Z5623 u62 62) u126 126),Z1392,Z1392⟩,⟨(R u109 Z2319 109),Z6514,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3233,Z7846,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z178,Z3536,Z178,Z178⟩,⟨(R u16 Z796 16),(R (R Z5100 u62 62) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1595 93),Z5976,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2555 113),Z6834,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z332,Z3830,Z332,Z332⟩,⟨Z1140,(R (R Z5275 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z6150,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2808 u39 39),(R Z7312 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z486,(R (R Z4795 u20 20) u84 84),Z486,Z486⟩,⟨(R Z1252 u84 84),Z5421,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2170,Z6390,Z2170,Z2170⟩,⟨(R u124 Z2976 124),Z7642,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u44 Z580 44),Z4927,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1413,(R (R Z5696 u62 62) u126 126),Z1413,Z1413⟩,⟨(R u109 Z2357 109),Z6554,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u124 Z3296 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33522 ok33522)
