import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s17741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648580960286) (lf 57349) (lf 57349)) (node (lf 100066766635142) (lf 1130534363923857512) (lf 100066766635142) (lf 100066766635142)) (lf 123709622493385) (lf 3277089)) (node (node (lf 1188963496369373188) (lf 138550545711156) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 65424633159703) (lf 8781713106670514438158) (lf 65424633159703) (lf 65424633159703)) (lf 1876163) (lf 3178869)) (node (node (lf 86321931657349) (lf 1044920335097200652) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228309023) (lf 8781397866791225835556) (lf 4228309023) (lf 4228309023)) (lf 1941613) (lf 13691805740)) (node (node (lf 828746454143238280) (lf 747687708499165220) (lf 828746454143238280) (lf 828746454143238280)) (lf 1062970472097464460) (lf 114852565098911132447113276) (lf 100065759117336))) (node (node (node (lf 1335443) (lf 1835048) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 738665108095631368) (lf 3154485291) (lf 3154485291)) (lf 1826971) (lf 3424565)) (node (node (lf 11476787339) (lf 14362935382) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925158) (lf 1044917583901622294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047258149) (lf 3539325)) (node (node (lf 30238650327059) (lf 1044920335231418382) (lf 30238650327059) (lf 30238650327059)) (node (lf 140750240579768) (lf 8781623046772594769956) (lf 140750240579768) (lf 140750240579768)) (lf 17047609578) (lf 1638595)) (node (node (lf 51129237020685) (lf 1107975678689460260) (lf 51129237020685) (lf 51129237020685)) (lf 64327403610181) (lf 9445881521099197104318) (lf 112160655343644))) (node (node (node (lf 11074084997) (lf 138553498501164) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 8560117987306438590472) (lf 3691421747) (lf 3691421747)) (lf 16980353237) (lf 3260741)) (node (node (lf 3154370575) (lf 138552827412566) (lf 3154370575) (lf 3154370575)) (node (lf 101717040857240) (lf 828752495148040224) (lf 101717040857240) (lf 101717040857240)) (lf 1892455) (lf 1144003925751349272)) (node (node (lf 7896026202252887867526) (lf 1098963531162615828) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8412670172896167502018) (lf 9445804913718660546598) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 68727329169461) (lf 1135024762163740739)) (node (node (lf 999886538786652302) (lf 1153012774474874918) (lf 999886538786652302) (lf 999886538786652302)) (lf 9003002018649834406036) (lf 3326211) (lf 13691486236))) (node (node (node (lf 2617434119) (lf 1835054) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025331) (lf 9445795892225754628108) (lf 134702591025331) (lf 134702591025331)) (lf 14967038111) (lf 3277145)) (node (node (lf 12013707411) (lf 1130511267736879112) (lf 12013707411) (lf 12013707411)) (node (lf 1466523) (lf 972886377069330464) (lf 1466523) (lf 1466523)) (lf 16577781959) (lf 109964250300446)) (node (node (lf 31337759285257) (lf 137999849668640) (lf 31337759285257) (lf 31337759285257)) (node (lf 128106595147913) (lf 9076870068527682142312) (lf 128106595147913) (lf 128106595147913)) (lf 140204310323383) (lf 900806797093486616)) (node (node (lf 1466531) (lf 1098986071620747332) (lf 1466531) (lf 1466531)) (lf 9076798002144061571270) (lf 3178773) (lf 10603577374)))) (node (node (node (node (lf 1106053) (lf 109963377033256) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 1130538761970434152) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 977398781112287384) (lf 3162407)) (node (node (lf 1188972293469052932) (lf 123158994010166) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 101717107957927) (lf 9076870019049658892302) (lf 101717107957927) (lf 101717107957927)) (lf 1892547) (lf 3252619)) (node (node (lf 99516339626117) (lf 1107970729880502284) (lf 99516339626117) (lf 99516339626117)) (node (lf 8523341855) (lf 8707691955289546227748) (lf 8523341855) (lf 8523341855)) (lf 138554371817700) (lf 1335342)) (node (node (lf 1269787) (lf 891802890870751259) (lf 1269787) (lf 1269787)) (lf 614415) (lf 9445872513900345000124) (lf 13691453464))) (node (node (node (lf 872488965) (lf 15032762412) (lf 872488965) (lf 872488965)) (node (lf 33538124849165) (lf 1044909887320227848) (lf 33538124849165) (lf 33538124849165)) (lf 2056395) (lf 3211577)) (node (node (lf 1206988890263601156) (lf 123159531061332) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9076653868811560468630) (lf 7305649325995941199894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852564517) (lf 3473791)) (node (node (lf 87421443301523) (lf 1130534357884059662) (lf 87421443301523) (lf 87421443301523)) (node (lf 680003) (lf 9445795905419894161444) (lf 680003) (lf 680003)) (lf 909417) (lf 138552156643452)) (node (node (lf 990878240020267148) (lf 1130511269750145062) (lf 990878240020267148) (lf 990878240020267148)) (lf 64327672045589) (lf 141304359002337) (lf 10469343260))) (node (node (node (lf 13221601413) (lf 1144052852273938476) (lf 13221601413) (lf 13221601413)) (node (lf 12282388627) (lf 8707908112678497615880) (lf 12282388627) (lf 12282388627)) (lf 16980353181) (lf 3211591)) (node (node (lf 86871016292486) (lf 1144052858850623612) (lf 86871016292486) (lf 86871016292486)) (node (lf 417835) (lf 1107975676205760544) (lf 417835) (lf 417835)) (lf 7047274535) (lf 109964250284060)) (node (node (lf 18143619768341) (lf 738675561106538518) (lf 18143619768341) (lf 18143619768341)) (node (lf 8412670172895966150788) (lf 8781713129760258621496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104664461493) (lf 1835203)) (node (node (lf 18144022470681) (lf 1062950677531951160) (lf 18144022470681) (lf 18144022470681)) (lf 1761367) (lf 3547567) (lf 1135030261869674524))) (node (node (node (lf 10134560903) (lf 17046683694) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025301) (lf 738668406630514702) (lf 134702591025301) (lf 134702591025301)) (lf 123709958095064) (lf 3490139)) (node (node (lf 15944596496403) (lf 1130531058946473992) (lf 15944596496403) (lf 15944596496403)) (node (lf 4094074909) (lf 1108004263508508704) (lf 4094074909) (lf 4094074909)) (lf 128108541542600) (lf 1134993975838007326)) (node (node (lf 48932092911641) (lf 118757658394656) (lf 48932092911641) (lf 48932092911641)) (node (lf 128107668906121) (lf 9445804952201567518828) (lf 128107668906121) (lf 128107668906121)) (lf 1112522164304265398) (lf 109961363652632)) (node (node (lf 88255274414891845003001860) (lf 1062958374113345606) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 9076798002144061472918) (lf 3162391) (lf 1008906382692761630)))) (node (node (node (node (lf 1597573) (lf 13691846696) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 1130537662727225452) (lf 31338833174537) (lf 31338833174537)) (lf 1827037) (lf 3391789)) (node (node (lf 13490004101) (lf 15033876534) (lf 13490004101) (lf 13490004101)) (node (lf 105015777091735) (lf 7305649324896429572116) (lf 105015777091735) (lf 105015777091735)) (lf 1925283) (lf 3187075)) (node (node (lf 7822230220957885309074) (lf 738675560569667598) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819292319) (lf 8781532974780047196196) (lf 12819292319) (lf 12819292319)) (lf 1957999) (lf 12080930868)) (node (node (lf 1302683) (lf 972867689868099620) (lf 1302683) (lf 1302683)) (lf 778255) (lf 70927023792239) (lf 1135030261601239064))) (node (node (node (lf 1409392645) (lf 123157516566572) (lf 1409392645) (lf 1409392645)) (node (lf 25841409253391) (lf 6789140484234552836104) (lf 25841409253391) (lf 25841409253391)) (lf 8389369941) (lf 3473723)) (node (node (lf 112710479093899) (lf 138553499156604) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772715033) (lf 8781695096670051434518) (lf 31339772715033) (lf 31339772715033)) (lf 15638241477) (lf 89620398538776)) (node (node (lf 100615985488019) (lf 738675560972320788) (lf 100615985488019) (lf 100615985488019)) (node (lf 1728707) (lf 8707691956389057855526) (lf 1728707) (lf 1728707)) (lf 1056877) (lf 963886874261880899)) (node (node (lf 1302559) (lf 1044926383417786406) (lf 1302559) (lf 1302559)) (lf 102762974708232082422267924) (lf 141304291885280) (lf 1144000075715166236))) (node (node (node (lf 1105927) (lf 123157516566574) (lf 1105927) (lf 1105927)) (node (lf 31339638579221) (lf 9445804897225986129928) (lf 31339638579221) (lf 31339638579221)) (lf 6376054815) (lf 3424597)) (node (node (lf 9530605704) (lf 698136016694919176) (lf 9530605704) (lf 9530605704)) (node (lf 1548459) (lf 1071947978161569824) (lf 1548459) (lf 1548459)) (lf 6912794663) (lf 954848888547205148)) (node (node (lf 18143619768329) (lf 972862741730230294) (lf 18143619768329) (lf 18143619768329)) (node (lf 1035937878814244998) (lf 8781713137456840015942) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1135041812513980596) (lf 16912449603)) (node (node (lf 158331889221656) (lf 1130534360702631992) (lf 158331889221656) (lf 158331889221656)) (lf 47834326425623) (lf 3260681) (lf 109961766305822))) (node (node (node (lf 11208351879) (lf 954875283268862004) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 7231862345302922264590) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 140752589652184) (lf 3162467)) (node (node (lf 46732801187861) (lf 1130534357481406472) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 1108016358136594464) (lf 8389107741) (lf 8389107741)) (lf 15638249672) (lf 13422321704)) (node (node (lf 119307280507029) (lf 130852286480416) (lf 119307280507029) (lf 119307280507029)) (lf 1044953874296258696) (lf 1040507) (lf 123155503218712)) (node (node (lf 1026919682161262724) (lf 1044953871208480856) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1549287205854937112) (lf 3522845) (lf 7896161313535881281566)))) (node (node (node (node (lf 1597575) (lf 15034056744) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 1130538762238869612) (lf 57728185999397) (lf 57728185999397)) (lf 1810587) (lf 3408175)) (node (node (lf 1006739467) (lf 15034056904) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669463) (lf 9003074038853966594068) (lf 135802102669463) (lf 135802102669463)) (lf 1876069) (lf 3416479)) (node (node (lf 1237015) (lf 882790748645785614) (lf 1237015) (lf 1237015)) (node (lf 2105535) (lf 8781541981979301953572) (lf 2105535) (lf 2105535)) (lf 8523735087) (lf 1144014371850010678)) (node (node (lf 18143888187405) (lf 1071946878649925659) (lf 18143888187405) (lf 18143888187405)) (lf 14430150867) (lf 115457101795695841518534718) (lf 900806797361922076))) (node (node (node (lf 4630683653) (lf 1671212) (lf 4630683653) (lf 4630683653)) (node (lf 11142328842320922066958) (lf 6789149491433807593480) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 15101305037) (lf 3547567)) (node (node (lf 112710479093893) (lf 15034122324) (lf 112710479093893) (lf 112710479093893)) (node (lf 1405154423310975000) (lf 9445795897723312766998) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 15906676901) (lf 123158389784600)) (node (node (lf 118209782210711) (lf 1044920335634071572) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111747322053) (lf 9445777892120896274470) (lf 117111747322053) (lf 117111747322053)) (lf 16577896691) (lf 1144030862041055299)) (node (node (lf 86441664369572614550798358) (lf 1071947981182058534) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 134704738771093) (lf 3219847) (lf 1008906382558543900))) (node (node (node (lf 4764803079) (lf 138552156323886) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864341) (lf 7305649320498383061004) (lf 64325255864341) (lf 64325255864341)) (lf 15101321431) (lf 3490135)) (node (node (lf 5570207763) (lf 738675560167014408) (lf 5570207763) (lf 5570207763)) (node (lf 1564843) (lf 1071957873766367264) (lf 1564843) (lf 1564843)) (lf 15638257831) (lf 13087506460)) (node (node (lf 48929945346057) (lf 1098963531296833558) (lf 48929945346057) (lf 48929945346057)) (node (lf 128106595147973) (lf 9445840960107865620550) (lf 128106595147973) (lf 128106595147973)) (lf 13798732086116386258998) (lf 17047249022)) (node (node (lf 417827) (lf 1062957274601717828) (lf 417827) (lf 417827)) (lf 103367511405016791359471638) (lf 3195149) (lf 1144001175226744862))) (node (node (node (lf 13356032135) (lf 1008923976355463220) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 8781388847497343172622) (lf 1499191) (lf 1499191)) (lf 843843) (lf 3342697)) (node (node (lf 83418980840616371656237060) (lf 698139315498287116) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12685058205) (lf 6789149506826970382372) (lf 12685058205) (lf 12685058205)) (lf 16040960235) (lf 1335336)) (node (node (lf 101715094446217) (lf 135250333057056) (lf 101715094446217) (lf 101715094446217)) (lf 130305886822541) (lf 2056427) (lf 1143997876691910680)) (node (node (lf 88858040197222780681601030) (lf 1098997066737025112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 119311441764553) (lf 3490079) (lf 15033679902))))) (node (node (node (node (node (lf 155653) (lf 15032746024) (lf 155653) (lf 155653)) (node (lf 126456052375714) (lf 1099005862830047336) (lf 126456052375714) (lf 126456052375714)) (lf 123709622493337) (lf 3178789)) (node (node (lf 1188972292462395396) (lf 139650057355316) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 93694038668630720082395158) (lf 9003074035555431710734) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1876131) (lf 3277173)) (node (node (lf 99516339658901) (lf 1062934733606715404) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341879) (lf 9445480653445977653284) (lf 8523341879) (lf 8523341879)) (lf 8389500973) (lf 117653515894819)) (node (node (lf 972861642219094152) (lf 747687706351681572) (lf 972861642219094152) (lf 972861642219094152)) (lf 8707854107422429315212) (lf 141304224719085) (lf 123158725328920))) (node (node (node (lf 1597587) (lf 138553498501160) (lf 1597587) (lf 1597587)) (node (lf 3154468875) (lf 747672307484590088) (lf 3154468875) (lf 3154468875)) (lf 1728715) (lf 3424567)) (node (node (lf 7453250302387237781643) (lf 1835208) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651925142) (lf 1071939182068498454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315693637) (lf 3359103)) (node (node (lf 47832447049751) (lf 1130531059349127182) (lf 47832447049751) (lf 47832447049751)) (node (lf 565315) (lf 8781695104366632828964) (lf 565315) (lf 565315)) (lf 17047609574) (lf 139651400097918)) (node (node (lf 85837127663781805736280084) (lf 1153011674963247140) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 48933972254741) (lf 9408965512754617893054) (lf 123155771621404))) (node (node (node (lf 13221568645) (lf 139653010145324) (lf 13221568645) (lf 13221568645)) (node (lf 12282405043) (lf 8707691939896383438856) (lf 12282405043) (lf 12282405043)) (lf 14832803997) (lf 3293509)) (node (node (lf 9961448981879698046982) (lf 139652339056726) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 516147) (lf 891802890870751264) (lf 516147) (lf 516147)) (lf 7449944167) (lf 878288799225069596)) (node (node (lf 7896026205551489900678) (lf 1107970730417373204) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7822338331541218279556) (lf 8707908139066776682552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13724936101522781798484) (lf 1144031961552699427)) (node (node (lf 999903581552459926) (lf 891813891691561016) (lf 999903581552459926) (lf 999903581552459926)) (lf 9002984002601856041108) (lf 3350935) (lf 116558702215196))) (node (node (node (lf 4764917767) (lf 138553498501166) (lf 4764917767) (lf 4764917767)) (node (lf 103916265447589) (lf 6051198666989325418510) (lf 103916265447589) (lf 103916265447589)) (lf 17114587295) (lf 3342681)) (node (node (lf 12013723795) (lf 891797947497889800) (lf 12013723795) (lf 12013723795)) (node (lf 2056371) (lf 1071965570347876384) (lf 2056371) (lf 2056371)) (lf 16577781927) (lf 963857187447529502)) (node (node (lf 48929945329673) (lf 101165472088096) (lf 48929945329673) (lf 48929945329673)) (node (lf 128107668906181) (lf 9445804950002544263272) (lf 128107668906181) (lf 128107668906181)) (lf 140204310192311) (lf 7895918115857467949080)) (node (node (lf 1351717) (lf 1107993270875504708) (lf 1351717) (lf 1351717)) (lf 8191327264458147414166) (lf 3195157) (lf 1144001175226794014)))) (node (node (node (node (lf 1138821) (lf 963870381587218472) (lf 1138821) (lf 1138821)) (node (lf 31338833174565) (lf 1071986464089030764) (lf 31338833174565) (lf 31338833174565)) (lf 1008925627905540248) (lf 3211559)) (node (node (lf 10268778631) (lf 13691699254) (lf 10268778631) (lf 10268778631)) (node (lf 101717107957911) (lf 9445840929321540042766) (lf 101717107957911) (lf 101717107957911)) (lf 1892515) (lf 3277175)) (node (node (lf 117110136348821) (lf 698139315632504846) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564855) (lf 8781478931584518651940) (lf 1564855) (lf 1564855)) (lf 130307833233612) (lf 139648916504622)) (node (node (lf 237595) (lf 891802896575283236) (lf 237595) (lf 237595)) (lf 778311) (lf 9445872513899808129212) (lf 1008923974476415000))) (node (node (node (lf 1409359877) (lf 376876) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 1071931485487104008) (lf 59926403915789) (lf 59926403915789)) (lf 1663131) (lf 3277113)) (node (node (lf 1206988891270258692) (lf 14228750420) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1515577) (lf 8781388851895389683734) (lf 1515577) (lf 1515577)) (lf 6778560549) (lf 3506559)) (node (node (lf 87421443301511) (lf 1098963530759962638) (lf 87421443301511) (lf 87421443301511)) (node (lf 1614019) (lf 9076870031144286797860) (lf 1614019) (lf 1614019)) (lf 1056879) (lf 138552156323907)) (node (node (lf 990895282651873428) (lf 891803996086911014) (lf 990895282651873428) (lf 990895282651873428)) (lf 64327135043605) (lf 17249067261) (lf 109961632137244))) (node (node (node (lf 11074183301) (lf 123157382332462) (lf 11074183301) (lf 11074183301)) (node (lf 16308953267) (lf 9076861008551869251592) (lf 16308953267) (lf 16308953267)) (lf 1826911) (lf 3260743)) (node (node (lf 1171597) (lf 139654889193596) (lf 1171597) (lf 1171597)) (node (lf 94905178124558540946620442) (lf 828753594659684384) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7449927719) (lf 112160655564828)) (node (node (lf 13745439023113) (lf 747682760361295894) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736550504384708614) (lf 9076861034940148318264) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 139104664330421) (lf 138553498820732)) (node (node (lf 1297054836638056472) (lf 1130533261190987832) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 65426915254343) (lf 3178761) (lf 1144037461124431900))) (node (node (node (lf 11208302727) (lf 1008906384169156660) (lf 11208302727) (lf 11208302727)) (node (lf 134702322458773) (lf 1107963581577822222) (lf 134702322458773) (lf 134702322458773)) (lf 1153045214564942040) (lf 3539291)) (node (node (lf 29139004497941) (lf 1062934733338279944) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107765) (lf 1108013059601661984) (lf 8389107765) (lf 8389107765)) (lf 15638249700) (lf 10939105320)) (node (node (lf 48932092846089) (lf 127553751547936) (lf 48932092846089) (lf 48932092846089)) (node (lf 1044953874296258756) (lf 9076897092324469669996) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1144050110474928310) (lf 123155503185944)) (node (node (lf 98967120789636) (lf 1130533262130511942) (lf 98967120789636) (lf 98967120789636)) (lf 9076798001593970114710) (lf 3375389) (lf 13423067166)))) (node (node (node (node (lf 1138823) (lf 117661166649384) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 1108015258624950299) (lf 57728185999399) (lf 57728185999399)) (lf 1810643) (lf 3440941)) (node (node (lf 110511187370117) (lf 1135030263614505014) (lf 110511187370117) (lf 110511187370117)) (node (lf 135802505339063) (lf 8560027921910960783380) (lf 135802505339063) (lf 135802505339063)) (lf 1990851) (lf 3219847)) (node (node (lf 7822230218758660702340) (lf 738668412469018638) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 17114325175) (lf 7969885242734605287460) (lf 17114325175) (lf 17114325175)) (lf 1040495) (lf 1144013269854871604)) (node (node (lf 1269907) (lf 1044925283906158628) (lf 1269907) (lf 1269907)) (lf 909327) (lf 115457138711704186634747998) (lf 1144037460855996440))) (node (node (node (lf 2483134469) (lf 12214255660) (lf 2483134469) (lf 2483134469)) (node (lf 34637770711055) (lf 8560027915313891016712) (lf 34637770711055) (lf 34637770711055)) (lf 6241820701) (lf 3506491)) (node (node (lf 10537246853) (lf 16913105020) (lf 10537246853) (lf 10537246853)) (node (lf 31339638497305) (lf 9445777883324803252246) (lf 31339638497305) (lf 31339638497305)) (lf 15638241445) (lf 109964250251288)) (node (node (lf 118208171532435) (lf 747682760227078164) (lf 118208171532435) (lf 118208171532435)) (node (lf 1459212463387459588) (lf 9445561719338782097446) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1056873) (lf 14228414548)) (node (node (lf 18144022421519) (lf 1130531060959739942) (lf 18144022421519) (lf 18144022421519)) (lf 102762974726248130400518164) (lf 3162371) (lf 900818891990007836))) (node (node (node (lf 1006706695) (lf 12214255662) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412517) (lf 6051171644292049518604) (lf 64324987412517) (lf 64324987412517)) (lf 1040479) (lf 3539285)) (node (node (lf 1204243) (lf 698139315229851656) (lf 1204243) (lf 1204243)) (node (lf 1548443) (lf 1107976775717404704) (lf 1548443) (lf 1548443)) (lf 16040927463) (lf 963856087935901724)) (node (node (lf 31338296188951) (lf 1044920335768289302) (lf 31338296188951) (lf 31338296188951)) (node (lf 8486466154191170060422) (lf 9003074066341757288518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1103514964915290292) (lf 16913031292)) (node (node (lf 303139) (lf 972885282054144068) (lf 303139) (lf 303139)) (lf 52232641372183) (lf 3293449) (lf 112160789561374))) (node (node (node (lf 13355835527) (lf 123158993993780) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 7305649321597894688782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 843877) (lf 3178857)) (node (node (lf 83417800140907063963435012) (lf 1098963530357309448) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548469) (lf 1153052355081388064) (lf 1548469) (lf 1548469)) (lf 15638233288) (lf 13423370280)) (node (node (lf 101715094462601) (lf 138004682096672) (lf 101715094462601) (lf 101715094462601)) (lf 1044953874296242312) (lf 2072827) (lf 10200907800)) (node (node (lf 1026919682161262724) (lf 1130531064315183192) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 189121973370904) (lf 3408159) (lf 116558836432926)))) (node (node (node (node (lf 1204363) (lf 1671208) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 1099009161364930670) (lf 57727112224777) (lf 57727112224777)) (lf 1827027) (lf 3457327)) (node (node (lf 2885787659) (lf 1671368) (lf 2885787659) (lf 2885787659)) (node (lf 135801968418967) (lf 9076861015148939018260) (lf 135801968418967) (lf 135801968418967)) (lf 7315726437) (lf 3441021)) (node (node (lf 30238650343447) (lf 1130511268139532302) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548473) (lf 9002902910864219226148) (lf 1548473) (lf 1548473)) (lf 139654017663206) (lf 1144014369366499382)) (node (node (lf 33537319477261) (lf 1071946881670430756) (lf 33537319477261) (lf 33537319477261)) (lf 14430134419) (lf 141304358887647) (lf 1008893188418813980))) (node (node (node (lf 4630814725) (lf 14227767340) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 8560036922513145774088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 16980386013) (lf 3178821)) (node (node (lf 918820095354028164) (lf 138552693194836) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12416639157) (lf 9076870023447705403414) (lf 12416639157) (lf 12416639157)) (lf 16443547845) (lf 10201096216)) (node (node (lf 6715326495144419672198) (lf 1062934734143586324) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 125907840344261) (lf 9076861025044543668262) (lf 125907840344261) (lf 125907840344261)) (lf 16443662515) (lf 14362632278)) (node (node (lf 86441664369572614550798350) (lf 1130534359494672422) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 134704470204565) (lf 3260675) (lf 112163609083932))) (node (node (node (lf 1543626759) (lf 14227767342) (lf 1543626759) (lf 1543626759)) (node (lf 64324987297813) (lf 8560027917512914272268) (lf 64324987297813) (lf 64324987297813)) (lf 17114603743) (lf 3539287)) (node (node (lf 3422740499) (lf 747682759421771784) (lf 3422740499) (lf 3422740499)) (node (lf 1564827) (lf 1107986671322202144) (lf 1564827) (lf 1564827)) (lf 16577847527) (lf 1134992876326379548)) (node (node (lf 18143619751945) (lf 1107970730551590934) (lf 18143619751945) (lf 18143619751945)) (node (lf 110514274869385) (lf 9076861052532334362712) (lf 110514274869385) (lf 110514274869385)) (lf 13798700558169410289718) (lf 1144052852273938499)) (node (node (lf 1351843) (lf 1130533261996294212) (lf 1351843) (lf 1351843)) (lf 135804250415303) (lf 3244301) (lf 123155905871902))) (node (node (node (lf 7305658333200028598407) (lf 15033860148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772698647) (lf 9002749776382260445198) (lf 31339772698647) (lf 31339772698647)) (lf 106994141370981130044981282) (lf 3285391)) (node (node (lf 86321931657363) (lf 738675560435449868) (lf 86321931657363) (lf 86321931657363)) (node (lf 16980091061) (lf 7305658340891777351716) (lf 16980091061) (lf 16980091061)) (lf 15906726059) (lf 138549404860456)) (node (node (lf 119307280490633) (lf 135248185573408) (lf 119307280490633) (lf 119307280490633)) (lf 1062970472097464516) (lf 2072701) (lf 98966247473176)) (node (node (lf 88859811084653856798556166) (lf 1062977065811017832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 123709622509769) (lf 3522847) (lf 1135030262003892254))))) (node (node (node (node (node (lf 155659) (lf 360488) (lf 155659) (lf 155659)) (node (lf 126455045701766) (lf 1130537662458789992) (lf 126455045701766) (lf 126455045701766)) (lf 119311307448473) (lf 3195173)) (node (node (lf 9740061028098481635332) (lf 112163609296950) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 93696104703966975552176150) (lf 9076861011850404134926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1925351) (lf 3309941)) (node (node (lf 99516071190661) (lf 1130534357749841932) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228243487) (lf 7305739405685070168100) (lf 4228243487) (lf 4228243487)) (lf 139104127639757) (lf 15033720876)) (node (node (lf 972878684850667668) (lf 828752501791981604) (lf 972878684850667668) (lf 972878684850667668)) (lf 1062970472097415308) (lf 9445872513900345131228) (lf 13423018008))) (node (node (node (lf 7158066364012550996100) (lf 139653010145320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128654337392778) (lf 828737101985218568) (lf 128654337392778) (lf 128654337392778)) (lf 2056403) (lf 3473719)) (node (node (lf 1155085) (lf 16913072252) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 1107967979624333334) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7315693605) (lf 3383707)) (node (node (lf 84022336846697872777953286) (lf 1062934733740933134) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 581699) (lf 9445777891021384646692) (lf 581699) (lf 581699)) (lf 7449976937) (lf 1671235)) (node (node (lf 85837127663781805736280076) (lf 828753601303609382) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 64327403610133) (lf 2105473) (lf 10469310492))) (node (node (node (lf 10000375941) (lf 16912449580) (lf 10000375941) (lf 10000375941)) (node (lf 12148170899) (lf 8781478916191355863048) (lf 12148170899) (lf 12148170899)) (lf 16980353229) (lf 3342661)) (node (node (lf 10671480971) (lf 16913268860) (lf 10671480971) (lf 10671480971)) (node (lf 516139) (lf 1044925280483049504) (lf 516139) (lf 516139)) (lf 7986815079) (lf 89620666974236)) (node (node (lf 7896026205551422750854) (lf 85222217744406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8412634141899923931268) (lf 8781695115361749106744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13724904574675183108148) (lf 1835171)) (node (node (lf 999903581552459918) (lf 1044936279022436408) (lf 999903581552459918) (lf 999903581552459918)) (lf 9003002017000365523092) (lf 3482023) (lf 117658213859356))) (node (node (node (lf 4765048839) (lf 139653010145326) (lf 4765048839) (lf 4765048839)) (node (lf 101716973625493) (lf 675618011578810382) (lf 101716973625493) (lf 101716973625493)) (lf 141302345490649) (lf 3359067)) (node (node (lf 7748434236364146507923) (lf 972862740790706184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150015983770) (lf 1107994367903711264) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15503777959) (lf 10940039198)) (node (node (lf 31338296188937) (lf 107762541953056) (lf 31338296188937) (lf 31338296188937)) (node (lf 119310502109321) (lf 9003083094431732973676) (lf 119310502109321) (lf 119310502109321)) (lf 1144050111280365782) (lf 1008893188150378520)) (node (node (lf 29140078370853) (lf 1044943975603830854) (lf 29140078370853) (lf 29140078370853)) (lf 9076798002144061571222) (lf 3277077) (lf 1008905283181117470)))) (node (node (node (node (lf 1204357) (lf 123157516566568) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 1130534364192292972) (lf 22542605918217) (lf 22542605918217)) (lf 761939) (lf 3309863)) (node (node (lf 13490004103) (lf 1008923976489680950) (lf 13490004103) (lf 13490004103)) (node (lf 135802102669491) (lf 1107966880112705556) (lf 135802102669491) (lf 135802102669491)) (lf 1990891) (lf 3309943)) (node (node (lf 6641530511650192507012) (lf 698140415144149006) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564831) (lf 9445561718239270469668) (lf 1564831) (lf 1564831)) (lf 138554371817676) (lf 112162266964020)) (node (node (lf 253979) (lf 891802894427799588) (lf 253979) (lf 253979)) (lf 909383) (lf 9335178535360133824700) (lf 117657945423896))) (node (node (node (lf 2483101701) (lf 123157382332460) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 1107960283042938888) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 9224371956932425629850) (lf 3359035)) (node (node (lf 10537246859) (lf 123159665279062) (lf 10537246859) (lf 10537246859)) (node (lf 31339772813353) (lf 8707610882799672016918) (lf 31339772813353) (lf 31339772813353)) (lf 15906709733) (lf 702645109250031640)) (node (node (lf 100615985504407) (lf 698140415546802196) (lf 100615985504407) (lf 100615985504407)) (node (lf 1630403) (lf 9445804912619148918820) (lf 1630403) (lf 1630403)) (lf 8657936489) (lf 138552156905596)) (node (node (lf 990895282651873420) (lf 1130512369261789222) (lf 990895282651873420) (lf 990895282651873420)) (lf 102762089264516544363790356) (lf 17249067233) (lf 123155771670556))) (node (node (node (lf 13221666949) (lf 12080021550) (lf 13221666949) (lf 13221666949)) (node (lf 8929043885775664726162) (lf 9445795890026731372552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 778327) (lf 3375445)) (node (node (lf 1171593) (lf 129752774959212) (lf 1171593) (lf 1171593)) (node (lf 1564861) (lf 1044926379994693664) (lf 1564861) (lf 1564861)) (lf 7986798663) (lf 112163273539612)) (node (node (lf 31337759301653) (lf 882790749182656534) (lf 31337759301653) (lf 31337759301653)) (node (lf 1035945575462789314) (lf 9076870042139403075640) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 134705544077493) (lf 139653010448510)) (node (node (lf 1297054836638056472) (lf 1071957873766367259) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 48934106488855) (lf 3211529) (lf 139648446742556))) (node (node (node (lf 13355786375) (lf 112163609280564) (lf 13355786375) (lf 13355786375)) (node (lf 6936804533563976614036) (lf 6125057700878335901710) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 140752589668572) (lf 3318163)) (node (node (lf 46731190542357) (lf 1130533257969762312) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 1108015258624950304) (lf 4094009373) (lf 4094009373)) (lf 128108541542600) (lf 10939121704)) (node (node (lf 84122774184073) (lf 138004279394336) (lf 84122774184073) (lf 84122774184073)) (node (lf 1044945627757707400) (lf 9445840982098098176110) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9372058511608756486326) (lf 10200875032)) (node (node (lf 125356406513826) (lf 1071965573368102982) (lf 125356406513826) (lf 125356406513826)) (lf 1777753) (lf 3391773) (lf 123158993813534)))) (node (node (node (node (lf 1204359) (lf 15034023976) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 1108015261108060268) (lf 57727112241161) (lf 57727112241161)) (lf 1810635) (lf 3457325)) (node (node (lf 13490135177) (lf 1144037462869262390) (lf 13490135177) (lf 13490135177)) (node (lf 101717107859607) (lf 8781388850795878055956) (lf 101717107859607) (lf 101717107859607)) (lf 1990819) (lf 3375485)) (node (node (lf 7822230220957683957892) (lf 747682759824424974) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 17114325151) (lf 8560181053094384680996) (lf 17114325151) (lf 17114325151)) (lf 8523735087) (lf 12215148598)) (node (node (lf 1269899) (lf 1062939682415673380) (lf 1269899) (lf 1269899)) (lf 7449665551) (lf 115457138711704186634616894) (lf 138548666662936))) (node (node (node (lf 4630618117) (lf 1638444) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 8707601867903835865096) (lf 61026049777679) (lf 61026049777679)) (lf 8389369885) (lf 3522875)) (node (node (lf 13758472325) (lf 17047322750) (lf 13758472325) (lf 13758472325)) (node (lf 11511025036863824265240) (lf 8781713111068560949270) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 16443613413) (lf 123156242300952)) (node (node (lf 100615985488007) (lf 882790749048438804) (lf 100615985488007) (lf 100615985488007)) (node (lf 1459221259480481796) (lf 8707908129171172032550) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1657395038999380072) (lf 14227767363)) (node (node (lf 34636831121431) (lf 1062940781927301158) (lf 34636831121431) (lf 34636831121431)) (lf 134704738771141) (lf 3187075) (lf 1008905283046899740))) (node (node (node (lf 1543577607) (lf 1638446) (lf 1543577607) (lf 1543577607)) (node (lf 31339638464533) (lf 1107962482066194444) (lf 31339638464533) (lf 31339638464533)) (lf 778271) (lf 3359063)) (node (node (lf 1543675923) (lf 698140414741495816) (lf 1543675923) (lf 1543675923)) (node (lf 2056381) (lf 1044936275599491104) (lf 2056381) (lf 2056381)) (lf 16577798375) (lf 963877533110681628)) (node (node (lf 48930482233367) (lf 1062934734277804054) (lf 48930482233367) (lf 48930482233367)) (node (lf 1035945575395639430) (lf 9076861042636729712710) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2023543) (lf 17046986878)) (node (node (lf 319523) (lf 1044942876092203076) (lf 319523) (lf 319523)) (lf 103366625961301253300994070) (lf 3326217) (lf 123155905839134))) (node (node (node (lf 11208417415) (lf 13691682868) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 7969732108252646506510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 827427) (lf 3211625)) (node (node (lf 83418980732527781374738436) (lf 1107970729612066824) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548445) (lf 1108019656671526944) (lf 1548445) (lf 1548445)) (lf 1925227) (lf 13691805736)) (node (node (lf 119307280507017) (lf 134150821412896) (lf 119307280507017) (lf 119307280507017)) (lf 15772262603) (lf 2089211) (lf 109961363701784)) (node (node (lf 1368103) (lf 1062968269717995608) (lf 1368103) (lf 1368103)) (lf 189121973354520) (lf 3440927) (lf 1008923974879068190)))) (node (node (node (node (lf 1335435) (lf 123159664312360) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 1108016360619688046) (lf 57728185999369) (lf 57728185999369)) (lf 1827019) (lf 3506479)) (node (node (lf 9597722763) (lf 123159531028564) (lf 9597722763) (lf 9597722763)) (node (lf 135801968320663) (lf 9445795896623801139220) (lf 135801968320663) (lf 135801968320663)) (lf 7852597349) (lf 3473789)) (node (node (lf 47830836387863) (lf 891797947900542990) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105533) (lf 9076689887159191650340) (lf 2105533) (lf 2105533)) (lf 139654017663206) (lf 117661167542358)) (node (node (lf 51129505521677) (lf 1071946879522947108) (lf 51129505521677) (lf 51129505521677)) (lf 1744981) (lf 9445881521099734106302) (lf 86871887822876))) (node (node (node (lf 9463472261) (lf 14362001452) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594819598) (lf 8707610875103090622472) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 15101304989) (lf 3195205)) (node (node (lf 1171471) (lf 139652204838996) (lf 1171471) (lf 1171471)) (node (lf 12416639129) (lf 9445804904922567524374) (lf 12416639129) (lf 12416639129)) (lf 16443547813) (lf 1134996726496591896)) (node (node (lf 7895918115861830975622) (lf 1071941933398343700) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 112713432342661) (lf 9445795906519405789222) (lf 112713432342661) (lf 112713432342661)) (lf 16577880243) (lf 14362001475)) (node (node (lf 86441664369572064459407374) (lf 1098969578946330662) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 9003002018649834406084) (lf 3293443) (lf 123158725361692))) (node (node (node (lf 2617368583) (lf 14362001454) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593222676) (lf 8781388846397831544844) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 15101321375) (lf 3178841)) (node (node (lf 5570224147) (lf 828747552714588168) (lf 5570224147) (lf 5570224147)) (node (lf 2056383) (lf 972885277557686304) (lf 2056383) (lf 2056383)) (lf 16040911047) (lf 1144000075715338268)) (node (node (lf 31338296188949) (lf 90170355646496) (lf 31338296188949) (lf 31338296188949)) (node (lf 128107668906183) (lf 9076861061328427384936) (lf 128107668906183) (lf 128107668906183)) (lf 13798732086115580952630) (lf 900805697581842456)) (node (node (lf 1368227) (lf 1071964473856475204) (lf 1368227) (lf 1368227)) (lf 119311441649815) (lf 3260685) (lf 10603560990))) (node (node (node (lf 1122313) (lf 1135030263480287284) (lf 1122313) (lf 1122313)) (node (lf 65424767508519) (lf 9076536752677232869390) (lf 65424767508519) (lf 65424767508519)) (lf 1892581) (lf 3457393)) (node (node (lf 99516339626131) (lf 747682759690207244) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980091037) (lf 8560036937906308562980) (lf 16980091037) (lf 16980091037)) (lf 16040943787) (lf 139648916504616)) (node (node (lf 119309428007061) (lf 138005219033120) (lf 119309428007061) (lf 119309428007061)) (lf 990904631520952460) (lf 114852675792889672658288700) (lf 900819991233216536)) (node (node (lf 88859811120682653817520134) (lf 1130533264412213352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 123709622509721) (lf 3211553) (lf 1144037461258649630))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123157382332456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 1108013062084804712) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 123709622395033) (lf 3309861)) (node (node (lf 1188972293469052934) (lf 13423263798) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 93696104730989123407757334) (lf 9445795893325266255886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1990887) (lf 3162487)) (node (node (lf 117110136316053) (lf 1098963530625744908) (lf 117110136316053) (lf 117110136316053)) (node (lf 8523341871) (lf 8560118002699601379364) (lf 8523341871) (lf 8523341871)) (lf 1135037413930598604) (lf 15033720878)) (node (node (lf 972878684850651272) (lf 882795697320525860) (lf 972878684850651272) (lf 972878684850651272)) (lf 614471) (lf 9445872513900345131196) (lf 123158993764376))) (node (node (node (lf 1089541) (lf 17046683688) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 972852292208558088) (lf 24741897609229) (lf 24741897609229)) (lf 1728667) (lf 3178809)) (node (node (lf 1206980094170578948) (lf 17047289982) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9076653869361651826838) (lf 1153003976569126934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7852564549) (lf 3408255)) (node (node (lf 84023517546408279848181766) (lf 1071941932995690510) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 614467) (lf 9076861023945032040484) (lf 614467) (lf 614467)) (lf 909421) (lf 1671363)) (node (node (lf 846763051944411276) (lf 882796796832153638) (lf 846763051944411276) (lf 846763051944411276)) (lf 51132995510293) (lf 8658083965) (lf 123155771654172))) (node (node (node (lf 11074117765) (lf 17046683692) (lf 11074117765) (lf 11074117765)) (node (lf 16308936883) (lf 9445561702846107680776) (lf 16308936883) (lf 16308936883)) (lf 14832738461) (lf 3162439)) (node (node (lf 10671480967) (lf 17047486590) (lf 10671480967) (lf 10671480967)) (node (lf 1007679) (lf 1071946878649925664) (lf 1007679) (lf 1007679)) (lf 7047274567) (lf 810737553593761820)) (node (node (lf 1253401) (lf 137998775877654) (lf 1253401) (lf 1253401)) (node (lf 8412670170696942895236) (lf 9445777902016500924472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104664576181) (lf 1835075)) (node (node (lf 8191210140077751713934) (lf 1130531062167699512) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9003002018649834291348) (lf 3514795) (lf 15033663516))) (node (node (node (lf 9597689991) (lf 16912449582) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025317) (lf 6051207674188580175886) (lf 134702591025317) (lf 134702591025317)) (lf 141302345474265) (lf 3391835)) (node (node (lf 1220629) (lf 1044920334828765192) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 1153030364848504864) (lf 4094074925) (lf 4094074925)) (lf 1621353597059760168) (lf 10603749406)) (node (node (lf 48930482233353) (lf 108862053597216) (lf 48930482233353) (lf 48930482233353)) (node (lf 128106595131529) (lf 9076870070726705397868) (lf 128106595131529) (lf 128106595131529)) (lf 1144050111280234678) (lf 83565971046424)) (node (node (lf 88255274378863047984037892) (lf 1130531063107223622) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9076770979996205891734) (lf 3326229) (lf 98966650126366)))) (node (node (node (node (lf 1335429) (lf 1144014369366392872) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 1099008061853302892) (lf 57727112241189) (lf 57727112241189)) (lf 104576584825608356753915930) (lf 3375405)) (node (node (lf 10268778629) (lf 9371909859828724056118) (lf 10268778629) (lf 10268778629)) (node (lf 105015777091751) (lf 6125057704176870785044) (lf 105015777091751) (lf 105015777091751)) (lf 1925315) (lf 3449251)) (node (node (lf 7822122132367603810436) (lf 738668406630473742) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2089151) (lf 7305793448880598712356) (lf 2089151) (lf 2089151)) (lf 138554371768524) (lf 954862087988478004)) (node (node (lf 1286299) (lf 1130512369127571492) (lf 1286299) (lf 1286299)) (lf 581647) (lf 2089087) (lf 15033630744))) (node (node (node (lf 4630585349) (lf 12080021548) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 6125057697579801018376) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1810525) (lf 3391803)) (node (node (lf 13758472331) (lf 1835212) (lf 13758472331) (lf 13758472331)) (node (lf 31339772813337) (lf 8781478923887937257494) (lf 31339772813337) (lf 31339772813337)) (lf 16443580645) (lf 878287699444989976)) (node (node (lf 118208171548823) (lf 85222083526676) (lf 118208171548823) (lf 118208171548823)) (node (lf 1663171) (lf 8560118003799113007142) (lf 1663171) (lf 1663171)) (lf 893033) (lf 963886874261880867)) (node (node (lf 8117414155484147122316) (lf 972868789379727398) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 102762974726248130400632852) (lf 17249050849) (lf 10469359644))) (node (node (node (lf 13221798021) (lf 109963377033262) (lf 13221798021) (lf 13221798021)) (node (lf 1482805) (lf 9076870015751124008968) (lf 1482805) (lf 1482805)) (lf 8523604055) (lf 3391829)) (node (node (lf 1155209) (lf 698134917183275016) (lf 1155209) (lf 1155209)) (node (lf 1548467) (lf 1062940778772611104) (lf 1548467) (lf 1548467)) (lf 7986798631) (lf 954852741669879836)) (node (node (lf 48929945346069) (lf 891797948437413910) (lf 48929945346069) (lf 48929945346069)) (node (lf 963880284776317062) (lf 9076861041537218084932) (lf 963880284776317062) (lf 963880284776317062)) (lf 1135041812513980628) (lf 16912769148)) (node (node (lf 158331889238040) (lf 1071957876786708536) (lf 158331889238040) (lf 158331889238040)) (lf 65426915254295) (lf 3227913) (lf 819741997224230942))) (node (node (node (lf 10134610055) (lf 13423247412) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 6789140487533087719438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 140752589668568) (lf 3514795)) (node (node (lf 46732801155093) (lf 1071941932593037320) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107757) (lf 1153051255569743904) (lf 8389107757) (lf 8389107757)) (lf 128108541542600) (lf 13423108136)) (node (node (lf 101715094462613) (lf 129752774836256) (lf 101715094462613) (lf 101715094462613)) (lf 8560262138234951729288) (lf 1024123) (lf 1143997876691861528)) (node (node (lf 125355399856260) (lf 1130534361642156102) (lf 125355399856260) (lf 125355399856260)) (lf 48934106603545) (lf 3490077) (lf 13691502622)))) (node (node (node (node (lf 1335431) (lf 1638440) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 1108015258960576620) (lf 31338833158153) (lf 31338833158153)) (lf 2056413) (lf 3359023)) (node (node (lf 900803497552822404) (lf 117661436018774) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 135802102669479) (lf 7969876226739257507860) (lf 135802102669479) (lf 135802102669479)) (lf 8929278100447367282850) (lf 3391869)) (node (node (lf 7822230220957885309060) (lf 828747553117241358) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564857) (lf 8707755005684329529380) (lf 1564857) (lf 1564857)) (lf 909359) (lf 13087719478)) (node (node (lf 1286173) (lf 1130533259848810532) (lf 1286173) (lf 1286173)) (lf 5839167571) (lf 115457138711704186097745982) (lf 139648178307096))) (node (node (node (lf 2483200005) (lf 15034056748) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852390) (lf 9445471630853560107016) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 15101305045) (lf 3350935)) (node (node (lf 13758603405) (lf 9371909876321398472788) (lf 13758603405) (lf 13758603405)) (node (lf 11511025036863824265240) (lf 9076861016248450646038) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 15906676933) (lf 123155503407128)) (node (node (lf 118208171532423) (lf 972862741596012564) (lf 118208171532423) (lf 118208171532423)) (node (lf 11953940565910645915652) (lf 8781695105466144456742) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7986913395) (lf 1135023662652096579)) (node (node (lf 34636696838159) (lf 1130533259983028262) (lf 34636696838159) (lf 34636696838159)) (lf 119311307415701) (lf 3195139) (lf 98966515908636))) (node (node (node (lf 2617319431) (lf 1671214) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864357) (lf 6125057699778824273932) (lf 64325255864357) (lf 64325255864357)) (lf 8523603999) (lf 3408215)) (node (node (lf 3422724115) (lf 85221278220296) (lf 3422724115) (lf 3422724115)) (node (lf 1564851) (lf 1062950674377408544) (lf 1564851) (lf 1564851)) (lf 15638257863) (lf 10469531676)) (node (node (lf 31337759301641) (lf 1071941933532561430) (lf 31337759301641) (lf 31337759301641)) (node (lf 119310502125765) (lf 9076870049835984470086) (lf 119310502125765) (lf 119310502125765)) (lf 69826975031351) (lf 17046683715)) (node (node (lf 352291) (lf 1130531062973005892) (lf 352291) (lf 352291)) (lf 103367511432038939215151126) (lf 3178765) (lf 10603528222))) (node (node (node (lf 13355901063) (lf 116560312827956) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 8560027918612425900046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 942183) (lf 3309929)) (node (node (lf 83418980840614172431630340) (lf 1153006725885853704) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2072765) (lf 1153056753127964704) (lf 2072765) (lf 2072765)) (lf 7449976939) (lf 15033720872)) (node (node (lf 119309428007063) (lf 135247849324571) (lf 119309428007063) (lf 119309428007063)) (lf 13758980235) (lf 2056435) (lf 10200924184)) (node (node (lf 30239724216359) (lf 1130533263338471512) (lf 30239724216359) (lf 30239724216359)) (lf 123709622509781) (lf 3473695) (lf 117658348077086)))) (node (node (node (node (lf 1597579) (lf 1144031961552699432) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 8781325793804024987656) (lf 1400875) (lf 1400875)) (lf 2056415) (lf 3522863)) (node (node (lf 11476770955) (lf 123159665246294) (lf 11476770955) (lf 11476770955)) (node (lf 7010591510958326464662) (lf 828744798566613014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047258181) (lf 3506557)) (node (node (lf 47832447000599) (lf 972862741193359374) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105529) (lf 9445624768634053771300) (lf 2105529) (lf 2105529)) (lf 16040935654) (lf 1638467)) (node (node (lf 33537050976269) (lf 1130534359360454692) (lf 33537050976269) (lf 33537050976269)) (lf 64327135158293) (lf 9445881521099733975230) (lf 109961632088092))) (node (node (node (lf 10000343173) (lf 1835052) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 9445480638052814864392) (lf 1466419) (lf 1466419)) (lf 14832804045) (lf 3227973)) (node (node (lf 25840603750411) (lf 15034138710) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416622745) (lf 747687700647411744) (lf 12416622745) (lf 12416622745)) (lf 15369543845) (lf 1134990677303123992)) (node (node (lf 7896026205551489900690) (lf 1130534358286712852) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 125908377247941) (lf 9076870032243798425638) (lf 125908377247941) (lf 125908377247941)) (lf 2007157) (lf 14362894422)) (node (node (lf 855771350710796430) (lf 1107976778201088038) (lf 855771350710796430) (lf 855771350710796430)) (lf 8117540287063797563540) (lf 3318163) (lf 13423050780))) (node (node (node (lf 4764852231) (lf 1144031961552699438) (lf 4764852231) (lf 4764852231)) (node (lf 101716973740197) (lf 9076861010750892507148) (lf 101716973740197) (lf 101716973740197)) (lf 17114587351) (lf 3211609)) (node (node (lf 10134659219) (lf 882790748243132424) (lf 10134659219) (lf 10134659219)) (node (lf 1466539) (lf 1107993268392067104) (lf 1466539) (lf 1466539)) (lf 16040911015) (lf 89620801191966)) (node (node (lf 48930482233365) (lf 91269867290656) (lf 48930482233365) (lf 48930482233365)) (node (lf 119310502125705) (lf 9445795942803289505896) (lf 119310502125705) (lf 119310502125705)) (lf 140204310421687) (lf 711652306692849688)) (node (node (lf 1400995) (lf 1130534361507938372) (lf 1400995) (lf 1400995)) (lf 135804250415255) (lf 3162383) (lf 1134993975837818910))) (node (node (node (lf 9740061028098481635332) (lf 1144037462735044660) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 65424633258007) (lf 9445471634152094990350) (lf 65424633258007) (lf 65424633258007)) (lf 1925349) (lf 3482023)) (node (node (lf 117110136283283) (lf 882790748511567884) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309039) (lf 8707610890496253411364) (lf 4228309039) (lf 4228309039)) (lf 15772246187) (lf 13691543596)) (node (node (lf 119309428007049) (lf 140747891277856) (lf 119309428007049) (lf 119309428007049)) (lf 1062962225558880396) (lf 114852675792889672121417788) (lf 1008906382290108440)) (node (node (lf 88859811120685952352403462) (lf 1071984265065775208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 119311441666201) (lf 3244321) (lf 138549069316126))))))
set_option maxRecDepth 524288 in
private def p17741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fc65f884e698ef01ac63ac4e3185531ce03c8c7189ca30aa058c447016131be323869118db172c040420783ba081a327c6990c9d3046191849f1821159e02b84e70ace318a630c32518c131ae1d5833786460cda634c49d09cd319e0ea81fc987307542648c38986313ec6184c6585f60b92626c4db18992ebe26d8c26853b01d40ee829d175d2e5e0ee8b9698c700ac0b1808498c30f341a54b97852a2e5a103c4e3040d159e2b385d498bf15640424c5982f23162604c07718110d4626b832d00da0d4262ec4a7075615122efc6910bbd316e00d80c898b300fc04b455d8962157262bc45b08d915761db855c8c5b1a9431682ca98ab0d742784bf784222fda629c0d5029e0e8c01c80f698a3058c1d283f0989f121427542b9849e0ae2626c51f091a15a2043c4ad010d312e246851e8cbb191c348865d07e11fde0d987f688270cb426b836106a10f1e0ee8b9687870f0c20983c6989316fc2a24c4389a6310a623c4af17d90d1e1958346988b110c0d44c4389d6310623f851e987f02543b64c3d83661f4261dc63b0bd31a442f4447588ea11cc61cc27b03f930d6195804918691a361dc855281130754044463d8c7a0e8c349865f07e9190e29e82e488ef190c34684769813135c196835d181130de244848b004930d61bc834498670c6c1724c3181420892617c059099914ee29d82e48d1b19b43464c2d895a30722dfc5bf0c851a1e34886868287135c1ac81429857077410242978ab2020213ec4d709d50226267827c810f13e42854001810e00040444207852e081a614c323005e0cda613c4f90a3d2f160b78bc4983f13645f9c4ad09d515761958c1e8ab32fcc31e44778aba11dc2ac4c25805e0fa260fc04d183d308e26c84ea9843075426881fc97a313645e84c1f86c60d1a5fbc1d502ae09ec5fb8086983b135427544cd864a13341e5834a98370c5423181c2983319dc273462784f609643138c048c932e643244c1788e215a426d85b8982b126c2734c138a1212342a743e98646129c1d0833687cf0f9c20d83e8976301e45d84c1187460cda607c4bb076a2fba2e4c32b0b9130365bc80590cee02142e9c66d0ba5302e0ba8069012d0a9e270806d06a50a9615282d7054d09560e98254980b07546024c0987ba0d4a603c00902793016264806103f90d36196834c84ef01cc1a8427384ee0b3c1394c0388b211a25cbc079172d050e25884e8827f050c00a813e980330046018ac5042e2b52601c21b043a2b02600ca29144a08645104bff83b6011c0f54b7d81be0432287c437080211a2058c01b01622df2286c50f08fe14325fec439070919fe34e86158cfe18525bcc4c709cd1a5e110823a83e712fc0f9429384761a5c34c8618851b0a4c14682e48cf3037c09e456b847615c45bc45678c6e19e2115c4b709e5079e0e980330456079a238c567090e15aa237c471082211ba31ac2cb0c7218d2311c68f0c4506b60c781ac97f71174234427d84fa07f2341c67b0d052fe612182e497ef07f45fac5230b9518163028bf38d2617325f8c5230ce51946347865097df0cac1b28043068d2fb626984ea8c07001c30186910b650cd6191833497d71a443234be9883210ac1be4be783a6079a5f2c26105c92f8e191849f0669095612a84a1006e07a25f0c49f09cd189e15b86090d22189a5efc0df021d2f7623183150b4119c6188867097b715d422f85630b3d2f660c68301023606e25ebc18d060a03040dd41c38322070a2dcc45b0aea16b42c5c30f0b4114e62d388c6822f11142c541118ae616242c58539096a125a002c111001a045a001c0050006029a2dbc0070b7216da5eac6610ba12f4e25081e697a3077414a8206979f077426c8204979b12bc275424b84960b925e5c43f07012f2612182a08c532ef43144bc78d2219ca5e2c0df0281168e2ba85a28c5719ec3154bc38656076c027802497830e741f84bbf86b22eda342cbbf09cd178e34985e28b7f16fc34249279252249c2164bbf8cea2ef6349860497770f241f84bb98a7215a25dbc4d71765198e07082e48bcf012c13581128b87198c07a85c30bcd2ed601280a3832a028a330c67b0cc10d3e196834e97670cb41a84bb1865a13941a84baf89c6081a104c1dd04112eb606f813a975712342a84ba9887e0efa1aac32d06a92e9e19684e506a92e560c78b94974b14041164ba38c7e176e34485da9727063c5c94ba18c82179633d85e4973f14e42a74b9d88720df25cdc5730b152e66349863c972f139410346558d4a1952308c6990c2119663378658971b063c5c64b95888e2e4e17a81ac972318f4349865e971b11245c6459d8aea16725c7c63d0d2619d25c6c2fd035913ce27c850889e313c423e84f2971711f423f851a8cfb171c34f45c58b8a19f25c0c2ed17012e262f78694970f077c0f082e496f715bc5bd45ed8d3217b25c2c32f066210b25c1c39707ad2e0621a85030afd2dfe0c5843503452df60d681a905f2044a5bdc4350af919c60c8812d0385187e25784e88b9312ec1a345238d221822290c521090a148a2dac5c90c3d11ee2da867108f52de65ba859696ef08ec5bac6a90c3719fc30d46178d4a185a5b9c0df004907160c881c496e31a6434b46a38d5617e633785f88bdf1a9435145c78b8e17ba5b7c48d090a06440e1812f025a15a20d5c18f0355) (ReplayFast.packedGroup 6 0x26431f85db0f7a029a0e5c03517c5036627880d881cb129c19b40d9839629b453b80d914ce026c0728251842629bc299831f14fd073e1db83468397026c4c780d9071e2aa457d8ac3036603940e581551626102c44c87ea83971d843ba81bf03ee0c443be40e5839603943b48813023a1f420e5c7691026047c40441b5808612c41a2419f883a11b20c2c4c909a22c5204dc0cf013503d617a81aa81e70c340df40e5862206fa055c24501c9026e0a380d9030a067c0bd817f131e073c489890f14a629c45338a6314d229bc539809b09e229da04dc0630332035401a864917c60f441e9863f0c82176c2ff85e5014e02ac07a80f3070e026c17383a704a2103c31a81b50395225e1c78a588f3f2a4c5f1419f830a03640e78a5314e2299c53a819f14e6018c1e6864914ee225c3cf84ad17fa227a324c035098e2f8c324834a839f13c40e7427380d61a2a0e7c98f030a051c06c8273071e2c3c58a8a59158600d45f181b30c7e17fc0e7486d871e2c4a3d9c3cd079e2c72139c38f1551096613d82131011022624f8088830b010c0c28a5310da05ec0bf8c0f14c629a45378a7b04e6066412c87b3184206a4223834290db03640c28a7510da29dc258879f8f3e29cc31c869090db299c0a3819f14e6018c1e684c70f330d2c347c64b054f19841f9419f94ce0a9c53e83cf114106160c284b10f3e18e45474185931e06140bd817f181e0e3c0cf46898382106c347419f84e62b0c5828a9116361a2412c81a9088e21b20c2c98f01b206140bc819f0d2622641c78aa915861ef40d98798913311740e047bd94b22b0c0cc8a90833f0e3c0cf81a9088e22620cfca5915862a440cc87bc830b263c0c2806b033d061602180d9030a296c4c7838f15522c545828afb1636016c13d8213093a07f2547c393071e2c6252dc3bb0b91263e036834e8f77228409188868f3f01b4335468f837e070416b82d9083a03945da467b871e2c52337c98b131e10b206cc68f151e01a433d800d028204f418880d90cd600fc01e81c508ba19bc3cf838f14d11a3e547867b001a036401f803d00d2050409e83110cd60714561845d0cde1e7a06cc67b001a01a452d8a8f027a0504188868f01b106863458690833f0e3c1c9868b163103660d8803f007a010c01380d714a6298c0e28a69082210740cc81a906fa1eea06bc38f07120e4458a8989131a29645878a9115f602641918be303aa017431d863f0b66177c2ed80d901ae000c06181a1033e08c41198632952716cc31d4a8f811e19ea52dc069069d19ee034834f0cf6025c0b98a6f071e2c1233dc67b00d20d3c534889d871e2b0a33dc0691816025c0b680cf09e219ea344c2ab04e62a4452c868916351e7e3cf8691071e18e453a8a63096212bc53883c3074622723cfca7316262a4452c839303322c643de8639184212bc44e83a5163519ee1a7867b0d1f1a2c347467b94b619ec1c78a6d14ee294c531821303321e7a33dca5b0cf630840d4844706860e3c5368a7514ee298c53884d1042631e252dcafb162a2a4452c82130332205640a879f8d261e7a347c6910d1d295e05680248d4b037c33c814106221a6622e81c48d2710f40d44691871e0e3453c468f94e60e4c58c468b89be30aa344c19904b21eca33dc8150f7a19ec1098a930332296a33dca8f0332295a003c5e5000d19b627283528cd7135c1a94667817e16da044c4c9011118e626984ec88eb018423a41d383a62f4a0d1c18b034506ee0c681ba8b0315bc2c041e983a607a20d2c18b03490cce1918332837b06340de41b9831a06e20ffc1d503fd07e60ea81f886970c941a541fb83aa07ea2ccc5710b3116562b885948b2715c42c946378ade2e022bec56f0af915fe2b7857e8b2f15c42cb45fb8c7217ea2f8c6390be1170631b85c08bab18dc2ea45bd8cda16f2310c68f0c4118be34c862e8b771a642dd46318d4a18c2332c67b0d15180633d86008bff1a242ff45d98d2617622d9c6910b65103e335840e8c631994207462f8cce103a165c631059516ee31782ca800f16ec00345b38b66001a2dec5bd000d17062e080069827160c25a8c129843063c62244a580ca3082153c32d054d09de196827683e7076c0f941e7894a079a08bc573022d2f5e22a8bd684ab086412a458b8aea162a072c19301c908960ef82248b3f15d42cf45a18aea1682101c1dd0405069e0c781a68353063c0d441af831e06ba0f8c1db03e107b60ed81ec83df076c0f7420183ba08021a1c32b06850d2619583488b1315cc2c445878ae6161a2c2c5730b090d4e1968352849b078412641eb83b607aa0e0c1910381071e0c881c6837f06440df458d8ae616325bdc2f116f50d16195834486830cac1a04bd180ea2f42618c1df1861323e0388bce97b70c4c5ed4bdd8aea2f7202fc05f00ca29b2102c02509120812094c129004907f626481d517e207f2646c06b1855322e272835f176519a603683548c67103c16586330cd1322601c8c10990f13745d94bc786be0cb41ed82a68c13131c3048bc716f130d625b8c348cdf117420546338cde18ca61cc24f0225191e1098c388c13075419286090c8e07f41a5827907920502642c06b012d320e231852099030a241724c7f8332029a63ec04306ca302a63dc1dd052a080263cc03917c22e3c60846278426189a044c2130112)) (q (ReplayFast.packedGroup 6 0x55c0a58b4b04ca2a6a199c1491496085410d8b3b164e0e1403c807106650e16615847d03dd0d161c68b55068a0dfe1c98a84868b05245258029068a2d746478b3b041a015c1088b2701022d2c25985cd03e22e641338b6b09ae13bc0a1835d169e0fa45ad434580e6097e0a48a4b042a31c459d419d8292292c12f8b27041a2cec10d8b5d191e0674542433396aa0e5454242918292292c145c15115d9097e0a48a4b05222d2c12f8b3b042a0a2a148c14914960874145c16d16b9097e50c8a1504b307ac0f78bff08fa11fc12f8c2b0026080c112828f05c907ae13181ea815316cc2eb80a883ff018413d8c66839b096433a416d896607ba0afc3a3066d055625f81ee8293033454281ff02da2a6c0668a8502922d6c0678aed14be057c0cc8155156e0a2c0d985dd0c0207320aac0cd150a2bb40678a5f02922d6c0b68a9b02be06641c78b5500d2055414585dd0cc2205414881731696084c1f98b5d079219aa148c75d0d261e0a145c16d1536033c52f8031019a2a1404c8c7f15d905760a7809b079a19720a4c0cd150a05241af8250829305b454d80cf15da05745a5817f09e22d741458149156e302c63e804101ba2c9c107881085172a6c5768a5f03321da43ae820f034e2c9c17c804103d50576576816d1536057406780cd150a13c45ae82130de61da4377808b011e05d43448c3d156d066e12a84a10d09001e01c832301aa001c629416d807e05b45ad817b03362d54036835f012d066e066838f150905b60668a85007e066c55b816d04a201a41f68155012d09665de81e882ab0334542835b06c22d740aa81fe8337066c5ae80cd150a0e3c5aa806d0825066e0668a8507da066c128c38f16a9066e0668a85033607fe59d8273033b0e4c5b3419b80da066c1ad8154833707d408c8c5916960a9412c41858942139a0aacb4f16b6055424f84c909ce19d45cc81cb019e297a0b4c03b066e07a41ce8c3882ab083c1098b2716960104576863d153609940f54127899208540fd412580ae085463140dd86fe10541c2405d8072017206dc0d5029a049206cc39d049e001204dc06318c1022629b83e90ab619943204003800609cc044809b0d2229ca069c4fb013d030e121826c81630eec13740a787760d2204fc09f04490226001806b0d160224547409b800602260358ba680bf134c5f94003813602241b0800314da29cc02f84d101360d84539836914ea29a41d3809b06d229d4534836714e20d845398069014e033c5298035016205a40af8a6f14c62f1414886790d4a0a640e28a7d082210741e5837d115902c6034891101860e741d18a63007e1a9406f810f0d6a1ae43c380b10049030e1fa8b910665029e0a3816d14c600e41d183f50d22197c5cc80c3066d000e04d808906c20a2c1c7800280bb0e8c199400380ba075404d808906ce0d841b48b13161e024404a808d019e2b0c52c8099006a029c06d8aa902aa2a3c06c8035064618ec31f86410b66176c33083f501a6000c1ce8197021d036e33c86a501be050418881c5082210741be88ae81b30cd4061c49917d9029e52c803515221ef41d180a717460cca044c09b0112049c0618a6d14ee29d4539836514e2127c0678a5303962e6433a825116f1035e18982e48187049c044809b068a0dac145838f00ba061458a8989131a2c3c56183d1160a05fc06b8aa903660e241c880cf14b202640e580d90c7618fc06e80db0bbe176c0618003046608c40cd819d0c650366191805d03aa036206bcb0f06462c540c28069019e296404c803503fe2a3c06b8679178a14cc1488521163e166c0e243d1893e084c27386751732072c0678896868b0d9443641278112049c5368a7714e6061402f8a69068a0e9e5338155079a1e621a2c06914d21a441d38a6f02e6033c52983d102be0d1453143d187a229f426683cb0d1d0f4614c84db178a05045dc8a6301a629ec0188199074a170a1d3ca690136084c0b48c3e824f0224093828b871e2bea093c089030a049c33d83d1071e2a3c561828b155205540d983a70f661e2c44c8762874f136c2978c27162d0a2e5478069019e0a2c1a2c679178a0c4464181c485170e3c52c809915861ef4548815f006218d40ff81cd0bfa176405341ff80ba07540d880c1027a04fc06982790b7a18340ff41a185a206b2093c0890cf602241e8889d071e2c1410981690ed902260368089074e29b2044c06d011229dc29483d314f103a614581408113026c036835f011203a41c9835509ba2c82074c09b06b601b41af81a107a2033c074834500ba0e4c1aa84e109ba2aac5638b2b14ba05540d98281079e072c61d812681d301b4067832d01d200fc5e280df0cf20a440e283550836104420e848b004a028c16881ad16fa2f7c205c269077903a603680cf064601740ea8393068a0d5426e8a9514ba00e464480990c7618fc2d985db000603a4205463d82be102a0d0c09b06b601b40d046358d5a1a4c35b45c38b860fd2205c63d19110f4e26e83548113026c1ad806d00ba0e4c1a2835509c213745958b1101122c2a1e8c09501350ede18a846303890e9e1c9835509ba2c021a2c39306aa137459141a187260d5426e8b1081b3026401a879e8137026c06c806b0cda0684539409b81b201ac5e780d900d619b404d8097004e010c01e803f071e2c545878a590396) (ReplayFast.packedGroup 6 0x52452580d900ae099454d802b010a0e2c2e685e304ce2dac12780f7073e05f20d9c149149600140398b550d262d7400480d903e212640cbc4bf169e00bc606417d8292292c268832500ae075406c8005017a06742888a13142e093c132826715362dac01580850b9a172c2f185b70a4603dc0fd83a904460e1c11d85b5081d05a60ce800501b62cec2688ab70292292c02b8bf716950366002819d0292292c06d8b3b041a036459340db80e21a2a06cc19d0292292c10a807f8d222d72002c1491496096459d807f000a08340fc804b164d00160a48a4b01b62d3c017807f04b22cec5428053033a020c2e68b99000a05a40be8b5b07d22dac06c8197188e2d720cbc5d30cee05c626484e682d305245258a8500a6036c5a7802f0106174c33b816902e22f845ae417184b22cec0a48a4b150a014c06d8b4f005e020c2e5852302d2319c13c80050b9a2ef403f868d164e0b04255824f03d105a612c8b3b09922d74260828909d5059e2468552800b0674002830f0a4100165a58167000a2bb412c8b3b150a05a455b82a5037e09ec0d987ce82d305245258a8500a6036c5a7802f010617345cc807f02e22d6c1f48b6b01b20cd20b3c14914962d2c5768165150a014c06d8b4f005e020c2e785ff032e074206cc0db169e01fc2558679164d00160a48a4b150a014c06d8b4f005e020c2e68bbd173201fc002804b164e12ac19b80d903d100160a48a4b150a014c06d8b4f005e020c2e8862b0b9a2ef45cc807f04b22cec002824f02ce2adc06f8bdf02d20e74593833704d6129c5b5416782ae09ec15a40058292292c542805301b62d3c01780830b96148c2e68b9900fe096459d800516fa0e7455b8475066d036e03f8259167605245258a8500a6284c50b804d01b607e40b38b5b0aba2d740e78b27005a020c118c4a1005a132402985cd0b962ef429181d303d2049c633824105ce08c4119862d0c1e08ba0e7c07f009a07e40b38b5b150a12fc0e7825083f301fc12c8b3b0292292c1068211042a2c9c5a583f316b9059e0fc81491496059c00041f98ba619dc15c81f916b90ae62e8866100fe0134542819d0292292c26984b1071e2d541ac8347073a2edc1a6807707922adc0ac83f081b7096459d81491496036c5ae8a85042a18a42e9867703f3096459d84c90292292c10a807f009a139c24c84a1093a2c9c3358b6a81b70ae4542407f84b22cec0a48a4b150a014c54d802b0d1e2d2c108816100fe173406d8b99156e07e423984d109922d545ae807718122d6c2e183918056057a0fcca850292292c029825916762a6c015868f169608440b0807f01b62adc2e68b9903f22d7423c8b4f071e2d54604839089d3011c0f74479950a07e45ae82b98962067426984e883f3096459d868f169605245258a8500a62a6c015821102c201fc2e8862b0b9a2ef412a8b2703f20ae45a741f984b22cec0a48a4b0d1e2d2c1088a9b00562a14029816100fe174c33b8be081b7172c2f485230b9a07540ff827b01aa11e40fc866701b50ae602782b903e51a3e54d868f16ba096459d84c90292292c10a802b150a014c04185d30cee2f845a784e70932128424e8b2716d6013c2fe45df897e177a347c1491496096459d8693164e08340158a8500a6020c2e68b99150a09443478c5516b51a3e0a48a4b005618fc24c84b10d1d1a4e0ce869189662fb2347c15f169d1a3602583f282d312ac0b4468988c20712274c4e906b2094233dcb990292292c01481ed0667126425f84bd06662d3a33cc04b097a19ae13581f0839f0d5c0e7465f8056058460642598cbe0962332c4fd0449197e0ce84df1882067426f8c2b00120524525863f16ba086c0f78b268c7f2fb40ce4259833a137c12c8b5d17da0a26620819c84b32a1414481491496014c3148a5f04b22c9c016808284b3067426f81491496286450a8047185607bc12c8075097e2d2c55b8b4f0c7b055c31ac02f01090a260ce84df05122c9c61580090a3e11fc0f74289833a052452584df094200b42e68bbd03d2093c1448b4b068a2dac12a8a9b0c6a2d5403c85d10cc206740a48a4b06aa147c1e4848d08fe1a345ad816b07e20e742a946358ba619dc5bc4289833a137c50c8a1504060a3c144851f09fa30ca319c029010518a6014860180a6020a0cecb67033a14a45ae45fd84ce07c22efc04f068d177633b85d30105176e2e98c188bb305241dd8a4a8baf05ac00045c3977e2d3a277c5bd169d0fce259837f84ca07c21a2c257095207a20cec4f1068a2c9c0a48a4b06fe297c01483f3033a2d9c04185cd173216f42778b4e8b7b12ac19a434596ce166c26b83448b3712cc27544ef86b20d12276c4d709d9104e12182a287eb19142ea8082856f18a415b43f38292292c02b80531676323c542416782ce2bb21e9c16515d90dfe5b3839306fd0e9e26b83590c3d0dfe0658a8484bf132c02b823501062fd40fd419d96ce067412f8b5d004e00240a48a4b06fe2cec1068b27009e012c5a78a9b074e0d121ddc15b15d90e9e1dd81491496015c1d3808087a3135c1ae84ee87770524525814b02c62adc6048b5a874f17345cc8bb706ba0e4602e8b5a86ff323c1bf425f8012097c1a2c38d16a90cce6358b6a833b2d9c0ce8a5f0292292c1a2833316ba05b4593820d042e2cec5a58bd105162ada1c4c1491496))) (q (q (ReplayFast.packedGroup 6 0x29406847d197da282a1a6c40707fa0d32047c08f012a1ad45d947cf936a08544fd47bd801203223ddc191054a235a3d9c195032201c4064479f886a0bc42bf46df8dbe1e661c9838f13d91e1e210842700f213945cb835517660d5c10383e48f0b266c10d89fe8dbf10ac2108419084e249c1c6891c8d8b120424180248d63063c0c886df0d620724362478383260654195804300491df64ee8775139e039434d8a1a8eeb266c4e7868d127913361d184cc8edb2eac284476381ca309449b44d389a6146a3b0c2a512b91d7602c834a8817064c0c78419084e043c205810c8ddf0f941aa46b9832606441ee813c82d305a404146b7842205ac04246b58326065461b46ab854a25ba352c19912d5197632e804f0086236232ec8df0082261a266c3cb0cba133234dc26703d91a4e5c680450ca104de099813700491a3e195832f06f5151e2a38549092d19fe18884610272070a33dc48708fa154a335c311025a06fa097c461025e070a333c311026a06fa17ec2fd0b11166e184859a88e71124239465188921942081c449020519661cb86308207040c3284653816e2e322d4c43b08b616a4236465185fa06aa323c0c10477146411d463f816e06a2315c45907fa11a2312c30f0b5a17fa2e7c43b0b9d188e28c8b770b31188627182028c270bdc2d781d28c1f185c307460985ee2e6a2dac4570612155c2da45ff85e60afc19045f580e208022f4c22103ee08da2f3c221018208ea1f9c3f30d35178e28a85978612115c2cb45d9861e16ac19045d788be162a152c2a51145174625c81ee8b6f10d428185a7093215fa152c5b70fd6175c42a85d105ee16bc21d81d30b2a11bc29083fd0f7622842388887114e155c15245d1906a1efc452889b0872165445385a70ba218da0b3c5af0b122e6c25a81670a1516de2db85d7881e226a2e8c6950bde0eea2e7c5af1735170e21e859481c314f407045b78fd61e140e487be8b6b048c2cc859b8d4606f22cac5ad18ad1576316860f045914d6260823a89df12e40f644c18bf2187224cc2210d2a1a7430b86150b8a08dc1168479841e14d223ac1ed097a12e42c6440f816e2e5212ec40f04b908be110822e88e70bf45cd440f8c42184a1ffc45908d90fce32883ae868b114c1a243f185d615042be43d784a20f5a1e9c43908d10eee22a830906890ea625b8346873f188c2fa438b89be080a1c4c5f10ca50d1628985968667115406081bc8597186c31242b988ba19c215bc67f04590ad612081f70596186c11b41bb8d4606ea153c5190b2d0a9628c80c11576049c544429181d6068a145cc1709b6312a085c10b03550a2621e80f484cb155c2ca425988360ef212bc4d90405094632c86aa846712f40f6422995ba066454b4227896607b2111c43d172507ee21e81ac83f301dc1a741d386160af419041d1896601040f741cf868a095c15b41b380de2dca0cec4d103f5065e2a9854f04863192070c0e1049905a62e9867718d105261dc85e6824f01bc62d814480ff128401685cd0b962ef429181d303d2049c173822100fd036602b808280ff132402b8127032e319a002c0d9000a02f40ce85110292292c5098a1701b62cec02b807f164e00b404185cd0b962ef429180cb14be05a45ae84c90942074c0938c6703d208a4113819784820bfc0be4169833a00140b481491496036c59d805701b201fc593802d010617345cc80f706b213ba0b4cb5502d2067400280db167613440a48a4b00fe2c9c016805701b202f42888a13142e020c2e685cb177a148c5f381e9094a07ec173824105fe08840bec5bb0c3208ea0b4c07f164e12845ae84990c7d03de0398c8680ff03dc0a48a4b033a001406d8b3b00ae036403f8b5509ba321c1aa8169153619e45b5817d16ba12740cb835707ba0ffc5a78ab7005e06cc31d86450a4617546028647010a09e45a58389058106ce0a48a4b005e0cd20cbc169153619e45b581491496067400280db1676015c03f8b5501ee321c0be8b5d093a132402580d916b6139c33a86771732174c6128b4f097e07c413285d7169505f602580d90292292c1ac835d07e62d3c5ad8b4b005e05ac62f83e882d303dc03f8b55033a13741aa8c8702d22d3c0be859b16b905f60a48a4b033a001406d8b3b00ae03640be8b5b07ba0ffc1fd8ab702961daa0bec02b18c61564608416981ee01fc5aa819d09ba00141aa83c9190e052452580db1676015c06c835716b6058c63182a70ba101fe0ce816900fd03961d580e482d3052452580d902fa05a40d98a9b009619e41328b6b03e212740cb41b382d205f40ce800501b62cec0a48a4b00ae036401580850b9a06cc1338b6b093a30320d9c149149600ac5cc833303e2011c33d8a5e82d305f40ce800501b62cec0a48a4b00ae03640b481b3153600ac04285cd17320ccc0e7849f169e013c0f741cf81b20524525817d02d206cc54d802b181906ce07b80d9000a0524525867901be2dac24e8c0d005e00a45a78a5f013a2f0a0bec149149605f41e98b4a82fb0524525817d04ca0eec54d417d828e0a4455b817d0bb22a6a0bec0f70292292c0ce800501b62cec02b80d90096037c0f884990c1103de0a48a4b000a01bc55b828b000a01bc0398b550292292c0b4819d01b62cec2688ab700ae03640d98265153600ac04285cb0a4607ec06a84a505fe) (ReplayFast.packedGroup 6 0x1d4263894902b20f3404d864b0cc22f041b883a880c7086c0458421084e018c03c84e5172e081c377406383220dbc3b0403f807a021c031803f02f1018e46e806311cd021e01e85d1008e021c3d980d082e700f4215841902e60d7425c85d1008e013c1be84d9010e1ecc2df4087810e239c46d821311b916fe1ae85d1008e00f4068435d82e600f40e5835d11ba018c60f88e686bb00f40b981cb06ba307c0bc435d807a05cc0e58c1f007d072e1ae88d911b6082c46e417382e600242e8803d0396148e045807900e2024c36f41cb839610ac20c84ad07a2017c278836306fa032c36f44ed937208344cd44cd934608344e041cb82e600242e8803d031e065405d81cb011611de25684d8839701c4068417383260b4c20c819502e6072c2e88bc30d36133423b850c89b3313c27641cb82e6072c27884eb06c6121435a84cd0a15072e01e808b185631cc35a803d01161ecc06881cb00920db20e5c03d039505ce01e847d095a12e4615808b82e6022c47344cd8856106405a837c83971eec30281ca88ef0c7c2c443eb8b7e31721f1c0930f0a0e54490821b12210f164a9821b1291024e26f8c26810f021c049435d86ba085c108898086bb269410689848397257410d896a82f3271410d8984807f087401f417382e626c4106899282e7085410d89808127271410a89a48117236c10788d8810f087410889b080c7086410e88d8807f239c10b8992807b064401f82a500c60eac01e808700ce022c1b3842b0832033c04684d880c700fc01e819100c609cc4e782a501260e344e14093865a0244268408780d60f12031c03d00c6033448b4063807a0eac03389c500c60e4c4e74063819e12b431c808706ce2fa201fc063007e307c4af403f807a258c105803e8117264c10589b080cf019c10c82131301019e4c2820f1349018e01e896312d6086401f403d8842109c0c8803d028e05e40bf81730116019c0ee82070f060f9404a866d054a25144b38969125e25944bc80630999019e045803d00ce12b427880930d6a13aa033c03d012a1814033408b811600f2033c35d007f0eac4ae403d807a064c0c883ab007e019c4a48069027a04ec14c8295019e0f2413c89a1130223ec1f1899307d613e429184dd054a0d6c28d89870b1e11dc0e54523879210ac2108419084e19bc1f0806518fa19244c343eb85b610840348191032604ec14c85a3134204f420c83eb08d20fec15243eb93360c7c4d18591118d019e1f5803d00ce01ac0368069121a252c4a7820f12a6017c1ca895687d700fc01e842b0842106421380cf07c6172c2fe83eb05321aac1f08c7d0c0a13661be80910a46136428546ab807a00fc1f185cb07d6033c35c842b08421064302835b06fa11a4457460583220a921f5c421084e254c107894b040e0fac64583e48bfb064c2108427032204ec4a9820f1296081c1e383ea8b97064c0c8813d12a6083c4a58191054a0f161e28c8c87c712b427884eb078b024435a403f875600f40c98191128a01a409e813b05320a544ae803f06b90eae02085d0807f13c4210842706c20da41f0403d87c600f40c88091054900f61f1803d0b9613e401f8041008610ac20c837d0a1a0b4c170842712ba259449785fd0b0609d41e283ab12e917f64b8852b12fd172e1f1842b0086106401e837d063e172a276c4ad0a15129625684ec87c7174406684a5012e033c35a852307c513660c981950d890f8e08c8421084e0c7c6158bf30b962fa41b2835b07c6000c613879909b1172e16984190a1a142c25a85888a47064c0ca848f0922009226cc921041e2452252c06b0ba2064404684f10ec20644152835d92be083c4b5434b89b6147a12ac55918c508c625e85fc824f181412a408f876a154a014c0291206033c0148903024e012419584a5124a023c4ca88cd031223ac016805306960d7426889b5010608c40a189fa869712941a544d1832606540ee80790049049e2528925024e023c4ca89d90076129449280291206033c475805306ba020c2e68b990b790d760478995041a086c10b89b513f60d744e444a58052032c481408f8052023c481434b924a049e1c789e8811f011c215818f0832065405d815506f500a6047892500521ecc4da40298d6223ac02b81f5024e023c492834b04221f3c4e484b3005201cc4f4838d0fa100a6093868d127612cc35888eb0052064c0ca8bc313b225bc0ad80810b9a2e64072869b141d0d2e09381db0d6223ac04789250856106405283810326063c0ca834b0dea1e84012804b09b225ba1a5c02900ae020c2e58beb0a4610ac20c80a507020644039806f13d2255426884a50696048c3e941278d6223ac014808f119a06244ca812713f6086c35589b500ae14a403f80828d57023c3d98924824f023c4928127191e26d2093c9951026276435888eb041a1ac447580570052023c49281910106172c2918beb0d5606441ac836313d227d426884a518c20d2c13c89550792049a409c6b111d600a404789250b7a191464785d5136a015c404c20d01051ac604780cd1249023e0c98195101223ac40989b507260e3c50589e9065a13740368bb306c227ec048802503b62654047820f0d6225ba1d5c25b075621c2409c80911d609cc1c98a0a89b3066449d435d97a21364210842700f2081c5d9835506ba0f92404c07d017a)) (q (ReplayFast.packedGroup 6 0x1704274826c8b8309b425e82708b7f0c4415045bd80ee050213dc24304f50cde11083368b6709bc25c83508b23114c311455f85fa0b9211dc3070475157618681c48273118409c81c68ab70bfc1838894866f145c19b44a989520a8a2a2c305060e1ff22a1ca39145e086451d4535899e31d415143bf884a105c1df444388862894565821515a9148e134865089eb10cc07681a289db083c56544e3861a0c82213c42711211366009820089a30bc45bf43c18612115c1e08596899f090c14f406f838601bc0e244cd8a9e09ba262cbed09d613542d144a989c601c461544878b4e2192224c449042e084455f44499446082c51044438886084c1088a2888872b3410e8a22884f0ac43c7440b966628fc10b8b0287e3086455f43eb85622b2a1f3c07100ea29921f2c0750d150e2e1c586210b390f8e035820887c3113c13243cf87de2e0a1e6c45717b10f2e0048200878b18841e3820100ea0f9a153c453054d0f0e0bb81c287831a8c0dc43a78cfa04ea094c12b02510e8e281822104590dde0fb882086eb03f40848024852310fc14843718f16048c3b2436f85be0b44137435d8efe223408e87e886a309bc138804b03dd0d262818836866f2f5c182853484fb158413e42fd86ea0ddc1124047808e05b2123c24705c90b86024834885b7006c0a042c986e619a41b542c380d6080214ac2c9046d0a4619c837a850f0284112428582de0d2c5ee427d8abe125a13dc31105c9042e17c810a831304bc0c4427580ae1ada132c307054d00fe254803e84b70ba41484033806616f2074c0e301d1081e0a6862682f30c0c0bc413b85e204ea0cec03b0b790196032819c83fb10c41f840e585ee176201cc03901c9042e221810a83e70c3434c4089897602220f4c04f02a9072e17b85ce836f112417e41b586ce06d20cac04f03e506262318bdd02de19c426d8568825f0c340974179889e09920b9c451023a06e20b7c463062a167a0afc12d06220a7a0acc1c5054904ee21a81a48243111c0d640f9805e127c60684c7093e2de401786750ce62e645f5833707de1d72053c28705860a1204dc02d09423032044c04d014d021e1b3835080c7137428d403f84b607a201ec27b03f9009e02385d0800f00a401e842b08420b6c20c842702e6001c256803f183e30b401385110b46018c0e5808709d6135c1f0831f099a026c16d84210a22168c4df80891355026e106866f134202261e585911185021e4d7820d1321018e25685d100a6011c5f9848517d2142a013c05f183e00fc25689b909da287410682110ba2014c4e78775004e07b44ee869b049e286c0ac877c807f12b4611803d007e235446d817311ca12b421082db05c2109c60e83e5055223d414083cf00be23bc2d18513111d00fe01e88db007e018c0e5804b0ba1018e0b984ad032610842138191183a05bc04380630816002409e827d07c1018e13c803d095a307447a84cf0d1a23644728193031e0134031810f021a23cc1ce824f095214dc2a286810d0e156c0a183cb11c5021e210842703222eb409f807707c100fe01e817311ca0b4c20c82e1084e234c01f805311b2018c13a88f307820e9412d887680c700f41d3805f11c60e344774053809e174201fc03d11a605cc4728419084e0efc46f83a3007e00f447284ad08420b6c2138c1d11ea13ac02f848709ae23bc2d1854f11c60f842c183cb11ee164445b403f807a05cc47288d3074600e419188db03aa12b447984a707d218ec3208683183a23d426785370a8611ec2bd84f50a11001e0148173007a064c0c8803f00c6078c25c85d10096011c34d8009004e013c0f6824f000e014c32e88e711ca234c479849f02be0e8c32085e50cc21a0c6298c5d11aa14dc47a8299027605140a38bba80a7014c04389391202280c4ea81630746129c1c886410bca1a9407c4087842a23f449989bd134e30940b183a30c82179407c819912bd014e4f88215135d001e0148063097207b4127803f0d3605cc2e8804f00960f0c0138009008e078c01e842105b6109c04387b3040e1a2c2d183e50136014c003891f121624ac48c80891849014e4a9894d125a25444ad8959093e0e441d185371891001e029800713a624dc4fc814b052e1d8a003c007079e281c4f18943093e0e44044cba118a5001e0c4818f0322001c0eb81d90e061b4c371874305da06dc2b8855c800f02244a180071211022602983c3032205e449c8941126a23e42628c250742022419180990c8a1fc409085c082f3001c48388ff184a056629b83ea800f05640298099000e27846288bd50101026e210842707ca009c32e88e511a6233c46a88d111ea0c8c62983a301aa026402d83cf0bc21cbc2d94063807e05cc01e808b00c61ecc468809b11ca021c46a820711ea0f3c210842707ca06443fb88d6813700f4291406382e600fc01e808b010e0f14031809b00f2279403883e2813705cc01f803d0116021c1e28063132600b44f8815900aa10842138207140e0f946368beb185e2e9c4f2408783261084213819100ea0a7414a8b9707c20512031c173043600f4045803f00c6021c004868b0f0a0e343c3898a810f01540b9821b132200f4045803f00c6021c498816300560cac21584210832109c268866f098e31bc04d4087865626440ee842b0326108420c8427032a013426880250cde) (q (ReplayFast.packedGroup 6 0x100420383fb05c60b5401a854f0aca25f436c81ab022609bc15d8209178a1c5c4b08281128d0b2616e837f074211a422c82c887431b2421e83a106961c8c2478489065a146c2898ae287430d2c391832f06620ef41d0842c877b11741de43bf865a2b9c1bf848f09121b6421e834b0a360e3457943bd8e461b841c7838d03750e9e21c868e8743123c244851b0a2625ca1bfc18f0db107660bd810c83af075c0ec85ba85931224240832b09d60b221bec46708ca2e1216ec74905ba1c9a1b8c489090213aa16ec43905b90d2e2ba845b17090b76197832b0d1e0df428080a5074e1e7a147c28f1901074623e84850a1506be0358c5882d30b8404481ae82b3128c3b0408381aa180a040c43708d101b621d85c080c707a401ac03518e6020401a834b00da01f40ed815913ae26cc01784a303aa015c19a863b0c8a17540418211138e0dc450281d1140205a4265806283a30cb42bc85770aea13745c5849682d3248c1c98a0080c7275c251832300e6018c50084f708f614dc50484e107b61bba0acc52f010300d41a5832d00da15e42bb81db0102276c4fe802f02b2283426e8497097a28440e889b70992085402b816883a3020401a815907d228320acc081006a0d2c29489fc806b1bd401a81590cde27aa0acc03502b2279c036807d06da1bd42bc8575102208544d684df0a4a27ba0acc03502b101b603680350696056637a85790aea19bc4f5852703a101b601a806d13ce020429789ea80db1bd40ac837f00da19bc476406d8a520b74036808113ee076c2bb8579065a283426e8497097a28441d083bd0dea22aa16ec32d0af215dc0ed89db13be12e426e849680db010437a841f05ba0b8c1af8bc700da302c35b83c7128e22144b0828112f90ef620b8425077e19e41de437f82b21bd433789fc82b30cb437a85790aee105c21281db0a4e0dfc29789d71402137424b84bd140a05644f983bd0742107c20b84691151056620f82dd06be03dc0ac896c80db01b41af8bc7012e302c0bf82a287d301e4345437f8a5e23a20e8c4d313dd056e1f48b8f17c100d61bf803481031bd43374035871a1d8c3a186f50eca2804259866f141a128c2748905006a1d8432285d503a223c402c8081071e24a464789bb04222744346893f02b625ca3b2c38d0dea19bc2978a0c8ec71bd42bc85730eca275c25987630eca275c2bc85750a4e134c4ef47658e860e341c789df1236036c4d48215019a23823b1c50713b519be2bc85730cdd1d8601a83348e871bd440d472f80b200ac0b080848e0700bc041437f8aea1482025c04b06fd1bd6214841706fa009c1bd434b83b612cc1a5463d80aa18f2377c37317650f6e2bb857509c20f6c2b246e3893e30a21b8c5770ae6099c1b8459b88ae166a1a5c5790aee0cb41a546df8a4a0012031c5790aea018a369c3b90a9d1b1614a87f883f30f740fc45c185ee170208ac10f0bfe045235cc49f16f1148e291821b042a2afa19bc0c1066d1ade0e182a48d6b117418681c28817102c108820b146d1ac6016880887c709e41f146ab95822b2c1068a248847108c20a83bc8d4b1a9451a8a43041628f2352c6a5042e084457f46a596120834598443f887e0ef2122c2f3048a0c82351c2f70b0d17062d7858887e707f42a083f2837b0c240de409b8436026a091c30102450a9e18382a6807f00dc01f407f842a01fa15ac2ff0569059e21d816686a70f741a9420583ba08121a9c07706a50b861bc82e0848b0b5c166826e81ff003412280ff0b8109ee0c8827a8d370dd40d544af895e12cc13745f7816a0092276c4ed158112de25b834085c312dc17040d78aea090c06b45438bee1a8c34d820f0436150a351c5f7043a084c2a1469b9462085457c45f78bee1a6c10582170a851a6e597820d148117de5838afd042228ca266c1db03c21332090c0b70241133624a848309990b6e00982da8247114409181bc879b124c240855286070bfc0fb898305690a563e381c90f1d06a618182e70ae206a2141c1c9079a17dc30d851503ee0a5414146998a2a17a22dbc51505da16da349cbff01b9189e00180d08953106425480068a7b1f6c0e4877084bb1624280853f04ba08b2141c3090392046c14183cc86bb2e242bf429b85360d721b8c4bd0aa1093612682e48537189c1b8424d8536038c29e824c8d0f07944104683831606343cd40b9888e040405c468196ea08e2302c3030c0908ce11984ef0b0d06a628a8221056902e605c81a88b030bac2c0467d8ca21a4c08942538c2216ec129822c86930d24458466f8972141a332c665112119b624584910a351816227860489af144c28b886489531404304434b89ae125a09cc31102710b165ee816f16de0d2a0afc4b50ed904b6335812d0952057a11ec5a710fd08e611e82c50471068e174843301e2068a334c303068913b62768ad4836f0bec0db83208ccb155c45f44df89be146a330c2fb0b66163232ecbdf0b81192e138804b04dd06e622b8309037119262e0804104d919062d388428c4f047c08d87f48c47123424285688c430fe41cc839f86722ea2141c39f050506ee2cb830908ae06ea2e0c26d0b8207ba302c5570b3117f61cc83f90bcb10fc19c83bc8bc312b427585d9890a14222e7c13502620092123c577048d148e5148a23041e28820dbc523036d028605086648b97) (ReplayFast.packedGroup 6 0x30340ae8215154a2b4c03a83848137058c04d435986b2119657280cd087b0e3c535435986b22b2403d8aeb06b6205c107836797622b4a1acc3ab000a01ec0c1c52f15d503de1da85de80f703dc03d836314d612c421e407b81ee01ec5168a6b010e2b942588367030501ee07b807b06b110f631c814315e20e54572435994d60e3c21e407b81ee29ac03d8aa500ee05b20c1c639072a2bc203dca8d15d2058c07b807d0232060c03e81e915921124569807b041a0d643b4444994d601e40b6c38f15c903de07b8ac9009e05b207bc0f7191e2b4a07bc38d15ca0d6407b8af10a4e1294002438d819a28b410680cb05920e3452a85cd15e22ef402f81e7000910f65df8ae480ff02f44bb897b019a28b4294807e886f0e34572442d84e610962928af087ef0fdc569820f15920eac1fec52f00090fde13983f38a522bc21edc04515190c260e081bf08220c220a0c00d00120502020c04119090f3610e865e80c30c1c2db403d80c200f21e3c21d0c7903a618580e8837b115c0de406380c6265a1e1c063133d0a0e17f828282cf0bdc0b3403d842600f213ec2f904f90e9e17f869887470bbc1d14235860e1642054c5ab015200d20efc1df03c215d418782e48117101c2374067874e0c6424583a709060f0c27585ab0b5e0bdc2b9849103ba077c0f081db05ca022c18f80cd0a3a019c4ff8921136208d438343c3874e16bc37b43a785ee15cc248848303be07841d382e50832108425486090a1606cc37b43a78df21244245830f0a3a0c2c16981dd074e1c2c38c81f70a2e2d021d3c30f06161244245851d0e2a07743848515072307dc5a042d38e8a0b4c1c886e485a716a416985a50922120c1d384590366142c0e542d388761694248848308420b4c0d9850b17350e9e2b987550e760bdc2898b870e120c2c06085b50e290e460c88573074d0a4e1108517052618da078c39701e109661fd846e8103020421b825881df03bc1c8870e84cb169c13243bf8dfe140c39443bd8e9e1c442a08732875f1d2c2818704874f0c3417b8b8687431af42d386c0872303ac367438983ba005c01081e1027a16fc0a040ef81da03bc363437f861a117403786b503e606442b982f7039616bc1908c31003d0cc6009800906610dee2b784310c5d0dd622e81b28663117409480c7038107ee2758542815302a42cf41ab85ea10f40fd833103550d162b88387071a18bc353859286631ad402281f284a7094c2c041a388b616b4187859e81e310cc07881a2865f116c290409d88422e1a022c09d008a0042196c1c506130b340d640a989b62e6c27c80a885ab052c16a42e380e60d3a157c3090b4e0d120d9c43908d9035e2b480d70ac9004600881b284fb004434d421780220dd20e6c0110b9d04a60088128826f004413e4111802204da06ac0110a8d02a60088110804b0044012402d8992015c2508217005a02a463380d5010a0abc0e6817081ab12842ed40a98992128410b8bf080ff015c03f82c8806300c406a80a884ab09541c842a398ea0a8c10042d5805a015404240338066156431942cf8b2e149c3cf42c980ae1ac2150c53d0f4d0a0628b851310bd091600880af0bed081600880b314ad06660068c06822b105c20f846c82270f0c271410d88c600d2011c30b004503a615d8bc8806b16ac2c540238576104a00fc0e905c90066187859c80231d241bd848f09020cb414080110b5e119c2328509074e0b240148b8513d60e345064011802210e4393401189121204275837b0b7211b422c801106fe00d40898489092615941c485330a562d82008c011050200d403682f702260c2c19082bb065e0f32008c28108da11641bd803500da044c2dc84890902008c00c8011003e043430982bb027a07c41e68c2b0802187c04b86f30d661b8438e8523023a2a82086c489092615941bd832d06fe2b9405dc38d15e1007e236845906f600d417b81130b7212242498321061615b41bf8019003e03241bd832d15ca2bc41ca8a6a806b0dec2dc82d5022a04341d0848f0902008c00c8011003e11b422c845d006a04f4171850701760b245308a9d15720664198411586f616e4244849305020ff42b2848f0902008c00c8011003e14241d382c9000a0dfc18581d3057a0b3c10282a0821b0e841bd85b90502123c2448481004600442498509021a0ff42018565022a0c2c1de410d891e120428483a1075e0dec2dc82810912008c0088493021e04341fb856503de091415d83bd86fe00141d382c885ab0b543a943af8502120424986d28743088c1bd85b9091e1204207850b03960b24065875906f60cb428982dc8713006400f80c906f60cb45b68b59072a2a2a1bfc7170eb2155c39f437d88620e5c07783f286bb0d742cb42e388720b8a164c2c90e590dee24784890a3d0dc615d83208347068c1c483ae86d707dc567427185e609c21a5c4470c7d09c612182bb04e10a7e12182bb06160a7a198c6af0daa0474361432f88020a920cecb9903390cae22486aa85c7123c240832f065614241bd4035806a1d4a140c3710501044e21d8573065e0cc408942dd96a20e3c54041138322044a16ac5a70eb10b26281870085030cb4195836b0e410826186868882271174216403585ba00d421c843d0d9900d616e857b06fe0efc1d084890902008c00c801109260cac1a582c906fa))))) (q (q (q (ReplayFast.packedGroup 6 0xfc57a815b00822ba201fc02b15d612d42998af70b0613ca01ec02b0a522baa002c03d000a00fc0228a2c807f010c569802b15d625e44be821d04362b6c01f8ac8808b00ac1fb8aea808700ac5758215041e28b41d58ac8807b00ac575803d15a608541fb8a2c80830d7c232403d80562bac01e8ac9043610b4516403d80562bac01e868b084900f60158aeb12f225f4009800900d628b410e8adb03d607bc23e847f04060894147402d805a28b401e897d12f200ac575821d15b60854569821b159200fc002852d063e2bda01fc4b90ba207b4005800904c630ac2428225051e080201ec04100022b7c0168a2d005e19dc2e9803d14aa180401f403d80022b7c0168a2d005e19dc2e9803d15ca18a4535827709ca0364569403d80022b7c0168a2d00562bac07c86b915d219d45cc86e3073a00f2020c00115be00ac575849f16f2139c572802b15d613241b3403d898e0164339867717d6174c3ae86350792051c204403980ae01545698b97154900de0158050805b11941b3802d159200dc1d58004806f00ac0c1402d80562bac10780370cea00b201bc00115be00ec0158aeb00672e645f1402d80022b7c24f8170805700ac51684f106c21192015c02b15a6000456f8037006600b454680390d222b2201cc0570956083412a402d806600dc0168adb00562b4c3468ac9188e000456f8af5184a19142ea82c8806700dc0168adb00562b4c02b800115be00bc019820d15921a341138a8d04ce058c57a8297007100ce01b802d15b600ac569805700022b7c0198ac90d1a2a3412a84a715ea099c113403395e200ac569805700022b7c017803304be00fc52a403780562b4c02b800115be00bc01e8ac9041a00cc52a8c43006d00fe0658a6a807b2ba425983d115ca12cc5f680ba805b00ac569805700022b7c0178211005a2b2401e860b0c1a2e642e98275010a2ba40a3816102ae2a3455280df02922bd42538334807b00ac569821100ae000456f802f07ea00b4564800115be00f4572803f154a30245748c2515ea089c135805d151900fe0168ac900562b4c108800115be07fc2658af100be00140ac804714a900f60158ad30422019401e800500be145c578403d80022b7c01784a3066900b60008adf005a06742e6403781962bc412f8a6a805b00ac569805700022b7c10887028057323c6398052800300045168465000228b4043835b006e2baa000c04900022bac015814315c900ae0008aeb00562b4c647843c80570004575838f071a29aa000c00100822b4a000c037005a0cec000802b007a012c564403d805a01f403f852f000a0de4068402d805a174c33b82150056022457a849d02e100b601682c9159100b6000803f0055000610a803700562b6c0168ac903b601340218a550cf22bd424e803d154a0114535838f00022b940b5835715d10136264802b0ba619dc634867915e9010e02b863280830fcc04983fc806f205c015803715b600fc564821b041e28b40d78ad2807f12fc02540378056013410e8219042628b45648ad3008212fc2ef810703e100ae03d8aeb007e2b6c015821d043228b4564804302a900ae01b8ae5005601e45528083007e2b6c03d8aeb151a013c57a83cd040e28b456982730175013e015803715ca00fc56d804f00f62bac5468c0f076a28b42ef872f024e2b22015c03715ca01c401f8adb009e01ec5758a8d06ca28b4015821d02c21cbc2e9867718d214cc57a8af7076a303424d8c13000901e603c8083809e01ec57584a1093a2b2407b8af480f300dc572803f15b6013c03d8aeb151a0f3463e8a2c806f00fc56d804f00f62bac5468357006e2b2463985df15a60ed457a820703f22a9201bc04f06ae00fc56d807b15d62a3401b821900f228b46078af501062a94103814d15a6073c27283e281070d4c26e83f280f300fc56d807b15d601e40168ad280f3013c1ab8bb080e301ec028c05115d500fe03d8aeb007e0146263812515c900fe01f804983d22b2201fc04f00922b4c038868b15e200fc1ab8436807f0124569804f00a228b4038868b15e201ec575821b007e295461a86de80e301c4224405382da29aa028c04306ca05fc642403f80922b4c0278a8d007e2bd46078a2d00f20b543148aa507ce31ea01fca8d007e2ef433a807b030a2baa024c07b15d62a340ea81e91592083c0288a2d00922bd401f86070ba60b22024c053009229540ea81e9159201ec575820f00a228b402b863300f3013c1da807b15d617345de81e7000a14cc6098af680a707a4564807b15d6083c2508a8d00a62bd4342803e80a701ec575804f09760ed41a3835715ca01fc21e4051951a00dc027804306ca303c066817f18fa025c06786f115ea29ac552805114aa00fc04c8082809f01ec5758a8d15d20d64516805315ca026c56d812500f22b24027823118e62bd4569849d042a159a03cc07b15d6014c572812515d20d645168a8d0942086c03c856715a501e603d8aeb00a62b9403c868b07e5049626484c315a60fa4578409b80f62bac5748359145a08740298ae5151a31cc56984c9024a174c33b8c69182a2bd400285330a522bdc57885830455014e5468ae906b228b40b1807b15d600ac263809b15b608740cd8c0d1592126c0298004813701ec57584c7151a2ba41ac8a2d02c600ac04d8ac9009e08c457a849d074a) (ReplayFast.packedGroup 6 0xc2c1b8408782721364043409d86160272043c1390796021a01ec4ed007a084c1f8403d958a082c566403b807600f41098219160500f601e8b24817f064c33140bb8a9a02ea05bc0b70ffd02ee19f843e8173105405140b78fe615043f340ab8a321a0415340a98a2e1a5a053c40707a502762bb824a8137091c06b4099862a15cc0c882f7021a16ac0c480a10c8605ba049c2430259019e2fa820100ea03ca02dc0c10469016622e830d05ee16bc1bf811300cd00c602d80bf0bda0164178843509a200c40d240898a2e0c142f3408788c200cc0e34079869602dc22380b901f601e2042c2210039020e1cd813301fa02aa003c45f000d020603f830880f306b4166807f037e0cb40958079007101fe06380c5004901f6063866680f7118c0034079883a015a02cc0590e8d01ce0fb80a680d702dc111405980b21c7a033c43b0b5e11aa02ec58f04f20172032c341096e12ec2c2405d88e2155c000405980ca117402c83ed00d50166039806500ce1ad408c805d00b2019422e83fb00d70f4c39240598ae2062c19483250ea21cf421a845300b2195c1ea405d80ca1ad408c807306520c9402e80790eae16b40d1846f04b215541f684070e7a01ec03583d880f301cc02e84350ade019422e850f0d6a04640c58329064a1ce42d681a308de09642aa83ed0e620f64226807880bb0194033807300ba1d6a03dc43506460ca41d680ed0d7501760d185550b5a16a422d805d06460ca419286e90d6a1654287846f023210bc39b83ed07f6101c3a086bf07b203b432b864f075901e602c865680e70174373804b0dad01ae32a864c80cf16bc17b843b061a1ad422e832108d605dc1fd837e80cb1b9c02ec0650b5e0172032c06500bb017423740658ea2115403385ad00e60174032806b0e4901ce36b856f0b4a01740c68329064e072421a82f10c6218bc2f586950be6134409d825b0afa2f6429f80e7039201cc0dc871304e21c6a039c0e706460c940a7814b04522b841ad8a2680d70f4c20e810b06720a440af808080cf1d44392805d07a6112c20e841b00d615bc0c68329064e103c03386310c5e1a54353805d07a6116c20e846f00e61e7c280829100c901ce15786dc80cf10d421886ad00ce1b441cf8291020e057a038c5ad08dd01ae02e85a508dd019e36585e50da101962d2818d06520c9c39a85ad08aa1d5c1bd86a70775017620386bb07f60fb4033873d00d601c402e85a90ead017622880650cb617ec08e864f064606e40e4806d0a7e017407382890dad01c6200873480d70fec20080670e7a0fb4228806b0e6a0634194832706f610cc395840f0db501ae22880650cb617ec327818d06460ca402c856f058e1cdc0b983ad0392039c14486da80cf0fec22a865707da1cf4032c329064a04741ea406385e62fe202ec3b1081a0eca02cc327065218ba02bc0490342028a02ac87b11721504462405388ba00fc0e14007861e0bdc222800680a3293c5a68211167d013e32981d108e5001e00380a8809b001c198404b800e06aa024c0070409011e00382448023001c0084045800e09f2021c007042d00fe00381cc8073001c0944037800e04da019c007022100be00380d4804b001c01240218a76162200ec3070ad5003e17c8120800f12442458483001e147c003801d0042019c01c85090a4e00fa010c0070922122c28f800f09061bac376851700ce142401786fa803b001c248848b0a3e003c24180cd00ce142400e8b6907262a1a00ec01d000e019c1df80cf090612442848381083a11b41d7401d80ce0efc21c83ae800f1244245851f09060c7c18e831900ce00dc28480430042033c00e8007170d007624184910a120774214801d0065010e37d86eb0dda140c28b8029141a2e1a010c483091607740ed81fa800f10ac003801d87020efa00bc2210475003e169801d0b4a0114007831b062e00dc08a809d08d9003e00e8047008a122c24184eb0b4a07740ed8543019e11bc11180430092008424184950aa212442848045001e005c04b83a106ca10040778bfd077a0efc54c40498906125400e80450b4a011c0ed848b09d607742a1846f0086154406680cf09221424336800f012a100c1a68347077a03741df8b5315060e545b24021801e00840ec4043890607840ed82f306a209b41dc84cc803b0b4c2d284910916120c00b81db003a147c28485b90b162f743828411083a108422f80c903be0bcc18d86f70086033c001838103ca1c32021c483092214240ee81db0085011e37d85a70df901163a685a70e95010e1d786a48083102c5998b0d041a291a01fc1dd03b62cf4594820d149900f61058b3880772d1c599820f161900e60ee81db16822cb41068a50806f105c20c8b868067018c4db820b139500be2818b68805b0f0c4e8820b137500ae222858c800b0fec601400180022b7c0158aeb007628b4017800500661732002c02b000200ec016837306da2b7c516802f000a18045358073006e015c56984e5007900de015802d000200ec1b68373145a00dc56d8adf15d60f1c55283dd005e00143008a6b010a18cc0a3816114aa0e241ed4037805600b4000803b06da2b7c516802f000a00e42ee802b000200dc56f800517c22baa01ec05506aa0f74552403b80562bac1fe83ab159200f4578827315a600ac57584c900022b7c01d8005005a)) (q (ReplayFast.packedGroup 6 0x862bb802081b3145c06c4109852620ea04dc42b0135040e06d878c81cb17f4134862081c30b7c168864a81b7047c3cb40d585e6035205acaa7063e2a7a057c50305de0422054c2ef0f51026e214855e80bb21a442e805d10a50266311809a80330c14199400d800222bc207800d003221f441687b51096201c030887e801b0034457840f0002006443e882d0f6a212c40385030c6e1a5434e86170c2a17141d180990fca0edc05e851708f208e204cc001003221f4425882d001a22bc20787b50c6e00be34a86170111006600688af081e000441088c510c220fc3e382e9044218dc0f28503056d00360008019001a006426b88af081e000408180e1005e02f404c87c91192062c18380a88133006429c402f81ca0c340e2841d082203cc1048001003222bc207810301321f2441188c9031607940d4802f026a224a04cc001003222bc20780e502060884173830d038a107420880f30412135c2b785a7104a1f2c0f2818b005e0ad405a80af007e225200cc8af01ca00042d28bdd0246026400c83b701b602540948823022e200a094c5310d49045e28186a5104102a607082e9044202a430c8611022e208c0f2812c822f10d408b4103890e218a072c87b115e103c000886102060ba4094884110461fec11081e5060a039430c8611025b14c4116412990c20004457840f02061a0c3fc8517086a0c140608117107d048e613847d09e5045e28182210d2e03ec30c41038f921e9c3cd87a305d6140c11081e5060a08b430780e481f70bac2b78b7104a503b62978ad481cb030405440e18c822102006c23d10f9002600680090289026660d8315032215d418f831b076e05bc5ee80a10499025606683b681230244109821d1479024659a82111491023603b813c8017002c3de40258122023401240938bea0b0c068406f80de0944302408781960eda037c44f00dd02063248180803306543494007860e191a000c83f10c2001c00082bf01ca135c11080190002001c15f80e50ab6040c463889110421f1c2b880ef03160bb430c861d0c3616ec2fc86a90c0a22fc09787f908ae166413f80c103790066430883f00020bdc0e985a5000e0afc185809301ca088426b80950002001c15f8086800f20fc43082f701020c7c1198001057a001c29084d7104221ec11082e703ca26644ce82b51121001e17b8081063e08cc18b8001057a006404c868301da038443587e505fe048c439800710f103861c5851703ca0b9c11083030fd20c1411088890182045c070869681db1f54406830102462074003881881c303ec30c408190c203940438081107e135c290887b112220840d482ad1399020641f80e509ae000417b81d30b4a021c43082210102025622980ed0ff1007e04a801e810f0394463401f880a061a000c0870002007c07088af088a0c340c882f70ae604a418f86090b12141413082e51862089410482db01e504a626b830d05ee0c842d288c7104220fc430889101de2dd415340e18002021c18682f70ae6090c13d82bb01c20c8409488af088a0bf40968380806b00d43b5407b80f605940a98a1e80f729140a88aae8003000403d88ae825b103c15d8243061602d42e5865d021e0a7c00a82a281d30aec12184af09d6308c26a80e8810f021c41f40eb8602048a043c8af081e111417b800108ea01ec00f85210f1e21ec26b844505ee0b9c43088210f8e088415981e501d62c2c18f825d022d01ee20786c4806b1f540e487a2805f04dc3134001800220fa00fc191003e0edc33f8034800304b403d830d005e04bc04c82bf01260002017c07b025a0c3401781390002021c290889109ae2b441bb88608277219444a81f7104904e6096807b061a0bec2b9827b04860aec03e8321025222bc22282fd027204c429a4139808e0e02017c191003e00bc01a83b6813302641db407b915e1114096807b0a4221ec17b8475118e144c3438ac6800300044634135826a04c4023400188e21994000412d907e04b43fc4137832a13bc1c14133812a0342091c0c10a2e048c2608696825b0cdc430412b98560aa204dc191076e0c540b78bdd050e026a040c6710cd6112c04041298b0616ca093c67b179901ce1658072824b118c18a82c482430c4c5e4841307ca168a08fc5570f01044e21d85af08d9044635a81a30b5a0f7c23740fd88ae03f2086c44d0cb1042628a835c81fb146407640198b56006207dc611174901fe18b8be5058100de2898778805f15d417d827b0b56043415d816f09fa158401b802f00fe12e41b740e18882152c330407582f2047c03a4019861e06dc00c406f823e155c1e7404f81962e3200cc2f5061e063c2ba85ab08e619445c680e5009e309c069801905ca0a34070401f88c60c540378c1b076e06442ba82f7021a0394050801e81f305bc6268bdc81ef00fc60d409b89b6026a03ac55707ad008e01180e900ea04f201ac30f08be15d417b85ab01ca00d42cf8baf01420b045f286a281df0bfc2f440ed81820072073c6510ae60bd40c7830b00c602fc33e40d98a261f8a031c30b00c5014e188805280bb0f2402e40d787de0df205cc4530689020e1588282810302f400e407f85f615242c3403388c2020c04080b3015a01fc01981c08103118404180d7010200cc03f80b881af0be408481a68173071416c80b90659021e2fa808681ab) (ReplayFast.packedGroup 6 0x1262011c7d50bc6209200fc2bf05e600042ba830f0642304c01482e501ba172425d81330a9e1234143400f801e003200ec8b910c2003400e82bf020e007c451401d80220034085806300460074155831f004a0a6c09f86c5016900960088001004a03944514025869214343628aee803b008c008800d02160004018806b004a095c278801d067207a40da83490a1a1a92012c00d02160044011803100d600f4012406b8022200c3ea8035066d00f61e283f9114500962138011004a00f43628442807b00441d586c500d5009600886c5007900761cc800d05e603fc011800104ae13c41fc801d061e117c262854d095e12cc05d84ad08460b7c40c83490d4a033406780248063208409f829b084e1b1454f4023801a0bcc008807505760c2c07f80310106008c267808d022e01c2011c00d00220bcc15d80ff0062020c011807518e631dc0384083801a0aec00080d50b62117c2b181208063090c0f480b101850076006810b10c200442a28001003a018c1e28097010602540184097904a1ff43c987cb112a04ec0e483ea812b0bc4054403180221a0c15386a70d522dc40eb861b012a1f6c15080310f51025604486370f35020e41188930f921fec041879081230cac12b8c00810f021c0bf831f08dd021e15f800c800b001400840858982006200ac00b002a043a035c0ed15ad01a60358788809701a402540798802005a00dc0d9023a0a0200ac01b002a0322039c0010b5e11ba031c001118a01cc18785a50022003443085ff10421fe441f805300c60a5419b4063907e0c3c2ff878f0ff2000420780d50a1a0e2c2138891023607dc031813f155901ce0008539118901c61b68017802e1fac1528855066e20d2037c45b0b5a06ca033c11d0236202a02ac07300aa01bc05b887711021edc17880670ef6072427a85eb0be217bc35088750872165444185a7059d01be002805480cf01540338071080e21ba033c06700dd01ce207887480df220c05b884d110221dc21880af105d019e02a845d10ea029c4374063861e117c2eb859f0a22155403980ee80b320042d387fe80a7140c41f404b8332025a01fc59b077500b602585270a522d7a00ec5710ade2322008c001118a004400e800d049e016200ec011003a019a008c821001a00b4008883e805b0bcc1db80c51836118c2ba8001007e09ec15d8075010e025411280a118620384090847f09fe014c14e8b9f17960d240484011805a0034008824f00c61f1a033c57b0b62004403387cb0f521eb43dc82a70d52186c1d387a280cf148426b806f105220c44018067072101be26b86370d2a17bc30b806f054e08842ad813b046d01be428866910c900762d28539003a03e2031c87b05e6018c2d2801d013205ba031c3b7017a208431b86950d3a185c30a85c510c2140c28b823908f20e8a02cc57b10f616c406a405788ae0992018c5150bc60f040dd80310d4d014e0298b490a5e2d12029c5270a522d0a026c51310d1012e5b4852f16c500ae1d483430b9200aa023c415033d00b600088c4803b15bc23183150b4a16842888575036206445ed804b112208240c582f110c220fc05e80a104420bfc0be823f04820b94179887a802f228c002c1f300a600440238017003a00141fd843900e202f404d401d802e014c00880470222229445387bf106a018440b4017802e16b4142847f0d6a068c14e85b906ea07cc02680d5053203345f681ed0a86206a00bc1f3017a1ad40298011008e11740c8852100ae01e404f8375023e029c2d283ed015a0c1c00e80170f86042445d401d805a1f1200bc3e10d4e1aa45b8861b002e1dcc422801d03fa20ba00ec3e10d52186c00b8515003a2012016c05911810076227806f010a0074419821f057602ac03181f5005902b607481191196230c3e688bd086a11340c58397108e18dc34a8655021a0e1c1ea409f8022026a02bc1f3017a014c008804700ae0dd404dc8b5060e22cc3e088390b4e0a4a02cc2931079015e2d281f3017a014c0088047114a229c3df8307052620d2023c04700f22152023c04706ea215a026c5b90516068a023c857009a1ddc21c85ad10d2011c42e800510a9014e22e8112808f0f2402c80470b4a169c1ba8858808f216c1cb83ef00ae0f2402c81f3018a031c35a830d009a215c08f840910ce214c06b813100a62134023833d04860bcc04d8b9c80f31174287404d813e21a404f8521015a013415c845d10ae10e403c8375014e18ac2d2834f08e2144c42e8397109e1eac2ab818b086602e45ab40ad90aa1174287885a813f16b4092407d908e169c422404b8ff200443e34049852210742874043891a027c04e403388fa1762008c011009600cc006403980f62b62008c043002201240794011802202b4059840f009600e4024855d076e104407a80df0b7a000429084d70692143416e40498196004618682f5034e06b4208855d0386031400881010281010e02582f500fa01240d381ad0822157406280430019012603e830d01660124056803f01ee02fc1248225091a12142b2812a817f0c3417a818f017e15740e180e300220b9420b80f4817f0c3417a8411083e02fc07a407780ee01a41b640a387f611641e940258146009208fc43917f5045e034813c81d315c42b788ca815f169c057407585e603a202bc44f00e9004e009801b00ad))) (q (q (ReplayFast.packedGroup 5 0x194040817b00e1009e00085af00f211ba009c0010b5e11bc03c8001022610842d7846f08760ffc006800b044216a40e5806d05ee001400f8023000e004c012c08b002d00260ba81f9001200ac03840238fb2203c075881e800f1f5c033800680271dbc3af810300b5002e4028001039601b425a85a90a4216bc17b843b0ae612a4009800b004303341d583ff08de011c0018c0f173a11dc0e8850b191a13ec00d801100f2059a00dc03b0a5614cc5a2820b166d002e00085af03960bdc002801b06420c2c00a84f101a2024c00585d10a85005617b80010b5e006c190830b05ae088c0e5806d000a01cc0688093080e100400580150ba209b40938542803700042d784a9039601b425a82f7087615cc18b801b00e603442008c31003b00440108552803700042d784a909e20c5c00081cb00da12d42d782f7087615cc1ff846f01a230c417180110042023c0384013800216bc25481cb00da12d42d4852105ee10ec2b98005019e034c1ff846f00260c5c008802100f2154a009c02706420c2c048801309e230d40078542802711c40138407080204fc170800f008214ac028807b01b620f2006c001001a16b42d785a51056219c434801b05de140c009801d0f5d003600687af0027103c42b400d801a004c43485a71056140c177801b003b10d4026835c803700143f04013800201bc42b400d800200340e58866801b0034000801309e2307c02f847717e60964203836906c610042dc8375081e06cc01984d5008e04545ce842105ee01b4069867b003e004402e813f00361d9c08187790a26014200dc07b01b2072428987b080270034000800510ce0bdc2d4806d002e0964203840102261084009801b081e007c01b801d01b1007e0008047096a03542a98043013a2e746188bef01a1007602e81c90f5d006e2d485210f12059c00d80d5027e14a400c40138002005c023800d0802101c12c806d0a7e16a429082f7087600141f6801d171a103c3288069009e004c0b480cf01a6059c134804501ce01dc03d805c803b007406a805d0fc21ebc0e48776803b1f843d7885d109a1ddc42d81c901e10066559852b1561004618b8be4801b11bc00040078442006426080068003003400887ed001a20dc430801d0002018c0068349116210c4177802f0afd0036000800d1189003e6398257058601c2006c053107e2184008800d060a1fe2006c86100c60074218800f012a15fc110869f0b8e1a5400886830ade0034316823f003e00940118498804b1e8c01a84f50ed5008e28b8860803f0bcc218857f0d3a185411780a50746078c34a85ef00220e7415f826d04de041400f802309ae) (ReplayFast.packedGroup 4 0x22ca003c007000216b400188cb000e16940018005001a1ffc2f186a90c3602244224007801a145c0018001000e0cbc0d988b2800f000c0008007004a1e52003c0010b72000c002800b019e11bc0238007002e09641b4836500122e74286802c8017005c00085b90006001412c800700122bcc0a88a508013016408e88c0800f2af42988533156a178400c4003800215cc21d82f70b5201b40e585af0a4212d400384a90006003c008801700e6005420080d30016002418b801c802300042d780070952072c03684b50b52148417b843b0ae6033c010400f8006051c00085af00da10ec002800f019e0ffc2378047027e012c60780d508022e740b3400f8006051c00085af000e12a40e5806d096a0bdc2b98005002e09640398015080204fc069830b0086065a005c5170019000e001800d0a2e002a001c007000216a429085af039601b421d80cf019a0eac1ff846f008e000c6078b9d08ee07443c48c8d010e006a005c0010b5e001c25485a90a42072c03682f7087615cc1ff846f002e0054203840101a60b843c4801f001e11c4081807f00a1002603d80391456055c5514007801600040e5806d096a16a42d782f7087615cc002800d02260ffc2378421002611dc0e8850b09f6009c0b380d50022008c190800705ae1e242038009069a)) (q (ReplayFast.packedGroup 3 0x170c3e0830f0b5a189406a87890716222c0e4836a801f002441c400b9036002600488050012001c207800100de001400687d7104e1e9421a80ae8013103c000806f000e00140068009002e028c00787cd1002230c182800b0182047414987970b4a022a007c2210b4e03f4030879c801300143ee800100de003428b8017000e103c3d48435000601f404a80c100120464007805706ba02ac353850103ea07dc5b88b7b009220cc41d829f03fa0152007c00100de211a004c0c1007e211a003c003000a0034000800702320024037800f0fbe212403e80c1007d003e00680050006001c08c87ff0017021404440098006) (q (ReplayFast.packedGroup 1 0x24007822100021fbc45a85a701f9000600085c3000e003c281800d0442002c00180090a1a00143f787c1031a0c1421a801110ea03ec30c80888023) (ReplayFast.packedGroup 0 0x68005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17741 : (runProg 6 (evenMask 217) (s17741,get4 s17741 0) p17741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h39 h40 h56 h60 h72 h80 h88 h96 h103 h120 h124
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u72 Z1235 72) 88) 96)
  have u86 := (R u96 (R u88 (R u72 Z1241 72) 88) 96)
  have u84 := (R u96 (R u88 (R u72 Z1244 72) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u104 := (R u40 Z2030 40)
  have u38 := (R u56 (R u40 (R u39 Z2033 39) 40) 56)
  have u36 := (R u56 (R u40 (R u39 Z2036 39) 40) 56)
  have u48 := (R u56 (R u40 (R u39 Z2038 39) 40) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5311 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z983 u84 84) u87 87),Z6660,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,Z2279,Z3472⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z5650 u60 60) u124 124),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1380,Z7163,Z1380,Z1380⟩,(R u113 Z2509 113),Z3842⟩,⟨⟨Z496,Z6078,Z496,Z496⟩,⟨(R u29 Z1565 29),Z7497,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2734,(R (R Z4336 u38 38) u86 86)⟩,⟨⟨(R Z612 u80 80),Z6350,(R Z612 u80 80),(R Z612 u80 80)⟩,(R Z1974 u104 104),Z3183,(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5409 u48 48) u60 60) u84 84) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),(R Z6779 u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2321 109),Z3566⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5776 u36 36) u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1408,(R Z7301 u80 80),Z1408,Z1408⟩,(R u49 Z2526 49),Z3879⟩,⟨⟨Z524,Z6146,Z524,Z524⟩,⟨(R u96 (R Z1655 u80 80) 96),Z7548,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z4580 u36 36) u60 60) u124 124)⟩,⟨⟨Z689,Z6394,Z689,Z689⟩,Z2150,Z3261,(R (R Z5079 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5501 u48 48) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),Z6833,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2361 109),Z3637⟩,⟨⟨(R u39 Z320 39),(R (R Z5860 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z7400 u80 80),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,Z2575,Z4118⟩,⟨⟨Z562,Z6222,Z562,Z562⟩,⟨Z1759,Z7629,Z1759,Z1759⟩,Z2965,Z4687⟩,⟨⟨(R Z772 u80 80),Z6446,(R Z772 u80 80),(R Z772 u80 80)⟩,Z2185,Z3327,(R (R (R Z5162 u38 38) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z5578 u48 48) u60 60) u87 87) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1337,Z7030,Z1337,Z1337⟩,(R u109 Z2421 109),Z3729⟩,⟨⟨(R u65 Z440 65),Z5992,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1494 93),(R Z7454 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2615 113),(R Z4216 u36 36)⟩,⟨⟨Z579,(R Z6300 u80 80),Z579,Z579⟩,⟨Z1854,Z7838,Z1854,Z1854⟩,Z3043,(R Z4927 u36 36)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6558,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2236,Z3412,(R (R (R Z5232 u60 60) u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5353 u36 36) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z988 u87 87),Z6668,(R Z988 u87 87),(R Z988 u87 87)⟩,(R Z2292 u124 124),Z3498⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z5675 u38 38) u48 48),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1388,Z7168,Z1388,Z1388⟩,(R u113 Z2513 113),Z3854⟩,⟨⟨Z502,Z6094,Z502,Z502⟩,⟨(R u29 Z1569 29),Z7517,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2782 u86 86) u120 120),(R (R (R Z4410 u60 60) u87 87) u124 124)⟩,⟨⟨Z618,Z6365,Z618,Z618⟩,(R u40 (R u39 Z1981 39) 40),Z3207,(R (R (R Z5026 u38 38) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5426 u48 48) u86 86) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,(R Z6787 u80 80),Z1112,Z1112⟩,(R u109 Z2325 109),Z3582⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z5797 u38 38) u48 48),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1412,Z7311,Z1412,Z1412⟩,(R u49 Z2531 49),Z3884⟩,⟨⟨Z539,Z6156,Z539,Z539⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7560,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u56 (R u40 Z2846 40) 56),(R Z4614 u38 38)⟩,⟨⟨(R Z719 u80 80),Z6412,(R Z719 u80 80),(R Z719 u80 80)⟩,Z2155,Z3293,(R (R (R Z5099 u60 60) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5508 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1292 93),Z6869,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2365 109),Z3644⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z5868 u48 48),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u29 Z1477 29),(R Z7409 u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2579 49),(R Z4152 u36 36)⟩,⟨⟨Z566,Z6238,Z566,Z566⟩,⟨Z1763,Z7723,Z1763,Z1763⟩,Z2990,(R (R (R Z4700 u48 48) u60 60) u124 124)⟩,⟨⟨Z778,Z6514,Z778,Z778⟩,Z2189,Z3339,(R Z5185 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5585 u60 60) u87 87) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1349,(R Z7068 u80 80),Z1349,Z1349⟩,(R (R Z2483 u80 80) u104 104),Z3739⟩,⟨⟨Z460,Z6008,Z460,Z460⟩,⟨(R u29 Z1506 29),(R Z7472 u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2675 u120 120) u124 124),Z4247⟩,⟨⟨Z584,(R Z6322 u80 80),Z584,Z584⟩,⟨Z1864,Z7845,Z1864,Z1864⟩,(R Z3049 u124 124),(R (R Z4942 u36 36) u84 84)⟩,⟨⟨Z907,Z6582,Z907,Z907⟩,Z2240,Z3422,(R Z5253 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5373 u36 36) u38 38) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z997,Z6680,Z997,Z997⟩,(R u109 Z2313 109),Z3528⟩,⟨⟨(R u72 Z180 72),(R (R (R Z5699 u48 48) u60 60) u124 124),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1392,Z7206,Z1392,Z1392⟩,(R u113 Z2517 113),Z3866⟩,⟨⟨Z508,Z6114,Z508,Z508⟩,⟨(R u93 Z1591 93),Z7527,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2787,(R (R Z4458 u60 60) u124 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6374,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u40 (R u39 Z1986 39) 40),Z3216,(R Z5049 u48 48)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5449 u48 48) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1160,Z6795,Z1160,Z1160⟩,(R u45 Z2335 45),Z3594⟩,⟨⟨Z282,(R (R Z5809 u38 38) u48 48),Z282,Z282⟩,⟨Z1421,Z7384,Z1421,Z1421⟩,(R u113 Z2551 113),(R Z4058 u84 84)⟩,⟨⟨Z550,Z6178,Z550,Z550⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7583,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u56 (R u40 Z2854 40) 56),Z4651⟩,⟨⟨Z724,Z6426,Z724,Z724⟩,Z2160,(R (R Z3311 u120 120) u124 124),(R Z5114 u87 87)⟩⟩,⟨⟨⟨Z88,(R (R Z5527 u48 48) u87 87),Z88,Z88⟩,⟨Z1310,Z6880,Z1310,Z1310⟩,(R u45 Z2395 45),Z3710⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z5958,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u93 Z1486 93),(R Z7419 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2591 49),Z4163⟩,⟨⟨Z570,Z6266,Z570,Z570⟩,⟨(R Z1814 u103 103),Z7787,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2994 u124 124),(R (R Z4723 u60 60) u124 124)⟩,⟨⟨(R (R (R Z803 u8 8) u32 32) u48 48),Z6520,(R (R (R Z803 u8 8) u32 32) u48 48),(R (R (R Z803 u8 8) u32 32) u48 48)⟩,Z2204,Z3355,(R (R Z5198 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5618 u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,Z7085,Z1356,Z1356⟩,(R (R Z2487 u80 80) u104 104),Z3765⟩,⟨⟨Z478,Z6016,Z478,Z478⟩,⟨(R u29 Z1510 29),(R Z7484 u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z4275 u36 36) u84 84)⟩,⟨⟨Z595,(R Z6334 u80 80),Z595,Z595⟩,(R Z1869 u104 104),(R u45 (R u29 Z3121 29) 45),(R (R Z4961 u48 48) u86 86)⟩,⟨⟨(R Z933 u84 84),Z6630,(R Z933 u84 84),(R Z933 u84 84)⟩,(R (R Z2266 u36 36) u60 60),Z3458,Z5292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5385 u38 38) u48 48) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,Z6684,Z1004,Z1004⟩,(R u109 Z2317 109),Z3538⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5756 u36 36) u38 38) u48 48),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1396,Z7284,Z1396,Z1396⟩,Z2522,Z3875⟩,⟨⟨Z512,Z6130,Z512,Z512⟩,⟨(R u96 (R u88 Z1641 88) 96),Z7535,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,(R u39 Z2807 39),Z4510⟩,⟨⟨Z682,Z6385,Z682,Z682⟩,(R u109 Z2110 109),Z3237,(R Z5063 u36 36)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5478 u38 38) u60 60) u86 86) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1171 u24 24),Z6807,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u109 Z2357 109),Z3620⟩,⟨⟨Z291,(R (R (R Z5844 u48 48) u60 60) u124 124),Z291,Z291⟩,⟨(R (R Z1439 u32 32) u60 60),Z7391,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,(R u113 Z2555 113),(R Z4104 u48 48)⟩,⟨⟨Z557,Z6210,Z557,Z557⟩,⟨Z1749,Z7622,Z1749,Z1749⟩,(R u113 Z2921 113),Z4671⟩,⟨⟨Z747,Z6434,Z747,Z747⟩,Z2178,Z3320,(R Z5133 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5557 u38 38) u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1323,Z6950,Z1323,Z1323⟩,(R u109 Z2409 109),Z3722⟩,⟨⟨(R u1 Z415 1),Z5974,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1490 93),(R Z7440 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2605 113),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨Z574,Z6282,Z574,Z574⟩,⟨Z1847,Z7796,Z1847,Z1847⟩,(R Z3022 u60 60),(R (R Z4728 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6550,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2213,Z3373,(R Z5207 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5638 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,Z7091,Z1360,Z1360⟩,(R u49 Z2497 49),Z3800⟩,⟨⟨Z485,Z6034,Z485,Z485⟩,⟨(R u93 Z1532 93),Z7490,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2708 113),(R (R (R Z4302 u60 60) u84 84) u124 124)⟩,⟨⟨Z605,(R Z6342 u80 80),Z605,Z605⟩,Z1969,(R u109 (R u93 Z3151 93) 109),(R Z4978 u87 87)⟩,⟨⟨Z957,Z6642,Z957,Z957⟩,Z2270,Z3465,(R (R (R Z5304 u48 48) u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5322 u48 48) u84 84) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z6662,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,Z2281,Z3488⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z5651 u60 60) u124 124),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1381,Z7164,Z1381,Z1381⟩,(R u113 Z2510 113),Z3847⟩,⟨⟨Z497,Z6082,Z497,Z497⟩,⟨(R u29 Z1566 29),Z7500,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u56 Z2749 56),(R Z4345 u86 86)⟩,⟨⟨(R Z613 u80 80),Z6351,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1975,Z3195,(R (R Z5016 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5410 u48 48) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1056 29),(R Z6780 u80 80),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u109 Z2322 109),Z3575⟩,⟨⟨Z244,(R (R (R (R Z5780 u36 36) u48 48) u60 60) u124 124),Z244,Z244⟩,⟨Z1409,(R Z7303 u80 80),Z1409,Z1409⟩,(R u49 Z2528 49),Z3880⟩,⟨⟨Z531,Z6148,Z531,Z531⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7553,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R (R Z2838 u87 87) u103 103) u120 120),(R Z4588 u36 36)⟩,⟨⟨Z694,Z6398,Z694,Z694⟩,Z2151,Z3263,(R (R Z5083 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5502 u48 48) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1281 93),Z6834,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2362 109),Z3639⟩,⟨⟨(R Z321 u8 8),(R (R Z5861 u60 60) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1473 29),(R Z7402 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2576 49),Z4124⟩,⟨⟨Z563,Z6226,Z563,Z563⟩,⟨Z1760,Z7718,Z1760,Z1760⟩,(R Z2967 u60 60),Z4689⟩,⟨⟨(R Z773 u80 80),Z6498,(R Z773 u80 80),(R Z773 u80 80)⟩,Z2186,Z3328,(R (R Z5175 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5579 u48 48) u87 87),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1344,Z7039,Z1344,Z1344⟩,(R u109 Z2424 109),Z3732⟩,⟨⟨(R u65 Z446 65),Z5994,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),(R Z7457 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2616 113),Z4229⟩,⟨⟨Z580,(R Z6306 u80 80),Z580,Z580⟩,⟨Z1858,Z7839,Z1858,Z1858⟩,Z3044,Z4931⟩,⟨⟨Z883,Z6562,Z883,Z883⟩,Z2237,Z3413,(R Z5234 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5357 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z991,Z6674,Z991,Z991⟩,(R Z2293 u124 124),Z3500⟩,⟨⟨(R u72 Z172 72),(R (R (R Z5677 u38 38) u60 60) u124 124),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1389,Z7172,Z1389,Z1389⟩,(R u113 Z2514 113),Z3855⟩,⟨⟨Z504,Z6102,Z504,Z504⟩,⟨(R u96 (R u93 Z1580 93) 96),Z7518,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,(R (R Z2783 u86 86) u120 120),(R Z4418 u87 87)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6366,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u40 (R u39 Z1982 39) 40),Z3208,(R Z5042 u48 48)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5428 u60 60) u86 86) u87 87) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R Z6789 u80 80),Z1114,Z1114⟩,(R u109 Z2326 109),Z3585⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R (R (R Z5799 u38 38) u60 60) u124 124),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1413,Z7316,Z1413,Z1413⟩,(R u49 Z2532 49),Z3885⟩,⟨⟨Z543,Z6158,Z543,Z543⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7562,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u56 (R u40 Z2848 40) 56),(R Z4615 u38 38)⟩,⟨⟨(R Z720 u80 80),Z6414,(R Z720 u80 80),(R Z720 u80 80)⟩,Z2156,(R u96 Z3294 96),(R (R Z5105 u36 36) u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5516 u48 48) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1293 93),Z6876,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2382,Z3647⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z5872 u60 60) u124 124),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u29 Z1483 29),(R Z7412 u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2588 49),(R Z4155 u38 38)⟩,⟨⟨Z567,Z6242,Z567,Z567⟩,⟨(R Z1789 u36 36),Z7725,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2991,(R Z4702 u48 48)⟩,⟨⟨(R (R Z798 u8 8) u32 32),Z6516,(R (R Z798 u8 8) u32 32),(R (R Z798 u8 8) u32 32)⟩,Z2197,Z3351,(R Z5186 u48 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5593 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1353,(R Z7080 u80 80),Z1353,Z1353⟩,(R Z2484 u80 80),Z3741⟩,⟨⟨Z471,Z6010,Z471,Z471⟩,⟨(R u29 Z1507 29),(R Z7477 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z4254 u84 84) u86 86)⟩,⟨⟨Z585,(R Z6326 u80 80),Z585,Z585⟩,⟨(R Z1865 u104 104),Z7846,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R Z3050 u124 124),(R (R Z4947 u48 48) u84 84)⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z6584,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,Z2241,Z3451,(R (R (R Z5274 u36 36) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5376 u36 36) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z998,Z6681,Z998,Z998⟩,(R u109 Z2314 109),Z3530⟩,⟨⟨Z182,(R Z5700 u48 48),Z182,Z182⟩,⟨Z1393,Z7209,Z1393,Z1393⟩,(R u113 Z2518 113),Z3868⟩,⟨⟨Z509,Z6115,Z509,Z509⟩,⟨(R u93 Z1592 93),Z7532,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u56 (R u39 Z2795 39) 56),Z4467⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6378,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u40 (R u39 Z1987 39) 40),Z3232,(R Z5050 u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5451 u60 60) u86 86) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1165,Z6800,Z1165,Z1165⟩,(R u45 Z2336 45),Z3595⟩,⟨⟨(R u72 Z284 72),(R (R (R Z5814 u38 38) u60 60) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1427,Z7387,Z1427,Z1427⟩,(R u113 Z2552 113),(R Z4084 u36 36)⟩,⟨⟨Z551,Z6182,Z551,Z551⟩,⟨(R (R Z1734 u36 36) u38 38),Z7587,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u56 (R u40 Z2857 40) 56),(R (R Z4662 u60 60) u124 124)⟩,⟨⟨Z729,Z6428,Z729,Z729⟩,Z2162,Z3317,(R Z5117 u36 36)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5529 u60 60) u87 87) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1316,Z6887,Z1316,Z1316⟩,(R u45 (R u39 Z2396 39) 45),Z3715⟩,⟨⟨Z406,Z5962,Z406,Z406⟩,⟨(R u93 Z1487 93),(R Z7421 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2602 113),Z4165⟩,⟨⟨Z571,Z6270,Z571,Z571⟩,⟨Z1815,Z7788,Z1815,Z1815⟩,(R Z2996 u124 124),(R (R Z4724 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6542,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2207,Z3357,(R (R Z5199 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5620 u38 38) u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,Z7086,Z1357,Z1357⟩,(R u49 Z2490 49),Z3793⟩,⟨⟨Z480,Z6018,Z480,Z480⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z7485 u80 80),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z4276 u36 36) u84 84)⟩,⟨⟨Z599,(R Z6336 u80 80),Z599,Z599⟩,(R Z1870 u104 104),(R u109 (R u93 Z3141 93) 109),(R (R (R Z4963 u60 60) u86 86) u124 124)⟩,⟨⟨(R Z934 u86 86),Z6632,(R Z934 u86 86),(R Z934 u86 86)⟩,(R (R (R Z2267 u36 36) u48 48) u60 60),Z3462,(R (R Z5295 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5387 u38 38) u60 60) u84 84) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,Z6690,Z1005,Z1005⟩,(R u109 Z2318 109),Z3540⟩,⟨⟨(R u1 Z200 1),(R (R (R (R Z5758 u36 36) u38 38) u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1402,Z7285,Z1402,Z1402⟩,(R u49 Z2523 49),Z3876⟩,⟨⟨Z518,Z6132,Z518,Z518⟩,⟨(R u96 (R u88 Z1643 88) 96),Z7536,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,(R (R Z2834 u103 103) u120 120),Z4511⟩,⟨⟨Z685,Z6386,Z685,Z685⟩,(R u109 Z2122 109),Z3245,(R Z5068 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5491 u60 60) u86 86) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1172 u24 24),Z6812,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u109 Z2358 109),Z3632⟩,⟨⟨(R Z298 u86 86),(R (R Z5850 u60 60) u124 124),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u96 Z1440 96),Z7393,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2556 113),(R (R Z4111 u60 60) u124 124)⟩,⟨⟨Z559,Z6214,Z559,Z559⟩,⟨Z1750,Z7625,Z1750,Z1750⟩,(R u113 Z2928 113),(R (R Z4682 u60 60) u124 124)⟩,⟨⟨Z748,Z6436,Z748,Z748⟩,Z2182,Z3323,(R (R Z5148 u36 36) u38 38)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5569 u60 60) u87 87) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1327,Z6953,Z1327,Z1327⟩,(R u109 Z2411 109),Z3724⟩,⟨⟨(R u1 Z420 1),Z5978,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1491 93),(R Z7442 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2612 113),Z4183⟩,⟨⟨Z576,Z6286,Z576,Z576⟩,⟨Z1848,Z7825,Z1848,Z1848⟩,(R Z3023 u60 60),Z4731⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6552,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2223,Z3375,(R (R Z5217 u48 48) u86 86)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5644 u48 48) u60 60) u124 124),Z139,Z139⟩,⟨Z1368,Z7092,Z1368,Z1368⟩,(R u49 Z2505 49),Z3823⟩,⟨⟨Z486,Z6046,Z486,Z486⟩,⟨(R u93 Z1533 93),Z7492,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2714 113),(R Z4306 u84 84)⟩,⟨⟨Z606,(R Z6343 u80 80),Z606,Z606⟩,(R Z1971 u104 104),Z3158,(R (R Z4988 u60 60) u124 124)⟩,⟨⟨Z959,Z6654,Z959,Z959⟩,Z2273,Z3467,(R Z5305 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z5324 u60 60) u84 84) u86 86) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z985 u84 84) u87 87),Z6664,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,Z2283,Z3489⟩,⟨⟨(R Z165 u36 36),(R (R Z5663 u36 36) u38 38),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1384,Z7165,Z1384,Z1384⟩,(R u113 Z2511 113),Z3848⟩,⟨⟨Z499,Z6088,Z499,Z499⟩,⟨(R u29 Z1567 29),Z7513,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2768,(R (R Z4350 u48 48) u86 86)⟩,⟨⟨(R Z614 u80 80),Z6358,(R Z614 u80 80),(R Z614 u80 80)⟩,(R Z1976 u104 104),Z3205,(R (R (R Z5018 u36 36) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5411 u48 48) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z6782 u80 80),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u109 Z2323 109),Z3577⟩,⟨⟨Z247,(R (R (R Z5786 u36 36) u60 60) u124 124),Z247,Z247⟩,⟨Z1410,(R Z7305 u80 80),Z1410,Z1410⟩,(R u49 Z2529 49),Z3881⟩,⟨⟨Z533,Z6150,Z533,Z533⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7556,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u56 Z2841 56),(R (R (R Z4611 u38 38) u60 60) u124 124)⟩,⟨⟨Z695,Z6406,Z695,Z695⟩,Z2152,Z3264,(R (R (R Z5085 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5506 u60 60) u86 86) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1286 93),Z6835,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2363 109),Z3641⟩,⟨⟨(R u72 Z328 72),(R (R (R Z5866 u48 48) u60 60) u124 124),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1474 29),(R Z7405 u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2577 49),(R Z4126 u84 84)⟩,⟨⟨Z564,(R Z6234 u80 80),Z564,Z564⟩,⟨Z1761,Z7719,Z1761,Z1761⟩,(R Z2970 u60 60),(R (R (R Z4698 u48 48) u60 60) u124 124)⟩,⟨⟨(R Z774 u80 80),Z6510,(R Z774 u80 80),(R Z774 u80 80)⟩,Z2187,Z3335,(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5580 u48 48) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1347,(R Z7053 u80 80),Z1347,Z1347⟩,Z2467,Z3733⟩,⟨⟨Z455,Z6002,Z455,Z455⟩,⟨(R u93 Z1499 93),(R Z7459 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2617 113),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨Z582,(R Z6310 u80 80),Z582,Z582⟩,⟨Z1859,Z7843,Z1859,Z1859⟩,(R Z3046 u124 124),(R Z4932 u48 48)⟩,⟨⟨Z894,Z6578,Z894,Z894⟩,Z2238,Z3417,(R Z5242 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5358 u48 48) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z6676,Z992,Z992⟩,(R u45 Z2298 45),Z3505⟩,⟨⟨(R u72 Z174 72),(R Z5693 u48 48),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1390,(R Z7200 u80 80),Z1390,Z1390⟩,(R u113 Z2515 113),Z3856⟩,⟨⟨Z506,Z6106,Z506,Z506⟩,⟨(R u96 (R u93 Z1582 93) 96),Z7521,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,(R (R Z2784 u86 86) u120 120),(R Z4434 u38 38)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6367,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u40 (R u39 Z1983 39) 40),Z3209,(R (R Z5044 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5438 u48 48) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1117 u24 24),(R Z6791 u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u109 Z2328 109),Z3589⟩,⟨⟨(R u72 Z275 72),(R (R Z5802 u38 38) u48 48),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1415,Z7327,Z1415,Z1415⟩,(R u113 Z2549 113),Z4051⟩,⟨⟨Z544,Z6170,Z544,Z544⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7563,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u56 Z2851 56),(R Z4616 u38 38)⟩,⟨⟨(R Z721 u80 80),Z6416,(R Z721 u80 80),(R Z721 u80 80)⟩,Z2158,(R u96 Z3300 96),(R (R Z5110 u48 48) u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5518 u60 60) u87 87) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1304,Z6877,Z1304,Z1304⟩,(R u45 (R u39 Z2393 39) 45),Z3707⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5935,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u93 Z1484 93),(R Z7417 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2589 49),(R Z4156 u38 38)⟩,⟨⟨Z568,Z6254,Z568,Z568⟩,⟨(R Z1812 u103 103),Z7728,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2992,(R Z4706 u48 48)⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z6517,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,Z2198,Z3352,(R (R Z5191 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5608 u36 36) u38 38),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1354,Z7082,Z1354,Z1354⟩,(R (R Z2485 u80 80) u104 104),Z3756⟩,⟨⟨Z472,Z6012,Z472,Z472⟩,⟨(R u29 Z1508 29),(R Z7481 u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2677 u84 84) u120 120),(R (R Z4258 u84 84) u87 87)⟩,⟨⟨Z593,(R Z6328 u80 80),Z593,Z593⟩,⟨(R Z1867 u104 104),Z7851,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3051,(R (R (R Z4949 u60 60) u84 84) u124 124)⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z6586,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,Z2242,Z3452,(R (R Z5280 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5377 u36 36) u48 48) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,Z6682,Z999,Z999⟩,(R u109 Z2315 109),Z3531⟩,⟨⟨(R u72 Z185 72),(R Z5701 u48 48),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1394,Z7211,Z1394,Z1394⟩,(R u113 Z2519 113),Z3873⟩,⟨⟨Z510,Z6118,Z510,Z510⟩,⟨(R u93 Z1595 93),Z7533,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u56 Z2796 56),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6382,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u39 Z1996 39),Z3234,(R (R Z5054 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5470 u36 36) u60 60) u86 86) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z6801,Z1167,Z1167⟩,(R u45 Z2339 45),Z3596⟩,⟨⟨(R u72 Z286 72),(R (R (R Z5815 u38 38) u60 60) u124 124),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1434 u32 32),Z7388,(R Z1434 u32 32),(R Z1434 u32 32)⟩,(R u113 Z2553 113),(R Z4102 u48 48)⟩,⟨⟨Z555,Z6194,Z555,Z555⟩,⟨(R (R Z1735 u36 36) u38 38),Z7618,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u56 (R Z2862 u24 24) 56),(R (R Z4663 u60 60) u124 124)⟩,⟨⟨Z730,Z6430,Z730,Z730⟩,Z2176,Z3318,(R Z5122 u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z5548 u36 36) u60 60) u87 87) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1321,(R Z6944 u80 80),Z1321,Z1321⟩,(R u45 (R u39 Z2397 39) 45),Z3716⟩,⟨⟨(R u1 Z408 1),Z5966,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1488 93),(R Z7438 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2603 113),Z4168⟩,⟨⟨Z572,Z6274,Z572,Z572⟩,⟨(R Z1817 u103 103),Z7789,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2999,(R (R Z4726 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6546,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2211,Z3359,(R (R Z5203 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5622 u38 38) u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1358,Z7088,Z1358,Z1358⟩,(R u49 Z2494 49),Z3794⟩,⟨⟨Z481,Z6022,Z481,Z481⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z7486 u80 80),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,Z2681,(R (R Z4280 u38 38) u84 84)⟩,⟨⟨Z600,(R Z6338 u80 80),Z600,Z600⟩,(R u109 Z1905 109),(R u109 (R u93 Z3147 93) 109),(R (R Z4969 u36 36) u87 87)⟩,⟨⟨Z936,Z6634,Z936,Z936⟩,(R (R (R Z2268 u36 36) u48 48) u60 60),Z3463,(R Z5298 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5403 u48 48) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1009,Z6694,Z1009,Z1009⟩,(R u109 Z2319 109),Z3542⟩,⟨⟨(R u65 Z221 65),(R (R Z5769 u36 36) u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1406,Z7286,Z1406,Z1406⟩,(R u49 Z2524 49),Z3877⟩,⟨⟨Z519,Z6134,Z519,Z519⟩,⟨(R u96 (R u88 Z1647 88) 96),Z7537,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,(R (R Z2835 u87 87) u120 120),(R Z4568 u36 36)⟩,⟨⟨Z686,Z6387,Z686,Z686⟩,Z2136,Z3259,(R (R Z5070 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5496 u60 60) u86 86) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1173 u24 24),Z6813,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u109 Z2359 109),Z3633⟩,⟨⟨Z300,(R (R Z5851 u60 60) u124 124),Z300,Z300⟩,⟨(R u96 Z1445 96),Z7394,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2557 113),Z4114⟩,⟨⟨Z560,Z6218,Z560,Z560⟩,⟨Z1751,Z7626,Z1751,Z1751⟩,(R u113 Z2934 113),(R (R Z4683 u60 60) u124 124)⟩,⟨⟨Z750,Z6438,Z750,Z750⟩,Z2183,Z3325,(R (R Z5152 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5574 u60 60) u87 87) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1333,Z6955,Z1333,Z1333⟩,(R u109 Z2412 109),Z3725⟩,⟨⟨(R u1 Z421 1),Z5986,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1492 93),(R Z7446 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2613 113),Z4187⟩,⟨⟨Z577,(R Z6294 u80 80),Z577,Z577⟩,⟨Z1852,Z7835,Z1852,Z1852⟩,(R Z3024 u60 60),(R Z4911 u36 36)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6554,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2224,Z3376,(R (R (R Z5219 u60 60) u86 86) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5645 u48 48),Z141,Z141⟩,⟨Z1369,Z7093,Z1369,Z1369⟩,(R u113 Z2506 113),Z3829⟩,⟨⟨Z491,Z6050,Z491,Z491⟩,⟨(R u93 Z1536 93),Z7495,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2720 113),(R Z4310 u84 84)⟩,⟨⟨Z607,(R Z6344 u80 80),Z607,Z607⟩,(R Z1972 u104 104),Z3181,(R Z4992 u36 36)⟩,⟨⟨Z960,Z6656,Z960,Z960⟩,Z2275,Z3470,(R Z5306 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5347 u48 48) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z986 u84 84),Z6666,(R Z986 u84 84),(R Z986 u84 84)⟩,Z2286,Z3495⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R (R (R Z5669 u36 36) u60 60) u124 124),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1385,Z7166,Z1385,Z1385⟩,(R u113 Z2512 113),Z3850⟩,⟨⟨Z501,Z6090,Z501,Z501⟩,⟨(R u29 Z1568 29),Z7516,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2781 u120 120),(R (R Z4402 u48 48) u87 87)⟩,⟨⟨(R Z617 u80 80),Z6362,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u40 (R u39 Z1978 39) 40),Z3206,(R (R Z5024 u38 38) u48 48)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5416 u60 60) u84 84) u124 124),Z35,Z35⟩,⟨Z1101,(R Z6786 u80 80),Z1101,Z1101⟩,(R u109 Z2324 109),Z3581⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z5787 u36 36) u60 60) u124 124),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1411,(R Z7306 u80 80),Z1411,Z1411⟩,(R u49 Z2530 49),Z3882⟩,⟨⟨Z537,Z6154,Z537,Z537⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7559,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u56 (R u40 Z2843 40) 56),(R (R (R Z4612 u38 38) u60 60) u124 124)⟩,⟨⟨(R Z718 u80 80),Z6410,(R Z718 u80 80),(R Z718 u80 80)⟩,Z2154,(R u56 Z3266 56),(R (R Z5097 u48 48) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5507 u60 60) u86 86) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1287 93),Z6838,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2364 109),Z3642⟩,⟨⟨(R u72 Z331 72),(R (R (R Z5867 u48 48) u60 60) u124 124),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1476 29),(R Z7407 u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2578 49),Z4138⟩,⟨⟨Z565,(R Z6236 u80 80),Z565,Z565⟩,⟨Z1762,Z7722,Z1762,Z1762⟩,Z2979,(R (R (R Z4699 u48 48) u60 60) u124 124)⟩,⟨⟨Z776,Z6512,Z776,Z776⟩,Z2188,Z3337,(R (R (R Z5184 u48 48) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5584 u60 60) u87 87) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1348,Z7054,Z1348,Z1348⟩,Z2473,Z3735⟩,⟨⟨Z459,Z6006,Z459,Z459⟩,⟨(R u29 Z1505 29),(R Z7460 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2652 u36 36) u60 60),(R (R Z4243 u60 60) u124 124)⟩,⟨⟨Z583,(R Z6314 u80 80),Z583,Z583⟩,⟨Z1860,Z7844,Z1860,Z1860⟩,(R Z3048 u124 124),(R (R Z4938 u84 84) u87 87)⟩,⟨⟨Z906,Z6580,Z906,Z906⟩,Z2239,Z3420,(R (R Z5244 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5362 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z993,Z6678,Z993,Z993⟩,(R u45 Z2312 45),Z3527⟩,⟨⟨(R u72 Z178 72),Z5697,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1391,Z7202,Z1391,Z1391⟩,(R u113 Z2516 113),Z3861⟩,⟨⟨Z507,Z6113,Z507,Z507⟩,⟨(R u96 (R u93 Z1583 93) 96),Z7522,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,(R (R Z2786 u86 86) u120 120),Z4442⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6368,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u40 (R u39 Z1984 39) 40),Z3211,(R (R (R Z5048 u48 48) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5440 u60 60) u86 86) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),Z6793,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2329,Z3591⟩,⟨⟨(R u72 Z277 72),(R (R (R (R Z5808 u38 38) u48 48) u60 60) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1416,Z7349,Z1416,Z1416⟩,(R u113 Z2550 113),Z4052⟩,⟨⟨Z545,(R Z6174 u80 80),Z545,Z545⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7582,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u56 (R u40 Z2852 40) 56),Z4649⟩,⟨⟨Z722,Z6422,Z722,Z722⟩,Z2159,(R u96 Z3306 96),(R (R (R Z5112 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5522 u36 36) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1307,Z6879,Z1307,Z1307⟩,(R u45 Z2394 45),Z3708⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z5954,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u93 Z1485 93),(R Z7418 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2590 49),Z4162⟩,⟨⟨Z569,Z6258,Z569,Z569⟩,⟨(R Z1813 u103 103),Z7761,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2993 u124 124),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R (R (R Z802 u8 8) u32 32) u48 48),Z6518,(R (R (R Z802 u8 8) u32 32) u48 48),(R (R (R Z802 u8 8) u32 32) u48 48)⟩,Z2199,Z3353,(R Z5196 u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5614 u36 36) u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,Z7084,Z1355,Z1355⟩,(R (R Z2486 u80 80) u104 104),Z3763⟩,⟨⟨Z475,Z6014,Z475,Z475⟩,⟨(R u29 Z1509 29),(R Z7482 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2678 u84 84) u124 124),(R (R Z4274 u36 36) u84 84)⟩,⟨⟨Z594,(R Z6330 u80 80),Z594,Z594⟩,Z1868,(R u45 (R u29 Z3115 29) 45),(R Z4951 u84 84)⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z6588,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,Z2246,Z3456,(R (R (R Z5282 u38 38) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z5379 u36 36) u60 60) u84 84) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,Z6683,Z1003,Z1003⟩,(R u109 Z2316 109),Z3536⟩,⟨⟨(R Z191 u84 84),(R (R Z5755 u36 36) u38 38),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1395,Z7250,Z1395,Z1395⟩,(R u113 Z2521 113),Z3874⟩,⟨⟨Z511,Z6126,Z511,Z511⟩,⟨(R u96 (R u88 Z1637 88) 96),Z7534,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,(R u56 (R u39 Z2797 39) 56),(R (R Z4504 u60 60) u124 124)⟩,⟨⟨Z671,Z6384,Z671,Z671⟩,(R u45 Z2084 45),Z3235,(R (R Z5055 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5476 u38 38) u48 48) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1170 u24 24),Z6805,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u109 Z2356 109),Z3613⟩,⟨⟨(R u72 Z288 72),Z5842,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1437 u60 60),Z7390,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u113 Z2554 113),(R Z4103 u48 48)⟩,⟨⟨Z556,Z6206,Z556,Z556⟩,⟨(R Z1736 u36 36),Z7619,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u49 Z2895 49),Z4667⟩,⟨⟨Z741,Z6432,Z741,Z741⟩,Z2177,Z3319,(R (R Z5124 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5556 u38 38) u60 60) u87 87) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1322,Z6946,Z1322,Z1322⟩,(R u45 Z2398 45),Z3718⟩,⟨⟨(R u1 Z414 1),(R Z5970 u80 80),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1489 93),(R Z7439 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2604 113),(R (R Z4179 u60 60) u124 124)⟩,⟨⟨Z573,Z6278,Z573,Z573⟩,⟨Z1846,Z7792,Z1846,Z1846⟩,Z3018,(R (R Z4727 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6548,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2212,Z3372,(R (R (R Z5205 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5635 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1359,Z7089,Z1359,Z1359⟩,(R u49 Z2496 49),Z3799⟩,⟨⟨Z483,Z6026,Z483,Z483⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z7488 u80 80),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,(R u49 Z2682 49),(R (R Z4294 u48 48) u84 84)⟩,⟨⟨Z601,(R Z6341 u80 80),Z601,Z601⟩,(R u109 Z1906 109),(R u109 (R u93 Z3150 93) 109),(R (R (R Z4976 u60 60) u87 87) u124 124)⟩,⟨⟨Z941,Z6636,Z941,Z941⟩,Z2269,Z3464,(R (R Z5300 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5407 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z6775,Z1042,Z1042⟩,(R u109 Z2320 109),Z3543⟩,⟨⟨(R u65 Z226 65),(R (R Z5774 u36 36) u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1407,(R Z7296 u80 80),Z1407,Z1407⟩,(R u49 Z2525 49),Z3878⟩,⟨⟨Z522,Z6142,Z522,Z522⟩,⟨(R u96 (R u88 Z1650 88) 96),Z7538,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z4579 u36 36) u60 60) u124 124)⟩,⟨⟨Z688,Z6388,Z688,Z688⟩,Z2146,Z3260,(R (R Z5078 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5500 u48 48) u60 60) u86 86) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,Z6817,Z1254,Z1254⟩,(R u109 Z2360 109),Z3635⟩,⟨⟨Z314,(R (R (R Z5854 u48 48) u60 60) u124 124),Z314,Z314⟩,⟨(R u96 Z1451 96),(R Z7398 u80 80),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2558 113),Z4115⟩,⟨⟨Z561,Z6220,Z561,Z561⟩,⟨Z1755,Z7628,Z1755,Z1755⟩,Z2946,(R (R Z4684 u60 60) u124 124)⟩,⟨⟨(R Z771 u80 80),Z6442,(R Z771 u80 80),(R Z771 u80 80)⟩,Z2184,Z3326,(R (R (R Z5154 u36 36) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5576 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1335,Z7029,Z1335,Z1335⟩,(R u109 Z2420 109),Z3726⟩,⟨⟨(R u65 Z434 65),Z5990,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1493 93),(R Z7451 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2614 113),(R Z4190 u84 84)⟩,⟨⟨Z578,(R Z6298 u80 80),Z578,Z578⟩,⟨Z1853,Z7836,Z1853,Z1853⟩,Z3038,(R Z4921 u84 84)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6556,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2225,Z3382,(R Z5220 u86 86)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5646 u48 48),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1376,Z7094,Z1376,Z1376⟩,(R u113 Z2507 113),Z3830⟩,⟨⟨Z495,Z6062,Z495,Z495⟩,⟨(R u29 Z1564 29),Z7496,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2726 113),(R (R Z4334 u38 38) u86 86)⟩,⟨⟨Z611,(R Z6346 u80 80),Z611,Z611⟩,(R Z1973 u104 104),Z3182,(R Z4997 u48 48)⟩,⟨⟨Z962,Z6658,Z962,Z962⟩,Z2277,Z3471,(R (R Z5310 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17741 ok17741)
