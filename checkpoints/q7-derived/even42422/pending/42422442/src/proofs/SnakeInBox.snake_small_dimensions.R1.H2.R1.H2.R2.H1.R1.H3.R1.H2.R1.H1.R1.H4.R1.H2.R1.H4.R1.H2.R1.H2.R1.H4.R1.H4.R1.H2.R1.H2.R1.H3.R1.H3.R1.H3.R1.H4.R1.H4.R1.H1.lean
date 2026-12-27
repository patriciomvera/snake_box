import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s28238 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 16912769040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 8264916049926136627228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 1135030265627541588) (lf 128106595131529) (lf 128106595131529)) (node (lf 130857723101360) (lf 78074720927756) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 9887652990688889487364) (lf 1008900880973979692) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16308936883) (lf 7084360459103108497438) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 1130494775464869902) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147449) (lf 6494001592850987663380) (lf 8121147449) (lf 8121147449))) (node (node (lf 10256632915856606773254) (lf 138551887462467) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136901614297269) (lf 9371846803936382615596) (lf 136901614297269) (lf 136901614297269)) (node (lf 778327) (lf 1130533259983028262) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 135251742343216) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 1144008871808172048) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 1135023666410192948) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266164902) (lf 16846323828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539287))) (node (node (node (lf 1089541) (lf 819740898585133084) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 8264952078723155656732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027366541) (lf 130852286586990) (lf 14027366541) (lf 14027366541)) (node (lf 136905641320661) (lf 9002803818478277361676) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 96217938911367) (lf 1008901980485607470) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573477) (lf 8265042151815214858270) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 891797948303196180) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905574121656) (lf 7305703376888051138596) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1237129) (lf 138552827101251) (lf 1237129) (lf 1237129)) (node (lf 1564861) (lf 6715425586424339398702) (lf 1564861) (lf 1564861)) (node (lf 942181) (lf 1071953478740197424) (lf 942181) (lf 942181)) (node (lf 3506477) (lf 134153707094086) (lf 3506477) (lf 3506477))) (node (node (lf 1035927981531652258) (lf 138550545121296) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 581699) (lf 9150485880549023481910) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 6124958618387998687240) (lf 16040960235) (lf 16040960235)) (lf 3342691))) (node (node (node (lf 7231862348606289805445) (lf 878296495940796446) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218744414351) (lf 8265042150715703230492) (lf 96218744414351) (lf 96218744414351)) (node (lf 5033746447) (lf 1130512367248523272) (lf 5033746447) (lf 5033746447)) (node (lf 9150688575524852891828) (lf 7674521152677973508110) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 44533509398537) (lf 138550546030644) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424633159703) (lf 1135043456143392798) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 792723704772952100) (lf 1810643) (lf 1810643)) (node (lf 1148555360443547838) (lf 114360215797796) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10478020865789331144716) (lf 139654889193539) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548349) (lf 1135012670891098158) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 1130512371275055172) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 7046832165) (lf 1008916274136809488) (lf 7046832165) (lf 7046832165)) (node (lf 14295801989) (lf 9150485886046581620800) (lf 14295801989) (lf 14295801989)) (node (lf 1941733) (lf 6789149491433807593480) (lf 1941733) (lf 1941733)) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 1008893184392585246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477613) (lf 1144052854287220764) (lf 4362477613) (lf 4362477613)) (node (lf 15101206729) (lf 747682759690207244) (lf 15101206729) (lf 15101206729)) (node (lf 136905775308983) (lf 6789194530728616263694) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12147925139) (lf 963875879145463872) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 1135006073687015468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 792724804284579878) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 108862791794726) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140077751713934) (lf 900806791724777488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091037) (lf 1135043457217134638) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 1098987171132375110) (lf 16443547813) (lf 16443547813)) (lf 3162439)) (node (node (lf 11745468587) (lf 138555109081104) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 1144052856703139904) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773485231) (lf 8707691939896383438856) (lf 140203773485231) (lf 140203773485231)) (lf 98966985670672)))) (node (node (node (node (lf 1335429) (lf 139646432993296) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 6641611578635998052380) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044945627757707400) (lf 1144052858045317204) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577896691) (lf 6493992581253686394892) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988683) (lf 138551552737324) (lf 11610988683) (lf 11610988683)) (node (lf 1482805) (lf 9150395795362336374814) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 828747553117241358) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528306077753) (lf 96767089967126) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429708439) (lf 963886874261880899) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 1135023665873322028) (lf 12953526453) (lf 12953526453)) (node (lf 778271) (lf 1130538757541249062) (lf 778271) (lf 778271)) (node (lf 3440927) (lf 114361557975096) (lf 3440927) (lf 3440927))) (node (node (lf 125906229502117) (lf 900815587817930768) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 9150593965840568942644) (lf 17114325167) (lf 17114325167)) (node (lf 8121032777) (lf 1130534363923857512) (lf 8121032777) (lf 8121032777)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 954848888547205148) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060967) (lf 7084369465202851627036) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832672909) (lf 698139315229851656) (lf 14832672909) (lf 14832672909)) (node (lf 139104933028069) (lf 7674674273965792755724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 95668115988618) (lf 1144009973803499566) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702322458773) (lf 7896161313535881281566) (lf 134702322458773) (lf 134702322458773)) (node (lf 999917328870719638) (lf 1044920335634071572) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056435) (lf 8781442902787499622436) (lf 2056435) (lf 2056435))) (node (node (lf 12416360585) (lf 138553498271779) (lf 12416360585) (lf 12416360585)) (node (lf 2056381) (lf 1135006073821233198) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 1130538758212337712) (lf 1925349) (lf 1925349)) (node (lf 3457327) (lf 134154378182736) (lf 3457327) (lf 3457327))) (node (node (lf 3288653861) (lf 963870381587218448) (lf 3288653861) (lf 3288653861)) (node (lf 1630403) (lf 1135023666544410678) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 8559928836122088685576) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195245))) (node (node (node (lf 4764803079) (lf 810737553727979550) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715651750) (lf 9150539909450900865052) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322848423588385046542) (lf 1044920334828765192) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 69827109511255) (lf 6493992582353198022670) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10035389090457605750792) (lf 864791194952532022) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93696104730988573316399126) (lf 6715398563727063498796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827027) (lf 882795697320525860) (lf 1827027) (lf 1827027)) (node (lf 8523817025) (lf 7674638259462424887334) (lf 8523817025) (lf 8523817025))) (node (node (lf 85837127663780156267462668) (lf 900805692213133328) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 9371846805035894243374) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 1044942876092203076) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 3825606665) (lf 963886874261880848) (lf 3825606665) (lf 3825606665)) (node (lf 98531217821732469624815622) (lf 8265096213702441074752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941677) (lf 8707610875103090622472) (lf 1941677) (lf 1941677)) (lf 3408255))) (node (node (node (lf 9740205138888510980100) (lf 1144003926154002462) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11215908654132681342992) (lf 7895981169550786134046) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 882790748511567884) (lf 14295916691) (lf 14295916691)) (node (lf 140204310323383) (lf 8560081961807954444302) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10537312389) (lf 1116999922857476160) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558581) (lf 8264961094718503436332) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 1130504672680280102) (lf 16980386013) (lf 16980386013)) (node (lf 3244301) (lf 7674674293757002055728) (lf 3244301) (lf 3244301))) (node (node (lf 1581215) (lf 1116979577059786768) (lf 1581215) (lf 1581215)) (node (lf 4362592287) (lf 1135007173735530548) (lf 4362592287) (lf 4362592287)) (node (lf 7047274567) (lf 16846028880) (lf 7047274567) (lf 7047274567)) (lf 3359055)) (node (node (lf 15772016811) (lf 7084261378811794538524) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 9371909869724328706120) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960209) (lf 7674737322161552801800) (lf 16040960209) (lf 16040960209)) (lf 105557613084688)))) (node (node (node (node (lf 1335431) (lf 878288799225069596) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 7895990175650529263644) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925323) (lf 1135043459901489238) (lf 1925323) (lf 1925323)) (node (lf 16309182643) (lf 9002749775282748817420) (lf 16309182643) (lf 16309182643))) (node (node (lf 11611119757) (lf 819750800632234030) (lf 11611119757) (lf 11611119757)) (node (lf 64325255864357) (lf 1135007172259135518) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 936833944174329870) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775554745) (lf 134150485868566) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 118208171532435) (lf 138552693514324) (lf 118208171532435) (lf 118208171532435)) (node (lf 1116998273120780468) (lf 1135024765384966188) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101321375) (lf 1130512369932877872) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 108864805060676) (lf 3227941) (lf 3227941))) (node (node (lf 1026919682161262724) (lf 138550142418960) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11806208975238779568176) (lf 9372062981116543303732) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 136904835915977) (lf 1130538762775740532) (lf 136904835915977) (lf 136904835915977)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 1116982328255512604) (lf 11074084997) (lf 11074084997)) (node (lf 91276186993368266130636814) (lf 9371765730346996776988) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062963874826322060) (lf 747682759421771784) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 136905641205941) (lf 9076626823570268815372) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 26939175854093) (lf 864790088998453300) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002839869819446395028) (lf 9371900839435329765406) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 891797948437413910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054572732) (lf 101166076067876) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 237595) (lf 1144037461594194016) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 8264961095818015064110) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 12349300792) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 135256305746036) (lf 3162419) (lf 3162419))) (node (node (lf 3825606695) (lf 1144014369366392848) (lf 3825606695) (lf 3825606695)) (node (lf 11953868501719538221060) (lf 9150593966940080570422) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 200118431989804) (lf 6493992579054663139336) (lf 200118431989804) (lf 200118431989804)) (lf 3285391))) (node (node (node (lf 11208302727) (lf 878301993499017246) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 9150548916650155622428) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 1071941932593037320) (lf 1712209) (lf 1712209)) (node (lf 140204444672243) (lf 8560027918612425900046) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12013723795) (lf 1008906378532118582) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 9150368781461153497132) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728715) (lf 11007123492) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 9002803832771928522790) (lf 3187075) (lf 3187075))) (node (node (lf 8117414155484147122316) (lf 1116978477548142608) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 9371900848231422787630) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 1130517868967493702) (lf 15906709733) (lf 15906709733)) (lf 3473729)) (node (node (lf 10920724719606016802824) (lf 1144030862041055248) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 963880284776317062) (lf 8265105220901695832128) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1957999) (lf 7674638242969750470664) (lf 1957999) (lf 1957999)) (lf 3211649))) (node (node (node (lf 1006739467) (lf 878297596391964716) (lf 1006739467) (lf 1006739467)) (node (lf 12953460909) (lf 6715398556030482104350) (lf 12953460909) (lf 12953460909)) (node (lf 46734814781461) (lf 10403020812) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372063017957968232630) (lf 8560117990604973473806) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14295408773) (lf 1144019866924638272) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 7822284272944942678060) (lf 66524816023607) (lf 66524816023607)) (node (lf 2072797) (lf 1130512369261789222) (lf 2072797) (lf 2072797)) (node (lf 3457297) (lf 8781478938181588418608) (lf 3457297) (lf 3457297))) (node (node (lf 1843393) (lf 810742494416699408) (lf 1843393) (lf 1843393)) (node (lf 8523341879) (lf 1135012671293751348) (lf 8523341879) (lf 8523341879)) (node (lf 15638257863) (lf 1107999867945271376) (lf 15638257863) (lf 15638257863)) (lf 3539279)) (node (node (lf 26941055131685) (lf 9150296715071022415900) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101532530700077023240) (lf 1135043458961965128) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040730801) (lf 127552476479496) (lf 16040730801) (lf 16040730801)) (lf 116553870237712)))) (node (node (node (node (lf 1597579) (lf 783712101566103580) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486564) (lf 9371729701549977747484) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027415693) (lf 9372063005305799114848) (lf 14027415693) (lf 14027415693)) (node (lf 66528306044981) (lf 8560036924712169029644) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 2080514063) (lf 954858789453594670) (lf 2080514063) (lf 2080514063)) (node (lf 93091568025198314593337380) (lf 8265006123018195828766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12617996332616565440534) (lf 1130531059349127182) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1121531563521933496) (lf 8560036937906308562980) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 118209782210711) (lf 1008923975214694486) (lf 118209782210711) (lf 118209782210711)) (node (lf 516139) (lf 9371954890327439704108) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 1044931880975925296) (lf 1843297) (lf 1843297)) (node (lf 3506473) (lf 114362497499206) (lf 3506473) (lf 3506473))) (node (node (lf 6912663591) (lf 900818886352863248) (lf 6912663591) (lf 6912663591)) (node (lf 12953559217) (lf 9150449851752004452406) (lf 12953559217) (lf 12953559217)) (node (lf 16712016073) (lf 7674476113383164837896) (lf 16712016073) (lf 16712016073)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 1144003926019784732) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122137102) (lf 8265006121918684200988) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449747527) (lf 1130504670667014152) (lf 7449747527) (lf 7449747527)) (node (lf 139104664330421) (lf 129751768203276) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44533509398543) (lf 1008905283517022260) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339772796967) (lf 9371909846634584522782) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007709) (lf 1044920335768289302) (lf 1007709) (lf 1007709)) (node (lf 8523800687) (lf 107763145932836) (lf 8523800687) (lf 8523800687))) (node (node (lf 1269907) (lf 138555109695608) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 7822284274044454305838) (lf 1400987) (lf 1400987)) (node (lf 1990891) (lf 1071957876786708536) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 7046897703) (lf 1008911876090232848) (lf 7046897703) (lf 7046897703)) (node (lf 15369576645) (lf 1144052856032051254) (lf 15369576645) (lf 15369576645)) (node (lf 16980484331) (lf 8560027915313891016712) (lf 16980484331) (lf 16980484331)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 954849988058832926) (lf 13355835527) (lf 13355835527)) (node (lf 26941189365777) (lf 1135030261869445148) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750363153) (lf 639588114712608780) (lf 53331750363153) (lf 53331750363153)) (node (lf 140204444672215) (lf 91268994875406) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29139004465171) (lf 1144014371850010678) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 7084360466799689891884) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 1130533259848810532) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 8560118003799113007142) (lf 3449251) (lf 3449251))) (node (node (lf 10551960982613777399830) (lf 783713199668314128) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 9371909855430677545006) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 1044943973456347206) (lf 16443613413) (lf 16443613413)) (lf 3178821)) (node (node (lf 1400875) (lf 1144031961552699408) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1135030264285364288) (lf 1646665) (lf 1646665)) (node (lf 16040943791) (lf 9002803816279254106120) (lf 16040943791) (lf 16040943791)) (lf 86865915133968))) (node (node (node (lf 11476787339) (lf 864785697394393132) (lf 11476787339) (lf 11476787339)) (node (lf 7717953587) (lf 8264925058224903012382) (lf 7717953587) (lf 7717953587)) (node (lf 12544200348022960848916) (lf 738675560569667598) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2039929) (lf 127552879132686) (lf 2039929) (lf 2039929))) (node (node (lf 117110136348821) (lf 1008916278633300040) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639541) (lf 1135012670756880428) (lf 8120639541) (lf 8120639541)) (node (lf 6510338135) (lf 16845684774) (lf 6510338135) (lf 6510338135)) (node (lf 3375389) (lf 108863462883376) (lf 3375389) (lf 3375389))) (node (node (lf 1351843) (lf 963864884028997648) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 1135017069340327988) (lf 12953575607) (lf 12953575607)) (node (lf 16040911015) (lf 16846258284) (lf 16040911015) (lf 16040911015)) (lf 3539285)) (node (node (lf 59926672416781) (lf 6715389547731715719196) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614601) (lf 9150548947436481200212) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638077617) (lf 135249057988616) (lf 15638077617) (lf 15638077617)) (lf 123151745310736))))) (node (node (node (node (node (lf 1106053) (lf 16911982608) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307602444) (lf 9150359765465805717532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035209) (lf 9371954912317672259668) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857454665904) (lf 6051198665889813790732) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 9887652997286160605188) (lf 1116987276527599660) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12282388627) (lf 7822230222052832739358) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206597) (lf 792718756098211854) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440295481) (lf 9002803822876323872788) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10256777044238822162438) (lf 138551888470088) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526455) (lf 7896161321232462676012) (lf 12953526455) (lf 12953526455)) (node (lf 8523604055) (lf 1071947981182058534) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 107764488110136) (lf 3522845) (lf 3522845))) (node (node (lf 3557138469) (lf 810743593928343568) (lf 3557138469) (lf 3557138469)) (node (lf 12819292319) (lf 8265105214304626065460) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 16846340214) (lf 1908841) (lf 1908841)) (lf 3359067))) (node (node (node (lf 872488965) (lf 864780749122306076) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 9150395794262824747036) (lf 1433647) (lf 1433647)) (node (lf 14832771213) (lf 698134917183275016) (lf 14832771213) (lf 14832771213)) (node (lf 136905641320629) (lf 9076590794773249785868) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 783713206178758790) (lf 1116988376039227438) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 9150485867354883948574) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 1130512368053829652) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040507) (lf 96768029491236) (lf 1040507) (lf 1040507))) (node (node (lf 1515671) (lf 138552827994198) (lf 1515671) (lf 1515671)) (node (lf 1548467) (lf 7084360467899201519662) (lf 1548467) (lf 1548467)) (node (lf 827427) (lf 1130534360165761072) (lf 827427) (lf 827427)) (node (lf 3359023) (lf 135253218738246) (lf 3359023) (lf 3359023))) (node (node (lf 1035923583015338118) (lf 1144013269854748688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 614467) (lf 1135017069474545718) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 6493893499862860808200) (lf 15906726059) (lf 15906726059)) (lf 3178857))) (node (node (node (lf 1006706695) (lf 783715955963707422) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 9150485866255372320796) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449698319) (lf 936833943771676680) (lf 7449698319) (lf 7449698319)) (node (lf 9298262528114529304756) (lf 82472901722126) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10035244958226898321416) (lf 138550545244212) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93694038668630720082395158) (lf 9372062969021915398174) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 1130500274499485732) (lf 1810635) (lf 1810635)) (node (lf 1148555359906676926) (lf 127554355527716) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10478164980977407000588) (lf 139654889758846) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 9371810776238875213870) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 936856485035114564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391803)) (node (node (lf 3825508361) (lf 1117002666804314128) (lf 3825508361) (lf 3825508361)) (node (lf 8412670170696942895236) (lf 1135017070145634368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676909) (lf 7674593206973476683784) (lf 15906676909) (lf 15906676909)) (lf 3416479))) (node (node (node (lf 1122313) (lf 1116979577060089886) (lf 1122313) (lf 1122313)) (node (lf 3288702993) (lf 7084324430306089467934) (lf 3288702993) (lf 3288702993)) (node (lf 5839167571) (lf 1130494775330652172) (lf 5839167571) (lf 5839167571)) (node (lf 140204310421719) (lf 7305703364793423233038) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14295408787) (lf 1008911880586788928) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 9371756731943835041836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 1130500274633703462) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 114360350015526) (lf 3211529) (lf 3211529))) (node (node (lf 1302685) (lf 954849988058529808) (lf 1302685) (lf 1302685)) (node (lf 1564735) (lf 9372062977818008420398) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 1130537660177088582) (lf 15369543845) (lf 15369543845)) (lf 3293511)) (node (node (lf 11611234443) (lf 1144050653250650128) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 8265096218100487585864) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773452463) (lf 9002839845076273135624) (lf 140203773452463) (lf 140203773452463)) (lf 98960543219728)))) (node (node (node (node (lf 1597573) (lf 139651063988240) (lf 1597573) (lf 1597573)) (node (lf 103915728511141) (lf 6715398554930970476572) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044949476249747592) (lf 9150593984532266614870) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443662515) (lf 6789140486433576091660) (lf 16443662515) (lf 16443662515))) (node (node (lf 95118293049477) (lf 1144008874291871788) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638579237) (lf 1135006072747491358) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364884) (lf 828740405016592398) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121032761) (lf 9076590800270807924758) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429642887) (lf 1008922875703066708) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184565) (lf 9371900847131911159852) (lf 136902151184565) (lf 136902151184565)) (node (lf 8523603999) (lf 828759098861748272) (lf 8523603999) (lf 8523603999)) (node (lf 3473695) (lf 8560226100085774745656) (lf 3473695) (lf 3473695))) (node (node (lf 810742502000967812) (lf 963865983540641808) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325151) (lf 1135030263480057908) (lf 17114325151) (lf 17114325151)) (node (lf 13282196222757368004680) (lf 1099005862830047336) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 963856087936163868) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060943) (lf 7896026204447548293148) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906414733) (lf 1130484879457419272) (lf 15906414733) (lf 15906414733)) (node (lf 139104933028053) (lf 101164465455116) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 95668115988614) (lf 819754099167117364) (lf 95668115988614) (lf 95668115988614)) (node (lf 6936804533563976614036) (lf 8265096195010743402526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951382) (lf 1071941933398343700) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 9002803831672416895012) (lf 2056427) (lf 2056427))) (node (node (lf 1515657) (lf 138553498820704) (lf 1515657) (lf 1515657)) (node (lf 1564851) (lf 9371756733043346669614) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 891813891691561016) (lf 1990885) (lf 1990885)) (node (lf 3506479) (lf 135253889826896) (lf 3506479) (lf 3506479))) (node (node (lf 3825524773) (lf 1008906378532012048) (lf 3825524773) (lf 3825524773)) (node (lf 1663171) (lf 8265105215404137693238) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 81372987424776) (lf 1941613) (lf 1941613)) (lf 3244397))) (node (node (node (lf 4764917767) (lf 810734798842003486) (lf 4764917767) (lf 4764917767)) (node (lf 8781442908838841073806) (lf 1135023664799580188) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920488879407054862) (lf 1130531058946473992) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 69827109511223) (lf 6789140487533087719438) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10035389090457605734408) (lf 864791188510081078) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101717107957927) (lf 7084333445201925619756) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827019) (lf 891802896575283236) (lf 1827019) (lf 1827019)) (node (lf 8523620417) (lf 96768163708966) (lf 8523620417) (lf 8523620417))) (node (node (lf 10537312397) (lf 954848888546885648) (lf 10537312397) (lf 10537312397)) (node (lf 4094074909) (lf 8265096203806836424750) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 1130531062973005892) (lf 7315693637) (lf 7315693637)) (lf 3375425)) (node (node (lf 7046897713) (lf 1008922871206674448) (lf 7046897713) (lf 7046897713)) (node (lf 127008023060679) (lf 9150539929242110165056) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484325) (lf 9002758780282980319240) (lf 16980484325) (lf 16980484325)) (lf 3441023))) (node (node (node (lf 13490004103) (lf 1144001175226966046) (lf 13490004103) (lf 13490004103)) (node (lf 106114751783085) (lf 8264916051025648255006) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309215443) (lf 891797947766325260) (lf 16309215443) (lf 16309215443)) (node (lf 140204310192311) (lf 8707655914397899292686) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12147990677) (lf 138551351337024) (lf 12147990677) (lf 12147990677)) (node (lf 3825655861) (lf 1135007173198659628) (lf 3825655861) (lf 3825655861)) (node (lf 1810645) (lf 1130511269750145062) (lf 1810645) (lf 1810645)) (node (lf 3375377) (lf 101166881374256) (lf 3375377) (lf 3375377))) (node (node (lf 1843359) (lf 138549068546064) (lf 1843359) (lf 1843359)) (node (lf 8523358271) (lf 7379562419573154644020) (lf 8523358271) (lf 8523358271)) (node (lf 7986798663) (lf 1044949473161969744) (lf 7986798663) (lf 7986798663)) (lf 3408207)) (node (node (lf 15771984011) (lf 7379409283991684235292) (lf 15771984011) (lf 15771984011)) (node (lf 57729259970569) (lf 9150593976835685220424) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960177) (lf 108860778528776) (lf 16040960177) (lf 16040960177)) (lf 107215269134352)))) (node (node (node (node (lf 1597575) (lf 774708756574732316) (lf 1597575) (lf 1597575)) (node (lf 130304812884133) (lf 8264925057125391384604) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663115) (lf 9372062999808240975958) (lf 1663115) (lf 1663115)) (node (lf 9224480056519836713138) (lf 9076536751577721241612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 774704907278172292) (lf 819750794189783086) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864341) (lf 7379562407478526738462) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 10403037198) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 6494001601647080685604) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 118209782145171) (lf 138552692867139) (lf 118209782145171) (lf 118209782145171)) (node (lf 499763) (lf 9371909854331165917228) (lf 499763) (lf 499763)) (node (lf 17114587351) (lf 936845489918836784) (lf 17114587351) (lf 17114587351)) (node (lf 3326245) (lf 114362363281476) (lf 3326245) (lf 3326245))) (node (node (lf 8412526040113556504708) (lf 1144009971319816208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575609) (lf 1144052855897833524) (lf 12953575609) (lf 12953575609)) (node (lf 16712016101) (lf 5239505895649074839560) (lf 16712016101) (lf 16712016101)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 1116978477548462108) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169894) (lf 7379562406379015110684) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472298791052) (lf 1130494775062216712) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 136905641074869) (lf 7674737324360576057356) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 44531361898509) (lf 900827139937992756) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 8265105202209998159902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 1130512368188047382) (lf 778333) (lf 778333)) (node (lf 1139548160517701820) (lf 8560118002699601379364) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 253979) (lf 1144037459110920259) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 1135007173332877358) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 16845832248) (lf 1990887) (lf 1990887)) (lf 3391797)) (node (node (lf 3288653833) (lf 900825483422728208) (lf 3288653833) (lf 3288653833)) (node (lf 11953940559313576148996) (lf 1135030263614275638) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980484331) (lf 6789140484234552836104) (lf 16980484331) (lf 16980484331)) (lf 3482023))) (node (node (node (lf 13355786375) (lf 864777994370547742) (lf 13355786375) (lf 13355786375)) (node (lf 1450033) (lf 1135024764311224348) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 1130534357481406472) (lf 6510223433) (lf 6510223433)) (node (lf 136905775538391) (lf 6494001589552452780046) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161436819) (lf 1116992774085738550) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 1135002775152082988) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 1044925283906158628) (lf 2056403) (lf 2056403)) (node (lf 3318163) (lf 9076590809066900946982) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 138548934311952) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 8265105211006091182126) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 13288824902) (lf 16443580645) (lf 16443580645)) (lf 3506497)) (node (node (lf 10920940896786848202788) (lf 1008923970718318608) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1035937878814244998) (lf 1135024766727143488) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438324271) (lf 96766150443016) (lf 69826438324271) (lf 69826438324271)) (lf 89620666875920))) (node (node (node (lf 2885787659) (lf 810742501865848876) (lf 2885787659) (lf 2885787659)) (node (lf 105564995961004) (lf 7084333437505344225310) (lf 105564995961004) (lf 105564995961004)) (node (lf 51132995510293) (lf 1044920335097200652) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 9002839848374808018958) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295670933) (lf 1144021520621748288) (lf 14295670933) (lf 14295670933)) (node (lf 8120639543) (lf 7896071249239915102252) (lf 8120639543) (lf 8120639543)) (node (lf 1810589) (lf 936839992360697894) (lf 1810589) (lf 1810589)) (node (lf 3490065) (lf 9002839867066505691184) (lf 3490065) (lf 3490065))) (node (node (lf 123158188507292) (lf 819749693805658128) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228243487) (lf 9371810779537410097204) (lf 4228243487) (lf 4228243487)) (node (lf 15638257831) (lf 15570526312) (lf 15638257831) (lf 15638257831)) (lf 3375445)) (node (node (lf 24741897609229) (lf 1134993977985187868) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 9372062992111659581512) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709713) (lf 129751499767816) (lf 15906709713) (lf 15906709713)) (lf 117653516083216)))) (node (node (node (node (lf 1335443) (lf 878297595318222876) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 7084360458003596869660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906463941) (lf 1144052858850623584) (lf 15906463941) (lf 15906463941)) (node (lf 66528305913909) (lf 6789194529629104635916) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3154255887) (lf 954858784151855150) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 9150449838557864919070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 1071941932995690510) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905708437688) (lf 8707610890496253411364) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7896026205551422750854) (lf 1008923970718318659) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1007679) (lf 1135043457082916908) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348688) (lf 1130531061630828592) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375405) (lf 8560226107782356140102) (lf 3375405) (lf 3375405))) (node (node (lf 100617059360903) (lf 963869282075574288) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953526449) (lf 1135012671427969078) (lf 12953526449) (lf 12953526449)) (node (lf 1117020816129425608) (lf 76974940848136) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539297))) (node (node (node (lf 11074183301) (lf 1144000075715338268) (lf 11074183301) (lf 11074183301)) (node (lf 97318524477583) (lf 9150449837458353291292) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436399631) (lf 882790748243132424) (lf 5436399631) (lf 5436399631)) (node (lf 9298276040563618513108) (lf 6124994650483552600078) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 26939175837705) (lf 1008905279020490804) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772698647) (lf 9150593953745941037086) (lf 31339772698647) (lf 31339772698647)) (node (lf 680011) (lf 1071941933532561430) (lf 680011) (lf 680011)) (node (lf 115457101795695841518534718) (lf 108862657576996) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269899) (lf 1144050653250650179) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 7896071250339426730030) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 1130534360702631992) (lf 1925315) (lf 1925315)) (lf 3408183)) (node (node (lf 7046750217) (lf 1116998268757737488) (lf 7046750217) (lf 7046750217)) (node (lf 125908377215173) (lf 7822320312737077985344) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104127639725) (lf 8707601867903835865096) (lf 139104127639725) (lf 139104127639725)) (lf 3375481))) (node (node (node (lf 11208417415) (lf 963857187447791646) (lf 11208417415) (lf 11208417415)) (node (lf 4362477615) (lf 9371954881531346681884) (lf 4362477615) (lf 4362477615)) (node (lf 15101206729) (lf 698136016963354636) (lf 15101206729) (lf 15101206729)) (node (lf 140204444672183) (lf 8560036925811680657422) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 29139004465157) (lf 900825483422752832) (lf 29139004465157) (lf 29139004465157)) (node (lf 7010591510958326464662) (lf 7896017206044386557996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956932425629850) (lf 1071946881670430756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3482023) (lf 8707691956389057855526) (lf 3482023) (lf 3482023))) (node (node (lf 10551960982613777399822) (lf 810734797835190288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091061) (lf 9150593962542034059310) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 1130531063107223622) (lf 15906676933) (lf 15906676933)) (lf 3195205)) (node (node (lf 3154485291) (lf 1117015860944044048) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 9371954901322555981888) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718439) (lf 7674674271766769500168) (lf 17114718439) (lf 17114718439)) (lf 94568939094032))) (node (node (node (lf 7453250302387237781643) (lf 954857689941966892) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 9150368773764572102686) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509879316) (lf 1130493675953225742) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147509) (lf 130851414065166) (lf 8121147509) (lf 8121147509))) (node (node (lf 7822230220957683957892) (lf 1008916280780783688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120705081) (lf 9371810775139363586092) (lf 8120705081) (lf 8120705081)) (node (lf 794719) (lf 1044926383417786406) (lf 794719) (lf 794719)) (node (lf 3391773) (lf 114361021104176) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 1008900880973791248) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 9371846808334429126708) (lf 12953575599) (lf 12953575599)) (node (lf 16577781959) (lf 15973179502) (lf 16577781959) (lf 16577781959)) (lf 3359063)) (node (node (lf 59926403915789) (lf 7084324429206577840156) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 1135024768069320788) (lf 128106595147913) (lf 128106595147913)) (node (lf 130857723298000) (lf 6124958620587021942796) (lf 130857723298000) (lf 130857723298000)) (lf 123158389325840))))) (node (node (node (node (node (lf 1138821) (lf 16913031184) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 1135001674566696988) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747652) (lf 1135043459767271508) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 129757943038128) (lf 6493920523659648335884) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 95118293049483) (lf 138550009159724) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 7896017198347805163550) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 792711607997562894) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131113) (lf 6494001593950499291158) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429642899) (lf 1144024264971190339) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184567) (lf 8265096202707324796972) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376054815) (lf 1130534359494672422) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 7674737348549831868472) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414894044026257412) (lf 819750793317302288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 1135024765921837108) (lf 17114325175) (lf 17114325175)) (node (lf 8121032807) (lf 1130533264412213352) (lf 8121032807) (lf 8121032807)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 864776894858919964) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349415) (lf 1135006072613273628) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906513037) (lf 1130480481410842632) (lf 15906513037) (lf 15906513037)) (node (lf 139104664576213) (lf 7231952416195958210572) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86871016292486) (lf 138550143377454) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702591025317) (lf 1135017067863932958) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 10403086356) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 8560081973902582349860) (lf 2072827) (lf 2072827))) (node (node (lf 1220745) (lf 1117015863829921888) (lf 1220745) (lf 1220745)) (node (lf 1548459) (lf 8264952088618760306734) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 1130537658700693552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408175) (lf 127557308317776) (lf 3408175) (lf 3408175))) (node (node (lf 1035927981061849222) (lf 864791188308672528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 680003) (lf 9371846809433940754486) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 7674485120582419595272) (lf 16040943819) (lf 16040943819)) (lf 3211625))) (node (node (node (lf 1543577607) (lf 783713201077731358) (lf 1543577607) (lf 1543577607)) (node (lf 131403384938639) (lf 1135017067729715228) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449665551) (lf 10402988040) (lf 7449665551) (lf 7449665551)) (node (lf 9298276040562678857908) (lf 8559964868217642598414) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10035389073414974177288) (lf 1144013272338382900) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730989123407855654) (lf 1144052854421438494) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 828752501791981604) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 129753378816036) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478164998020038606868) (lf 774704900767711248) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 8265042160611307880494) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 13154607172) (lf 1876069) (lf 1876069)) (lf 3473723)) (node (node (lf 7046897701) (lf 138551887462416) (lf 7046897701) (lf 7046897701)) (node (lf 1630279) (lf 9371846814931498893376) (lf 1630279) (lf 1630279)) (node (lf 2072813) (lf 91268592222216) (lf 2072813) (lf 2072813)) (lf 3359103))) (node (node (node (lf 1140924423) (lf 138549405138974) (lf 1140924423) (lf 1140924423)) (node (lf 35737416605713) (lf 7379472335485979164702) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430150867) (lf 792718755963994124) (lf 14430150867) (lf 14430150867)) (node (lf 140204310421687) (lf 7674638246268285353998) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117108525670547) (lf 1008911876090257472) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 7084369473998944649260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 828753601303609382) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 8560226090190170095654) (lf 3227913) (lf 3227913))) (node (node (lf 12953313437) (lf 963857187447488528) (lf 12953313437) (lf 12953313437)) (node (lf 4362592311) (lf 1144052855495180334) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 1130538759688732742) (lf 1892455) (lf 1892455)) (lf 3457353)) (node (node (lf 15772000427) (lf 139654889193488) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 9150548940839411433544) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144045712696983726) (lf 9076626821371245559816) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 100066497314832)))) (node (node (node (node (lf 1138823) (lf 734173611149213724) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 7084333436405832597532) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249731208) (lf 1135030265761759318) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577880275) (lf 7305649320498383061004) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246853) (lf 810743601377476654) (lf 10537246853) (lf 10537246853)) (node (lf 29140480991253) (lf 9371756724247253647390) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098995421161226388) (lf 1130504671069667342) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872496543863466164280) (lf 101165136543766) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429905047) (lf 1008922871206674499) (lf 14429905047) (lf 14429905047)) (node (lf 16711622837) (lf 8265105209906579554348) (lf 16711622837) (lf 16711622837)) (node (lf 15101321431) (lf 1130504673351368752) (lf 15101321431) (lf 15101321431)) (node (lf 3490079) (lf 127555697705016) (lf 3490079) (lf 3490079))) (node (node (lf 1026919682631049378) (lf 1008901980485435408) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 9371810785588483047582) (lf 9371954894725486215220) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16712016103) (lf 1130537662458789992) (lf 16712016103) (lf 16712016103)) (lf 3539291))) (node (node (node (lf 4630814725) (lf 1008895937198424092) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810471) (lf 8264961085922410414108) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472298791108) (lf 738675560167014408) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 139104933028021) (lf 8560117989505461846028) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 783713206178758790) (lf 819754092724666420) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 9150539910550412492830) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108003719927611542) (lf 1130494776001740822) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1139548161054703836) (lf 9076590807967389319204) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 101165137297544) (lf 138553498271811) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564843) (lf 7084369475098456277038) (lf 1564843) (lf 1564843)) (node (lf 1876163) (lf 1130512370469748792) (lf 1876163) (lf 1876163)) (node (lf 3522863) (lf 130857453863016) (lf 3522863) (lf 3522863))) (node (node (lf 2617548809) (lf 1116992771199516688) (lf 2617548809) (lf 2617548809)) (node (lf 1728707) (lf 1135024766056054838) (lf 1728707) (lf 1728707)) (node (lf 1639370194860933164) (lf 82472499068936) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3260781))) (node (node (node (lf 9597689991) (lf 819744752982736926) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715651726) (lf 9371900838335818137628) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879407022094) (lf 1062934733338279944) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 66528440148023) (lf 7305649321597894688782) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1543675923) (lf 954863182198366262) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 7895990184446622285868) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056415) (lf 891802894427799588) (lf 2056415) (lf 2056415)) (node (lf 8120967233) (lf 8560081975002093977638) (lf 8120967233) (lf 8120967233))) (node (node (lf 12684861581) (lf 963856087935844368) (lf 12684861581) (lf 12684861581)) (node (lf 4094009373) (lf 9150539919346505515054) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 1071964473856475204) (lf 7315693605) (lf 7315693605)) (lf 3408193)) (node (node (lf 7046832137) (lf 1117009263874179088) (lf 7046832137) (lf 7046832137)) (node (lf 118210990497927) (lf 1135023667215499328) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127590573) (lf 6789194527430081380360) (lf 139104127590573) (lf 139104127590573)) (lf 3473791))) (node (node (node (lf 13490004101) (lf 1144021518340046878) (lf 13490004101) (lf 13490004101)) (node (lf 11879702701) (lf 1135001674700914718) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 1130512367516958732) (lf 14430134419) (lf 14430134419)) (node (lf 9372063017957968363734) (lf 7674674275065304383502) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14295474325) (lf 138551350550592) (lf 14295474325) (lf 14295474325)) (node (lf 66524279136309) (lf 9371765739143089799212) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353237) (lf 891803996086911014) (lf 16980353237) (lf 16980353237)) (node (lf 3408145) (lf 8560118009296671146032) (lf 3408145) (lf 3408145))) (node (node (lf 1581213) (lf 1144001175226662928) (lf 1581213) (lf 1581213)) (node (lf 4228309039) (lf 8265006135112823734324) (lf 4228309039) (lf 4228309039)) (node (lf 16040927463) (lf 1071971070926241872) (lf 16040927463) (lf 16040927463)) (lf 3440975)) (node (node (lf 8633859947400709554314) (lf 7895918118056491204636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 1135030264822235208) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927441) (lf 114358336749576) (lf 16040927441) (lf 16040927441)) (lf 109964249595920)))) (node (node (node (node (lf 1204363) (lf 774704902311346204) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 9150368772665060474908) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 1144052858179534934) (lf 15772246155) (lf 15772246155)) (node (lf 2007157) (lf 6494001588452941152268) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 864786796906020910) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 7822284265248361283614) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 16845488142) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641238713) (lf 6789149506826970382372) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 100615985488007) (lf 138552693776468) (lf 100615985488007) (lf 100615985488007)) (node (lf 499755) (lf 9150593961442522431532) (lf 499755) (lf 499755)) (node (lf 14967038111) (lf 11812429872) (lf 14967038111) (lf 14967038111)) (node (lf 3424553) (lf 127556503011396) (lf 3424553) (lf 3424553))) (node (node (lf 1368103) (lf 819754091852234768) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 7379562420672666271798) (lf 12953575601) (lf 12953575601)) (node (lf 15638241481) (lf 6124949611188743929864) (lf 15638241481) (lf 15638241481)) (lf 3473761))) (node (node (node (lf 10000375941) (lf 138549405122588) (lf 10000375941) (lf 10000375941)) (node (lf 91277957880799342247591950) (lf 7822284264148849655836) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062970471896088716) (lf 1130500272620437512) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104664461525) (lf 108861046964236) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175854089) (lf 954862082686738484) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857885867424645268) (lf 9150548917749667250206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 936833944711200790) (lf 761939) (lf 761939)) (node (lf 9335178535360133824700) (lf 8707691955289546227748) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286299) (lf 138555109433464) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 9371765740242601426990) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 1044936279022436408) (lf 1892547) (lf 1892547)) (lf 3424565)) (node (node (lf 7046832167) (lf 954868679756480528) (lf 7046832167) (lf 7046832167)) (node (lf 97926681115941660810297348) (lf 9371954895824997842998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941739) (lf 7305649318299359805448) (lf 1941739) (lf 1941739)) (lf 3277173))) (node (node (node (lf 10134610055) (lf 878307491057238046) (lf 10134610055) (lf 10134610055)) (node (lf 3288719405) (lf 9371909845535072895004) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 1098963530357309448) (lf 5436416017) (lf 5436416017)) (node (lf 136905775538359) (lf 6789149494732342476814) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7748434236364146507923) (lf 138550680248374) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 9371729710346070769708) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728667) (lf 1130531060825522212) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 7674674288259443916838) (lf 3326211) (lf 3326211))) (node (node (lf 10551816850382935736334) (lf 1144000075715018768) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980123837) (lf 9150548926545760272430) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 16845946950) (lf 15638241477) (lf 15638241477)) (lf 3522881)) (node (node (lf 10920940896786848202760) (lf 1117010363385823248) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 8486466154191170060422) (lf 9371909865326282195008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735087) (lf 8560081958509419560968) (lf 8523735087) (lf 8523735087)) (lf 85766403489808))) (node (node (node (lf 5033271307) (lf 810742495423397932) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 7379481342685233922078) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1062934733606715404) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372063017957162926262) (lf 108861181181966) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99516339626117) (lf 954873085252239432) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 8265006130714777223212) (lf 4362543157) (lf 4362543157)) (node (lf 16980353181) (lf 1130517866820010022) (lf 16980353181) (lf 16980353181)) (node (lf 3522833) (lf 9076626843361478115376) (lf 3522833) (lf 3522833))) (node (node (lf 303139) (lf 864785690750451728) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 8265042163909842763828) (lf 8523341871) (lf 8523341871)) (node (lf 16577847527) (lf 16846225512) (lf 16577847527) (lf 16577847527)) (lf 3391829)) (node (node (lf 26941055082509) (lf 6420241642551826022428) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 1144052857240010824) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709681) (lf 130851011411976) (lf 15906709681) (lf 15906709681)) (lf 117660831105040)))) (node (node (node (node (lf 1597587) (lf 810737553593761820) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 7379508363183486566428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13624713357) (lf 1144052860461236344) (lf 13624713357) (lf 13624713357)) (node (lf 112434528969722038816768052) (lf 7674638245168773726220) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3154370575) (lf 954870335063883822) (lf 3154370575) (lf 3154370575)) (node (lf 93091568025196665124454420) (lf 1135012669817356318) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104422856248573974) (lf 1130534357884059662) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1121531563521933496) (lf 9002758795676143108132) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1237141) (lf 1117010363385823299) (lf 1237141) (lf 1237141)) (node (lf 417835) (lf 9372062976718496792620) (lf 417835) (lf 417835)) (node (lf 15101321425) (lf 1062946279485440048) (lf 15101321425) (lf 15101321425)) (node (lf 3391789) (lf 127556637229126) (lf 3391789) (lf 3391789))) (node (node (lf 127005875364007) (lf 1008905279020367888) (lf 127005875364007) (lf 127005875364007)) (node (lf 869299194305118384) (lf 9371810780636921724982) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449976939) (lf 8559919828922833928200) (lf 7449976939) (lf 7449976939)) (lf 3162467))) (node (node (node (lf 13221666949) (lf 774708756708950046) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221927) (lf 1135012669683138588) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449747471) (lf 1130511267736879112) (lf 7449747471) (lf 7449747471)) (node (lf 9298276040563618513076) (lf 6493929531958414721038) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 44531361882121) (lf 1008913530995081268) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508519) (lf 1135030262003662878) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608356753915930) (lf 747687708499165220) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148555360443678942) (lf 8560181053094384680996) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1286173) (lf 1144050657881211000) (lf 1286173) (lf 1286173)) (node (lf 2056347) (lf 8265006131814288850990) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 891820488761327684) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 3825606693) (lf 138551350525968) (lf 3825606693) (lf 3825606693)) (node (lf 125907571875973) (lf 7896107289032050409536) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726061) (lf 9002749773083725561864) (lf 15906726061) (lf 15906726061)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 963877533244899358) (lf 13355901063) (lf 13355901063)) (node (lf 3288719377) (lf 1135043456009175068) (lf 3288719377) (lf 3288719377)) (node (lf 1712329) (lf 639588121155059724) (lf 1712329) (lf 1712329)) (node (lf 136905775440087) (lf 8707610878401625505806) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 46732801187861) (lf 900827140743299136) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 8264952087519248678956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1130534359360454692) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 9076626837863919976486) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572064459407374) (lf 819741997224149008) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12684992669) (lf 1135030263077404718) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 1130533262130511942) (lf 15906676901) (lf 15906676901)) (lf 3227973)) (node (node (lf 3154468875) (lf 138553498271760) (lf 3154468875) (lf 3154468875)) (node (lf 57729259987013) (lf 1135043458425094208) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 101164197019656) (lf 16040911023) (lf 16040911023)) (lf 95668450738192))) (node (node (node (lf 1155085) (lf 954857684640227372) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 1135002774212558878) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 747682759824424974) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528440393833) (lf 134149948997646) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237015) (lf 1117002666804314179) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 8265042159511796252716) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523620447) (lf 1130531060959739942) (lf 8523620447) (lf 8523620447)) (node (lf 3440925) (lf 127555160834096) (lf 3440925) (lf 3440925))) (node (node (lf 1400995) (lf 1116987273641295888) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 8265096207105371308084) (lf 12953575583) (lf 12953575583)) (node (lf 16577781927) (lf 16846274670) (lf 16577781927) (lf 16577781927)) (lf 3408215)) (node (node (lf 90671650296583557193433100) (lf 7822194192156302082076) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035269) (lf 9371909876321398472788) (lf 128107132035269) (lf 128107132035269)) (node (lf 130857723297968) (lf 6493893502061884063756) (lf 130857723297968) (lf 130857723297968)) (lf 136350381572112))))) (node (node (node (node (node (lf 1204357) (lf 139648916504592) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 9371720694350722990108) (lf 95119232770189) (lf 95119232770189)) (node (lf 936859236700815496) (lf 9372062998708729348180) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986913395) (lf 6125057699778824273932) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537246859) (lf 138550008373292) (lf 10537246859) (lf 10537246859)) (node (lf 8929043885775664726162) (lf 8264952079822667284510) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364932) (lf 1130500273023090702) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131065) (lf 6789194535126662774806) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282224791) (lf 1144024269602144328) (lf 12282224791) (lf 12282224791)) (node (lf 16711622839) (lf 9150539918246993887276) (lf 16711622839) (lf 16711622839)) (node (lf 1040479) (lf 1130537658029604902) (lf 1040479) (lf 1040479)) (node (lf 3408159) (lf 108863999754296) (lf 3408159) (lf 3408159))) (node (node (lf 99517413499013) (lf 864786790262095888) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 9371909858729212428340) (lf 12819226783) (lf 12819226783)) (node (lf 7047258185) (lf 1071984265065775208) (lf 7047258185) (lf 7047258185)) (lf 3440987))) (node (node (node (lf 4630585349) (lf 900827138327379996) (lf 4630585349) (lf 4630585349)) (node (lf 26941189316623) (lf 9371756723147742019612) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906611397) (lf 698136016694919176) (lf 15906611397) (lf 15906611397)) (node (lf 139104664576181) (lf 7305739392490930634764) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95667109314694) (lf 138550142591022) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702859460757) (lf 9371846796239801221150) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951430) (lf 16845537300) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089211) (lf 8707655926492527198244) (lf 2089211) (lf 2089211))) (node (node (lf 1515669) (lf 1117015860944044099) (lf 1515669) (lf 1515669)) (node (lf 1548443) (lf 9150395804158429397038) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 1107982275759226928) (lf 1892581) (lf 1892581)) (node (lf 3440943) (lf 130855843250256) (lf 3440943) (lf 3440943))) (node (node (lf 8486322024707295297670) (lf 954863182198259728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 8265096208204882935862) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 78074452492296) (lf 16040943787) (lf 16040943787)) (lf 3309929))) (node (node (node (lf 2617319431) (lf 878297595452440606) (lf 2617319431) (lf 2617319431)) (node (lf 7010555477762724118670) (lf 9371846795140289593372) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879407054918) (lf 16845438984) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2023543) (lf 6125057700878335901710) (lf 2023543) (lf 2023543))) (node (node (lf 10035389090457605750796) (lf 1144013269854871604) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93696104730989123407855638) (lf 6641611587432091074604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 1130504672546062372) (lf 1810587) (lf 1810587)) (node (lf 8523817057) (lf 6789194543922755797030) (lf 8523817057) (lf 8523817057))) (node (node (lf 10478164998020038606860) (lf 864776894657298448) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 1135017068937674798) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 16845930564) (lf 7315726437) (lf 7315726437)) (lf 3506491)) (node (node (lf 7046733833) (lf 1144024264971190288) (lf 7046733833) (lf 7046733833)) (node (lf 5839069255) (lf 7896161332227578953792) (lf 5839069255) (lf 5839069255)) (node (lf 16980484269) (lf 8560036922513145774088) (lf 16980484269) (lf 16980484269)) (lf 3383707))) (node (node (node (lf 4899086345) (lf 138549068849182) (lf 4899086345) (lf 4899086345)) (node (lf 4362477585) (lf 7822194193255813709854) (lf 4362477585) (lf 4362477585)) (node (lf 16309199059) (lf 828747552983023628) (lf 16309199059) (lf 16309199059)) (node (lf 140204310323415) (lf 96766553096206) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117110136283283) (lf 1116998268757762112) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 7896026213243641315372) (lf 1515577) (lf 1515577)) (node (lf 1843421) (lf 828753599156125734) (lf 1843421) (lf 1843421)) (node (lf 3195149) (lf 127554489745446) (lf 3195149) (lf 3195149))) (node (node (lf 15100797085) (lf 1008893184392282128) (lf 15100797085) (lf 15100797085)) (node (lf 4362592303) (lf 8264961099116549947444) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 13959913552) (lf 7449944167) (lf 7449944167)) (lf 3490121)) (node (node (lf 11745452171) (lf 6346391615862070296604) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 1135024767264014408) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960233) (lf 107761266884616) (lf 16040960233) (lf 16040960233)) (lf 105564055535632)))) (node (node (node (node (lf 1204359) (lf 711654507528044572) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 7822203199355556839452) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 9371954913417183887446) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 90169349013516) (lf 16577880243) (lf 16577880243))) (node (node (lf 11610988677) (lf 810743594935025710) (lf 11610988677) (lf 11610988677)) (node (lf 31339638464533) (lf 8264961087021922041886) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 1130512367651176462) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554793) (lf 114359276273686) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100615985488019) (lf 1117009263874179139) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711688377) (lf 9150548925446248644652) (lf 16711688377) (lf 16711688377)) (node (lf 17114603743) (lf 891809493645049904) (lf 17114603743) (lf 17114603743)) (node (lf 3522847) (lf 135252279214136) (lf 3522847) (lf 3522847))) (node (node (lf 1026915284114751620) (lf 1116988373152940048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 1135043457619787828) (lf 1581121) (lf 1581121)) (node (lf 15638257865) (lf 1099009161364930670) (lf 15638257865) (lf 15638257865)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 1008892084880957468) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 1135007172124917788) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280788394124) (lf 1130493675550572552) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 136905641205973) (lf 9002839847275296391180) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9346855575561) (lf 864790095440904244) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 1135023664933797918) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553853078) (lf 1130504671606538262) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1139548161054703804) (lf 7305739405685070168100) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1269787) (lf 138553499082848) (lf 1269787) (lf 1269787)) (node (lf 1564827) (lf 7896026214343152943150) (lf 1564827) (lf 1564827)) (node (lf 1876131) (lf 936849887965347896) (lf 1876131) (lf 1876131)) (node (lf 3244337) (lf 135255768875116) (lf 3244337) (lf 3244337))) (node (node (lf 7046750245) (lf 138550679355408) (lf 7046750245) (lf 7046750245)) (node (lf 1613893) (lf 9371909859828724056118) (lf 1613893) (lf 1613893)) (node (lf 1639370194860933164) (lf 6125057697579801018376) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3342701))) (node (node (node (lf 10134560903) (lf 819741998096760862) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715618958) (lf 8265105201110486532124) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879004368910) (lf 1130533257969762312) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 69826975031351) (lf 90169483231246) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013707411) (lf 1008906383028650038) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 8264925065921484406828) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826971) (lf 1130512369127571492) (lf 1826971) (lf 1826971)) (node (lf 211114286383168) (lf 8707655927592038826022) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 103914386137229) (lf 1008892084880637968) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 1135023666007539758) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 936857584546742342) (lf 7852564549) (lf 7852564549)) (lf 3440961)) (node (node (lf 7046897673) (lf 138552692867088) (lf 7046897673) (lf 7046897673)) (node (lf 1035945575462789314) (lf 9371900858127027437632) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16980484269) (lf 7305703361494888349704) (lf 16980484269) (lf 16980484269)) (lf 3506559))) (node (node (node (lf 109960357789828) (lf 783720904101576748) (lf 109960357789828) (lf 109960357789828)) (node (lf 12953460911) (lf 6641611579735509680158) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 936833944040112140) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363702) (lf 101164599672846) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12147925125) (lf 138551552901184) (lf 12147925125) (lf 12147925125)) (node (lf 4362543159) (lf 7379562415175108132908) (lf 4362543159) (lf 4362543159)) (node (lf 14832803997) (lf 891803993939427366) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 8707691961886615994416) (lf 3440913) (lf 3440913))) (node (node (lf 1843357) (lf 783720896249823248) (lf 1843357) (lf 1843357)) (node (lf 4228309023) (lf 9150449850652492824628) (lf 4228309023) (lf 4228309023)) (node (lf 16577798375) (lf 1130534362313244752) (lf 16577798375) (lf 16577798375)) (lf 3457359)) (node (node (lf 1417261) (lf 8264852999531353325596) (lf 1417261) (lf 1417261)) (node (lf 12101424440460528091144) (lf 9371954905720602493000) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040927409) (lf 8560226073697495678984) (lf 16040927409) (lf 16040927409)) (lf 116559171977232)))) (node (node (node (node (lf 1335435) (lf 783715955829489692) (lf 1335435) (lf 1335435)) (node (lf 6936768500368374268044) (lf 1135002774078341148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027415749) (lf 1135043460572577888) (lf 14027415749) (lf 14027415749)) (node (lf 66528306159669) (lf 7674593209172499939340) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 25840603766799) (lf 864786790463569966) (lf 25840603766799) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 7896071241543333707806) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104422856248672326) (lf 1044920335231418382) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905708437736) (lf 91270471270436) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 118208171532423) (lf 1144030862041055299) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 1135030262943186988) (lf 516147) (lf 516147)) (node (lf 17114587295) (lf 16845766704) (lf 17114587295) (lf 17114587295)) (node (lf 3457321) (lf 134153572876356) (lf 3457321) (lf 3457321))) (node (node (lf 3691372583) (lf 864790088797028368) (lf 3691372583) (lf 3691372583)) (node (lf 12953559225) (lf 8265006136212335362102) (lf 12953559225) (lf 12953559225)) (node (lf 136904835899593) (lf 6493884492663606050824) (lf 136904835899593) (lf 136904835899593)) (lf 3490145))) (node (node (node (lf 11074117765) (lf 138548934631452) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 7896071240443822080028) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472298741900) (lf 828747552714588168) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 139104664461493) (lf 114358605185036) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 44531361898505) (lf 963869282075697204) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 1135024764445442078) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 16845553686) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 9076626836764408348708) (lf 2089087) (lf 2089087))) (node (node (lf 1302683) (lf 138555109081155) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 7379562416274619760686) (lf 2056371) (lf 2056371)) (node (lf 1892515) (lf 1130531062167699512) (lf 1892515) (lf 1892515)) (lf 3522869)) (node (node (lf 3825524745) (lf 963875879145439248) (lf 3825524745) (lf 3825524745)) (node (lf 14295834821) (lf 1135043457754005558) (lf 14295834821) (lf 14295834821)) (node (lf 15906726061) (lf 90169080578056) (lf 15906726061) (lf 15906726061)) (lf 3309941))) (node (node (node (lf 11208351879) (lf 900827138461597726) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622125) (lf 9150593952646429409308) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223377) (lf 1130537656016338952) (lf 6510223377) (lf 6510223377)) (node (lf 140204444672231) (lf 7674593210272011567118) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1220629) (lf 138550679461942) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 6715425585324827770924) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056395) (lf 1062939682415673380) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 101166210285606) (lf 3350935) (lf 3350935))) (node (node (lf 10551960965571011592206) (lf 774706000279355408) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 1135024765519183918) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 1044943975603830854) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 10920940896786848186376) (lf 138552827101200) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1035945575395639430) (lf 9150593972437638709312) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17114718443) (lf 8707655911099364409352) (lf 17114718443) (lf 17114718443)) (lf 89620801110032))) (node (node (node (lf 9597722763) (lf 819749701120606252) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 7895990176750040891422) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879364) (lf 1071941932861472780) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9372058511608756486326) (lf 114358739402766) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117108525670533) (lf 963880284506996808) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023605) (lf 9150449846254446313516) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826911) (lf 11141341222) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 107763951239216) (lf 3162391) (lf 3162391))) (node (node (lf 319523) (lf 954857684640038928) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 9150485879449511854132) (lf 8523341855) (lf 8523341855)) (node (lf 16040911047) (lf 15838961772) (lf 16040911047) (lf 16040911047)) (lf 3424597)) (node (node (lf 59926672416805) (lf 6641602571436743295004) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 8265105231896812109908) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906513073) (lf 134149546344456) (lf 15906513073) (lf 15906513073)) (lf 123156241842192)))) (node (node (node (node (lf 7158066364012550996100) (lf 819744752848519196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 7896017197248293535772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906513093) (lf 108862054031430) (lf 15906513093) (lf 15906513093)) (node (lf 139104933028083) (lf 96766418878476) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 96217938911371) (lf 1008901984982138926) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593222676) (lf 9371810767442782191646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038389123694614) (lf 1130494775867523092) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905708339384) (lf 6789194542823244169252) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10134659209) (lf 138552827732054) (lf 10134659209) (lf 10134659209)) (node (lf 94905178124558540946620442) (lf 1144052855360962604) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709958095056) (lf 1130533260654116912) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457325) (lf 130855172161606) (lf 3457325) (lf 3457325))) (node (node (lf 819750800901554310) (lf 1116991671687872528) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 565315) (lf 8265042165009354391606) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 6051171642093026263048) (lf 7315742763) (lf 7315742763)) (lf 3228003))) (node (node (node (lf 13221798021) (lf 774706001822973982) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221903) (lf 9371810766343270563868) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449698375) (lf 891797947497889800) (lf 7449698375) (lf 7449698375)) (node (lf 9298276040563618382004) (lf 6789077437138304417806) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 44533509398541) (lf 1116991671687995444) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424767508503) (lf 9371954882630858309662) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 1130494776941264932) (lf 1827037) (lf 1827037)) (node (lf 1148555360443678910) (lf 8781541981979301953572) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 33537050976269) (lf 139654889496702) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150015983770) (lf 9150449847353957941294) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990851) (lf 891820486613844036) (lf 1990851) (lf 1990851)) (lf 3473719)) (node (node (lf 3288637449) (lf 1144019866924613648) (lf 3288637449) (lf 3288637449)) (node (lf 15369674949) (lf 8265042170506912530496) (lf 15369674949) (lf 15369674949)) (node (lf 16980484325) (lf 6494001586253917896712) (lf 16980484325) (lf 16980484325)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 1008895937332641822) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622097) (lf 9372062967922403770396) (lf 35737416622097) (lf 35737416622097)) (node (lf 1843409) (lf 738675560435449868) (lf 1843409) (lf 1843409)) (node (lf 136905775440055) (lf 9076545759876487626766) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10537312403) (lf 954868679756505152) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 9150395803058917769260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 1130538757407031332) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 107763280150566) (lf 3547567) (lf 3547567))) (node (node (lf 14966579343) (lf 864777994168942608) (lf 14966579343) (lf 14966579343)) (node (lf 16980091053) (lf 9371954891426951331886) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 1130534361642156102) (lf 16443547845) (lf 16443547845)) (lf 3293509)) (node (node (lf 7181033515) (lf 1144037459110920208) (lf 7181033515) (lf 7181033515)) (node (lf 40136939708425) (lf 9372062987713613070400) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718383) (lf 8560117987306438590472) (lf 17114718383) (lf 17114718383)) (lf 107214061027344))) (node (node (node (lf 24740957921293) (lf 1008900885470511148) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170899) (lf 9371729702649489375262) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 747675611723776014) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147497) (lf 135249460641806) (lf 8121147497) (lf 8121147497))) (node (node (lf 47832447049751) (lf 1117002671837872200) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 1135017068803457068) (lf 12416639157) (lf 12416639157)) (node (lf 6510338079) (lf 1062940781927301158) (lf 6510338079) (lf 6510338079)) (node (lf 3473693) (lf 129754184122416) (lf 3473693) (lf 3473693))) (node (node (lf 1466531) (lf 138550008184848) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 9150539922645040398388) (lf 17114341567) (lf 17114341567)) (node (lf 15503777959) (lf 16375832692) (lf 15503777959) (lf 15503777959)) (lf 3424599)) (node (node (lf 90673421184014633310388236) (lf 7895981168451274506268) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455598217) (lf 9150593983432754987092) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071986469257216176) (lf 7674485122781442850828) (lf 1071986469257216176) (lf 1071986469257216176)) (lf 136347495456784))))))
set_option maxRecDepth 524288 in
private def p28238 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x55e09981568d771a8c35d470f8eae1c3a381c7570e051bd63ab86f48ecf1e643cb47498f321d9a000c74900011d8e3c787628ecb1ecc3b247178f661c5a378c7b30de11cd63de87348e2b1ef438a47438f861d0a36ac7c30da91d163e387448e731f1c39c46e78f821b9a13dc7bf04f514963d085248f0b1e7c29244bd8f1a12f23c1c78709791d1e3c484bc8e8b1e0c25e47438f0a12f218fc747063d1cc63a2831e8dab1d0c18f427b8e6209ea000c6d5000140c62bb83ce856b0ea415a4feb82f23faa7f1c6a91fc53f3e09b8fce8d671a943594fc78a123f1a7d6c05b1f59090602b824081ab04e406a46138d52184a0f6c17d03d91af635386bc8d831a9c36041a382f6068a0d0c17b0341054609a8150832705e40c9419182f206420c6c1790319063e0bc818e833f05ec0cf45a98d5616a2358c6a50d611abe35286ae8d5b1a9435643d587520f52143c17f050d062e0bc818a82c304dc0b042d980b60b62801c05b20051d7e02b875e9f970e147e546c38d4e1b0a7bfc05f1efd1ad627886b4a05f182433b502d80a205ec11d81a284430adc80b421b84360c94110502787ee3e6a3c5c4bd063e409c3c5502b802a024a814c5771f353d361c08f4c8e031c0418f90278f321d1a812c05120110b2e165833e9f1b144c7d742d982f60b647c6502382f60b442be81a0a01305ec80447758f861dd2810c15302e53dc67ab8390876b0e7c1da41a780b605ec16c81a6859f05ec1678f70a03f01647c150098afa4022251c05f1f01128625184a0a03b13ac24547a98f821ea280dc54f08ea18723a0c7c70e820c7a80cc6090cd9405e0bd8f7089231984170448d891a130424850158cc212b21e1c3a70785404e2a181e90bb20932808c02f00dd403e200900a8def1efc37b45af8b3a16ba3afc23b1f4d10a6214841d09b5128625084da85af19442a142d385a60b5c19f41a582f60692369c6d30ebd4036371806887eb15c41fa900b8aaa166a3adc75b00d1402616881a4a00f1bec38347b983d20cfa3adc7b90eb540160a780faa00715cc7d65001899610b2257c5390bc912b625684c9095d3e3e02f8f8e9fff119425543c98c12157c2a140ab874e02aa171c56b092a0f22170c2e106560b8a7fec5530d2a166a1e9c63b050218fa1e7c3a9079d0ad602c83d285630ad419182b09ee3017c7b84ffb821214542554ff981da13bc2454ff786860d145704ff5898a12fc1c286c09fe7196c7d5464582f200dc0c5463f8c8a14ac31f4ff188b6139c21b471f8f661c7a7f7c61b17993fb60ed82369fd7158c0c94fe980ee024a344c38105b519d67928f290d123c22338c6710a6619d20d3c57d034d3f061bd8fc09fcf029c0f18077043d1cf63de873c9fcb19bc33682d909513f8e23386129fc301dc0524fdf82fa078c00f47b58022150a3d8c7b10f693f7619384da9fb7268430d89ce8f731f04371472f8f721cba3b0c7610f7e1b827d2c00f1f493f660f082468eef1ef43bb4fd78a861aa430684da87670e7c1d94fd58f7e1d827e9c4c709b210ba7e8c6390d613f3e084851502c11b0e28b838b0d853f3627583b7085d3f2e35385130cd61b027e4c6bf05a2093a7e3c13306e602740ad4fc58b3211743024fc38c6a18942a14fc183c209ac1264fbf8d4e0dfc3614fbd89363eee36c87088d6713c43594fb98d4a1ac435986090ab2150a7dbc26f0bf93ed60bc80310ac20a940c843d780ba0f5a7d9c6a70ca21b0426486129f631f143c843d7875212942bd83d69f5f0e243624fad82f60b3c0d24fab870a1afa241c47f0906136a7d4c51902e53e9e0bd85730345090603c824101453e9600a80a49f470a1419f4fa184fa0b727cfce7f1cf21a0c73746c58d4e1b127cec3a702f200fc00f4c9d88ca136a3dbc3f50e251b4e36987b69937327464d84da8e2715c47cd46d78dae1c4a03dc13b00f50f461d483d09f370ea41e94f8f87523e3a7ccc26f1f170dec1ce47059f161c127cbc4491f2b1b6c3854f938d4e1b0a7c8c6a7034e15e42be86c49f1f15fc1e94f8d8afa06923b4c7691f171f1c3c840f781ee039400f4f8981c603c400f4f8783c209327c2c4eb09113e0e1d483d69f030ea42bf83d69eff05ec2bf81a68ebb1d74374c7b90dd13df63e387688f571ee43d54f7b8c1218ea7bcc5c50b922c5a39bc4e7085d1b7e36f87369eef13a41ad8f758d4a1aca7b9c7c10eb53dc62bf81a48eff1e443bdc7c70ef51dbe37d87928db71b6c3b7471d8f861c7236cc6d90efd3dbe27884349edb0d447af4f6b8e6a1ef437e46bf8d4e1afa7b4c137027602927b3c1e104913d96293866e9ec715d43374f6182fa05fc19f4f5f83c208727aec32504911ad6352835f0b9e1ad27adc04d00de0014052479d86ca1e727acc6db0de2031a7abc74d0df71f0c37d46f38ea6031c36ec6dd0de53d561a28afe9ea71d34399c7c30e653d461d583ad09b53d3e231847a9e9b09f47a44f4b868e29127a4c1e106ae0cfa3cec277058d02ae2af83c2815302a400680aa8eab1b7c3aa472d8dbe1cb2368c6d10f3a14927a3c2370f9b1f34394c7b30e511c8e3e387229e8b11942454f438e963d063e387048e1b1e6438647c58f8e1f1279fc35704313cf636e87009e7704c403f81471e73031c37d87c30dd93cde09884e1068e051279ac41108593cce2d4833909b5) (q (ReplayFast.packedGroup 6 0x444e0df8cd28ebb02ec1ef875c87e70fcc0e68d5687e7136426385771f360fcc21a4d679aa60f8c6b3511199fe17b4887c4d9098e10ca633c33509aa317c6398c670aae15cc8048543220e184a664ccc9007e00cc6164cc9987600c46644cff86720cbc67f91099ed2093267fd11119fe44246168cbd039a068c2b98cd2a21333fc8888cbd037e07040d18573189133fe26384d918ca326e019843498eb02b464d4c65864e0ce410e910b18ca33fc1938339043a136409c832f098e04ec21a83a7003e05ec1248d1d1a064424889910f18e9444e0fa81f919ad340e889822b044e340a889c4d9099e131c26a8c7d0452326a68ec13b026e02b2632ccff064e0ce410e84d902720cbc263813b026e34746328d21198207ec21a83a7003e05ec1248ce1221208bc0568c8299ff136409c84c7027633fc8888cc1086610d41d3801f02f633840d785ed1a31444626c8139098e04ec7ce8434a21f318462d8c5f044e07dc884510b827204ec8884cff99fe442c0fc813b027207dc62f8f9d221d44460c781790a5a007a885d10b221f131c26c8434997b32f40d481bf186132f665e81b31859443688681c1036a32f2886ccd3035233ea885c3270672087488584d9098e10cc88681c1035217b467d510d827604e47ce8cbd1ed204ec09c83a7003e3e74197811718f2089c8844cffa21604e409d8cff221a007c0bc910ea21b0c9c19c821d221633fc886910f8352335a886c52d031d442e26c8139098e04ec0bd801f074e10d2884c139027621c4437801e830b13b41ad8184a20f0a940c651058b6a17042a1455b8ab6156424351038a2a198408c84aaa2030d8427a90e31eea43fe30f90f88e9f1cf43a750fd8d5616962d284da822f05f40bd82468223044408b801ea1f713f4351813109c21d0a87cc5bf0b66150a87bc6270c6e150a87ac4f909fa2f52879c5330a4e1902878c40d080e15c47c150ef8b8a10d2876c4e121c91bd637a879aa1d7098c03380caa1d3157c24283c321cf02340a8420389a2132c25541ff84060c540ff50e5869a01fc0a350e386c21ac2856c4f52159438607582b0a1bf0e24127c6590a261b02125c24f065a092a86ec5c50859436e2ef90d6a18b19ac86250d981da122286bc3891f2543562ea823682bb09dc04c815ca1a713a47ba4f478baa3d1c35d50d18d8e2fd2867c57d0341433623680d4a1970d547ba50c9898212aa863c057033d431608682dea187144c7df50c18692060c17c829ea17f15740c7472d846e1cb422550bd83e20a5a85dc62d055942e68598236a16f15740c650b58cb61b02859c70d0e5542c60cb8230a15f0c7414c50ad86c23dd2855c5df1fe542a631686b0a14f199433490a58b86428e2db8542a1370d7c84d4779899610ca36fc29b0dbe1de2850c4d10865427e079848a82bb0dbc28280ff0c9a0574163909d8e7a1c2284dc4e9210942662bc81a0a12f177c1c4824900ae093284ac1ad1d99424e3818778a123085c2ae8190a11f03ac157508d88ca12a2845c1970589422602b801ea10f1ca439f50858b8e3dd2841c57b079d42061998218a0ff0cb410c507d84ee1d020a4c0dd02911cb63968770a0f715840c650798076062a83bc0fd0c8e0b7a83ac6db089141ce02e83d0a0e31bc4385506f8062063a067c0cf050d1cc611b87290e6141b61c585170d810ed623a83b4848b015c122506b806e063a830c56320c1417601d905c8c17182c1435005806a4012834c1a31e9a0692833c03b0ac20aa40c850658efa125a831c2a50321418601f83c2890b00f4242505f8206124c7c1505d8aae416e1518190a0b303cc1575057882216a282ac27d05bd414e2bf81a28ec31d8403447838eee1e0a828c5610321413e13e838105bd413625f84aaa0970d5c7af5049820a0352823c557031d40fe0d281a303223d340c74e4f8ac606423d9c563031d1e76018818a886f014c38944318862130c21b4245848a1e723ccce4f1d8210ec3cc903f0f6541161bc839ca08309f415547b3a0821eca821c57d03453e0633f858a8f6704ac3d947c7850a3f8a3d9c7c720861eca75ec1e90a851f1e75e80511d8208f47c087c6a0873af40288f808ebb152c038802903f202043ae83b29d7b393c75e904188763b0275ec7991d7a40fe1fd8ebaa07b144428f503b870a0cfa81cc4e90d5940de2a3858aa06b15dc7c150338e8a1be22a7c4e708590ed62a783b49fcb0c841724fd18ade1a4c2cd4f918992147a799c56f0d1e40623cfc79f1d663a540da8e9e8f33393c7608f330f323e427e4c48909a210ba799cec11e663e4621d8eba9e77014411e4f3380a60f5475ec12b1d793afe028806e9d7b3ac476181b91d2d121624280aa9d5f014c1e8479980a61e62750c51702c1333e287851e8f8f10ec21e8ebe8f87104c03d47c19996333c26d47bf817202cc70447b38f663aba3dec6a10c121a7a3d9cea103963af23d0c4c909151e7e3cf8ea503623a623cfc1b903963a4a11ec23d0f3b15e40d143d58afe0f523ccc57107a91e5e2be8fe48f1f0e147e4478d869a3cea3c4c17b1f211e1e3558f3287930e9c1e442e387420b8a0c2c6a51fa10516098814482ab04cc0aa415b8266056a0bac1750309051e0988146829304c40a44141826205020a1c13102850ec61cf83b08eaf0ba43ce415d826605720acc13302b1) (ReplayFast.packedGroup 6 0x1b8c69781cf1ad51b9669c81cf1b0d1b8e21e8c97039e3222369cc43184e10f462845238da6406a290c5210a451b8669a81c7198901a60e780688a4734d40dd8ce48a43073c0db8cfa884b07140e78c2c80d331240e18cd28093157410a818e807b00f40958d3100d20fec2128d5300a2148468a8023037a012466845219e761d7c6bd84451925109667b81b1035634542908cd080d304ac0348d311d7e01bc026805319ee06ac21285210bde332c63c844519b5109668a81b119ed01a6001802f0bea008a01ec12b007a35cc6988031038a334201ecd73025600f4034842519c206e46854425839606d46724069827204ec0bd805100d2007c01183a9084a1014037403d8a4233440e2803c809308540244521806211c2239c5c9012511c610790be87e71584831423f902e01fc437423b847e02a2056c23b01590ec6151848a859f142c0ad40ad827604dc02b80ac84f709a44dc89db0d92277a134c269137e1b344f142698d961b1c4dd4229849202a2110c4cf065e3e4a041c083026a04dc22f8172827f017c829412f8e9a0e42023c05f0afe0b3c0234103820604bc05780b3188504be61180b718dd040e6138c5b017a3242080c13702e5020e09a84cf098e04dc28f81728103020467081cd19f502060d981bb1a3101d6184839c80e7072467240718cb2129a012c09b14ed008e01280231a2a072c01ec12b1a610096011803d00d2009201ec0711a2a05e40bd910c804b00f46398024807b01c40118d15007a01cc7b48339065e09340388d871a3a414c64b84451aad01ce6c38d49067204e419784c709aa04ec67d8249045244340d8855d0062064469a801f1f6a0a8c6c5848f195211d444e407187e6009601284d9098e008c0bd8069085d0126018910a808f40243ae4045860e043433082de804b3da40238d15007a012468a8045065e0ce41238025064e011c10b802300e214dc43781f51996409c7e9407180463f4c034c13902760e9c019801e808b011c68a8c610352317a012c0251ed201147b484d900d2011c01280231a2a00f4263842f065e0ce412380bf027204ec019801f00921f72034c4d9098e0e9c21740499a06179c886404789b204e4263813b1991011621d8c5a804b31bc68a802501623da464840259ed233cc63780231a2a0ce409c8327065e04ec1238c91044e1f7c3ee801f0062085c76081f512dd008e19c832f027604dc63380750046353c0228d6d004a09240568445192100966338023188601d46a780251a2a30ec6148081009204e409d81bf03923b046978f9d200640246a18cb51ae20f7c3744025827204ec0128f9d18d1008e0118075187e011421c8c50808b345401e8c2918ce179c040402398ce01d46b38d1518ce00f461480750102008c63585e7087231da011cd15037e01d402380451a2a319c61d8c2900ea0204034813b02723e7469e8c1f004604bc0d981c919da34ac2b981a3034a400c82e8223056e32c40398ca080d3319c0228d15187630a4040803d039201a403884390876179c26c8339099e0cbc26384d5027604dc1248c7480e304ec09c8f9d004604bc2b981a3034a400c11182b70bce01c421c808319763084039407188723532034c049004606cc672900d0dce01c46448245087234e2022c0231a2a319c01e8c2900ea02042a881ef03ea01143718f7300d2011c2f3813b02723e74885803b020210e46958d3d1942441c1da8d60820335340418d39076a441c6c7404789b2133c26384d5008e1f02034c1c91a29011e21d8c4c808b34546338c2900ea02040348049008e01146768cb1200603360e48d2a80d334540118c67187601a2041ccdb1a72417465540819892136409c84c7027606fc6648cd280eb30a468a87b7189201d409d81391f3a444a03acd151852319c3db8d6b189230ec09d8139075232f40bd801f004215fc6a483e9037e334c01d8ca900ea32e41108045019a01a437086f720bd01d61678cc080e7011406680690dc61b843728f730dce1bdc39783b3076202040418103020209a4290852308e611c406e807500e604fc282836904f61e2a66bc61f0c251ede26c8c67098e1edc2174cbd98ce345426c8139098e04ec65e8cc99f3a10ba652c61f0d61319e6528c2907e6312468a84cf09aa06cc0e48c6719f634d42bf82cf0eb9329661483f318e60ce41978d5722123292660c1c91a69329661483f318e6361c09d8137088a02b464b4c698046009c6344c9b876a3292639c5e900790096012802318bd319e0d981c919f6402469a4c659a8a0f7c6a94c5587d63512626cf6918f130ee06080bb18dd30a668a81cd18891d861d383a908111d762558f828e23071c66046e98ec20b8a2a6c62b0d610fce2f9803d9a2a319426c84c7007a10d401f803319ae06fc626403d98ca13642638c9b07e633fc632875d18aa07e40108c67199230ec01e8c290a9a1c4437480711ed2309a038c07101620202633c4d9098e319a62acc6507e6443c26c84c718aa319e1d7843498ab332461d83fd038231222a6c54d030207e40ba81bd197a070414a8c370af231247fe8c548ebb13642638c9b18450fce1f98cff1ed20734639856d18e63194004800b064e0ce410e832f036606fc0e48c6118be319c0d185570a72404a1f9ccff18ca444488783f30eba07347b48c968ebb07343ae8d49007e))) (q (q (ReplayFast.packedGroup 6 0x5fc6b650e386ae438a75ec26d03c23af2877d0e721de05ca75ec3890bbe3af4213510b9a1a05cc1c39037013e3f3a884c4bf0ef1441e170813f202943be09b8383020e0b7c63790e98d56079419f50e786ae062431882ac9a1f142c68750e381d6354a86cc04d00dd354e0488d52a0a701f482950d38e561c347e350c78c8e41b2862c1971ca942fe31885930d4142e60c48631056142be0ad84551eb33d6438550a3a13e0f1c25d849ea13f11541e38448a11f019c844c4550ebd420603e8d529fbb1ce4391819705de3f727fcc4651ff1418e033858903ad08b618e822d0589417e1b9815aa0a70d640758d52a06f04e413f8f48814308c418e82c8813f028404f501b830e03bc15840f581ea439a7d7ce61218e3b1a7aec27d026a0d640758c31055615846a2818f1f5e00dc7ae5013812e0dcc65d500d8e3e1bfa7fec45d0b9217ea7f5c2fb05de2ec27eed08b063a08c268ec6731a3a3f3a7e9c1210811148e303867d0a453f461ab838504fa1a9c09a80eb18620cfc1558189040e0544277863b0a66199416e82df1f7b016c0d14f9d80ae068a7c6c63b055d3e1e2cc865b0d3d3da617783909ebb12fc0a84ebd9ece15f46a44ea189d6334a6ebc3b70861363e15887b309191e261b3836914f1069e0d3878900ae106a6c5c3b919d9361e19983250672350a04fc09f003d35fe14086128a47148c0154d7b855a0abc01d818e9aef18c43504d738502188c7d94d718cb23e326b6c27f003d358628b8d609ad718c434c4d6786ae3d247b082810a85358608e81609aaf3f1c1b990b89aa713cc0a84d4f80fa05426a6c5df0c0533163348cc49a930924697824c9a8b0e2435386690cca350e7b08ebd067d34f604c875e9a730da41b28a8e9a6b097c1328ace9a6300dc8234d2186ce34820eac19503a934be02b81a49a5716643014d2186ca2cc268ec0730a8600640534d1987123e1a68ac281067d344e1d383a90809343e04b815a82ab03fc0aa4d0b8a56149c3394d03996205ca67fc33f1ec207942a14cfb8136026453c4abb96b63f1c55d4cf79e860e42306c60d0a8533ce026841a99db103420280531f0533966eb8ecf19c301440cf4cdb863a08ca669c3b7085901e603c81ec99a30264284815a8d8b145c1c586c4999703e40a84cc99f5e178c2a14cc58cca150a660c467090d32f60f29056997714140ad4cb189e632c265cc35d0122087265ac5e120ad32c61ae8091024e0542655c74b072132a62ef826d0bf932861c1833e993707942d44c97813608da649c0ff0a0a0562648c35701f202440a84c8381e6123263bc3b7091931d62a18c6f18e7067416e4c718666087a2d1c5a3067d31be32a865f0a8531ae11b8c698e461d2a633c5990d3d3186075835902a1317e22e85fa98ab026c1184c5186ae09b40c48c4d83c20862624c5d90bba150a20bc4f1082d1d761bd875c9887159c81b4c3f870a431261dc46521b130de27890ee98630d6484746f786b61bda107c053041d0ed62b09106805700ac1da42e38aae0642025c04b05c5064e2ae81928f6700fc3d94c2d86aa434a614c4f521c50f5602f83d4984f00fc7f544178d4a107c20b8fdd1ee9308e85781fc9843195432f9104983f139c22f851e913b0d1413283908fbf13cc87447c189c643923dbc63309151ed613f86e88f63177c361478b9f7a05623afc15b20e203223aec26f1eba0e723adc4bf09921cbe319909e8e23041c1c182da8def18b435746e98492093403b90888dcf0d5c84082ac8dcb172410e46e38cb21a6a370c4ef21b1173e2e786b28da703b40a844278712177c35f42d78cae0b5a212c38b0a2e1b0c36085db05ad106e1c58ea085730d9412b81db07220c7c11ec2b90461064e01b8215032508a620d842709b5083e1fc90108207040c10781cd0376394a107ce690366396a081cda11b4606d46d440cd9c92394c0d68da2807b04e409d803c810704dc05481028103015c7f0407380261ed201ec179006e007a010cd77004200f4369808100e60124011805f007a1b4c03980490046020402b8083039a325c6ab84450876361c2f48d6a810700f4369808100e6012401180571a1e320c222843b1a4217a4689407380e61c4468c4073839a444a01ec5e7007a311404180731a42072469c4073807a083c0248c450106008c039805f019a015c2228228819b03346874229991207246414083845208f42a8820f0092008c0018191099e0cbc26a85e70d263f440418f9305fa19c41e684a8845308a411ec03d041e0124622802300b6048c0394229841e0124011803d06720cbc09b823d0ae215cc2b6822900c108f610780490046000c82385510322004c0bc833509aa08f41528613214501ce212807319c110960d981b71a1508f619a84d5041e01240118003208e1544009803d02f216dc2a1861320ce04b2024c0370091083e01e8c4519a206fc68a40219aee17d401040ad81fa04b2021c03f08e100866bb803d004231146b981bb19ed00866bb84250aba083c11e910708e200fc01d8021006e00f40568c450086324a30ec7b10c39010e0218d731a8a31c46bf8c55015e1d6c64d4425884a1b4e01e8c44884b35cc0e38cd0847b00f411e8069884a01a43704425986e1094624423d807a11c42fb8521000608f405686d28a4314846248c31037230da369c6d30dca) (ReplayFast.packedGroup 6 0x1e689480788f6b0d6c31686f70b7e35ea26cc07d028104061ad85ce80f301e41b5892b125e040409a835901d6136458b834504ca4204121830d0f6a09f461882ab0c62188c0c08c6916ba0e0463a86ab0a62350a634c1db1de21c6c0fe47b5976601e408084d9162e0dac177912b11391e1e13e8f4d07021aac63a44d9a1c60402153c315072104067a487b514b2040458b807f18d20d1c65a82450dfe1bc41c0827d061a24bc4958d8f054e18c43118c4918ea1aac0f4833f09aa131c26784d9004216ac3c34d8f962e0c343508599222a2fb265ac7b51e92040458b826518d20c3452c834700f20dac3518d8f0dfe1bc438f8cb5064a0e0413e8a59162e01fc186892f12563d743188623189231d47f5c5b520ad3d7658b830d056206043d981ff0b561a842cc904717da00dc8758451086132d61c0827d00fe24bc4958cb5055e0aac0ec86310c4606046248c7503fe1aac2d5914709b216a26c7cb17061a363a7a4c10118d201e45d98a5906d63d2452c8b1704ca0d1c12286fb0e9a0bbc8934f49962e0c34177889d0e9a1bec6c7c7c1180218cc6c747b594b2040458b807f04ca31a4186834700f20dac5ae81db0f6a09f477886f90e3634743e081fd1eba3002778cf410e46343c55e8711032a175411947b580f231a40808b1704ca0c343da4d678c6603cc1584cb580fe04c465a81fd03020aac15882750c661d0460086f90f8132d6098871b0e421d0479e82750f820abc3198c008f6b2ecc890827305de3b1c86790991dea1ae4778410198d20c34497892b06ae359c1338cb504da31a418680790b922ecc0f08357125e24ac35b82191ebe061c17781011a1a442c0b98c0d070e193c7a48ef505021ed46b8c5750ced32d61ab8c69061a24bc4958cb51acf09f48774d4f8c8e174435d4cb596ba097c52c807906d632d45d983471a9d32d65d98b5d04be29641a3807906d63da46348a5900f20d1c3a686fb0ea21c5c5d98b5d04be0c342e48d67028e138c600863318ee32d40338bec9acf1d4438b874b0e462ecc5ae825f06d601f489082ef18e206040e880af04721ae47ee4c7186ae31c41554d6180c604b265ac2b10302448417781d098d301e4121c6c9182d01e603c91310485178625f90da848731a403c830d18360e242f0827d0486196c16f810702e5178660d8c6900f22ecc1b285e106b203ac65a8b1704ca42042ef87b1084e35c486b8abd0c8e303427b875b19a2026407f8c010e161c2423186f10db61b6424f80c70186428c1e2845100c62fb4664c599081532d660d8ebd18d117865d9836518d2306c03c8a59068e178458b8265196a1c1c66887b1157932d658b807f125e24ac18686fb0e3a34743e090e518021374319875b091a122c158856308ce06040ff81fd0b56076465a82d7199117866348c1b125e24ac03c8feb02e60e2481b830d0bc218c485c901b1ac117861c481370d86178c2f08d6698d301e41868c6904fa44c48a6514f8cb63fd4358514d98362d741c28c3f0cb6097c1b38c0d05be0b740838195157a025c809870b0e5208e489ec5d11fe531a603c8c69227a452e3168c28a27b44f463451498e9644fe177889ca27b2d7412f8163157a025c5d98d2105de44f2634cc6900f244c6316910f86b63f4627886b09a8b171c37b4c699a4201e460d8bb31a8a2d7412f8c1b05de31a27aec633221d35165d98d2116ba097c52c83471a8a353e12286fb0e9a3da26a2c30d217224bc4958173084b1b0c2eb8424848b035c079814509c6300203ccfeb048a04d41ac80eb226209f417f8c310556158403c8f4d048613d48358150848709f409a83591fd60e0419f8f4d01d60bfc1558c310ac2306c4978d4505ba090c7ae4079a26209f412282ff01d60d64155807909ea054402490ac80f30bfc13e80eb06b204d47f58c1b16ba0e147e8825f067e2c5c0ec834500f22af467d8fc71aae1c1c2e8871d1f26451c25f8d4ea2630914898913ea28f0aac19f818103b207f28a2c0991eb144c61ac8c9718362ecc75e9130a2571d2c7a08163225544fe1228359192e44fa8a1d119113945062e390aca27f305c6908bb305e22d7412f8163157a025c89ecb5d2242448c3a58391062a434e8698230a277058c55e51399ea23ee289bd00719a1358604f8d60a26b0e242f182490afa1b1268ec0d701e605140a084e300fe2c120d3c38b0a2e42640d386c4848b347417f8244a2473d047e34feb8d4e1a9460d4245a252091203cc385026e041c361833f0836175c03c42459a3a306c0b9827d020e1c443618245083534767f58d1d224644a489851338f6205ca898c3651836305c58b87b105e244be44e91191579448e1ab8ebd224544b61338390a257334455e4d1d84ce34747f5d129176534767f58d211a3a31a48948c1a98d305cc36185d118d244a61ad8c96a24f0e4444e83471401325e2e286b298d32c5c64b8c69113934761ab912302e61a9c1ab8d21026e0e2c361906d1ec2175c2ed8647224e171c35786270c6e3472893ca5916ba0d1c04d83911fba1d2a892c5c90431325e5ae8b1703b6325a891c5cf183544860cb8b5ca23f3d0488ec36919a1446e08583cd0959422657e8a6b00ce026484451198e96445e7a08cd08f6b0cac19987b4a22b115487551138982134421a511183fa443e0c082b0a21b048420d81729adb)) (q (ReplayFast.packedGroup 6 0xd6c2d1872318a93d76184806881eb13cc1ac80f49e8f306c121c24317b139ae59e8af515322e5c0ed809706e6065c8694e3b80d20c246d141198706046269ac63309de38ea65ace5d20d60aaa034c069196a01e469a4e5f870a42d272ec2ab0ac20aba69accb517b101a60348359192d328613e8ca0863f0c7c6874c7f9a6a31fc59e4e558d0239ba71dc0f91e890c7e386831e9af70ab42ae8d7a9b5f141c7a34d1d8f9e1aea67dce6b03f6392265ac16d00d131fe12f825915e90806806820080d344a452c8f5d00d12aee0ed81fc94d700e47f4449b8a2a0582034c06917b108f632d82de81df14047be877b089612ec24d4069869e01a465a837f0106094c0b480a919f603bc5ae8daf03b608f468e827d1e822ecc8778aba81df33ec0988069020203bc13a827d16ba2ecc877836d032e31fc6fd8a6b069a076c3a08d1c94d729ac28490889bf716643504cb5869e2d740b48cb49a3b01fc1a681010df21c6c68e9110996b01a46fd8daf04b2076c11e82751836076c1a681310d461b543838cb4847b01fc1a68101055a0abc0c0823d1a3936be0808b1681df0ab415780ef208e1a82034d12900d2368e03c8bd899c30dd404d90d4854315ec3374069854201a22d1c71b069a01fc10084d58b561aca18ac3731e821c8c0ad823709ee0c52154d1230df10a861a78c96847b40340fe41ed8e0e1c2c36a87290479067e0e28ecc81070dfc1ce406982d20a841a7819f04fa0de415580690106047413e91350f9a0b7a034c2a1069e067c13e82ab01e60de408086a7024a047489a82df0cd2199432d81a30c760034294855303da01a419f408382020aa40cf837916ba37ec26a8cfb05420d3c13e82ab01e6459c092811d226a0b7c0bd813f0afa18240d180131b4633840418e3b090a36bc547863b18de1a3c35585a30bf538ee20585530b3218ea670c45108ba33826d1cda31cc2070c7244dfb86e60dd455f419f8152067a6d7c5eb0861338606380c900ce2bf403f8a40951f15642a985fa8cbf37046d781c51b8d067e15482a10202459c67d8b5d1766197c0d0819f0ae6433c02d8ce10a4e04b429980f30d3e18ea32fc1970cbe394c72a8e471bf6368417981c50242396c71d85f5057e397472f81fb0d1e2c52154c16902020a841a782a9151e09f415580ef0126003408e913520860b7a547c2a900fa0a84080916719f62a3c87780a916ba2ecc8b58fc7157945ae38586f10cbe030a55dcabb032e0bcc72a4feb8bb61afa71ec5d71fd532461b79136951f0a8467d810100fa459c5ae8bb306da13540618c91000a000c0518a8e992301f4080916716ba2ecc1b684d501863fa4049800d151f067c32fc1971caa070c72344d58dd63d0465a8c1a855304041509167069e0cac1bc82ab01de3fa4049800d033e33ec1bc8bb3072a047464842a182d204042b082a9031e00140018031006e38f400582a10f6605e40518a8f09aa33ec32f916b034615e433486bea2d70b743328cc50c76175c7df91698992148625f848889ab2a3c2b08101031e001400180a3055200c401b8e3d05421ecc1a78b5d22d6197c29081a30a6614c431d81ed1f4e0cfc26a84c709113e9e26984c509111486080913505ba0434304866d1e6614c40f685211f4e323419f4fa78a4245a4640833e8cbf45b40d18fa70cbe1a7a8b6c2dd0d1e39bc72c9169837206dc6d44a8f8ac204040c780050006028c0188037033e2a3c5ae916b1766065c72a91690bf2065c72d81cf1b4145ae04b8abca2d337ec72b80bd1b4138f61bc837d033e028c1ca8a8fa2ce38f45478a13159e01fc70d81b71b2d2a3e8b38e3d032e2a3a672c07f1bf92a3e547809719c9459e12e8263159d459628b8f50a2c7026c06351618c9a4566231878b8a0a1e2a84ad1591d4a42546ea5159a2b206ec0e38e929c2f06b470b515f86de1d7a89cc6a520da1b0c28b8575227145760578dcca2b7099c12e8b3ca0ff41fc1ce51599b6206bc6df42c986f609ac1ce424586fe0b22080c1010489455e0e481cd03663b628aac25d032e026c72951538b1a1a7a8a8c46b0ca6188c6bf46e580fa1b928a6cbb10c922eaa8a3c4d5099e12a289ac27d05b533ce0278cf2a25709740cb8dbea24f17b420351218bb61b0a88acda31bfa02f47324c39a21630e40e58c4aa21730d468681cf1a35435e3268ef49f3b368c6cb80b31ba138f66df8e53015e38526b0cd0d19c606dc61a4ce59ca6368c0db8e609923398471e82bb1ca51f462778c908f9b15f47ce47a983b208da367c3750baa141c6a187cd0d75174e2f786c28b6309f432d82dc862b17447c942459eba2f641848f5d17b20d5c1228379059309c41ce4245a1ae2af47ae8bd906ae07bc5d9836f22160e741bf837b18362d746348d0f012e0974383870b0e123ebc37d87290e7a0bcc36785d3047208c43e886b9062a0c740b687a90592296407e82450b6235842e48ce4a2173d741388bd8a1df426486786bea1af3d740b48bd8a1470934123857900a2069280dd09d05913dfe70f8dd3015e399a7aec38f00f13d2632d906c98a3170c6284ef1870e177c89a8d489a8717546a141198cc2046416f4ccb89de332a2e9c1df0ba608ca6c7d0cf1efe067c02d84ac9a87026c11c478784fa439c7a686a90f0d32d66878abc89b3035c26c4c69a2422eca618d1190721) (ReplayFast.packedGroup 6 0x374a6e3d1571b8e06d40e58dc09b8f455c6e381b11bbd48ce9198dc5035236da919c1bf03663a5a918c27d070a0b6a837c55d20dd412613f9048a45f255c1309218a45b0cac7f14cff86ae33fa915c77508ed48a627084df1495489e78c8f2507ca37b2912c3850cca46ca911c053207700c40374eb38e0a056274cc03121b136e6353827d2075197e6dc8eb31d3206bc0e3865e9d6736e40e781b90cbd3a666d981bb1d2936e66dc8e990356070c32f4e999db206b46ef4db99d663a640db8db89d873b0c91181af038e3712911cdb703763a5a761cec31be206b47734ecd86660c9415946e786ae06242a982190dce0ccc09382b29bab37547638ecd039e36fa6ead2231baa06e46e65223837606dc776522184fe038406a521f80aa015c89a50e184b22cea4b7c96f21c1484605a80b91bd943869088acb04c6261a4b7c26712dd0f4e1e990e0a43b0154026812ca437019c064495992b2099c90d495992b2096c4af521b84ba29ca70fce1f03f63a8a90cca6304c6257a90bc3650589422e1b6908a9f1b0abc3048e5d9cba3e324b7c25b04c225ba90ac4f9092d484e29f85350ce5484612e825512e9483e8c1900719254836007800301f545d63109174a41714fc2968640a00b13b4802520986d60da455f41f1826203740f89182a40f095490340d1826e03440b0520783b608ca902c7b3216e1914218520389da3f0c358520181ba42748c151ff8c36470a8fec277239946ee2b0863c987746ec5c542d389de30ea120c24105a5470673786871cf93a0e8e08e830a850346068833e9c8b396c15d8e44a35f46bc5c551fb89de12223d4c1db0e6101e61c581350d4e0d8403c42d58e461ea2068c2d501a1461e1b29186851b001414651f9825642528fbc005000602927a8c191001e14ac143460d9ea2183426d51f585ea0be45eb4e8380e6006405145cd8b9a18a4357429185220a3c74151f3a0f642dc35642c786de0bac13b82c6a3e30c0c1ce40d181a247be3078286a3db09dc8f5c36f058d05261a584e30291336e0cb82f319b6422a8f4c4ed090d479e2ac8642a3cb18cc82c4d5386ba354a8f1c6150d5947861bd826b236d37be0d78deea3bf025c3af4d0f86ea343a8eec6152385476e28a8ffe9b4741ec85b8645184e41e46d151d986aa0c161bc8304a3af09dc8e151d586aa15328e9c343068a2b728e7c653239d4746329865d2149473e32e9104844b08941614fd78af63f5a8e6c1db06921b5265cc5c9197132961af8ca4a3970ba467b4117802e004408b51c986be0cfa8e3c1210835461e1749186a3870d2c8e151c5812a467a8e1d1772305470600b8011014546f61c586a7026e3d848de8f74802b005400780a6a37f19647ff51bd8b7644e28ddc61b180141f61b6907ca373035c24751b7861e0e728dac35f234f171c8b986aea34b46945b691a716cd46968da91a7234946d65eb82ed172d46ce14282dca36309dc14c502f8d3e40bc3504f5384ee0ba47a951af85d22eca2e7c35f0b9d3d5e7ab9182a35b198434f4305860a0e722a6c4ed0a9945de06e9176a357029c0b051a98b8a1ab23abc64f0ead469e17482f11711469617b8bb0976b0d941b58bb4a32f3d048cb516d97121b245c64c37874e0eac8b68c36a347005c00480928b9713c42e551a1864a02028cfc1070835172e2e5919d8c521ab287fc4f10d6643fc358519b8c2e1864292429b81ba186c14d51998ae2150a815ca5b0d92295a802c62b0d590a3600180a6806b00d4815900483fb0a340fe51978e9622728cac5d10bf945ee307917aa17b0d9c44e428b86ca22720f8c6f90dfa1d0439a90bc81b707c43a040d9863a0a2c0fe400181b2036c00051938aba08e28c8c19b048d460601b82e28e2b0a143108fe28ddf1c54377431980fe460211cc031032108d611c83190469441e330810d220d463e8be821a9baf11746eb518da1aa13447e65187a30e1d5a8c5c1810435462684591878e9e0e428c2c62f0d41460e1a584e301ba05128c0c1831c36191474f4c9386de324a8bfc6fb028945f601f8e4ea13b1bf439a8296858f03fc28282c7213a05628bdc007050d3d4e1c88f53053145e68bc8b6705ea2e5a8bcc2eb05de2db28bbcf6b053545d63178542a2e7087410c9171806e41428a6c037006a0aaa736ce6d229a2ed2736ce6d183219346074e6d8c96193c6054e299c52376c0578e6ca2bb386c8ae8e6080d344a4034516f855e00ec1564cb5829632d28b6c0190016024a8b5d0070f810b3e1bb82ce9b4713ac21a84d1091d01a60348da2a2cf0d941c84f5d8aae154c15840699eba09bc0344f5d9b460c247ae51158a7214c4339511188ca43561db8f84a1a705f40bd8248a16b3bbc74f81fb1c3542261ac8ccb01f232d2835d09d0585020612680810491045e0528116a0870aac72e818ea01b01347f04f5d9eba368a7cec3710a0e193c35d4f8b84fa18c43118c748f731aac3dc411588ca13ac1db8486821f0454087801e80b7387402d82469ebb01a4735c34f1f1538ee1b78cd09a2b1aa468a4e1d849a091c64ec579034931561ad90a88b4713ac64e40799ec201e2080cf9d222a02bc05b8e1c80f313d409a90ad2272168436140698b4604047ae8c7f00d201e40b182ff1cd5168e71d8f5d020231fc0348079167a0bfc5cb819706da040457a81db1472)))) (q (q (q (ReplayFast.packedGroup 6 0x311c013854902ea06ec0e68cf91a2e0ecc7d685f70be23dcc2938d791afa1e941f58c428b0f15ac11383c502ea351c6ba8d330d0615240dc858b19f21e8c7ea804b196e3f4c0e79279188d12c66a385490ad605d47da8d810cfa162c3d287a31ee63f548dd804b194e047c65b446f989e17dc61a441f8076416a1f5c6790cfa0fac6c043f3844e35d21d8c67f0cf63632113c2270762155c0ba85f907e616641f58d171a8e360420f8ca720ba0724699441f80561d647ea804b196e06cc0e48cf9200634ca1f9c2270b32134c2fc83b1078a1aa426686a71b061e5c68b81b319f10fae35486a520ce3e9c31d422787620fcc2fc806307d615cc2b7858d083e358469482271a02349220fc56f0ae606cc0e48d0919d2089c6808d0687d7155c0ba86ab0d521a940bc83ea87e7155c2f683b102ea1aac35486a502f217e469181b31a0a15cc1f5c9030a850ec66238557078a1aac19d86a9099a0cc419b84d30062100c2f68e9900de013c93c825100e617e42b7858d09620b94095858719c634a49408d0c844f1ae435286a70cf6163460e4175844e05d41ec83b120c249fa1f2c4d7098a10bc024842c87630f941d8803b01e60b8a1f2c3b10aae0f641f5859b0ada0f940248d31041a0fcc210860087e7089c0ba927e87cb135c26283e50f6610bc2f9843487d7089c0ba83eb22fa49fa1f5c4c509a61eda1f2c33b09ae0ca426285c9086617e410e43b18762089c0ba92831ab50ec61138175188e0f946aa422782ea00c411382e322fa0ec493e8d5a876305d4113917d00620b8c1d883dd1ae90ec693e8d4a844f05d411383b100860faa1d8c175044e0fac1f9805119f2013464a841f07e6089c93d8051087611146b7856d076211ba20fc17507e6089c93d804d1aa2323c30e8d5b0ada10f46af422786620fcc02684cd009e0584028801302ea1aac19d86a9066e05e420f8c8f19e232cc30e8d5b0aae17e42a182471a2215bc11382e51aca0b044c2809914e118761f9817500a233c41d8c1b90761107e1f98051083e0ec42d7c1b919f10ec60ba83d9098a134c93e8d3320c23ed41d8441f87e6013420f85f90be232642228d88883f0fcc198804d099a013c02881750676134c123841f08de15bc2b684b10256161c6918445190d161e198833705ca161c65681b1195d161e2c38c81036232322c3c58719d234246828495057e08ac5974587888a06c469d446f9a3604ac67e81b11a6d107e1f980130d561aa40bc85430aae35d21f9c3d920750fae6a38d5507b635a20bac3d907d64a1a021c4d7098a010c0ba843287d70fcc67a83eb1a9605e42b1925519fa0f64830917d083e11bc6c6441f854a107a237c4d30c2a4074151841f836e34da1f9c3eb07b20fb42c39289039e06ec1f98f8f19d50fce1d486ab09ae0cf426684c502f200fc3d9856322fa49ec83081ef24aa3f5c144857708de107c6748d091a0a0fcc2d78d070f5a181c30e52899a8e19fc26683a902f2131435584d7067a158c7eb8d8287d74a141f583d9250f488c62352859aea33d60bc855719e9495635586a907524952150c6a90d4e0a828ddc3dd0055340635486a51a0146666b1867d1ac9340615291ba99eb1aac35483a92331107e67a8ceb083e3402941cd7507ca311a940c2bd0d4a1a045db527f988e35541ef8d46a4fb35541ee8d468d071a0c699527b8d561aa40bc83a70ac6150a6cac1b51b29383e0fb8e0ea4f3014481d517186163e62854c2a30c89347628583751f8e17543868d1ca02317243004f5786b613a48544edb854a45c219ac335065e0b6a75cc411086505d610687b2805b00b40ba4eb582d62a9274dcf57072137861ef8eb89b9349648084dbb9d3636ec6f081ab1b913a6e75a81c3036e3a6a75aceb5035a3b6a93bc4eb090d41fe1a8907ea4eb1dbc28d527389ce400428f5271878e3aea937c30f1bf549b613e82ff20b149ae2e29004a4d30d5464b52678c923caa932c3890d7d491e2b883ce9297138492384df12961714802895109ba432c3668946a4c7078413691b48b7316e482b52618a32408292fc34b028916c618085b09f0f0c047c34ec9868e3b222e6c35f0b9905561b7815486730ce401085ab064e087215cc72b05711ba686986e898470d246114ee79dce3bf46e981bb1d95377e9198ddea4bb0dac1b383651669496e6f383e71be141261a68146a02b043480a4ec9869a2be26b3c30d1acd038607090489ba337440d68ec8a0bf025c82f40b5820202d405880b91b31364e06080bf1b2549660068003012549562bf8542a4a3495477d4f7f9efe49446d380bb1c01495e0e381ad1dc907ae0f585a8a423484492a80c11b4d49569088e76a4a748ec91ecde7247a37c2773cee71be206d46e25251816202d46cd524f84b22bea926c25f04ca2b52925c1a9037e370a91fc179247d49263ed82550fb9442e0dd8ce2987330e4885524789c2254a13fc4e11489039e003827f01ce410a665c359199549161f58f12994304dc6504dd589c21e3261ccc390392073469b4dc79b8e3752921c039078549061a38146a47748ec78a83df1e3948fe0be8218a47b0f746f5523b87ca0fac788522f97821b1c5e25219a432099c917504988da412291ccdd1036e3b22773c1b3039a3b9a91bc555078548d626f8bcca2af26044c98257137d377e7518ecb035a) (ReplayFast.packedGroup 6 0x1c16382851a87670ecc9348472891f13ac24746d786160e721d9c4570fd50bf617e83b28da30dcc8ef46919e82417a345c383020e4152342c6a722c90eb607683ac8d071714856467d89c6186c7a7463b86be4212291c367072101ce497867d0c7601cc1448c29241603b4291467d925e19ee2e78c3687cb13c41f2463b803a073c47d447ba306424c23d46398b321d8230ec74d1139181e12b85f783b616c604e8d568b3b401c8c1458b89da171c86545878bbe09322b5c5c7189915a61bf824e875b0e9c1d691fa8acf0d840a8456585fa41122aec35b055d08f613e83850479152e13b82ed0c9a47aa2a4c64b05e6065c76e45479d563a740d98dbc8a7f0d0c17a8267186114ee24a8e908a470e9c1d684ed0911148613e82fd09630de416d44758b321812239c457100911be2f886c2885f05b4408441f82da206a1ffc63319050ff61c285b087f31b3449c41cf8b32073a1d5c4f111dd0cde0b7833708c2002c1d583a70032139c2168473085d0f961d583a721b90cde22f801d066e0f921f5c26b1ed90f960b888dc87b314342534337803a05dc483836b0d92240c47f84e91eae0cdc28f88b311ea144442b83d902de209a1ecd1830df23d0466887ec876313a466742cd8c861a820bac1751df107d61bd8fd8803b00741ec8013001601ba025c1b11dc500b60fa8e38803b0ea41d382cd003a48ec2fc802d076206fc02543b1859a0e9c1d4801d247614b429a85f9005a319493f8013001640fc1d883df03663b821d8c3a703663b7a025c01d07520e9c6f08eba805b00741d483a71dee0f7c77c401d803a0f6429a852d07c9007602582cd0a5a007400583a7066e379c1d885f30bf217b485686f71be6374c6fa819101f6152c2ce8db71b5607dc2d687af0dae00b40de82951bba1a546fb43378c560cda1f2c59b0761012e16683d90a7614d4296853f076217e46e9804b100a098c44443b3869e020a1d8c3a9074e48f219bc3a7075a47a2038c51300e10b361d483a7059a379c6f583db1bd90b361d483a7059a0f8c1f48f10859b0ea41d38f1307be3c62165c26d20950a961a7917085470264167407187520eb403840738ff601a445e404b8b36002c0398c45188e374c1518db700960b8c6e28d45054a06c46ee42a5874e379c152905d1bee12346d5847512290a8e1d48deb188e31140c081bd246637740d19069034a0b447d692631bf236b425684951245073e22e8d1282ef143c60f41759e0212547444129859a0b2a027d1270b35012e0bd854300e6002c81f404788ca148484640438c7249b2014c57b0791009e0148d690086009c8be80470c660a94699927b02ea1a941db8bf10d021a2c6c1856f1ae9011e013917d00860a94699906107fe0ff462381cf1ae9010e0138563098a134c021841f0916011a021c0270086011e22e90608087009c8be8329066e4162015c3f71d5d00a601480270f6617246bc40298b5600ac01480270b5600ac228927b0ada1802018c4a90ce100ae0138451008500a62288604804f009c1f28029005600c41fc8d5a806333d462084030bda00c46af402b80520f94025802702ea1aac35484c50d4a134c0bc80471a82356c1cf854b0aae013c82e83eb1946123c6b1802b08ea1d6409489150a8504a62b2856d0ade15cc6af8d6519e2167430381770da1013e0138d2d0bf207246884047a50a00a601483e5009e160c01380470546357c69681cb02510a8e1d98c530be230e2023c2a30766314c2f88c35008e12c2151c0271aa9013e013804f1aa904a62f88d10809f00a41f2804f1afa17c402381cd2215013e01483e5009e17c40e78d3a809f018c2c18c3880530f942378029009e311c0e78d3280530a8c02785670096151c0ba81290f4a3dcc1d883eb008e152461e8c57005200ac6128523185515261f58f730096151c0ba81bb19d6341c014802b18c6327c291c20d21510fae35486a507d50ec661a8047221504a6025854702ea162c33c8d0107621a1462b8d91037604a468343b18cf234042c183b08547013c2b3804b0a8e009c0ba8d411a22310429182a31ee61e940dd858b19e219e40948d0123310a8e0ba802918da083476d86451ac60a8c0158ca28a47073c696404f804e0ecc6aa4031806217440ba833b099a0cc493c90d900de33c46478251009e08bc4c48161013229d2023c4cd09a6011a237c3e50096160c2d582532329012e0138175009635046ae855d0bee34442f98d5b08de310401881910512072c0da8d2d19e240947da82a31aca358c2918ca288df17cc6ad85f7039a3442025c17919ea012c6c2855d0bee495468d8cfd03660fe61d98c4a8097012c2fb8d78809705e423792550aba3e3c1fc804a88df12c467181bb076611ba258c1b5039a30cc1d9c3f92445009e01383e4805300a41d943f38b32344a1f5c56120ce0a947d386428097313c0e68d1e804f009c02583f31a66360c0e781b90396311c67c8d170afa3cec8168d7d088a3252113c77f0a3504a635486a70afa0b44337404b804e089c6ba8d830ad212c46c08d471aea05d40258129194e0fac62344b18d2234021f5c2a320f206ec0e68cf91a2e09b481141299a8e05d47da8d81009604a4653404b8a9200ac7b987a50d0a162a013c56b044e05d46ba8d470a92009c65b804b0ec61e9c7c040279a8e089c6ba85870962)) (q (ReplayFast.packedGroup 6 0x5e40598397017a382470a81ab1c3502f60bd81790b0e02f46e68db1035636fa059c397001200440378353002e024c1a7852f0a8204940b4918d0c8649bc0048017012600440bc80a5022e262461080b31d820a4477440b38f7e02cc1488e1a9313002400b80931bfa47044c44c8382f605e47538ecf072e06ac7774c758012004400b81350126008a637c1bf0352372a636c35104e2172491f4c5782e2315c62288eb100205ac4328c6586d214fa631c64f23d5315e62288c098a7118469544b182f605fc2584c4f86d20dac4344c4d8022005c3d880a6988b05bc6224c4b88c2147a624c009002e311e2e78092988b002400b909b01261de2621c36922311de62748c1f08be17143bc4c418df230f67a082a291930bac17a88c898730c8464b4c37a26e460a248c10d092130d63158f4498671b540974c2f8a2646fa615c17f02f2234c85d88aa8ad709b42b54c25826a1a941b08f609843212404b888c965f143c86d4a7586420b6a538c26304ce097443c886f06f6045a4c4c83100fe220a4c2c6570ca21e64802494385d247b249ec5b3127a3e4c25f84cb1eea0c942d4493d86420cb47ba84c30b5124e63f68faa925f199c23d457185d2475a080c571203d02d608080b51b26369405d8dfe924701a44e04915849a434c04f490784fa0bfc15749038a0211541e3844c91ff07a42dc48fb9f8e095c67b48f799a2115c8a248f584be458a2f1c6570bc64992479c6f5019123be43686c091d3199c331854291bb13fc82f420180fe0804876447b8a261af2109c4e301ba11ea104c20904260cfa45ec2bf05763b4a15ece8b057a3a12459c06d00d6007a444c6b1097e131c3608f6105ad21c6298830104fa14cc29387ac8b770d7c65285cd1eea16ec2a1486d8aea3dd42d0867a90bb01641e848578a9a401419183211f661afc2ed879890ab118c27c849890a313fc759851a908f19cc6dc866c8017002c67f4841801635b2413c00b2405206e0059174821f002c08748118016473a405c00b23a1201600590fe8ff7002c7c5409f8016027a3fac00b1b0d109600584248f0f002c3c347ed801633123f5c00b214d1ba600586e885af002c16b47b7801630823d7c00b21491eb60058c748f4f002c62447a5801631ba088c00b02211e8e0058f888f3f002c8804799801643e23bfc00b22091d8600590f681ef002c07b475980163f7a376c00b1f8519ee0058fb88a87002c2a1401f8016007a31cc5130cb21af22d7c5af1cf610ec78f45af887210f473a44d380a6409a266c3011f410a8601385af0c72331a018c4cd0d4e134c15080308c7307140d78ce8838343643cc41b5804e07040da8cbe885f07040d48cfc8807009c61781f7189d0fe60d481bf18650fce0138ce3198606b461a43b38ade19b219bc5270cd907fe0a8841d091101ce005838103c209f47a6903702760ce48a6801f243e464201fc03f0f66412c727403d830607fa00ec00b007a008a005c33700e6002c00e423d85fe413a00ec33700e6100c365801d07f20cdc039842f08060ecc4368369047a241c1f986391016114403182671a790ece0b1816b076619ec03945658706041c17f905488071bb42b283f900161a0c20146ed87f21bb4479800b0ac91bb635b85650cf70fe433d840287670ecc36146d78a1e1af2217c00b085d14b61bd826b1ecd0fe60b6867b07f1067e3cf819f037a07040d48ed8833f14b40d5819e87f30fe400e845d12050c7e09986a306ee0c7a342c37f0d7d0fe634283f302e201cc005926907f11a1600e926912050eae19d83aa8b0f3b049258dd087670ecc2b2c33700e514d674a8e9f036636ca296cec7035e3bb2239c34f0ac910be21788f30d8e23a2217c6cb0d9a24f220fc30f1f310f9613181831c110ece1d9845d0bd2107c856867a8767002c1f283b312720fcc1f2841f803a240a201c9430d9623ba1fcc93907671b1c4a143ad89f6146a1d5c027043108f627e84ff10d907d67ac815a839f09ac0fa41a3869e1b5a038d2752305006607f915880270c1c11e400b8016068c038801309f6073c3fa885d08ae02641b4801d11ee0eac31c40138346002c1c78519002600643d880a702c6443431c801d0cf6240a1d5c06304ce1d7a0e7c00b039e0da427c838f0a3205cc1d68683122a11cc4028cd109be1c120e7c1a3039e007442b41a383461a0c1fc800a87530e242c341a380160e3c28c817320da1dfc0848107242503361c5824e809f1b6c3ca851a80170ecc29a852d0026002c00c875907560294342804f083e0ea40d1884704ba026c7328e53032e214417e81911c9203340d7806f080639a220fc25304e209bc420884701363754217404f89f6006400980a50a6a14b4005804f04e209bc0c781a304de09c412980990ec203243af86ed06e61bec43890ed083d1d8603187611cae0e6c3cbc5f90cbd1d860d681bb1d8217e4728404f8026006405280990026013c1d4c37f0bbe109c2c3824b20120e9e1928082809f14d429683a900260e9c0d1879701060c3c09583030ec2013c08147978a6a004c0d1852d00160d441cb818f0f2e392473081ab1ca51e5e131825d10e11a161d58019002602943ac88550766026400e88dd08ba39da1d5c1370d0a05a41d5477f802600643b1c51707161ec48d5476186fe3efc35f851324251d663f592691009) (ReplayFast.packedGroup 6 0x11541c9847f1c56048c1568417211a38cc1e38918855b145c15643938862444c1c98e1b1c4e38942fc83dd1c590e4e09384888523185445c852f0a82242c32085710726233a123d2690a92115c1d682470d121a0c40983470022005c365888b022e41b41ad864710e61d8c07e8107230e21da123c3ad0d12091c2a38387184a0a443d886888a8f091c1d6826524d200440bc8017014e151c64b85c506c2205c04d827319f5151e3418011002e029c1a28265102e23d404d86f10dba31646fe8c5d1bfe1d4436686cb057217c441888391fe6207a123c3ad04ca1a2493490ed00fe1bfc378824704e6032c0318546848f099403f90ed0dfe1bc406580631baa02540bd817d070e094412385f10cfd0eb6622926911c621e4341882309c243b437d87930d220eb2349c25901363752348cc4508ae238a344cc4524d21a1e34181728cff05ec0bc8d991c2e3b022b3c8c9115e0bbc455454984ce098c43c44d5a3f2067a221cf5718ad10be46e80971eb1100e183910687f31ca411a43f3858224aa0dac38903690e5e18382dc872705ec0bf83070e210df6864851e858302cc0bb82c085b7118c10942c187260b0441a817918ae359c173834702f605fc48f893f1222140c1b584e308c605ac432837d072e0fcc190835705b6221407e81590e0e1bec872880087e70dac3518c57068e04c40bf81790556035c0a286f91e821f143a2815b08861aea1cbc2ef11a90e4e160883502d6313c62b8347123e24fc4328503072603f41cb80ff11a90e5e0bc8d671222138c186817b02fe44d43448321114a0aac06b81450df21a44400439382b23d043a5839104ce20021bec50302f605fc0bc86470c9e235417082dd01fa0c840ac82ab0e0e035c8bf41f382621d2c3a687410df607cc82442c1927e1b2449a42bf84ae0e4208bc137022d0af607f9160855b1b2449842918d9620e2124c6cb100d07de27891a8836b177c124411f8d9624fa08bc6a707163d8206dc457075902ce2868c1e804713d42b3401b8036008c1bd837d14e2492200dc023003602cc190817f02f20c2c15682ab023a036c0bd81b50d1e067a059c0db0036008c1bd837906fe0c8429b854102fe05e43378117111622a4059811f06120474155411f82f60c240da411780360c242a0802306fe0de429b866f01b6006c1bd832102fe05e41558117023d06d60da81f7057a3a1a0fbc2c1117a3b1a0dacef5117a3a2a08fc17b02f206d445181971d263b4c76382bf03863a1408f8dbe836b192c1798ef4822f008c2a0837f06f214dc33780db06f605ec08b82550a92220a08bc17b02f2228c32582f31dba06a475b40db8036008c1bc887706f20a2419080db0cf20c2c61588d481b70de41bd889104aa036c1bc854106fe14dc33788d902f23ab4469817903ee19fc35c88d5185a3a942f38ea881b70de41bd889104aa05ec765837906f6224412a832102fe05e40d681ab07260aac0928dcc81670964403401b80460df400d837b108620f442481db06920de4426836304ee0dfc43486a30fae05c40b6885f101a04c438090ec8037008c1bd837906fe006c462888b11b222a4051c17b02f209540cb81831d25006e011837b0022005c1be80a302660de41b1801b01b605c40b681b503ee02cc68787fd0d8e1fda059c2770d461c1c8e680b281b704cc00d802306f6004400b837d01460de4004816d012606d406d88770fca045c40f41b58012005c04988730fc2207408bc259012e339206dc6a30266008c1b1827701b61c1c68788010fb647540da87ee81b7008c1bc8363052247348ea81168037008c1bd80170d460de41b18009003605e443788a5111a22443ee834904ee0e5c8ea816d113203ec40b80930f8201fc06e80da872f0dec45186c702e2227a148c8d5110a47f446041f791a61b1c46740db8df2380c06d8e04836b09dc09983490d46076c8e687410e0e1be468791830fa5045e011837b06fe0df44458873107a21bc43d881323061be47a08d0f0fb502ce44186c710fd01d622e8cd28047008c03a81710d4a1a9c49f89350d8e24aa03ac0230d4a221401181b502f605e403a85ab02560fcc1fc8403036632fa03ac02300ea06d40598693022e1a943538179127e230435c818319b2179c66e41b580460ca41ce407580460ca403a411782f605e46948cdf03523422059c17b02f202cc68d8cc3035e338a059c17b02f206d42178cd4804705f40bf802306aa0cfc26a8020804702cc0be801102fe0e5c01140b3910a045c14880b302f605e40cf8353069e468c0fb8599001200440374023867e04d48d1802283ef14bc2a081790c7a1efc4c48c2103ee1a1c7054c218b5605e434390b4931305e40fd81f91d3e1a1e34389348f7f1efc0fd81f91d551efe70881f71c41045e0598291072e22141a98009002e045c04987be822f05ec0bc81fb03f2045a3dfc17b02f2151c0fb85350362381a2a3c17b02f238546cb81ad1c110a460be817f18ea0cfa059c0211ec202cc14844b18a8e31bc76881ad1bb10a461a783970fc20a440bc87db0242060c25887e505d63ac2148c34f072e1f840bc817b033e05f46dd85e704921f6c3ee818304aa045e6d88535036e3a4a05ecdcd035a3b1a059c0211ec202cc0b48a70816700240088c83016617cc22e806f02f605e484a40b386a6002400b809302f6))) (q (q (ReplayFast.packedGroup 6 0x3df43b3844b096e146a370cf470dc21b343658c1c8dc33d1c5ee86c717c10aae4de816184ba2d0204fc09f02c1081e03489b881f3332c07c83592112081c15546dd80d22772344c36b0d46076c1a28c32850707841918283043221a401b801e8abb09f42ae467b84da45ca320c36d032e0974118462b87460e943a1460d876e13ac07686e1002e3f242348467029a021c26b85e58b1e10322ddc59908ba10322b3cad50d962b2a2a4cc3b182d151e2e483ea8a87248c5ba45418a8237740d68eb08a8306ac0db8db683873a5c0e18ed6807700ec1714009801218aa29ec009105914de00486dc8a6b00243df452f8012213228bc0091271135e00488b2898f002447444c5801221b2258c0090b75110e004887080e700240394029801200a2212c0090c19105e004882687e7002440d410f8012043a1e4c00910210eb6004880a87370024402439980121fea04fc009013d0e5e004842486a700243c342d780121fb2160c0090fd50ab600482d6854300243db429580121eba124c0090f5906d600487a682ff00243d24111801204420bec0090f4505ee004879e82f300243cc414d80121dfa08fc0090ec103de00480f6822f00241e440bd80121bb2053c0090cf5028e0048542803f002400f401b81e6005e03a84d121a9002608b814d002e105c00d80090fcd00462ea85f68013029c08b814d00121b243fe4009814e045c0a687fd0146045c0a686cd100e05343fb800900220ec4230806e814f004400480a3002e05ec0bc80a7075a067a053c12b0147005c08b8417003605ec0bf817902fa425412480a310f221fc36586cd1116220c0da80a7023e21bc43b856710e6065c05e8e930d2a12c414a81271d01092600b84170036053429b852f0886166c3fe87e708c21b241d888068147005c08b8417003605340bf87e70fee1b2c36688070ffa06d4053811f0fba1f9405187e082fb045c00b8417029a005c00d87e704c21f6a08bc117002e31b400d41178492045c160801702fa05e43f3854918ae172479f411784920a8412d811711490a8612482a1022f005c0da81168543225412e87e68493005c0bd81791d463b2c0d681ab1ba604ac775423f8a1a3e0a053c385014d06a61ad8640823f0c343da40a78cb60e5a052c3430a8d005e053811f02fa05ec2ef838904a2004400b87b10149047e05381a904de047a10fcf4902e5029e11f80a702f605e41c585170d8631340b085ef238e048c32f40a7814e09c410f81a90582029c13881a911d5087e10f8172847f029c13881a9023d08be03383c71b69087e04885c9043d047e08b811f11d605bc1f94117823e24aa053c53d0a6e14bc0bd85410a6a09cc1cd83950732029c09a81651ec23a0c1568c81108606ac64640a78012005c049827307320e5429a81a90a7a14dc2978541014e3d8409b8e831001029e1398009002e024c1ca8399047e06a41cd8117114a14f429b817b0022135c05385e5045e17d42fc8432845f0a841248cfd045e326211fc4c5098e3d8208bc273073214d429e85370a5e00242a0801706a61a2408b80931d06203411f8834901b09cc1cc8689099e3efc2a0852f0a7a14dc08b8e830012005c1a98093073614d4129817b02f2203441e809718fa31e40d58c88901b17440ed88490b622032424c07f106b0ab462d4801914a221441a886500fe025c62d42c182de0b0229ac1a910010d4e09a83530d1109264248d3b0356341210fc17d02f20d7410f41a9992e0534004801707320d7c1b087e704e6024c3bc87f702e61ec4124411f823e23aa05ec17b02f214d40d480bc91531b2c4f248a38d3e17bc35e489fa132433c35e48998c0616843024841830e2102448c2832199223632a828505bd136626584c91f9a136486a47a18a3e049c3d0462b89da18ac80285bf0b661ac434b83230b1a3f8c2a1487b8b264612214c1350a26119421482d290d309b47af485f8aa61544356485789d6444c8dc484d9fe60c1c32d85d70bb6206c34d482d930a18ac42b414f868620b201ac14f00691fee18087fa903f045c40f481d86da20720d4c25303511a4e22b869280eb13ac03a4209804e082215ec36f057919f606e867c89230c1c24843ab89da30d2164c3510591010e1ad804286770cb419d42398aae08e2194c329075516f62de8cbc9093009c66e4843804e31ea41cc027198507c61a681f083db0db40f642b98ea60ae2418c36d19b502861b680a08f5b0e043d6482d86ca3d4a411c35919691fee1c087fa903f04dc89c481d84b63f72373c5510dcd036618980d8902f140484f481386ea350a3c3c3010f0d08b61b6822c8feb0dd46d747ef861a47923ebc30723591f4e1af91bc86770cec3fa47bf8a2623a436046dd8a260d541bf86dc8ec70a1430946dd91de3efa35cc1e1197110be12c842e8d2303b46a9439782fe05ec1cb441786be105a344c17d02fe1a9c1bf833e8cff1a948e4456b87120cfa0d4c17b02f214d40d481bf1b81151e1b491cb192511fe30a8570882f171c91f41b582f605f40da43ad8b3201ba1c9c35f0ad50ab604d809910850a4622b9162829b05341af817d02f2171c10f90ad1891091e12f842e829b002400b82470126053464b4247a4d215241d6868909e2311429b8011048e01a443f88b9192e17141b086ad105a01fc148926b124a0bdc6eb88f91f36) (ReplayFast.packedGroup 6 0x1406216892d0a02249c7a488d10d8641b4021890d08b613c42e58c55055a22ec2d091e30ae114062168043121a116c1d287f900d21edc45d4043885a24b4021853d124d010e2168043098b239420bc42d24d224b2021c42d0cf224b4176891b0086105c468864d030a22ec13b91eb10c241b436191150aea113e05e81f6882f10b4496804309da10b4176891b0a020e841d184171e823df42628861020e1b0c20d85d1012a113a262c42d06d233443fc44178e9610b4496841710c20da431d8881113a1fe220bc42d125a1ec43e988a1110242f43fc4043885a0bdc17888bb00862342176c2ed0a261b0423d8321098a175c20b44c5885a3f444964417885a105c486845b05da144c360837f11ca3f2c468847b125a18542b888bb0bb6047a20bc42d05da144c360832f064211ec496846509da43f42ed841685db10b433588d10cb2249c49687fd121a199c17688bb06b613c426242ed88b6138c1a582770c360bb406e86df08f91ffe13b82ed23fd199e21687fd121a10b4289892d1f7e239433588d10cc6199c22d8f93064205e449e86af098e185431b857111751ff63318667085a24b427681790d5a02f43f4c5d712791f8e1c4842d049e246c07f90ab11a111f622d839f074a037423e47e1861a1a6a387cf95089d183607f8c931f76127a2aec5990d3e0f247e2408d876e16ea043c087011a007a29bc5d7055912c622e860c88f30e7c1d284df08f1116e2ae845b02da1a0c476445b89621b2c22d44b18aba10b4258445b8aba10b422d84b18d0624b222dc55d0fc2116c341893688b712c42ae86cd0a6e1f8c28987e908b6436c401870f114d14de36685370fc7250493488f08a6f1b3425885130a6e244c47684df1f7e174440184fb0fc514de25885130d9a15741cf83a509ea30a429b80790c2a237c42990db09be11dc44b91230ee51fee2ed892e8fd31a9421480ed004512c625889210d0615723f0c55d09621a0c3f087e90fef24842b488ec8fd324843f2c6590a2610b449683a10746436c31c906d114e1f6c2e8886709f602742278f9502b51f862ae868312811f562ed86388abb12c4216882f1056157441286cb0d9a20dc41d88330f6b30e4127460787163f3a258c7b5096220942aed269106d12c621687b5105e13e42ae8499106e2084365883b0d9a20cc7f9865b0ba2176c2ef8ff5103212c430388148abb1ed4407855d0f6a1f543f0842d0f6a20bc27c86c30ba21f8e22b804e8abb1ed4216855d105d1f863da88370fc249a441247e18f6a10b441784df105220dc366926b10651efe1878c668f6b1a0c3df815302da1ed440188ed06d2115c3f247bf82c6219a3ddd1170f211ed6216892c8f070e7c1d283a309be1e0a3c3c6152455013e1d083a3009e111a387c3730136115c3df468d8d9625022aec6cb10751476180855c88b7219c0b288ec885b05c421687e902d6214c22d878709c604c43f0870e88b710b40b8851d085a05c43f4868d11e2116c46d84550f462cbc44b4781874a0e843da468d82e21a3421688e711be10b493588ec8d1b10b43c0817111be23b428e8503074a0e84324842d092e1dec3dd86d90f9613941bb86bb0ba20614458845f0b8a1ab42fd86150b060be43464781816610b43c047e1885a116c22a88da8f470dcc3d1470f874a0e841d187e10132142418d870e885b10b43f1845b02ee1b2448247e382d61f8a3f8d25907a11f8e3f1842d0d9205dc43547e38fc610b40bb86c910111fb62e285cb207218043f5c61f03691f9e01c80aa885b116c21688fd0ffe05ac3f3442d88b6139c22f8c1f099614443f585c524d6172c21687788fd7200c22d886712020da422a87e48fc711543f147e788aa1f9a216d24308591f9e3f188628f5f0f3c84187ae8fcb1f8443347e386d21f8215ac57b05691f8604c87be8fb70d9c1b488448fb3191c24b47b58c5641923d7c5db0dad1e0e3c184788f4702743df445b88c2116c3d787a308b61ebc3ed886702ce20da3d7c45b074a0e8c098813d02d61f6443384e9076221ac351851f0b9e132426584f70a1a20fc3d787b510b11f76274851e8fb713a481e47b78c36084a08cc27d02311eb613e82ff187d1e8e0b7880e8a3b05ac429445b88c214743d6845b07621e8a22dc51d0f6e116c1d847bf87420e8c2848f9702b51ede1b487ad10121edc3d6851d19a21c1c37d8c1f192e17143bc84cb06c20d6c750807d1076231c0a489168f6f1eb41d083a308a2142440480991f2e33423d6c45b0f591ed627190330f811eb628e87ad0f6a05bc28583770d4604cc1d083a301323344383870b0c561b6c271844f0f0e17442e286c90bf6166441947b58a3a173c3d684e90a3e143426584c90a160ddc1d083a302de05c43d788df0132334438586db089e17142e886c90bf6166448747af876e43547e6812524b243c23d6c51d09d2147c265850b0d4604cc1d283a3192e17141b0835b1d421f543f187f12306138c81947a78a161aea3d2c50f0f311e8e0b888f08a3b04cc1d283a30a121e6428789410d460ddc0b781710a3a200c41b88ed19a20d1c38386fb0e86138c26c89128f3f19ac256479989ce312a3c0c17111c11d1e209817c8e1f41d43a34499874a0e8407f84990f021c3c649478782de05c4412477f8a2a42323b0c35b0c5a453a269c57b09a51bb627d874b0ea6)) (q (ReplayFast.packedGroup 6 0x12f422d89b70d9a275429e8613098a1ad44e4899b08fe26a228ec271236d12f624c894d08f227644eb89d312f20d3422d89b70d9a275429e8613098a27244cd89a923060d9417486fb0e9a0e4412b9133131512664eb8499228225e224cc9d7215a30a42ac847913b201e44b289d302da26dc1b486cd068a27548a584c50b66266c4d482ad05d2109c47d898a88f3274c36589b708b749a44eb444f864a3522223c30d2171105e0f083890bbe09b42138f670102183c2be829510d109062ef8221071209b47b38d19084e1a9c1a882411d790f5e8c189c881cb039486a43a584e20c121d1c30f01050e860f08ef0864f15ec1eb422788d6028a027c51306420c9c7c990fd0a69010e289846509da1a943568f750c6a0c8419385350b4a3e4a004c2270012010c49b804f08ae200a027c04309f6116c27083a507421b1c4a0804f10ce1e8c28d88a70f22109c86d877b0c8e144c90a8920809f010c363894109f6116c27086c30ba2013a1cfc5950c09089e934800900860e7c1d188e70d8e23c447684fb082e3e4c36186bf127a144c429864711c2089c306845111960b5c54781f6882f0e8c004804311ce1b1c47888ed0bb6175c22783a311da237c23c912911610eae27680bd0d590e8e02180090d9a0e7c365893b09f6116c27083a3009e17447c986bf0a26191c113891c8747002402186cd073e1b2c49d893708b60e9422988fd192e07dc2e2832506b6185471e88bf0426243c03a80bd0996176c7c9439f8012010c190839f0d9a325c49b439f8642325c4764009882e0e7c4a0839f0086002422d83a5074643ec1d587070e060c3c40190ed110e05a4164886711ba229a1d5c45b0086138409883a507461a8c27e84bc873f49a4004c4170012116c02184e1026223c435184fd11da0eac470926b11be0e7c3c0864f11950e7e22d804309c20e8c1d281310e8a1dcc37c839f0f06460c23b80d71162185428e43ab88b6010c27083a3074a04c43a286f9088e116c02184e1030a0eac45880d724bd111e46f91830b4222c2113c45b008613841d283a1044e485220bc04309f6105c00484930f6a1fda20bc009082e0adc22385630932214c43391d50c26216423c884a8ac7116c470856312421c1c8ea86130df61c3a315c4530a35158e42d8e3b0fe5111e22d804309c204c41d083a3019a41b436187b1072e195c2e881a70b260f5c2b1862b0ed61b7c22384570fe51b7e22d81310086138483686470f01158e1cf83a11a7e35642b18cef035e33321ebcf8307ae016420d460d808613e41d283a10c191a66183865b1fe60e1421385db0bae1b7c34c80a28e1f24248c188b68dbf164c34f4699911a3ef48d9468d8d32164c3b180a28a030fcc34c85930e2a028a20bc009082e232c46b91d50c26233423c88ac882f0e841d1865b1cbe3d247f98ff509ee174420b84c5084e229c7e3809d0e1d131632d8e5f099211f47fa8ff30bb6175c0bc919d014511f61428cd6882f214c43390cb0bd64762004c0430d9600241b48365082e1a344338f4911ad105e20b836506ce0da423e884f0f62224a23ecf490cb6109c3ed4417a4d61402004c0430d9611f400484c5082e168423c88c68b43454437b862d061a05e432e869a882f105c23e44c580861f94346447d8086116c27084c508fa1a34489892108f213e4461830d0b42235c24c88670d860e5c2e88631009e114c6fd89008b43116c02184e11fe63e1c2e8890108a6013a23ec4c500861b2c280847d0c26010c2d084f90dbe11e443a863b0b9a12fc1cb8e5f1096126445646df808613e443e863b0b9a12fc1cb8e5f10b2126446645a1921211e445b447d8c2611f42d088b70c26010c27c84f10dbe41b4213884b111e12640ed8257115a44f42d846df88b6010c270839f074a0e8432386510cae48540bc877d0f0e1ab2309c6a518aa1bdc1ad862d098212fc2df85b311120ab419586130d7a176c0bc45a1a26222d223ec45b008613842d0890923061bf43bb847d0ccf18540fb45a188b60d1c02184f908b6138423c85a10df21e440a3851b00fa114464b85cb0b8a0c8419291091c7a0ab436045a180860e941d08f410ef64854323906d084e21647e3889a88f3010c22d918301ba1bf43bb84788a03116c1d2891709e2171462a86ad0c2a084c46344c580861b2c262926b1281131629e845b068e248429788d705de10b44618277098a191c4a188670f62229c12d9188898b010c27c906d0932219a216c30d07fe359c31985630d360ab42eb85bd0f6500260048417849e0c8464b87e48013245c4a09005001216fc2d982ed8cba194c0514043885a010c499892d098a105c49386a308b604c41d283a324d613c42e2890d18aa1ab427188bb0c2a1d141764417885a105c47280430d9224ca262c42d0086141c49942ed8ee611f2021c42d098a116c2168043121a138c176891b125a0e7c1d283470a0221841b485a1124e0af446883850cce22ec1ad827d05fe1b7c37c8773028a11dc06b8615120d1b7e28283a507423d043bd815920ee125a333c45b074a1eda2d0c42d0a0221841b482ed12361414021890d125a116c2d088d10ec222ec8c186f91e8205647e387e3114116862d0842d125a0bb448d850110c2010c486845b241e22ec31687e08b4310b4176891b0a02218428283a50742191c32d860d11a1) (ReplayFast.packedGroup 6 0x2bcc51b8a97178e2f548b582a28a5b2a140978aa8888f002c01284e90b8a1ab422f909b07ae1de493980390abe0f0c312852d04a6111c0da86008a5b002c0128779183e13dc03e8177097a160c1eb860f0f461b7c29686eb0d922f92375c455018e1b243f1452d8a5a1baa398c9ff0fda465c3d546df95722fa404c90ae8c1f2a5c5ea8bbd01320ddc857458389d21714356845f2136172c935861f0ef249cc01c83c31f8a16642fd81b504e515365898a5518262e1c0978bfc8a5b3d043648582825f0bdc3e091ff0df60c5c09744bd82d6009224cc35f0a9900960128bd100160f5c0348b8309322acc1b48cd10e0e3d0437d874b097a2d4c2968c0f0d92302c341926b149e460c5fb452d80d22e0c3fe85cf18162c3417b889c897b0da46688f410e9601a45c1834304be173c1c88b0d05ee0ba40088c0b17561314607449980d22e0c25e8b530f62303c3418a4f0932171427885cb24d6325c3568bf70646185430f8571036a2eac47f8804897b01a45c1834304be0d9c04d8683149e04c42e78b0d03b601fc25e8c0f0d46175467087310ec21c9438e80d8897b01a45c181f720da1b0c30485d10bb6175c05187610b960bdc60544998d92302a012c00b07ae173c64b868306820d6c307802509321b3436584bd0ffa295458987a3157201fc13288f6897b160c587820b14a1126651b8af3152e138422b8099097a1e32012c499088e0094400836909fe056c36686cb0e0e3d0436f852d0df61d2c876839114aa287c17484c51455183e27885c50d5a185464b835b06461a0c30787b110061b343658c1314aa2e1c2e5926b0c3e2ff40da857111fe2ebc402c3070491200e30787b1192e0d0434185cf146e2bcc87a84e100fe051c22b92748c1f1a0c2e788010d9a1b2c36f85cb072e183a400ca3715e61a4c59d47fd8bbe24f486d84bf084e195c328856302f2467236fca510dbe2d52296c52d16262b345348adb098a3f1c1a191cb15cd196e6eb8075002e49643a345a58d6a0e4c1af85c510d200dc16590508ac70ab4932453d84a617f20fec71d06860d9c0ed81fd2399116e045801e81cb11a4072400b87ae002c22d82631621116e29e81710a7a0f5c005856306a2116c60642418f6209022b1c25d16ad14f600583d704ce2f4a25ec2670979142e2be8676888f169422344bd84c62bca223cacd04be2bca005c44702e2111c0058b1107ae2f4c25e8ab70a1630540b78a5300fe1b2460882a301321c1c38587810df61bc422a87c101862f9c5fd80630119142e0bb8446897b05ac223c00b16220f5c60684470a16294c87686f91e8212f460a816905462ada25eca5309c22c4425e84570f621e3404c8ab68a1705b4223cc0d17a614f41eb800b1622111c2858a5321da1be47a087b1223a2ada285c163156e0da436684271822196c5d68cd11e824522223c00b07ae12f40058b1116ae076c1b383d702c62adc04b88dd0d9a1c2c7a08c110e521d2c11b889d0ba23fcc1778bac8017002c0b8800b07ae2f4c2238c1506d6158c5ab826d02d62adc285845f0b921b243028c110b3202648478be68ac730541b5816b156e025c687870b1e821bc4394874b02de294c1a3839108be172460f910900fa204c0db80c2888f05dc005cc0d00160d44223845b883e05a4120845b1829133e1a58146888f0f5c5ab800b02d22adc04b82710152399a005cc0d17a614f46068bd30016078436685c91c7a109c6088ca90b260ab2005cc0d07ae2f4c5ab83670ffa2adc2b188dd0e0e3d0437d874b1002294c1a38f370722035c3668c1100162e148c182e917f614bc5d6400b8d4e111c1778bad070a397c13e8ff31ae6133c2ed800a90030f5c6068bd316ae1ff455b88dd1e821e4427f869117f6137c22b851a8ffb303429e8c0d0ffa1b3460847fd82c6294c60684e116ae0f5c3618f490ba22eb427d845701361fe45c282e9054e146a3fcc3970b260c346bb46cf832e1b3a3fbc45f22111fce03e91088fdb287c17b8a508fcb0efc03e88568fc7026455a47e184d60c247354025813200923edd05f0417401c8764205840a082c19f47d385ce1a7a2c1cab506d2334455a447988f229a20eac58303a91ed63548fa28f5733444f647a386d60da455c47858f561e123c3c2d720d90026004919a80030024000478580121e12292c0090a4914b61b4836714ed11e61518b12825309c423c40218b5600842a88351059207847e0852d0b6e15cc69780a30d5204a21d2c35107491e0e207843288eb118423a42cb870e04dc2e4835703c209b462882cb1a2a0ca404781b5206e2452062d07101891e067ac82ce8efb09640084777880a15ec676476b875e11da35cc26d0d710a9e1b387910f361c8c3aa82a7046d1d8612f836703b631ac44e470f84ee422a381cd15108d1b7e3498b0e8c1f2d6452a8693162508ae065822b0189183613881a28b4b0994870456397a614f63658c14897b294c5ab8693162112664f68a770d2629a223cc5c91f89116e3638c1085070a5414142258e0e1c2436a873d04490f5e23c817713ae11e484d89d913ae25e422d89b70d920dac4ea8499129a12f44c5853d08f23d5c4cd834504a60bd41c8874d24d61bec1eb453d88f2117c3f644bd936e095c25e801112c912f60b5847889331a0c4eb447f84ae004223cc9d313ae11e44ec8499129a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x488c10d427f88d619ba0dcc3cd00c1044e042814b02262242094c01506a2478400a83510a8204a43bf839d065a35148d341298a8200543bf81290372164c1a8839d065a17cc2f6907f043a211c8a89180837300542a083510efe0c140948d8f073a0cb4195827f075a1a3c83f821d23020abc09281b884ff04a42cc86e7002a15041a8877f060a363c0dcc457039104a600a8129002a15041a882a90efe05a434f83ad20fe02a430285fd073a0cb410e841900fa174401b864706c60cc4197832b060a15a421080890846116c25081b908ca1fbc244908d01ae049427b84a724a609fa253c4a70f76200c35d87c90df6050c4f98d1d142d200e04c809b14fd1eee91d8da6894f2d1c2538d1d1549129e5bd84a7148e2a9c0ad900724bd06e634f83ad0c0a11449148d8f0372097453e84ff0f76146a253c09b1691072640c92390392129a0dcceeb1dfa06e476547d19bda38dc05d8efa8eff0c3c00a43298d520a54194454184e20052242c2ed07e61a6a23dc69f08f61a820e1c4850a82070a0d5cec10efe07140d58ee48eff3c2c0d78ed48e2709ac0f0835121220faa1dcc3b908091b9e090843709591b7e27f870511b90b363de82cc89b736546ce44a78362370a242c5411b8911ee2b082ec855305b400a407b803e021403d411185da47bc87440158a320054088827b1f96093c2e386b52282010c30a877f055226ec4a389a5136a1ffc4cb42a98d9a27344d689510ae2267a127c9bd03131b344f04111802a04448a88d450dd61964429884c822300542e786eb0a26436c3ea80cd0cb2093c0f2832d094e215c014c9a11322273c4b589530552460a00ac519002a438c0b985190052173c370801506ae144c86d81e51f961724361906d034e181c33184c703123f9c67985db0dcd005628c848502e6121401485cf08f62dc428c86e11f96144c86d8607002a0a34088881109b62e6c51e87ff1799136e5cc8a3b179609dc17591c28223181c09b85130d4e119427584db0826007c08880592119121601485cf0a321b8428990db08f62d0404d816301521a4431f88111cf911ee28c847b02e61b342e7802908f6297427085190dc2144c86d8b611f962edc04d84fb08ae41b4323851b103a1e4223dc5190052173c370851321b61b345b08fcb176e11ec8718b8e88f70d9c12f834305d2213c1c88ac10e9641b4323809b103908b6116864087ff1fa426380a30bb611ea08cc34b147900a62e785190fa200a428c848502e620b41ff87d102320b2c38986470dbd1f4628c880307fe2dc4416845709fa2f3424287ed147912161ff882d012213cc6a986b91682058c54e8809196203a406f811d1a3a1e8c323911b090900a63e8802890071a444018172905b21641ff8be08fdb138403843ff8b9e146443081730d962164430882d07fe1b2c42c8861105a0b2c5b2809b04be046492e8bb914c20d1c389864705de1fb4655482d94c20d1c27084fb08ae17245c9882d08ca200c5628369223a1c1c7a086fb0e661d2c0a3814500fa035c6eb901d092218545dc82e904ee0e4414c82532315200e2758465026e14544018109100120b653084e124ea20b2430c6cb10b221848718b9290c31b2c42c86b916ca0d0c0b18ac510b70bd4427c369109d216628c8513019a1964127832d10ae05ca253c3f3094d215e6a98cb9024e228a429c5930c621a5a427c25f19ee2372426c7d503ca028a425c099013629ca424c51321b5211e2e485bd0bfa163405148458c0618042c682948eff1ad43f487fb023d1c4e7fd846b021212b440685c9061a1a6c34f86310b32163438980a3000616f41e185ed1e6907960f28e3c89a715ec2b7840a805313ac2328173026e1454401846501e604247fd8f85203a00a43bf44a78cb21a5c2cc84a687ff119407983ff061a04247fd877f09a604b2421c0951f9d20fe2298960907b1194881483b88a6266241bc4e1147920d62708a60894f11942898659185e129c23d483389c2137c51a482f8956129e253810b205120068ed865d100120b65c98c0923062982415d20d025920a65dd8a3323062daa15ac1090a2a3fec15a84a8904f460c4a848259fb62782204c34714c10ef61de84088f471e8c044801e8dcf175c05181891d8617bc373456b8d4e07842b5482186ba007c04280e902a1206e17a82ef132920666ed8ed503663ba240ac32b1f19204e04c8a7c815f38bc73980af1bc520465ee8fef16e1203e14385330349124680a8f8f092104661808118901b1304826448584061a6c24285c908691e8e3d1801e9017137c4e748098d7202a207bc41301ed201e171917d0811201604d8b42813f0e1c04f4487a2fa41442434803a1fa16f2400c46507e60bb41df92768f471d643e1423d821a08f222dc10b0f450216042845a842f078413682168fdb2d9440e8bb88fc70bcc84547ab88ca13ac39747a3820a007a3c6c9e50d8e2782398cac50d8e2b02375c8a913791b7e5a08b9b05561b3a307c2710b070de48f8454d8b9e002a296c16d004912f6323842688f30b5c2134447855a176c34240b19c6e3bec0588e76804b002c01283d72136171422f8683192e0d041ad84bd0b06111c3bc817724e601f41db860f0f461cc423c82650f461cc42a6852d05461c1c37d87c10d922fe2296c52d156911e623c8adb16061c1c37d81488c1f) (ReplayFast.packedGroup 6 0x221685f83968ed3036c3b4890291071b2c0b1838f101e1a4c5304881812a375243fc5d10ec11d762ef875c89b71ec437041cd89b606cc0e68e1890fb0da442c45258c8a149243cc2f91c9521de0dd8e4682ab03fc835815490eb09dc0cb8c9301fe41aa439c3070259046e1918fe4800f001c001811a90e3496c6f6486f8ada166a436c575014521ae8158a388ff703fc3279158855b13c42e286ad0c3e325c19085cb0fd20ab47f580a28c6b13b435686010c6a18940da45778aee3e6a3c1c32314e91dce36a873b0fc519f627188650cfa118c03e87730f061d123e3ca8f0a2d10c68848431022e1b02334c7e920da1b0c2ba83aa85331fa441682988af303fc80d8c928a6b186c06e91831ed64302292cc27216e10d20fec6fb2092050425c81fc898f42cc7f64415871e47d417d8b8887ff1fa421390db097e029a1cec73d2115010e3f4804307fe14d4263862524590a663f483ab017a16fc3e3817884f315e47e3426b8ff61052004c7e9073a3fd4334826a80030004292800904f20a6242cc34710b10a6e1a5829a90cf0d2c0a4861b22ed21960a490930cf9218e32380fd22b1010e23280428f8f0b5c3e347b788c61eda32bc5df084e195c6a4486184ce3da240cc8191925207640e874b0c4d170e2c985c30c09189e1b3825b1ed118763138178807b00f417a871d0c39213e42783ce90bb09dc6314859a3060bd47b848578c9e250a429c61518451a2612b82e904ee1a22427c85d0aef15dc7c7824a909b164c051484788ae1b7a41ac36f22b118de8438636873b1fa41ce882d8a4e20b2135c66505ae05e4135482d8bb6145a1d3c26f0bbe0e9a3c7cd450c5915e67a182bf868a0d9c15f43fd9fe60ff42bc8012848b0d4412246f7878e2e521d4c25515750e9e1d4878f074d18b61ad862d0dee0c0413e8d7a847308e451f48198e1a1f3c7ce467f97261b1c5c7456b8fd211e42df8f748ab7177c7f98ebc882f105c2b543538d6a1fa483686c30aea047a087c27d070604dc33f81e306ae43a4087433d9322452c4c742e386660c94157410f860218b4873916f02fe043c82a42df85c6086a16ec69f05be0b742c68fbc80e70d4c19e8072808713b42ad8042901f2c7c3658af888d711ac66b41eb901e07ac57d480f8d961b1c57b47e1963e1b1c58d47a38d96251a3acc9750d962602268c5dd09a11c061b58ac2803b009c00e46e7953a1b2c5624073860201ca358ca3f0d9a297a337ca610d8e297231bc36d032e481a2c8cb610d8e2d922c5c1310e0243922c3c9f314da1a4c4b5458186ea1a8c8fe45798af23ef2268c58f0c0510de4018436884309c4210407b8eb201ea20cc003083110a6353842883ff13440ff44478a62111a07cc33301f104661a181188aaf3514931454d802a153223ec65508f9110e1c0844283e70d340f942b9868a0ae20ffc4c303fd08061a6820080e70d5c039454189c2146a253c36706d6264a20ac7e906b60e7408f84c10d5e16fc0bc84c71afd0e761ad811f0d610446330811084d70d6c31b86ae84731b1c51d41eb8d9a2c720e7d24f1685066e8a88631014500a620a81ea802b00541a8802904d60dec1ce81690fc20c3c11c81ce803b078400e40319ea23872014c015094e00a42c5846504e200c41a8878d0a263efc041819b024e108a253c015005205a42c5827100620d4418783a5236e0cac3f780a9060a129c4c889a1135e0bac86244a7932202744b54437932602744b640298b9e00c4014878d002a0d44138858302d200c40548305132225ac4d78197013a3962141c283132500a600a82710a263efc0cd8421027e00a435a85611bbd0ca604e898e805300541388351010605a4184816d006200a2182c4031b1d0a0e7e3896c808f0f2c2c88046825302140a590cc808f19742c04031802a04a40238547039e05a47f08059006108e6018805923ee3f8438940318592048c1a8826b0b061f841bd81e1095a00c47d28238839f0b241bd826b03c20d447e081cf0af23eb419487e10b06387480b84ad001e08e68f79147067d066e2eb8282808f129c02340e1a1a22fc2023c541025200541a8804701c2172422e86050c020fec2008431011e0224307842108b6066a070c0470a8200541a885c908ba02d4302808f0112163c30781a108b606e43d1846d01c20b8c83f8219024e0c12023c5410252005411c84210b920d442c18047024218143008437033510861a8812b010508e62a08129002a05a42e483510b061eec0b685cf0472114421080830e62161c36388350cdd10862e785c906a2160c3dd823902da0c24093855708ca13ac2448421231d155e22892291dce17b486186e70e61108e27583bf091108e630286010ada166c2ab8422841f399c05b8dd28337066c25640478b92083c1a885830b9e04ac0908125073a020c83f84ad06560cb40cd821d0bfa108411c80471f191eee0d090990ae617f23cfce29036e395a3bfc121024a43343d146e78b0e19be36386df16c9161e5f8806716c244ac5db427f84fe12b2257c09b013229ea253c01502d202a2211c4570b0d0a0e1bf853483373d8c2ba84ae80830474090804108b500760cd8283003a0cfa20cc007101d0a0e142819d05050cc630d8aae827f04fc6c7810d0f3d0cbe25f9000860b0ccc06a875880973bec0258f08855314ac7b2420f841e)) (q (ReplayFast.packedGroup 6 0x225e27f8fc708a61c12315cc090d8e3012008c01509fe25fc4f28fc700223d0412987910aba18aa445c453138920ee1e485fa906325fc12a85f6902b09647f646bd808e0c4c00d86bc8ff7415c05146bd8d7a00540b691310b0d1af600a92690e623f2c86185d10d7a29b23e6c6010c061c9e2c6814c8cef0dd42ea86768d7b25ac44b8a90808f00943938313008e1f3436586bd22521b8c2a68a6111362c7a3e6c04722521af4371854d114228f235ed1290a9a20c436687ef163644a4349824e8853076c12a90b0808f10a469a854d0d7a1b2c8a8912906e613fc371880f1812076c12b809d1f8e137c2fb870b1e82174439487910462065428d845108a62fd42cc8047029a17ea3b7c4590dbd1af68948d350dc63f1c7a08791246a036c375442986b244a428c86e10a2615342148fc71e821d2c3b786cd1636095c15f85f705ce17440758f93102a1af23b7d129246a3f1c7a087912252036c12744298852332a393c01b22522adc894862d0dc61b9a316ca9d0d9a2b0219ec4df155d0c4e189833d164649a459445a18132115c1b1c2631ba90cf619e83130d962ca41568b2a867b0c4c593801b14de260c19e8ac70a9a0d8c591816d1412138406d87911e82324c59083030d8e091459543638626222a19ec313067a1c54504433d86262c9c366816d16450c4e3b7801b067a0d3c18985a11a8a0e9430680150a9a0d8c1408a7d16ca2ccc3fd8b4e8b431f342d084e122622b4c5b28991188243922d0c16d142e452c2d0862d14321c9c5088a0b06ee1fea3e6d13114f91e761b780ff10a10c4e19e876f00360c4c3098a7c8e4f285c8ea8a0e86270d3c186861306262642371c30d0faa1b8c31c85d703350cf63b7801b0a320cf40b9914b085a078a19ec01b0a320cf40b947118e4e261a19ec01b0ede1e7433c914b067a2d0438884570f991fe632c8c668f9b13fc28d911f0f211e765398a7d0d96184c53f476f80361dbc3ce926906120d3c4c885910627020c122816d04a62b4c04c845706251e769348a7c8edf44a438141e383c62d02388c4df169d1c0e5a086cd16c1033622b89868037006c066870302d22c8a381c16922522d02362ca1521da2b4225dc76f21d9006e00d80cd097605a42e78b708977006c06684bb02d2265a308cae30d8e2b7a2b2ca230d8e289a25dc01b019a058c0b484ba850f184414344bb95b21a4c50d441b96e61b1c5b742ab833e1e746e3423588ae20ea00dc169003508b604a82d48037033411a88a5004a1c443fc81630aca0aac1a9801b147a08b412742d58836048c76b422d89c22e6c04d80db0c9a08b43c8401b89f226ec51d8457013615043c885c91efa1dec00d8bc1078e240c40b85d109761b12155c56502c61fe41a988a5106626f4155835306ae0e2c09b8b9b0d8641b404d80db06da17442ed879105aa1c0a362c7d90d891c460b488a68acb09f417f81070aca1c443e6841a914f03340b18831a25220c2452c16302d200541358831906226f2451c5951b15225e1b68676873f11741cf4831947a1a4c57c472d8f22036a33bc25903b613ec04d84571fda1cb439584b70ece036a220c44110a908d6066823502d219da402c64d136119de33b8268845b1ce4391825d05e608b441846778a3219dc1ab8c970dc119de44b869303d508d60b480cd112e228c4528677173a26fc270880501b61e44391825d032e225411a80670ba22f142cc8ffc914b225c4df869315f5228e066889706ea13f44518025114a19dc6a28b9b0dd6193c2ea84570d763ec42a048a5914a44a437548a58d2644a457c48a3802a1684450c80f11371a4c375489782d2225c0b18238912f058c8988a3c912b115c04d88f301b5224e324864f135918ae31589c484030964100489188b2146a447c45921d50f161e284ac91130d5c14041e38d962d920c4c1e30f8503360c480cd1112222e3668b269113062406686cd22522d820c4c0cd0312222436586cd1722267c03c8a230d26173c56f488983120334443c6cd171d062689481888ed718543b5488589c2137c5244189819a06240b1825f06ce03341c781370a321b8436687ef0d8641b41c584e10ba2176c22b84fb01361a4c58d801506ae1c0c0ec82370e561d9c28d4883963643b452e47ef8d9a2972153c6cb1345033606685cf054d1c9e3658992819b033415391310d960ab44d140cd854e03348988ac70e2a282403c86cb16551c56270868ba1da03be37d879301b5033615391310d9603341568163144d033615391310d960e3c066802509c21a2c7a486c320da1744323869301de2b5a066c0cd0d171a4c571420183b60802319ca61163e43b44f242a7854e18cc594467786ae0c3409b838304fa1a2c87390e902fd18ce18686cb110a2d92189cdd5142d0a9e153831313410e7632a87148627097c15d86c31e921744836864716d2026c1778197103a08d4189839d0e4d0aee3658b92854f221c319888281df026c22b825f01b61e44153872301de0aec11a46338d96058c3fc8a61068e1384365825f06ae0c341b385c908ae026c06d87910f261e543cd87230df61bc43aa92411e6e03241c8807d01ae31c40138627036e2ee411881d919410a0618686330fde49b434d86a10502163433b4883910626844418887861a0e3c44286ea9107220c570869302c62892441c7f91105) (ReplayFast.packedGroup 6 0xb440408af91cde47dc0c581f88103177c213838904da078468c82c1010247dc16f85fc85a3093c22b828905a2111c57c8183067609448fb818b08ba3b0219dc33b0b2a22c2223c26d1ecd0e5e7a0874b05ab0d0c17a912c83db0464127862d09fe1c0c82f8f410e961c2c36d80a9013204cc16a81ed00160e5c43d8897096e205a0f6c703051200547e58af904e625bc5cd83110692076c7308c8503d90e5e381824f08ae18b428c8173096248d436f42d584be148a116c6590d3d04fe25a88c70f15046608c801521be196409f822712de09cc144822c844f18e42eb87d50a2616642c982270fdd08b634b907b09a9046634c8449045a3ea41cb83f90f62069c41b811900160b544d78b2d04ba2e54208c06711290fe6293845d11450b568368647072e17043d884f908220bac36185d120da191c1cb85270a561ec428d8451019a195c0cb856304a60b5439f809507f1104629485270f221e4c39c86fb0ac62834245814724be0fcc3f2422d88221b0c2e887b1034e112411689af16662284133852301361bb2116d06d0c8e1ec408c800b09f2111c17a85e11322065c116881c8bc30bd413384230e961ce42b18a1708ae1502208c00b0ea61784208444980160a2427981630ea61d9c2ad84270bbe436c2f186470ca2132c0a685250796164c2fd845d2106112416389af15ca1bdc5ca80990306019c7268f5b1b691126549844914c51d9e27981630ea6002c5cd8b4102aa2a723a9c00b051210442ad84270bbe436c2f186470ca2132c0a685250796164c2fe85fb04a61174841834305ea1d4c1b4894307223d0c45e475394da2a94224c18324e1104627c841112b229f454882f512d6108c1b3819704ee1d2c3a98f7d0e721d9c2b182c3092a115c06d809b096e11222b1c2eb0e1d111e13b82f50f221e6c39c87552116108c133899088230a242238991135e206c2084447888e099c052452386860bd429144478686216c59944238686459a1e5c5e30b52158a1cdc423203a18843e642ed8b960bb425683cb0736028c191844688a7114c3f648c393f61fb457848b7a13a497a443c8a710b218c243ac071179921365128a2f13e6285c0aac09d02a9195e0a6884c88230dcc43a41e9a15610440f4865687770eec676484d8c0218142eb884c8f8f2f3c3638bca85770aec5b84225992603fc0998343014a0ba413b82248d7f221c5b845b183b61afc2d84385870a1fa47c987c70a2e12fc2df86ac8fb30c9c83646bf8ba210e43ec86be912f225c43d4891940a060c512487b97861b345f8468d89921a32234c469140d20be3648ac0905b17147e247ef8cb220bc31c4155832e09dc17581548aa3060c2a8415586de05523d0c4df1121194e1a5920088531fbc51e41cfa49a073a20cc4e50f410e7e1b68428840b17041cf4027804e08120c3c187083100862f3802089370da424d401189260042235c5311059111e329846a8667149c223428786262c92023c289008d034e0698286831302240c44031866600c2112c36d044904be1a3812e8c7b0edc92f84cf01ae01f431e8c770ab208a231ecc7721aa119c31e41f983060be4758402d805a387c0fc8e0e805b3b140168efe9003015c45b46af85f2060c1318c228b471e4c39985148af71a8c4df45158692060c28a455184c60be4831451585d646c2254c3212341126e1bb83731685122e1899183167111a60c18a268823177c6a688c30aa2158a078c30f01e108a68898f8481e321ec1cb409f89d6122c24684690782027a071c11d01e2038c04f41378b8a19a208ac4650a2a04242548fff0af604dc35285a3082202f408a9277056a08a424d83210d5d128627581370a2a042423284a91ffe200435584110941234e4aa89470d922542468d18313461f0457148cf84c62552466c18313e916a619d85a8919700e488448c985e6435a462c8c52451082e1059012918f2f4c07f8b9a8f7303ac1ac813504fa0e043dc8906918b05b491a48c38bbe1802460c34f06123e6211ec661047922fe2708a04917b44744d748bb84c6031a45cc45712d522de80b81a50ae6102a455d017115606921e9d043031e0f4a441c88313c111de1ef84768603138452e4249836a09f418084430492053445ac33b20ad18c63188bcc9167116425d48b1829a317a457c4df10a122b65298c93145d22ae2be84ac91532f0c3658bf4897712ec2a047cd836a1f32453ca610d9628f2318c6cb18110e6622186310c460e6419d814d036a415a452c3e31e39228622b89ae906337e46d684951bd5083e908820f24a11f6e26090a08f731ee41cc47ad9d1e125478c4145869a13840a2427f84fe12a22edc4df0dbd0c2e1bf81a31ae60c2c34285d70bb617bc6b580a28d7b10e42fb40478022011c934800a80231af4023831300361eb400a830906e613fc0b692690fb61eac9148831114202740ad87071e821bec3c88011245213fc8768d1d1122191c6338afe914305b400a926906e613fc21b815b113f1c1c37d86329063005493487db06e613fc4a9905f012e1c2c7a087290f2220c441dc77d140920c69349229140e224412c8fed148e17442cc845d1076319a3edc4ff0cde1f843ed878c8f5b0054184834f0a261eb47df808304d6227c05485d10be2094c418837309fe025c22b88f70da201f43cfc0630f3d226e5dc86c7176d))) (q (q (ReplayFast.packedGroup 6 0x1cb2224d269245210c427c844914da2abc16d88b30c2a49bc55244498416404c2ce8b0884030384934820113e611241d28155145d11261b19269000e08044f9883b14c10806070836309c20804218c35104e2045c2e4832d043a01f407784ce840349a41b18201086229b2100c4f9041608042d5865b11662a92218d0131e821e4427080db06c503869348363000e19bc2c880e102d21cc2070c00711ba1c1c37d91830c561384003828911ba1c1c37d863d0ede0382210c1db20f90e2e40289e286c70d8c00385190d0649a464b85c503ee173c1f2827b0e220d0480286150eb20ee416d81db004a1084201838a8843460c37c81310ae215ec83e440f860e0ffe0bf869e87cb1e8c4aa43b9936a1b2c4e8438b93621b2c4d242a18b6a0a848a9850086c70e2c1b143a38b320edc3bb8c668717001c0b486ea86c70d8c003816d0dd50d8e00382830e0e1bec4a99183139e252c267807d24be035c7a0879109f6146c228918d11150a0e4b58283034e0b3a19dc4e110e90c0e27786d285bf237404b8373098d02061b780ff01010b4679c84ce807712fc264917d007612220a3c1db0b1501c627c807081031e2c25a885080f318dc2b14007800e05a403c400780f249a403c8289028e001c1d38081046f47dc1d3826f02da0b42003c00705be25ac0a384fb132202a40d3837302b61c2c394870700f20c0c0b68079048a25fc37d81db04aa060c11b85d11f7e12fc26582891106149443c42df8d32051e0038079135e25ac16f84271092191c00591ed028e0b9c0ca875c85bf001c4b589af09f626441b681a702b61c2c39482df073e25fa16fc96b02aa15320d3c09d1321045e1a8851c800f01e408b80070206069c13783a723ee0b462c18fe9064a0ad2163c07f07c90ad686d84cb097e109c33285df08d6053471e8fb7086a155428b41a780f2045c003810302320a2418181a708ae026413c836315a509e622b822589c21b7a0d3c103023202a427d846b142e281422b809920be0dcc12c81db085e1c2c2fb86d100fa1ca42e8806304623efc3428195097e132c332814d221210d4613879719f504664f98a7d0d2629b2081c3510c1d001e08c811700f2001c21388490482191c081800a828f09dc1b785788207040c22b8099058e0d8c5754103858e28ba003c079023213fc00381170206051c00590c30ba2069c5998a171c761c1c37d90ed15a5069e82f8373012e1c2c7a087290f2220540f64147851221340a38b331926152c38386fb0d89051e10581a6820701e41bf90ef0152046408b82890a9a09c41228421109a0b9c0918147166603fc8f6864708ae026434281030bda39020a3c34b09c213fc82f87070df6051c03e8f7e823301e427d8457022e27cc08c8ebd097629b208cca9106fe02a48778a7d0d2645541388a6c800f1a6403c833306fe001c2ef826f089e0e8a003c079061e046403c8245015215a40058117044a09e422b8099000e0d8c5054007851203fc64987070df643b446682eb1c9638fc003818a84f3002c45f8ac906de03fc22b8850844b097427d905f0e161ca404b8373048a0a2411281db102a08c42e88fbf097e132c0c184570a4a1b440db8e4a844b417c7a0879103db22fc06d41a782aa2baa08cc11700f209142c38a7c822f05b403cc11903da01e40d382ad022e26ec4a38225026e26d2112c7b70ffe00947e589a4822f04640d381ed022e0094361906d0aea198c0bc80790569045e09b80791066124c3d882ad09f21b0c2e8906d0aea1fa42e785c503ee045c3048673233e025414684571fd2146c7b78791081e3df422541a782321b34168822520da1b0c03c8575034e254413c89ad1f960a6401289cd0cce0b6a13cc7e904ee0ba40fb8615017a470c4e6422585a21b3408c87e9034e25a411289ad1f9611ac14c8025139a09e44c790db08f20ffc25f85bf06c21ab44a8861505b509e67e387070df61a0c413422585d20b4436681a712d20894012854d109225f413c898e844b069c16886cd05d225a428c89430c8e109c054898f0652089413c8c8b1a0625f2168c6cd0232069c0f687b100f20b4414c84fb05be28545a6830188ae1fb216fc1ed0f62046403c82d1233e0a343f487870b7e069c3668299110a1b0c83685750716097c2e78fe903ee10c42a9856108de225475181c71df90b4608c81ed00f20b4401286c320da15d43318179056b181c2a687b1051a3fa43f4838b03ee10c408b845d22260ad2168c1ed0d8641b42ba8119034e124c339860903ed07e625e894283db046428c8686834f0ab408cc119049e07b43d8906d0d861c0c32385d10bae026c0fc82d10fb20b7c0d382c10f0d0b7e005824f10f60f1c481876d0db61b643ca9215096a036a168c24f002a058c57c86930851069e08c81ed03f22e6c3d881a7049e1c0c04d845705120c4412e819705d63ebc2378ed483f3046412781ed0f621c0c04d86c30bae174436681f9176e3f2c3c3816300161f6418082c10ed221ea160c59508ba0ee20fcc25f06ce0d0c04d845705d21bb41c8413f8016093c316845717360dbc09f879c83db0464127862d03da3194424800b084e191c04c8457051207e443d82c71736020457c8bdd00ce098c2a886ef019107e608c824f0c5a07b463288490016109c32385df071202641448bdd058e0be45cd846b0cca) (ReplayFast.packedGroup 6 0x114072805b1f4a47dc07d921d03161efc2cc865d034a0aaa0c5d1f71fd20a240c584fb2452078c4f983c50df61e4c1638a670f4229920f1c4ff012a48a41448fa523ee03ec0c590d9025a03f40ab87070e121bec39e83c5112228bc13b82eb06de3a7c6d981b30585016e70e90a300b620aa072d22912a6273c4d780dd04ee0bac45b818312fd01c603880e100ea09bc0b4816d01ee0c3c016828901ca166410282cc81cb115c07289f303c60a4457f41e389f21fb44598a6681cb48a400384570132036c3c887930f2a3d0437d86f1059e0c7c50388cf2436291a038c0e1005a05b49148953139e0b6c038861524de222a070c00701ca15340b6816901c10396003878d02da19bc07b87e108ae0a4205dcb9b0d962ee2016c02d00ea1ae400380bb005a039400586eb02c61b9c04c845709f6203c13184b10a321b8437588a90922019c375875f22be04261b48b9a81cb001c05d880f03060a246d1802d0926146437086eb01ca22a40338db71d5e49c205dc16d005b01d4003802d0176153413680150a320e3c37086eb0b923f14454884f078e099c77c40bb805a1b2c003838f0dd618cc37d8793114e138406d402d800e00b407b88a7106e146400386e10dd601d4136854d002a17247e288a908ae213c1e380db1df21e4c3ca86fb0eca133c92f807d0176035c1f783af045103de03a835104da15340038169083e160c398866f1136138464987070df6133c03e8546805b001c01688a70dd6203c87686fb0f2620dc06d402d805a002c03a800702d203dc070c0e10cdd03de137837b083e0c3c2ae8325092203dc2c9858d090a17646a440f78d421a7c3de862f079206d47db40e18fc21cc42d0878c805b0384003802d0cde254c187816913e6124c0668a4501320a8c3858f410db61e44077c817096e036a016c02d02d2138407790ed14da112c151402d800e1e34016897e81c301d400380e10cde281c187866f092609bc0668a47109e0f1c4678ef881c3038407b830f092601d413780cd109e001c22b84e109f20a2425d851b16021e4c1e386fb1e0e497c14782931d7641ec79040f781c21384003868b0fc10386003878d130200b6187816912d6001c3c6849300ea09bc066888b0059033622e83a2805b001c3c684e109f20a2428d87910f263d0437d8c93099e497c4d7807d01ae0a841148c27005901d600380e1019a153403a83c103c6450424c86b50c2a03dc3658b5105b6286207bca0d05b62ce203ac0cd0b9e0d8c06680e1000e01d4348863109be042203ac36300ea097c1b380e1000e229c44384e101c2001c06683630b92115c04d80f680eb03342e7807485a3001c16886c714760b6c3e342d1947e0b6c5e74075819a03841b1800700ea1a4491a810982c6211c373407581c220dc00388a70a321b84066854d09f20d8c176837500ea18c419d918305b6116437c861511521f142cc8ffd1a9e1a5a03ac0cd0b92146407080070dc215341b1809b0baa1da4454808d00ea005c035874681ef0b4403e8dd7082222a2066c0e1000e03dc0f180cd0d9604243418a18880b0ba4211429189f212ea084c0cd0d96001c07080f703c60a440fb926b0c2a2d442b882db089a2cd2066c00701c203dc0f1868301c203dc5068363000e038407b856709c2439437d87930dfe1bc437c8f4100fe2d0c27e81e30522171435981f724d60c8430a8b3905b61e840128b37080620b45968253019a38ec063884314e503de084800701c21084341880e81cb166422e808d076e03942028053010e3f3407b918c88430424341810901c2001c224842106c60d2442d442182121a0c08480e1000e1084224c1630dcd1086176877d06c50bb6070800717c1042607084210d9611244fd8007101e13f414883630b8a1acc0fb84f124d60c8430a8af123060b6c37c86fb004a3d043c988dd0f42298c57781091f9e1174176828d1fd23ae2224c4210cee0d8a210c0070842112450380e1000e2bec14881f724d61854585857105b62bb4226c40300491126224800701c228fc210829124d629341b181cf0899053e5188469029d113627d845709be146c3cd87550a4511263498362886307dc30f8c97064a172c93585c509fe237416f87071e82174437d87910b7243b40518a4d0b1a1e842fd845d148d10861b1800701c2203c34988a685230384003829107830f0436386cb167d0f065a186cd16c50a4600380e10a321b843418363000e03840f58693047308e436586b084030a4437a80da81c305b407041478c8a41e40a840e182d203849348363000e0804005854d028e29f450b844f08062b5459a8c9121d9051e2018363000e051c4f98a2f026623743838a610b0228120a3c40306c604c4270834b028e0f0435183c50df23d0446e8a91084229b21e2d0e523062c221e0c4e1000e0c7c37c8f4111ba2b1218fd0e523062c2a0a3c34b09c2100c1b184310d460dd418f8a9114da09dc0a3431f89fa1194275834b09c2100c1b188dd012e1c1c38586fb0db64394267925f15d601f406b82772222122418f8aff0782076422c80a90f8634742ea845b0c8e0f142264431800e2b141b18007113e2372100d2690402285c22484e101c210c41b14449a4d2001c1008a7d06c61124227cad3188243b2224c4e10d162b52100c0e124d20d8c1009229089227cc809844b9e82)) (q (ReplayFast.packedGroup 6 0x2dc2022c02d000e011418984272156191c0408b68808b004c36f801311ba1c3404b802d0266004400384b916e22b8403882b90ba23fcc5b44013805a004400380450c26021c00a855b004a0c4c0098373085a0c344e7808322b2191c633888a810f00b402286130022001c21686e3004a004c4e780870626109c8558647106a26ba043c0830022011401686e3004a184c21689cf002613fc1b981590e121b6442a89bd12fe095c35e40838022011401686e3004a184c21689cf08c6004c40584ff0266146c428879106363d043bd87450882055a009c0fd01fe004c4d74045805a001c15689a0805b00b42e7802d2252011422b802d0d06021c041804509fe12ea043c011000e286c3668a22810700440038ad90d9a2b7a038c25905bd011601691290022001c4cb86cd133d00b60a98011000e1afc0168357008a177c1108416808b00b4008824f000e0c4c22b8011049e237400386bf09fe01148718428808b3d043c88540805b00b44248011049e001c35f84570132011486d84bf06b203ac0a8807d004a132421386470712177c27f80f500e2020c17382ff0246342c9108f7b031e021c76682b3212e09d412991eb021207d2041c35901d63e3413e8d0b07a501c6008824f08ae011400386bf01ea00940a9808101060bfc0384083802204fc3668bb680e301f400380110d7e093c22b8099008a0d6427f815301ce422407c827d0dd204fc129836903e901160089260805b004412784570022001c18986bf005a10a4075835921020044127842f048e2be2016c011049e001c11283128033001c3084011a4d200641c78007005a0d3c02280711182011c008801b06260c243988281118a020c30683a504e20cac1968a9102da27cc372809d154a1efc2cc926f219e188c0cf8d7104ba065c2fe82151c29027627c845901b61e443c987950f8a1dec37d87750de2050c5628aaf01ae3e743278463055e08ac24b861508ed020e003802d1182006c038816d14da001c01688c10626011400d80710d2627ca038c02d00e2011400c8007069e0c247cc831311ba3d043c8838f00220a0446280da80e301c40228007005a0d3c1848f9906262374384873d0e161ca404b8011008e00643f0827108e619c444d80ff04ba065c46480a10c9e3072038c045000e00b41a783091f320c4c46e870b0e52025c1b98011008e006412c81db041608c40ca816d0cde0a0452580710c8228ba038c3790a42218c2664045805a00643c682a5008e0d3c00380110502273c231838f118a13e400d82830e0e3d043ba87910a36114444587bf0b3249bc3b58776805b00b40b48007151500b600c80070cfe0c3c022802d15c20b240b6831304f22892016c007005a05b4512402d8032001c02290ed0df23d041518b92803305b4934801900ea001c016834f06122304041824506260464054825311ba025c1b9870b1e821bc43c8845711ee03240f6807d11ba1c2c3948373012e094c0ed8231032a06dc0dd879f0bf239c2016c01900ea001c5128a8b005a01c41208271062602a404b825d1ccd01c60038ae0805b001c03a8a8b00fe43b437c86ff1e821bc446e83131092002c6498b69074e025422b88ba803349a40168569001601d41bf8117000e01c44b88957054a0c2c216831307fa191c4bb8373003225ca03ac0070f62006a038c02d0ad2002c038894b066615a41bf8007018a114434c809d062601d44ad883f061635cc0a6859907f214dc2fd409d86fe09bc0f4407580ea1c2436c870b0e5213e41bf8007013a0c2c0d1864704a6033407f849d08760e7a066c9a708c616c204ec09d1329031627c837f000e03144ad8963054a0c2c0d1846306260ff432382530a36076c4ae879106da065c391877b046208cc2228496818b13e43828074813b02741cf4075800e324c0628995054a01d2062c007215601d67e3831280e30c3c2b4894b000e14bc21680f1132a256c1b780ff019a08d4428402d800e254c022834f061223040418169048a011c189825312d613ec4bf81db06e6069c016815b0df21c340a2872b01ae0e7c1188071135e065413e92251cb901c602280f3118205a44b581a7000e0c4c1b98309048a25fc1a7808304a60e7c7f689af0ba241047df87b322d1011600389a0805b25ac0f7837f1e82324c4d7802d046e0e9a016c0070626069c0ed82550629001e0168683000e01c403a802d018a155c27d80450b8a07dc93585cb0c3e06d447f80a30b1a17ec228845d11861b2c5038b0b08a62c02038c02d0d0601d401680c50aae01142e286b303ee49ac2e583230642185430f81b511fe028c2c685fd0bf6094c228807101ee001c07086cb09fa20cc25d851b0b4628a2070c28901ca03840a740f7860e05fc63940e5947e038627d84ba80e3001c1f2807107710316022802d000e03140f5854d0d6a171c31d8615215a13b411c82d105b61b2c3668c0681b338ec88e8b9c818b01140038269005a1a0c11c90ed0dfa1cd437f871f0de201fc0fb86150b8a0d240f7818304c6308c17a80d9053a03743e3865b111e48ba022d269005b0114003802d0c62038445381630dce001c06286ea81c313ec00383010dd5031626f80db0f223d0488e82a317c101c627d87ec80b702640628e3a808b038403a826f06f600b4144816d083e0c3c07b832306820c940b480710016) (ReplayFast.packedGroup 6 0xd7404880eb000a09b40138123024204140428019042e02d42db85f308f5009e2bb84ac800b001c0b791410116008c296809f003a024424880eb02c60d741c680df0246048408e8105010a0544261807b000a45e48ad915d0d360d741818105026a182c3ef80270081037e011852d01d2024600e80230a5a027c001810b040620341ae8cb101221a442e484350fbe0f0c2aa869c8117008c296809f044e32c41164031800e46ba00ec09f06ba008c296801d03c2037c33080f504da0eb443480190432022c0a58031020a4332018c26d065600c207ac1e100060f34035880704da0eb410c40df813e03e4011852d223600740f0835d0406203406f8151022604a4195826d1c3903ae003816f13b900760b180230a5a027c1ae8135003a03ac07a810d02420474082838d010a0544261807b0232129408885930779046607a809f01f3048c63340f5800e008c296809f02c6450400e816f01ea191c33080f9021345e48ad8109019a2af2084c007167a2a6468e8bda81f3001c4c689df1a3a259a07ac0230a5a027c07580e98406354c06fc0e901be01ea075c10b00d60c140dc401d804614b404f85130cb2446c00e81230ff100762558203101a11b400e40db9936028a04fc16f013d02be00389dc813f001c011852d02c6027c8a08cb101221a446a988090a9218fc09286e11f96469405740cd800e2e2c5d98c43084502ee0038b5c813f001c8a089dc8047027c05d914b0046027e05d816f01cd008e05d80eb0d4a058c01180db013e09f417f8822813f001c05d816f02c601a4144809f0199036e05d816f00d20a2402381351e9a027c06d40ef8caa1d8a05dc16f017605b407740f18b320fe416640ef800e03c4077868313ba001c1b581630a7e2af2077c163000e03c454c80ef172e001c8bc885c81df001c5ec80ef185242b40bd86290b66163420740f1800e03bc02380f10d06306c89d8007215607e45d940f1800e2f643fe8bda81df03bc3418007048503be0b1800701e203d40778c1917b62afc58c82f72412450a077c00701de1a0c07c40ef800e03bc55e8bd9182e2c5c1b482f7228503d6003804706ba078407a8c1b1852171c33d40f997662af42a58c1681eb0d740238135082d03c6003896713ba276c4ef80ef0a9626aa077c36109ea15ac023c16f008d039e00386dc81cb01a413d40e1800e45b2034c00700d1036e00389dd019b06144e540c5800e081a023c0470176001c34186dc8177001c3418b8a813f027c050c00700d2259c4ed82bd1355027e0038b8916ce0af4543404782c6011a04ec8930715021e0038e6c81071b6421f849e808f05bc00380470d062d72040c2650079011e0b7804680eb097c1b38cf72025011e003804706ce1a0c4ee8abd072e404a038c1db0fe9011e0b680070d0605bc5ec4045829a028c2c985fe805b185404f401d9042001403d401b83c20e043da81b504da07841c087b5088e067400e8295043100661ae80851ebd00564b5809b14f9004e04c81a68023026c4094007803244a40038015002201c400c80130036155c0238387005a1a0c04084570522009413188811f9d004e0098011000e2a343658a80805b006400a80110a3200b200cc011000e005415d80130dce006c37582cb02c6203c38a88a6802b00548948019000e004c03a86cd002a0ab45444015803201d40098011000e2a2c316896b085a0cf400a90ab0ab62a44536836501b61e6c3aa913e802b0064009807512d6001c189825f00222a2c316842d067a020c02289f306b203ac27980148107004c03a88b8808b00641a38007062600440098075151618b4371802509f210b419e851b0f361d541fe86271521006603a80130022001c540912900ea004c0088a9c802b054403e82008027004c22b8044802700548948013000e004403880150032155c02380450d0617140fb85cb0102187c0da88ff0132028c6ea858d0a79011e0088007008d0206008800714361b2c5134019800e0064189407188361b2c3668b90803300540098011000e173c00c804795c61b2c56c40198026011446e87070df6005434185cf00320044003825921da10c43658a1a8033001c00c90ed0ac90056008800700260aec28c86e1008a011c038880f002a1534871888904da48a4039879d017501c60098045008e01c40058011000e0aec28c86e10f5618c426f8047047a02ec1b7830d09fe12ec28d8851114e1e5407e835909e603ac378812d02a2018c03e8263019501c6008800700260aec28c86e1008a13fc24984bb00e2229c1b483590f720a0405d863101fe22ba038c493008a004400380130576146437084ff0976229c1ac87b9050202ec462879c808f004400382bb09fe0c4c46e8f410f22011c40790e30a82229a023c011000e0aec0238313041610bc82988a6808b004c00885190dd600b613d91310022001c15389968027004c86d84cb005a109c32885e30bbe0114186814d217e0f2a009c01308ae001c1898045005a004c216861300e2091c03e86df09ba3184914407180260114016842d0c26231436f4045805a0ab4009802d000e0114005854d21be18e418985d100e22b82022c01308ae004c0168007008a156c18980810bb62e02040c013000e00b4022855b062623747a087910e161b6c04b85c90102091c03e8dd701de2de2040c011000e)))) (q (q (q (ReplayFast.packedGroup 6 0xdec1a882711072074c067833907d61c4c711917b0411033e8be8193006e45cc0c8852b0552349c19f80d3019e123a0e9c1e1018901960f08064800307e40ae8005051e0d2c098803d048e0a4403c81470c960dc41858277054e02ec15c825d0fc61dcc39d873f03b207740ef87330e2e0004032c181018900061a5827705e646c414b81d303a218642c2806500010576123829103f201e40a3864b06e20c2c13b803d01f20d240c1815d0176076c120877300fe04cc1478165029d057601e8291048e09bc0ae816d051d05760fc80f90306098c13b82f300fe219c1168da31d4501e61238277007a0a44179821701f20d240c18079044a008c326828f00fe090405d87b102ba053a120c7e307521c7c39f407986fe144c42490c30d8202ec2e8864700f1085e1bf824704e205a412080a9017643bc8aa403d848e0a4417980eb04ce00f407c80e703f200c43708173066e091c05d90c7035d00f6148824701ce07bc075826706ca0bcc0fc8031051e14d403f828b045a00f41978750823f170c0da8844814302bc934834f0087010c018802307ae09ac13d404382c6009c15280a104860614102827704f6010c012864d23d604dc10b40a182f60a0c15281f70c2a09ec3f48571040a047c89080a0869f0a0c15282ef06b20d3c0bd4359a29600c21a7d131040a09dc93581f723ba090a19ec09b02ad02461338090843b03e403e82ab043903860708200833f067c468822a8143061413582430142009219dc06905f107f6098834300fe07f219bc26d07410be6018817285d3489c17482f91bd50cce2958336866301a4018817300d200c414781f901d6136c3d88307028e0dac13382f510b208b419880f91b46060c758433184da3baa197c5ab0e2e196c2a8814c865b01a4018431f82122f0a189c31302ae0dd40a5431386d60d9c09f430b8d46051a184c28702b6460c11a4303868e04fc0f6822b04be0d9c74d430184ea0a0c0bd84a70486216410242bb8402068c12a82370ffe082a13ac2bb0506096c1504239859e067442c8244838f09e413a8859047106be387874f0a4506b60d78da91cb606b472841af838e36840d78d9e838f071c43b42f987c237c2178cec124ae37bc6e142e987da229202ec3f500ba43c20f9c36510c107c617482770ca6138c0f881f308090bb60b58956834f0bb44f3816b034d0bb617689fb140a0be450186c9140e0bc44fb8185001209ac4fe89f9057a27fa17cca05034e3d5c4fb82f185da27ec1b4853f12890bb60b881a683ff06e40c181fe81eb09bc93480ba81cb03d456040c586a209c48924027818a0394013806905a7002405742c784be0d1c098807f03fa07e2062c2c7018a0b1c16982c700d2058a169c2f100d20a92072c2ed01ca0b4a176c28300d2009a16fc40100660f0a003c0070f110b6e003886a85a7001c20a42d1800e1522167c0070a850b3600391788597001c61d42c9800e2ed2163c00723490aee003915a8573001c63442b3800e3482155c0071ef10a9e0038928854b001c4d542a1800e263214ec007159d0a4e0038a788523001c60b428f800e2962141c007137109f60038b3084f3001c5164275800e2d9a134c007173d09560038b96849f001c5d84247800e2eca122c00717c5090e00389ca847b001c5554239800e2e9a11bc007179108d60038b4a8467001c5ff422d800e3002115c007180508a60038a4e844f001c5e84225800e3032110c0071541086600389ee842f001c4b34215800e2efa105c00717ad081e0038adc840b001c4ce4203800e2df2100c00716d907fe0038b8883f3001c5c541ed800e2e320f5c00712f507a60038ae883c7001c57a41bb800e2c120dcc0071629069e0038a008347001c51c419f800e296a0cec0071481063e0038a208317001c52b417b800e253a0b1c00713b5056e0038a1282af001c59e4151800e2d6a0a7c007157905360038bec8297001c5ed4147800e306a0a2c0071831050e00389de827f001c5af4135800e2c62094c00717dd04660038bea8227001c4e04111800e2d12086c00715f9042e7588f0d035e3b5a084cbf10d922fd2082c6a90d56028a076c5c503ee0cbc3f391088063001c0b7868313ba05bc018868301d500c6003868302c605bc0208005004614b401880ed2222124408240318d0613cc0b1816f004614b402080050062144c32c90df044e1b0434f801d064204ac0a3830504e64252018c007157a001c9048ff701f204241328593021600c4618410b8cc20c1c086840307021a6c4468642820b34e40824109800e48243eb8105806244bc07cc007162d03d61988a8a808305bc34186e10082008c2968fcb062103ae0038bd8810b21c40428f2507d23c52042c3ed2489013e0038bd716da186c5e44041800e1a0c011852d010a1a0c3708007000a008c2968849009e3fe42a48040809f144c35381350c7e13bc076846505a6120c2af804f03fd03a60038af503062db200ec01d01bf001c63f409f800e474a048c00715ea098c4dc408b800e01ec5df4085a34a3f2c370407b800e2fac3648bee808325bc1398ef2804f001c20a8bd705f22db200ec007137225ec12b898c800b05b40024019800e456c59e8b970d9e2f6a002c16310121ae4003816f2282022c011852d013e001433080eb0c8e058c0844005803a4504011852d013e) (ReplayFast.packedGroup 6 0x37e0b7807a81a7007436480cc80f7044c034838f00620b3c089808b01a6099403d814d003a00040668299025e091203dc14d003a01ea069c14d0b9e0432068c6b7019a1b2418f909b15dd03360698bf301a203345e040d382ee0462068c1710231033635b836b01a22a8c4e1853f019903460b58118819f1adc1678087019a110c85f8249183e0e6429c86550d1903361c780d116ed0326094816b019a2f145538369019e03244e340d1a2520c7a064c0c901160d1c5f9812905f60424133909b03ee44a41c88b010c2a2dec3a6807f03061c743998c22819f00745fa40cd82e204a2064c16f025103161e188cb183d02be2608f9080e314341be401d803a02bc000926b08be03b460f401d815e0004230801d0b8a01c42fd40af8b8a0c1c00e80af0b9a031431d84c31936028c2c683fe815f0314057801d24d2172c64b832306420c9482b80a301ee09ca062c61f08fa130435640af803a17f4038c58d0b2600740fb8c970c3e0c943fd401d803a031400081f7192e1a54057868f06460c8416e401d818a000400e85bf0b66103a00ec0c9018a00043c784c5003a1a9430290ad04a61f5c18386a10d3e18a40578647210605fc03885a705d20334032835f0c7612fc0b9838301a20a3486c40cd803a03140008605060e1a84057926904e501c602185cf00e1032693485cf105a07dc0578272818b171481c80af185a031400e8605213609ca062c01d09d2147c2cc926b01d9007600e845f0001007622f84c50be247640fb80af0bd242b42f685cf105a0c1c00e80430d3e191c330908300e2009400e83c71df101c6088810d0252026c03840af8c521faa04fc16f011502567a0874b03e5022e04f89eb033a05c45198369129202545218a451eae28741cb808a813f05ac0ce4095833a05c451981770d92291a045d11d1291021e0438b9502e209a2043cba30116021c5d2408b81160ab45d0408b84d21b245d2845f04d20ec45d1408784d2139c04386c917422e8c93580ed0a3d021e22f826880f30d542c1406586a209c42c18000808701040b980430f6201e2021c16904ea05a414182a106ce021c0f5804302f60d1c032802707221d3437d827b015e0d4c14c82052306090a043c16900ca09ec04582430086041c0f7808700ca05a4013828302f6467c04a87b1054200741b381db057e1d2c3a687230df608c48c1819524620812045c04300f20a64057404382d20194021408780ca05a40438043808602ba043c06502c605ec17f820500f23f2c1eb80af0f6e0a64121407982d209ec032c0a100ca02bc7a48079021e021c2ab84990601021e0b4806480f3019403c8f49014101e6032817b028605a414180a100f21e3c057407983d609841b5820510b2090c93580ae80cb05cc020d269015d00f689880ae805b00b45c7881106d230140208c3714b900b60b882d0804300841008347031d00861a1834b034500660b68030800300040509269065a0284000801924d205ca00cc5c524d201a401882cd0032008401e85cf192e172c15681f7012201941908325031a0b2430f83910e9a1bec0cf86a3005a06d447f80a30b1a17ec228845d006201941c887510e2e1bc43a58739038e08e403380c9019602547e78251004a06542be864f03a23cbc16281fb04ee081a016c2cd005a09cc0e381970f76135434a8ec6807b49a4034803109e201e43d8863b007901e603492690042006401885cf05920b34048806507221d3437d819f01c20b6c3648859046500869348069059a00c42e2926b0cd2045418880870ce23cbc2e7865b1b463adc010808b03f638c46e480671bc900669348069059a00c42e28255013e49ac33483110416052c32581150ce201e42d28018813f49a4100825504ee068c16682370ca6173c074407981d2368c75b4065813e068c1a58200807b49a401380df00d200f409b86c320da325c0fb82bb21e6174430483410c2a0acc1c886730e9a181c37d809506121d840f48207034e15c40dd403d80d2037c013831301c20b6c098834b007a0e443a68065027e07f409a40658d92093c0dc868902a100f618980df04aa052c0ab833d03c609dc2ea86a30f5100b613e815b050e0a740f882348043078c09a86c90371001607381f88003091c050800101ce07e41758005004205b4187837b04de0a3c08b80f904c60c62010c2470042053c07381f905d603ac13380cc8043039c0fc82eb04ee1ec41c3814706160dc40b480eb0062099c1a181f3051e1d2c3a6813110b21f1439c87410e6608b40ec84a1044a193c7ce8757242e174407e8195088e094407c815f0a2a038c01640058142000405d82b9000a008401bc169029d008605d82b9000a0c3c12e824706da039c0fc82eb04ee04cc0aa8097044a3ebc182827119ce03e48e68725073d001612e824706da039c0fc82eb04ee03ac0188343051e21640f981af045a1d2c39c82c301fa0014066814e800b191c8ed82250c9e41b40a3400181ce028401e815d0002078406280a1007a07e403c82470522051c325815d000a00040f7828f04e20d440f0821d04ee0bcc433822d00ca033c1bd834b02620dc418582a70042064c01b81910a8a149c1548d491e5e174428386bb0f921f2c39986d50e7a46c42cf82c50c2e16b40cc878480430dec138833907d61c4c10480212326061c0e640cf83c2)) (q (ReplayFast.packedGroup 6 0xb64455401f8092007c0bd805500e33f8401f404980960664230801f0242484200fc19902f6012c0c38461003e02a40d481b1242204ac7cf858f201e066404b896e803f06640258461030e00fc0b7825309a202bc038802501824844095806b00da01240928f8302fe04ec70e832b0642035400f818921aa325c821863e81830664025846100e2009412984d1007e05ec7f0901f009a03020c3c199009611842cc81870d3e04ac9084187809606640bd825300b700fc7f0804d00b503060259211100220c406081b31dc502c600e8b2f18a616646fd84d108ea176481787bd03360fcc8f3405b8b7610ac23a40498c2a00fc0258199033e05ec129812b00d63f8402d80b9016204840928049080212340c382e3056234c410882af0656428c0d8c26704ba2cfa024c0b9025639bc025806b033e094c13381bd03962e647288e45009232742ff40b182f600fc025806b1fc204ac30a91c080b705ec01f804b00d63f8409580630c2a01f40cc819f04a6049402d8675080212340c382e3056234c410882af0656428c0d48e7680b7099c5cc805b153500fe13182670332067c025846104a61de40588af90b9200fc7f840b1833205ec129896f0152172405a81891fe2086c3ed806b0242049426b917d10820352025c0b1017202fc0d8804b02f63d6c70040b1836206bc025817b04a63d6c05841b1835e012c12987d1018202fc6cd41af88be0662025c04b02f647dc0cc845f009606640b78fe904a640441298199009605bc7f4817b1fc201640d7808b036202a402b85e724e6042491b8621083204bc0e441b18b92025c300855510dd06be01790d88097066412981af025600bc037805108be06c405c804a839b026454d41b180a239640d88e6e838f39dc73a81171cf106be0cc845f242106a6133884a833f05c40ccc0010322094c03c8065033106760d1820b0f6e08da0ccc26301f1065e011852c832718748874187830e099c1318193032a186c84d8ad8832b426c57b419384c6099c84d8af0832305ec19d418d965e25ba0c3c267102105fe0f381e1012505ee0b5817b02d209d20bdc16b02f605a40208253012207843d891b50dc105ee133816902c70074075415f9d1a3c1c24a8f0e827704ec79040f581ea05760b8803c81eb05c400240378f66153c0248736800b49a4002827124d203e41a4818301ea0a240aa83a90e423cf438d8f4102ba0a3c82484b320be00da0aec2890031055603f8019051d05362098092827f1a8434f813f0c05050e5578143152a258c11e801d21362ab4533912908be2a0c90281831d821b2409787a51561050e0b8823c826f050c01e81370ef226f209bc03d0a1e027c03e8155136a00f428683d70046117c28884cb2136171492c814d1d423f841e880a1026d05564dd803d0a1a0f5c011894710ca26f48948996829b00f4288895f0a1e26fc28683d71376192468e89870bb217741d5809e828700744de413f8c1221b209dc53b1e6104e609d813909ad04f67908f29021e3c5a09bc5af1e3104c619880ba80e70fc4039406780ce01ca097c45500e504a61f48072823f0f9c039411987c601ca08bc3e100e5044e1ef807282230f74039410f87b601ca086c58900e5036615180d8821309b408f4105839e455a062c4ed0189011e111804681fb155416f40f7826219f2076c4b10cb5039e132812e81c7041421240df9d5e491c0424015804a4754005401380260052069cf7503521ab2067c0252196002a066c90300e5017e2bf805f047d0326257832912d103163128cc0810b0214206807281430f1c039409d813a0f5a04fc9e513c21b244de403f807e086a045c40b05d201ca021c0410402009432481ef007a04f44328237008649642e2865b00e637241e8864501d208ba021c025008207bc07485c51bae368c0398e13078e420c706404180d200f601e804104f602841698042807b00f4021407b830607e2021c019008501ce039807b01162f140bb8214811701cc03d808b16d6033430a82150192307c26480f32039022e03d8073042a022c288807300f6307c10a408b80f601cc4d9809f01162f0c066861501921ad4577807f0696085406287070df6050406b901d0992307a066c0cf00e601ec0648bc3003a03344d9809f0116173c0c28aef16d601fc06287070e3a1ccc35740d188be171431a40c980f601cc10a80c902d62a4a067c07300f605ac10a40c980f601cc4d9815301921c1c06240c980f601cc5dd809f011626cc27182150df64394068809f00e601ec37d8829042a3d5c5e140978b92117c939408390321c1c38480830e8501ee03d8171029a01e4000407b82e201ec16781830226098c04f808b00fe0d340b4822101ea0e541d481db012e1c6c7a083151a1e04a204fc16d013d031603982a31525027e039816f042901ee032810c80e701cc0bb807a80e7032406986b700e60422043c7bd036901ce069807b1d6a034c4e2867900e62bfc7aa836b223a11fc7a08b470e96227416a81f305ce033c5bc407380f6034c75a80e701a62de41ab838f0d6e0c7c071836b00f601cc5a3825f1a1e3d043a580df1e960e4417385c908be07cc0438403217e49cc14080c480e701ec04f838f0d6e034c136831f01ce2de4039808701c60d1c0f98c3d0e95039e03d80d31d6a038c15180e306d60e5a071c0d31389) (ReplayFast.packedGroup 6 0x3ddc0004037806e000206dc1950001025e04b800081af1fdc000405f80be0002059c0b30001035639b8000819b1e6400040af815e0002065c7dd000102ee36b800081731ebc000409ba0720002048c419000101ee0bb800080f31de4000407387620002038d273000101a660f800080cb1394000405b8a220002027c1710001011e0b58000808b117c00040438a3e0002020c4e9000100f62738000806300042728486805b0f64000401980a640d200acdd302323be2002c5930b1a1c9c0da88b50089000601e8015005a00640008015033201040188069000a4814751807b01f100b600082b7005a010602780148063019400ac001002a0cea016c14f002a091a013cadf160e05240d34023904a00b40724021913204fa003c97f02ba00241eb897d007a13a44ba850d02d6147c4ab86c9000e2602004c00902ba25d2004c97f004225c44be835b007a13a43648185130225dc3f48009103e25cc15e8956804325f401e82f702de00844b9864d04ee47ac1764021834e25f436487b712fe260414c89768033001c228803d24d201040328199028e03e404c81550f01001e0108b2f0002008459785df02a6010400c800704de160c19284a90569008622f803d00d200648108065007a0264011845100020a647e580f901760894284825906e6011c0488070802b039c0b48015004e00f401886e1030a13b4070863b0042036c0bd807100b61b240f1807f022a010a02dc071041606e40ff836b00fe22743a681f70e3a1ccc4294021802a1b840188027028a00f4276863b00b6061406a85c5022a03b4012810d00ce075c09780a10e321d24039401582d201e405c8031008220f401e8015003a0c4c010807d028e07e407580bb0b92375c2ea809b019a1dc43aa82d480430c4c05c8031008220f40cb802100e200f40cc8107003a07e407585c901ba1d343a886fb0de2050406b8873002e018c09780ca81bb0b5401e40b980f200c441e819700e200f40cc8041003a051c07c80eb0176076c163872519c101e601e801d0661013e0028078806305a40008041007a00c4038819900460374071802701c202e411b814b02ae013c8c191c30df20c743918ce08173008c020803d033200c401080dd01c60384013831300e20e44181874d0df602e2071c041003a08b40fc802301ba01040188071003a0c4c01e819910b203aa06ec041007a00c403881990046037407181ed0456460c42c82f50dfa0c5c39a829b028a00740a340e381ba038c020803d00620084038819906d60cc400e802707221d3437d85a501d202e68c180b881d3080c3e0820681bb01040188071040208dc8c186fd0e6a058c03882370082080406e8021004e013c14f818101d20e4c07540e380820be205cc6c90465008e07180010046450405c80068047000401180e3020603aa071c0010d32038c0008023022604c4116800b01d60a4423180f505fa0b2c0fc821302da01c2098c03d070a04c42e28605215a001400341318bde179c8568079000d038e000846b0226038c22e83cf026204d49348683000d04d60898001004611ac1e7800b01d60a4407a82fd01420b2c31f8f208263117401e8001003a42ac7f9800b01f202ec00980a90be209640508e6280470004089838f000e008c01241139f960002073c16901b6001a071c169008200c4003800081b7059c02081650061035609a818303d903460b780410031031e7898ded02263c62060c82f158901d62938597077501ae1a38345034d001e01e8191043e009c0388075068e44cc06080c7025e03443a68391000e3f2c36187d9058201aa068c07100ea00f4020821f004e44cc06080c708a2034409786fb230603540dd82ab01d9035637d803d0322010403a807103fa0c2414c813081a3081c143809b057e1d843a685d1070a0b1a063c07100ea00f4020821f004e06440638207050e01fc04d86f3057d031e01e8191043e009c0388075068e031c1c8836702a20a7405d80e7053208d2063c07100ea00f43a5874d0ea23d0437d86f1223a460c06381bb053203e2063c03d032201d4038807f03fa031c8e28292818344cc0b9919f051a030406885d308de41b486c866b064e022a068c03d032241b43358327004a436405080671b9d03060f2906d0cd60b5c19382c080eb3f2c11380410402087c0ce829901d501c603881a70b9e0a3a038c0710082063a038c0d502b6034413c80711f9608a406081a3007a026c03a82191e921b0c013887e80eb00f412b834500ea009c89e85f681ab034413c80710182068c85587b10316086417b8369228600f2038c0c100e1034615b80008183000414780b981ea01e2058c5d12021024603f81f480e30a3c00e82da80db0a5406d406b8bae1e1a02dc14b04ca04d202cc26704c60164048896f04a62be40688af080b305ec90c8091031a098c57d8af902de069c15187070df6460c8948ad8809b02840978de8809700fc05c80498f5a3caa01fce7f1c86125473a401f8332012c3d2803f033205ec025825300b606bc01f801f0332012c338850d009205ec03840498ce2013402a805909a609fa01fc1990096118401f819912de426c1338160807f012c908806d00d604e4095803f003e06640b7825302fe2cbc0588e1d0ce20aa4195850d0092092c2ba85d909ce03040a680e2818301b4035877e8093))) (q (q (ReplayFast.packedGroup 6 0x28a006c00508ba004c05983fb0032007a000c5cf0082001422e91f30f66000402d906f0bc9002600985cf008e034400491f71fd201e2004c0050026173c00a845d001200342ee801f8b8a17ea006c0050026117400580b305f607dc80c85c50bf601e40069035011604ac090815e8013001400580070026173c133801508ba032c2658041016616542c780090a72007c17d80230ce23ccc053838101360c942f385f50499008e002845d0196132c2ca858f0012016c0058007009e02cc011812b0622048c1c0828505ca128c02480b71061008e002800b000e1174012815f1e1e0fec0114025800a002c003845d0166048402e820f0bde008c2d78f2a80471a046ee80b71e11007e020800b0166399c2fa85ef01363dd47998321064a0944251801b807e048c72a8e7e802b1b24023800b000e013c0828803015209cc733401380261b24009800b000e005400280d108ba007c52e80cd05461c1c37d84d9180a1f042718b1b0036490200fc34714b9004e06884090026307200dc5c90fe5004e00a801306d2002c00382fb1861005602380c08027002c1338006801702cc021400780160014023807b000e02cc22e804f12d627944de86c913c21664034830d217e132c34f87bd0c8e34744c88109049200dc4d7850b05de042a005c005008e01ec00380b308ba013c00583b712d627944de89a105ea1b2442e89e1135e166403a840f0a6233b2005c005008e01ec00380b3009e027c07882e7060e25ac4d789e510ba2682003c0b3032e001422e804f003a173c0658073008e001c09b85c5225203b4469826100161b244e887b71345002e4b489cd10fa267a004c179014500160228009000a014c06340058012007402780050166002c9238069221217d42e4801500b204dc130897e80170024059808b07aa420c81886970d3e17ec2e483b51d85002602780b3000a0024095800b07aa491c04280b9206217ec03c85c90f6603e4178400b80f60024095808b0166013c012800500f201a404f91090bea04ac00a800b0116027402380b5017e47dc00f92368013013c004400b9c6e38d408c8d9a8013001403c807b01f2002400583f501ce02cc1ea83d1079e41cc0018527025a0f0c0798481006206aa005c00901660094005900b0ade15cc016804902420722005c0b3004a002403d808b00660484092806f0092014419983c3020619b42ba86030bf611c40d54009808e02cc01280df01ba02740708121024a01242b7859b0aa603a47ae848d027a008c17d8810800b0024071802f000a037421580b3032e01bc92c800b04da1812005c009000a038c0598197005e011c806806f24b2173c00981c6800b002401780e3000a48dc06a400580120014059807b0052006c092800a8053038c21580d48037002409080e3000a00a402780b300ca033c00d8174805300b48058070803702cc03280cf01c60024023900d005e3afc002812b05c2057c012804b0141002600480b301c6027401e842b019e01ec01c808b246e011c2aa841d000a007c00d8029001639dc01d804d0a66166a026c1b5014615cc016824a807710dc93380c88053155408e80e50091006e03d80470aaa02cc0cb807714d63f8402a80490ce2015c19a8783003602a200fc12702460124005c1030765002605980e3013a00f421580cf00f600e40459237083a00140cb8069009e03e42e781f714d6024c004856d005a1802004c0f90c4a173c04e808b0aaa02f405180290bde00540829211026e00243648257131d001607180b3032e013c03480050996496405d809d011610ac01c858d246e411c005839d0c42069404881c28017022c2c9858d01ae028c4b78014800b038c04b8089011e014c045923700c217bc071805300d2022c91b800b01c60054034875b011600ec057804f000a0e6c1ce8127003e02ac75881bf1bb9002e0598053002a0074005804f009a03ac09b404d80ce099c02640618116164c2c680690996011c05790110b7a01b413683f301de02a40d0901d023a01840be40e38166065c3f885c9016640c492385fa8157206c4d282eb132d028605082fb05de26b2050c9bb05e6269202dc1930001014e02780330256014c07e80ab0d41014e095812500a602cc0128069099602bc0198121077e1d6c80e862121b201bc8be81c100a2016c0af82e10d3e163439380d702ea007c40d813680b704ac09280af203a188403480b3004a016c34781c7003a004c0da80e3014210f478d81c51e09014e02980b307a1040e23386092039013602689bc81f304bc04f40f58c9e2ea2075c25b132103a6020885e81af17bc051806d04e50036001800d215a311a00ac0151df5035604e80c780d2025c26580d5017703446e4409d818e03a46f3810f1bd5010e0278024805b010c07a856f0bf202bc016802501423c8a021c0f50ade17e4057802d0ada02ec2c6857300860094095812105c20124097809c808700f42b785f9015e00b42b685f50ae6010c07a80d100b6009407580e901f23c642d780a901ae09b453540f9892a04647478ee3024606dc78440eb814237aa074c0c7023204a478840a3814606d42d440e78066014c1fb806e81cb15bc2cd40218d42156401040e39e5a3c9c08b8f1e81c33c1c784810f1e05037606e8f131e22045c78a40dd81ba3c640888f2481bb043c08f8f1c8003) (ReplayFast.packedGroup 5 0x34422e89f300d2000c03e807f221217245364003800200740238005009e2a7403d8ac506d602cc1fc803d0016001c06889f3068e11740578599000617ec7fe85ab0b6a29b42078a9103e602043a68a8b0df61cbc3e08aae8007000400e8047000a013c54e807b158a0dac005800701a227cc2cc845d0ba2000c2e485eb14da0084132812b061a02340078a8a8007000400e8047000a013c54e807b158a0dac03484f7099603444f983470b3211747e28ea104a62abc27192410df21bec3e2874d0d760e4432387d2800301ec01e800300020014027800b01a21174004831b001a14141bb8a3f17c2173c2e2912901da2dcc07b8bce801b0c6c023804f00162a7c2818a9d000a013c00580d1008e27a401e845d0019002601e80030002011c002804f0016034422e8009153e27a43518503153a00362e785c5225203b454080f71529002600486f91e82002c66880068013000c0008005009e002c00380d108ba02cc00481ef001a004c51f8649013228f403c85c503ee44a403880ed21e640645358e7e8027000400681ef0016001c002845d009e0d343e08013179a1364034401380060014005800701a2117405980cb00f217140fb912900e2136492c90f3203229ac7c18099003500360238005009e002c00380d108ba27a41a687c1153a2a5426c80ca8013011c027800914c6173c54e4009809e002457d85cf17c1002602780d10012069c2e78a3c8013002c32486a30a0a002401e800b000a117402785cf0b8a44a456c80ed01ee2bc2004c00b0a0a001c002845d009e2be46688d1d0e1a2d043e7826d01621aea001c001008e013c54d8bdf06ee2f74002804f0016001c0688a3b008e2a6c22e80cb01b607341a68cbb0e0e1bec26c87c1179500060238005009e002c00380d108ba02cc00985cf00d60024133801500020b9c095812702460e443a88717003e49647f085c503ee325c894801721e640641888f83007e046c0458049016e0752000c019000a004c00681210002011c004800b000e0104059801f201a17140fb912907f2034c304815f007e0264001401f80f2004a00cc005001a049422e80af21a90036000800508ba101c1db8013000a000422e808b0b1e016c0238009002a002c00385cf04ce032c27b80d100f2325c03e8035015a003200ac3690e010036006815913e22a24007c8590285003603587071e821bec3a5802707220bd45bf87c11445000e17a8a888003004c000800508ba032c059805f00060fd4015865e8007001422e80130196132c2e7804f0016001c06880b3001a02142f290f10b2a040402e805b001e000c92c80b5025a17d413980fb018a)) (q (ReplayFast.packedGroup 3 0x2bc2cc801d0016001c02785b50b92103c0068ec9001e2c7c57c8aeb223a215c3838ae10df61cbc92084e31611003e01e800f17c22ee4132911d014a1c1c5c986fb0e5e1f04604400f86ee141404c80d90e0e1c2438686fb0db21f3c87284d90f8212d45e680f5175209943d380ff03ea10e424f400d800200142cc80b307f216d420785c900060074027800b000e03440064009800a02cc00083f900d2132c03d80030b320074027800b000e034422e807d22123f342da85c9081e0024006ca3d115a28bc035809480131414099807f163e2c2457586a30546118c27180ff0c9e020a001c001003a011c002800b000e) (ReplayFast.packedGroup 2 0x600140008599003a011c027800b000e1174059803d00f601a426583f9001200347e284330bf6094c11d800f04da0834008849b19761c2c37880c300c6332402f81ac801f00140008599009e034422e80b324b240d4664812b010e09ca006c009000a02cc00083f900d201ec01e800308ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28238 : (runProg 6 (evenMask 217) (s28238,get4 s28238 0) p28238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h20 h39 h44 h62 h64 h72 h76 h80 h102 h103 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28238 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4042 u62 62) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,Z5097,Z1119,Z1119⟩,⟨Z1860,(R Z5845 u62 62),Z1860,Z1860⟩,⟨(R (R u120 Z2890 120) u128 128),(R (R Z6894 u44 44) u108 108),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R Z270 u38 38),Z4351,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1287 93),Z5236,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,Z6120,Z2171,Z2171⟩,⟨(R u64 Z3059 64),Z7215,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4583 u62 62),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1443,Z5472,Z1443,Z1443⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6432,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3456,(R (R Z7671 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z883,(R Z4812 u72 72),Z883,Z883⟩,⟨(R u93 Z1590 93),(R Z5636 u62 62),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2626,(R (R Z6644 u44 44) u108 108),Z2626,Z2626⟩,Z3724⟩⟩,⟨⟨⟨Z35,Z4143,Z35,Z35⟩,⟨Z1147,Z5122,Z1147,Z1147⟩,⟨(R u102 Z1963 102),Z5939,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2975,Z6979,Z2975,Z2975⟩⟩,⟨⟨Z343,Z4403,Z343,Z343⟩,⟨Z1342,Z5272,Z1342,Z1342⟩,⟨Z2229,Z6198,Z2229,Z2229⟩,⟨(R (R Z3104 u108 108) u128 128),Z7503,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4687 u62 62),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1484 93),Z5509,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2492 49),Z6478,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3533,(R (R Z7779 u44 44) u108 108),Z3533,Z3533⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4836 u62 62) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5669,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2708 113),Z6735,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3774⟩⟩,⟨⟨⟨Z87,Z4196,Z87,Z87⟩,⟨Z1186,Z5152,Z1186,Z1186⟩,⟨(R u39 Z1990 39),Z5996,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2996,Z7060,Z2996,Z2996⟩⟩,⟨⟨Z372,(R Z4462 u62 62),Z372,Z372⟩,⟨Z1380,(R Z5310 u62 62),Z1380,Z1380⟩,⟨(R u109 Z2314 109),Z6354,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3260 u128 128),(R (R Z7539 u44 44) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4731 u62 62),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1500,(R Z5540 u62 62),Z1500,Z1500⟩,⟨(R u113 Z2519 113),Z6536,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3589⟩,⟨⟨(R u20 Z1002 20),(R Z4863 u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u102 Z1756 102),Z5714,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 (R u102 Z2772 102) 120),Z6807,(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩,Z3868⟩⟩,⟨⟨⟨Z139,Z4235,Z139,Z139⟩,⟨(R u20 Z1212 20),(R Z5192 u62 62),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u120 Z2073 120),Z6050,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3035,Z7107,Z3035,Z3035⟩⟩,⟨⟨(R u76 Z488 76),Z4531,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1410,(R Z5441 u62 62),Z1410,Z1410⟩,⟨(R u45 Z2333 45),Z6402,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3351,(R (R Z7598 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z776,(R Z4774 u72 72),Z776,Z776⟩,⟨(R u93 Z1536 93),(R Z5584 u62 62),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2557 113),Z6590,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3642⟩,⟨⟨(R u93 Z1070 93),(R (R Z4901 u62 62) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,(R Z5752 u62 62),Z1824,Z1824⟩,⟨Z2828,Z6834,Z2828,Z2828⟩,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4047 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,Z5102,Z1128,Z1128⟩,⟨(R Z1868 u108 108),(R Z5852 u62 62),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2921 113),Z6947,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4364 u62 62),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1307,Z5244,Z1307,Z1307⟩,⟨(R Z2184 u108 108),Z6126,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3067,(R (R Z7336 u44 44) u108 108),Z3067,Z3067⟩⟩,⟨⟨(R u76 Z545 76),Z4651,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u76 Z1451 76),(R Z5492 u62 62),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6444,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3463,(R (R Z7705 u44 44) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z927,(R Z4816 u72 72),Z927,Z927⟩,⟨(R u93 Z1594 93),Z5644,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u20 Z2648 20),Z6660,(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4163,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1155,Z5127,Z1155,Z1155⟩,⟨(R u102 Z1968 102),Z5962,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2983,Z6984,Z2983,Z2983⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4418,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1353,Z5292,Z1353,Z1353⟩,⟨(R Z2237 u108 108),Z6210,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7508,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4701 u62 62),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1488 93),(R Z5519 u62 62),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),Z6488,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3540,(R (R Z7800 u44 44) u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u20 Z990 20),(R Z4843 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5691 u62 62),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2731,Z6742,Z2731,Z2731⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4202,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1196,Z5175,Z1196,Z1196⟩,⟨(R u39 Z1999 39),Z6006,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z3005,Z7083,Z3005,Z3005⟩⟩,⟨⟨(R Z378 u16 16),Z4470,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1386,Z5419,Z1386,Z1386⟩,⟨(R u109 Z2318 109),Z6362,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3271 64),Z7570,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z696,(R Z4758 u72 72),Z696,Z696⟩,⟨(R u29 Z1505 29),Z5550,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),Z6546,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3613⟩,⟨⟨(R u20 Z1006 20),(R Z4883 u72 72),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1789,Z5733,Z1789,Z1789⟩,⟨(R u120 (R u102 Z2776 102) 120),Z6813,(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩,Z3882⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4250,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1225 u56 56),Z5216,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u109 Z2116 109),Z6062,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3043,Z7112,Z3043,Z3043⟩⟩,⟨⟨(R u76 Z496 76),Z4544,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1414,Z5449,Z1414,Z1414⟩,⟨(R u109 Z2358 109),Z6408,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3375,Z7635,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4781 u72 72),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1556 29),(R Z5596 u62 62),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2578 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3680⟩,⟨⟨(R u93 Z1083 93),Z5062,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z5778,Z1831,Z1831⟩,⟨(R u120 Z2869 120),Z6848,(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R Z4007 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4124,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1138,Z5109,Z1138,Z1138⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z5860 u62 62),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u113 Z2939 113),Z6956,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4374,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1322,(R Z5256 u62 62),Z1322,Z1322⟩,⟨(R Z2188 u108 108),Z6138,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3082,(R (R Z7380 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z551,(R Z4666 u62 62),Z551,Z551⟩,⟨(R Z1461 u84 84),(R Z5497 u62 62),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2412 109),Z6460,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3491,(R (R Z7734 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4824 u62 62) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1627 u16 16),Z5651,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2662,Z6704,Z2662,Z2662⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4178,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1169,Z5137,Z1169,Z1169⟩,⟨(R u102 Z1973 102),Z5978,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2987,Z6990,Z2987,Z2987⟩⟩,⟨⟨Z356,Z4427,Z356,Z356⟩,⟨Z1357,Z5297,Z1357,Z1357⟩,⟨Z2241,Z6258,Z2241,Z2241⟩,⟨(R Z3207 u128 128),(R (R Z7515 u44 44) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4706,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),Z5527,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),(R (R Z6506 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3553,(R (R Z7830 u44 44) u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u20 Z994 20),(R Z4848 u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1734 u38 38),Z5699,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),Z6794,(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4208,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1200,Z5180,Z1200,Z1200⟩,⟨Z2030,Z6014,Z2030,Z2030⟩,⟨Z3026,Z7089,Z3026,Z3026⟩⟩,⟨⟨(R u65 Z446 65),Z4495,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z5428,Z1395,Z1395⟩,⟨(R u109 Z2322 109),(R (R Z6374 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,Z7575,Z3318,Z3318⟩⟩,⟨⟨Z722,(R Z4765 u72 72),Z722,Z722⟩,⟨(R u93 Z1528 93),Z5571,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),Z6572,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3617⟩,⟨⟨(R u20 Z1010 20),(R Z4888 u72 72),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R Z1813 u103 103),Z5738,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2787,Z6821,Z2787,Z2787⟩,Z3888⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4316,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u120 Z1242 120),Z5223,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2145,(R (R Z6074 u44 44) u108 108),Z2145,Z2145⟩,⟨Z3048,Z7122,Z3048,Z3048⟩⟩,⟨⟨(R u76 Z500 76),Z4551,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1420,Z5457,Z1420,Z1420⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6416,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3395,Z7639,Z3395,Z3395⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4800 u72 72),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1566 29),(R Z5606 u62 62),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2604 113),Z6622,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3688⟩,⟨⟨Z1096,Z5070,Z1096,Z1096⟩,⟨(R Z1843 u44 44),(R Z5786 u62 62),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 Z2876 120),(R (R Z6863 u44 44) u108 108),(R u120 Z2876 120),(R u120 Z2876 120)⟩,(R Z4023 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4135,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1143,Z5114,Z1143,Z1143⟩,⟨(R u102 Z1954 102),Z5867,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2961,Z6965,Z2961,Z2961⟩⟩,⟨⟨(R u39 Z309 39),Z4394,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1329,Z5263,Z1329,Z1329⟩,⟨(R Z2211 u44 44),Z6148,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3100 u128 128),Z7495,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z557,Z4674,Z557,Z557⟩,⟨(R u29 Z1474 29),Z5502,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,Z6470,Z2435,Z2435⟩,⟨Z3514,(R (R Z7769 u44 44) u108 108),Z3514,Z3514⟩⟩,⟨⟨(R u20 Z945 20),(R Z4828 u72 72),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u80 Z1646 80),Z5660,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u120 Z2671 120),Z6723,(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4186,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1173,Z5143,Z1173,Z1173⟩,⟨(R u39 Z1983 39),Z5988,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2991,(R (R Z7017 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨Z363,Z4450,Z363,Z363⟩,⟨Z1362,Z5302,Z1362,Z1362⟩,⟨(R u45 Z2300 45),Z6270,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3216 64),(R (R Z7524 u44 44) u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4724 u62 62),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5535,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2515 113),Z6518,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨(R u20 Z998 20),(R Z4854 u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u102 Z1750 102),(R Z5707 u62 62),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u102 Z2768 102),Z6800,(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4227,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1204,(R Z5185 u62 62),Z1204,Z1204⟩,⟨Z2048,Z6029,Z2048,Z2048⟩,⟨Z3031,(R (R Z7100 u44 44) u108 108),Z3031,Z3031⟩⟩,⟨⟨Z465,Z4510,Z465,Z465⟩,⟨Z1406,Z5432,Z1406,Z1406⟩,⟨(R u109 Z2326 109),Z6384,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,Z7582,Z3333,Z3333⟩⟩,⟨⟨(R Z747 u16 16),(R Z4770 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),Z5576,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),Z6579,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩,⟨⟨Z1042,(R Z4893 u72 72),Z1042,Z1042⟩,⟨Z1818,(R Z5745 u62 62),Z1818,Z1818⟩,⟨(R u120 Z2817 120),Z6826,(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z3983 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4326,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1261 29),Z5230,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2158 u44 44),Z6114,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3052,(R (R Z7152 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z504,Z4570,Z504,Z504⟩,⟨(R u20 Z1428 20),(R Z5462 u62 62),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 Z2383 45),(R (R Z6424 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3451,(R (R Z7653 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4807 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5615 u62 62),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2614 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3715⟩,⟨⟨Z1111,Z5090,Z1111,Z1111⟩,⟨Z1851,Z5840,Z1851,Z1851⟩,⟨(R u120 Z2885 120),(R (R Z6867 u44 44) u108 108),(R u120 Z2885 120),(R u120 Z2885 120)⟩,(R Z4031 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4043 u62 62) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1121,Z5099,Z1121,Z1121⟩,⟨Z1863,Z5846,Z1863,Z1863⟩,⟨(R (R u120 Z2891 120) u128 128),Z6903,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z273 u38 38),Z4358,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u93 Z1292 93),Z5240,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2179,Z6122,Z2179,Z2179⟩,⟨Z3061,Z7235,Z3061,Z3061⟩⟩,⟨⟨(R Z536 u12 12),(R Z4584 u62 62),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1445 76),Z5488,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2394 45),Z6434,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3458,(R (R Z7690 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u20 Z894 20),(R Z4813 u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1591 93),Z5638,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2628,(R (R Z6648 u44 44) u108 108),Z2628,Z2628⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4146,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,Z5124,Z1148,Z1148⟩,⟨(R u102 Z1965 102),Z5954,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2976,Z6980,Z2976,Z2976⟩⟩,⟨⟨(R Z347 u72 72),Z4410,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1347,Z5274,Z1347,Z1347⟩,⟨Z2232,Z6200,Z2232,Z2232⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7505 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4688 u62 62),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1485 93),Z5510,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2494 49),Z6480,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3536,(R (R Z7780 u44 44) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R Z985 u84 84),(R Z4837 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5670 u62 62),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2714 113),Z6736,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4198,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1187,Z5154,Z1187,Z1187⟩,⟨(R u39 Z1993 39),Z5998,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2997,(R (R Z7061 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z374 u16 16),(R Z4463 u62 62),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1381,Z5311,Z1381,Z1381⟩,⟨(R u109 Z2315 109),Z6356,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3261 u128 128),(R (R Z7546 u44 44) u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4732 u62 62),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),Z5541,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),Z6538,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3591⟩,⟨⟨(R u20 Z1003 20),(R Z4865 u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1762,(R Z5715 u62 62),Z1762,Z1762⟩,⟨(R u120 Z2773 120),Z6810,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3875⟩⟩,⟨⟨⟨Z141,Z4243,Z141,Z141⟩,⟨(R u20 Z1213 20),Z5211,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u45 Z2084 45),Z6052,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3037,Z7109,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z489 76),Z4534,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1411,Z5442,Z1411,Z1411⟩,⟨(R u45 Z2336 45),Z6404,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3352,(R (R Z7605 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4777 u72 72),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1553,Z5585,Z1553,Z1553⟩,⟨(R u113 Z2558 113),Z6592,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩,⟨⟨(R u93 Z1076 93),(R Z4902 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z5769,Z1825,Z1825⟩,⟨Z2831,Z6836,Z2831,Z2831⟩,(R Z3999 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4048 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1132,Z5103,Z1132,Z1132⟩,⟨(R Z1869 u108 108),Z5854,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2928 113),Z6948,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z290,Z4366,Z290,Z290⟩,⟨Z1309,(R Z5245 u62 62),Z1309,Z1309⟩,⟨(R Z2185 u108 108),Z6127,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u64 Z3070 64),Z7341,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u76 Z547 76),Z4654,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1452,Z5493,Z1452,Z1452⟩,⟨(R u45 Z2398 45),Z6450,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3464,Z7706,Z3464,Z3464⟩⟩,⟨⟨(R Z930 u84 84),(R Z4820 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1595 93),(R Z5645 u62 62),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2649 u56 56),Z6662,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4167,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1158,Z5132,Z1158,Z1158⟩,⟨(R u102 Z1969 102),Z5964,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2984,(R (R Z6985 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4422,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1354,Z5293,Z1354,Z1354⟩,⟨(R Z2238 u108 108),Z6218,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7509,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4702 u62 62),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1489 93),Z5520,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),Z6498,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3542,(R (R Z7801 u44 44) u108 108),Z3542,Z3542⟩⟩,⟨⟨(R u20 Z991 20),(R Z4844 u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5693,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2734,(R (R Z6757 u44 44) u108 108),Z2734,Z2734⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4203,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1197,(R Z5176 u62 62),Z1197,Z1197⟩,⟨(R u39 Z2001 39),Z6008,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z3006,Z7084,Z3006,Z3006⟩⟩,⟨⟨(R Z379 u16 16),Z4471,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1388,Z5420,Z1388,Z1388⟩,⟨(R u109 Z2319 109),Z6366,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3274 64),(R (R Z7571 u44 44) u108 108),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4761 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),Z5567,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2528 49),Z6548,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3614⟩,⟨⟨(R u20 Z1007 20),(R Z4884 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1799,Z5735,Z1799,Z1799⟩,⟨(R u102 Z2777 102),Z6815,(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3883⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4251,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1229,Z5217,Z1229,Z1229⟩,⟨(R u109 Z2121 109),Z6066,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3044,Z7113,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z497 76),(R Z4546 u62 62),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u20 Z1415 20),(R Z5452 u62 62),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6412,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3392,(R (R Z7636 u44 44) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4782 u62 62) u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1557 29),Z5598,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2589 49),Z6606,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3682⟩,⟨⟨(R u93 Z1088 93),Z5063,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1834,Z5780,Z1834,Z1834⟩,⟨(R u120 Z2870 120),(R (R Z6849 u44 44) u108 108),(R u120 Z2870 120),(R u120 Z2870 120)⟩,(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4130,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1139,Z5110,Z1139,Z1139⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5861,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2942,Z6957,Z2942,Z2942⟩⟩,⟨⟨(R Z294 u72 72),Z4375,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1323,Z5258,Z1323,Z1323⟩,⟨Z2189,(R (R Z6142 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3087,Z7489,Z3087,Z3087⟩⟩,⟨⟨Z554,(R Z4667 u62 62),Z554,Z554⟩,⟨(R u29 Z1469 29),Z5498,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2420 109),Z6462,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3496,(R (R Z7741 u44 44) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z934,(R Z4825 u72 72),Z934,Z934⟩,⟨(R u80 Z1638 80),(R Z5652 u62 62),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u120 Z2665 120),Z6713,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4179,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1170,Z5138,Z1170,Z1170⟩,⟨(R u102 Z1974 102),Z5980,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2988,Z7001,Z2988,Z2988⟩⟩,⟨⟨Z357,Z4432,Z357,Z357⟩,⟨Z1358,Z5298,Z1358,Z1358⟩,⟨(R u45 Z2297 45),Z6260,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3208 u128 128),Z7516,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4707,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5530 u62 62),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),(R (R Z6508 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩,⟨⟨(R u20 Z995 20),(R Z4849 u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1735 u38 38),(R Z5700 u62 62),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2762 120),Z6795,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4211,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1201,(R Z5181 u62 62),Z1201,Z1201⟩,⟨(R u39 Z2035 39),Z6016,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3028,Z7095,Z3028,Z3028⟩⟩,⟨⟨(R u65 Z452 65),Z4502,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,(R Z5429 u62 62),Z1401,Z1401⟩,⟨(R u109 Z2323 109),Z6378,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3326,Z7576,Z3326,Z3326⟩⟩,⟨⟨Z724,(R (R Z4766 u62 62) u72 72),Z724,Z724⟩,⟨(R u93 Z1529 93),Z5572,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),(R (R Z6574 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3618⟩,⟨⟨(R u20 Z1011 20),(R Z4889 u72 72),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R Z1814 u103 103),(R Z5741 u62 62),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2802,(R (R Z6822 u44 44) u108 108),Z2802,Z2802⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4318,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5224,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2154,Z6078,Z2154,Z2154⟩,⟨Z3049,Z7125,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z501 76),Z4552,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u20 Z1422 20),Z5458,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6418,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3397,Z7640,Z3397,Z3397⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4801 u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1567 29),Z5607,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2605 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3707⟩,⟨⟨Z1101,(R Z5071 u62 62),Z1101,Z1101⟩,⟨Z1845,Z5787,Z1845,Z1845⟩,⟨(R u120 Z2878 120),(R (R Z6864 u44 44) u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩,(R Z4027 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1144,Z5116,Z1144,Z1144⟩,⟨(R u102 Z1956 102),(R Z5868 u62 62),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2962,Z6971,Z2962,Z2962⟩⟩,⟨⟨(R u39 Z310 39),Z4395,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1330,Z5265,Z1330,Z1330⟩,⟨(R Z2212 u44 44),Z6154,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7496,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z564,Z4675,Z564,Z564⟩,⟨(R u29 Z1476 29),(R Z5506 u62 62),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6472,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3527,Z7770,Z3527,Z3527⟩⟩,⟨⟨Z979,(R Z4832 u72 72),Z979,Z979⟩,⟨(R u80 Z1649 80),(R Z5661 u62 62),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2678 u84 84),(R (R Z6724 u44 44) u108 108),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4187,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1180,Z5145,Z1180,Z1180⟩,⟨(R u39 Z1984 39),Z5990,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2993,Z7055,Z2993,Z2993⟩⟩,⟨⟨Z365,Z4451,Z365,Z365⟩,⟨Z1368,Z5304,Z1368,Z1368⟩,⟨(R u45 Z2306 45),Z6278,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3237,(R (R Z7532 u44 44) u108 108),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4727,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5536,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),Z6520,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3574⟩,⟨⟨(R u20 Z999 20),(R Z4856 u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1752,Z5710,Z1752,Z1752⟩,⟨Z2769,Z6801,Z2769,Z2769⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4231,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1206 20),Z5186,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u102 Z2067 102),Z6030,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3032,Z7101,Z3032,Z3032⟩⟩,⟨⟨Z476,Z4515,Z476,Z476⟩,⟨Z1407,Z5437,Z1407,Z1407⟩,⟨(R u109 Z2328 109),Z6386,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3335,Z7583,Z3335,Z3335⟩⟩,⟨⟨(R Z748 u16 16),(R Z4771 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1533 93),Z5578,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),Z6580,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩,⟨⟨(R u29 Z1044 29),(R Z4895 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z5746,Z1819,Z1819⟩,⟨(R u120 Z2818 120),Z6831,(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨Z244,Z4342,Z244,Z244⟩,⟨Z1278,Z5232,Z1278,Z1278⟩,⟨(R Z2159 u44 44),Z6116,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u64 Z3053 64),(R (R Z7154 u44 44) u108 108),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z510,Z4572,Z510,Z510⟩,⟨(R u20 Z1431 20),Z5463,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6426,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3452,(R (R Z7660 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4808 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5616,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2615 113),(R (R Z6638 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3716⟩,⟨⟨Z1114,Z5091,Z1114,Z1114⟩,⟨Z1854,(R Z5841 u62 62),Z1854,Z1854⟩,⟨(R (R u120 Z2887 120) u128 128),Z6888,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,(R Z4032 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4044 u62 62) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,(R Z5100 u62 62),Z1122,Z1122⟩,⟨(R Z1865 u108 108),(R Z5850 u62 62),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R u120 Z2892 120) u128 128),Z6905,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z281,(R Z4362 u62 62),Z281,Z281⟩,⟨(R u93 Z1293 93),Z5241,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,Z6123,Z2182,Z2182⟩,⟨(R u64 Z3063 64),Z7320,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u76 Z542 76),Z4587,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1446,Z5489,Z1446,Z1446⟩,⟨(R u45 Z2395 45),Z6436,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3460,Z7697,Z3460,Z3460⟩⟩,⟨⟨Z908,(R Z4814 u72 72),Z908,Z908⟩,⟨(R u93 Z1592 93),(R Z5641 u62 62),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u20 Z2637 20),Z6656,(R u20 Z2637 20),(R u20 Z2637 20)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4147,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1149,(R Z5125 u62 62),Z1149,Z1149⟩,⟨(R u102 Z1966 102),Z5956,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2978,Z6982,Z2978,Z2978⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4414 u62 62),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1348,(R Z5275 u62 62),Z1348,Z1348⟩,⟨Z2235,(R (R Z6206 u44 44) u108 108),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7506,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4698,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1486 93),Z5516,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),Z6484,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3538,(R (R Z7797 u44 44) u108 108),Z3538,Z3538⟩⟩,⟨⟨(R Z986 u84 84),(R Z4838 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5671,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2719 113),Z6740,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4199,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1193,(R Z5155 u62 62),Z1193,Z1193⟩,⟨(R u39 Z1996 39),(R (R Z6002 u44 44) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2998,Z7062,Z2998,Z2998⟩⟩,⟨⟨(R Z375 u16 16),Z4466,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1382,(R Z5312 u62 62),Z1382,Z1382⟩,⟨(R u109 Z2316 109),Z6358,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,(R (R Z7547 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R Z694 u16 16),(R Z4753 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),Z5546,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,(R (R Z6542 u44 44) u108 108),Z2522,Z2522⟩,Z3594⟩,⟨⟨(R u20 Z1004 20),(R (R Z4866 u62 62) u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1765,Z5716,Z1765,Z1765⟩,⟨(R u120 (R u102 Z2774 102) 120),(R (R Z6811 u44 44) u108 108),(R u120 (R u102 Z2774 102) 120),(R u120 (R u102 Z2774 102) 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4246 u62 62),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1215,Z5212,Z1215,Z1215⟩,⟨(R u109 Z2110 109),Z6054,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3038,Z7110,Z3038,Z3038⟩⟩,⟨⟨Z492,Z4535,Z492,Z492⟩,⟨Z1412,Z5443,Z1412,Z1412⟩,⟨(R u109 Z2356 109),Z6406,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3353,Z7606,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z806 80),(R Z4778 u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1554 29),(R Z5586 u62 62),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,Z6596,Z2575,Z2575⟩,Z3656⟩,⟨⟨(R u93 Z1077 93),(R (R Z4903 u62 62) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5776,Z1828,Z1828⟩,⟨(R Z2839 u103 103),Z6837,(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4122,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1133,Z5104,Z1133,Z1133⟩,⟨(R Z1870 u108 108),(R Z5855 u62 62),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2933 113),Z6950,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4370,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1315,Z5246,Z1315,Z1315⟩,⟨(R Z2186 u108 108),Z6128,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3076 u44 44),(R (R Z7346 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u76 Z548 76),Z4655,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u76 Z1455 76),Z5494,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2409 109),Z6452,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3465,(R (R Z7712 u44 44) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R Z931 u84 84),(R Z4821 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1604,Z5646,Z1604,Z1604⟩,⟨(R u120 Z2659 120),Z6664,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4170,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1161,Z5133,Z1161,Z1161⟩,⟨(R u102 Z1971 102),Z5974,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2985,Z6986,Z2985,Z2985⟩⟩,⟨⟨(R Z352 u103 103),Z4423,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1355,Z5295,Z1355,Z1355⟩,⟨(R Z2239 u108 108),Z6244,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3205 u128 128),Z7510,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4703 u62 62),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1490 93),Z5521,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2509 113),Z6500,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3543,(R (R Z7819 u44 44) u108 108),Z3543,Z3543⟩⟩,⟨⟨(R u20 Z992 20),(R Z4846 u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5696 u62 62),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z6772 u44 44) u108 108),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4206,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1198,Z5177,Z1198,Z1198⟩,⟨(R u39 Z2002 39),Z6010,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z3009,Z7086,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z408 1),Z4487,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1391,Z5425,Z1391,Z1391⟩,⟨(R u109 Z2320 109),Z6367,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3283 64),Z7572,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4762 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1508 29),Z5569,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),Z6554,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3615⟩,⟨⟨(R u20 Z1008 20),(R Z4886 u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1800,(R Z5736 u62 62),Z1800,Z1800⟩,⟨Z2778,Z6818,Z2778,Z2778⟩,Z3884⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4252,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u120 Z1231 120),(R Z5220 u62 62),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 Z2122 109),Z6068,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3046,Z7120,Z3046,Z3046⟩⟩,⟨⟨(R u76 Z498 76),(R Z4547 u62 62),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1417,Z5453,Z1417,Z1417⟩,⟨(R u109 Z2361 109),Z6414,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3393,Z7637,Z3393,Z3393⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4783 u72 72),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1564 29),Z5603,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2602 113),Z6614,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3683⟩,⟨⟨Z1091,Z5067,Z1091,Z1091⟩,⟨Z1837,(R Z5781 u62 62),Z1837,Z1837⟩,⟨(R u120 Z2872 120),(R (R Z6856 u44 44) u108 108),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4131,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,Z5112,Z1140,Z1140⟩,⟨(R u109 Z1917 109),(R Z5862 u62 62),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2946,Z6959,Z2946,Z2946⟩⟩,⟨⟨Z300,Z4378,Z300,Z300⟩,⟨Z1327,Z5261,Z1327,Z1327⟩,⟨Z2209,(R (R Z6144 u44 44) u108 108),Z2209,Z2209⟩,⟨Z3093,Z7490,Z3093,Z3093⟩⟩,⟨⟨Z555,(R Z4668 u62 62),Z555,Z555⟩,⟨(R u29 Z1470 29),Z5500,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2421 109),(R (R Z6466 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3510,(R (R Z7748 u44 44) u108 108),Z3510,Z3510⟩⟩,⟨⟨Z936,(R Z4826 u72 72),Z936,Z936⟩,⟨(R u80 Z1640 80),Z5653,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u120 Z2666 120),Z6718,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4182 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1171,Z5141,Z1171,Z1171⟩,⟨(R u102 Z1975 102),Z5984,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2989,(R (R Z7002 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z359,Z4443,Z359,Z359⟩,⟨Z1359,Z5300,Z1359,Z1359⟩,⟨(R u45 Z2298 45),Z6262,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3209,Z7517,Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4722 u62 62),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z5531,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),Z6510,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3566⟩,⟨⟨(R u20 Z996 20),(R Z4852 u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1736,Z5701,Z1736,Z1736⟩,⟨(R u120 (R u102 Z2763 102) 120),Z6797,(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4212,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1202 20),Z5182,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 Z2037 39),Z6018,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3029,Z7096,Z3029,Z3029⟩⟩,⟨⟨Z455,(R Z4506 u62 62),Z455,Z455⟩,⟨Z1402,Z5430,Z1402,Z1402⟩,⟨(R u109 Z2324 109),Z6380,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,Z7580,Z3327,Z3327⟩⟩,⟨⟨(R Z745 u16 16),(R Z4767 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1530 93),Z5574,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2551 113),(R (R Z6576 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3619⟩,⟨⟨(R u20 Z1014 20),(R Z4891 u72 72),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1815,Z5742,Z1815,Z1815⟩,⟨(R u39 Z2807 39),Z6823,(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R Z3979 u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4319,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1254,Z5225,Z1254,Z1254⟩,⟨Z2156,Z6082,Z2156,Z2156⟩,⟨Z3050,(R (R Z7138 u44 44) u108 108),Z3050,Z3050⟩⟩,⟨⟨Z502,Z4564,Z502,Z502⟩,⟨(R u20 Z1424 20),Z5459,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2365 109),Z6420,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3399,Z7641,Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4802 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5612,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2612 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3708⟩,⟨⟨Z1107,Z5088,Z1107,Z1107⟩,⟨Z1847,(R Z5788 u62 62),Z1847,Z1847⟩,⟨(R u120 Z2879 120),(R (R Z6865 u44 44) u108 108),(R u120 Z2879 120),(R u120 Z2879 120)⟩,(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1145,Z5117,Z1145,Z1145⟩,⟨(R u102 Z1957 102),(R Z5872 u62 62),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2970,Z6974,Z2970,Z2970⟩⟩,⟨⟨(R u39 Z320 39),Z4396,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1332,(R Z5266 u62 62),Z1332,Z1332⟩,⟨(R Z2214 u44 44),Z6156,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3102 u108 108),Z7498,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4683,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1477 29),Z5507,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2470 80),Z6474,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3528,(R (R Z7776 u44 44) u108 108),Z3528,Z3528⟩⟩,⟨⟨Z980,(R Z4833 u72 72),Z980,Z980⟩,⟨(R Z1654 u128 128),Z5662,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2682 49),Z6725,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4194,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1181,(R Z5146 u62 62),Z1181,Z1181⟩,⟨(R u39 Z1987 39),Z5992,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2994,Z7056,Z2994,Z2994⟩⟩,⟨⟨Z366,Z4452,Z366,Z366⟩,⟨Z1369,(R Z5305 u62 62),Z1369,Z1369⟩,⟨(R u45 Z2312 45),Z6350,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3258 u128 128),Z7533,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z671,Z4728,Z671,Z671⟩,⟨(R u93 Z1498 93),Z5537,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),Z6534,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3575⟩,⟨⟨(R u20 Z1000 20),(R (R Z4857 u62 62) u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1754,Z5711,Z1754,Z1754⟩,⟨(R u102 Z2770 102),Z6803,(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4232,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1207 20),(R Z5190 u62 62),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u120 (R u102 Z2068 102) 120),Z6031,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨Z3033,Z7102,Z3033,Z3033⟩⟩,⟨⟨Z478,Z4516,Z478,Z478⟩,⟨Z1408,Z5438,Z1408,Z1408⟩,⟨Z2329,Z6388,Z2329,Z2329⟩,⟨Z3337,Z7586,Z3337,Z3337⟩⟩,⟨⟨Z750,(R Z4772 u72 72),Z750,Z750⟩,⟨(R u93 Z1534 93),(R Z5579 u62 62),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2555 113),Z6584,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩,⟨⟨(R u29 Z1056 29),(R (R Z4896 u62 62) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1821,(R Z5750 u62 62),Z1821,Z1821⟩,⟨(R u120 Z2820 120),(R (R Z6832 u44 44) u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨Z247,Z4343,Z247,Z247⟩,⟨(R u93 Z1281 93),(R Z5233 u62 62),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2161,Z6118,Z2161,Z2161⟩,⟨Z3054,(R (R Z7155 u44 44) u108 108),Z3054,Z3054⟩⟩,⟨⟨Z512,Z4579,Z512,Z512⟩,⟨Z1440,Z5468,Z1440,Z1440⟩,⟨(R u45 Z2385 45),Z6428,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3454,(R (R Z7667 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4810 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),Z5633,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2616 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3718⟩,⟨⟨Z1116,Z5095,Z1116,Z1116⟩,⟨Z1856,Z5842,Z1856,Z1856⟩,⟨(R (R u120 Z2888 120) u128 128),Z6889,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩,(R Z4038 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4046 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1127,Z5101,Z1127,Z1127⟩,⟨(R Z1866 u108 108),Z5851,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2895 49),Z6946,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4363 u62 62),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1304,Z5242,Z1304,Z1304⟩,⟨(R Z2183 u108 108),Z6124,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u64 Z3065 64),Z7332,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u76 Z544 76),Z4588,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u76 Z1449 76),Z5491,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6440,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3462,(R (R Z7698 u44 44) u108 108),Z3462,Z3462⟩⟩,⟨⟨Z926,(R Z4815 u72 72),Z926,Z926⟩,⟨(R u93 Z1593 93),Z5642,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u20 Z2644 20),Z6658,(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4152,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1154,Z5126,Z1154,Z1154⟩,⟨(R u102 Z1967 102),Z5958,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2979,Z6983,Z2979,Z2979⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4415 u62 62),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1352,Z5276,Z1352,Z1352⟩,⟨(R Z2236 u108 108),(R (R Z6208 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7507,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4699,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1487 93),Z5518,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),Z6486,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3539,(R (R Z7799 u44 44) u108 108),Z3539,Z3539⟩⟩,⟨⟨Z988,(R Z4842 u72 72),Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5688,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2720 113),(R (R Z6741 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4200,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1195,Z5156,Z1195,Z1195⟩,⟨(R u39 Z1998 39),(R (R Z6004 u44 44) u108 108),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2999,Z7082,Z2999,Z2999⟩⟩,⟨⟨(R Z377 u16 16),Z4467,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1383,Z5418,Z1383,Z1383⟩,⟨(R u109 Z2317 109),Z6360,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3270 64),Z7567,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4757 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5549 u62 62),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2523 49),(R (R Z6544 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3595⟩,⟨⟨(R u20 Z1005 20),(R Z4867 u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u39 Z1770 39),Z5732,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u120 Z2775 120),Z6812,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4247 u62 62),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1218 20),Z5215,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2115 109),Z6058,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3042,(R (R Z7111 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z495,Z4543,Z495,Z495⟩,⟨Z1413,Z5448,Z1413,Z1413⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6407,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3373,(R (R Z7612 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z807 80),(R Z4779 u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1555 29),Z5593,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),(R (R Z6602 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3658⟩,⟨⟨(R u93 Z1082 93),Z5058,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R Z5777 u62 62),Z1830,Z1830⟩,⟨(R u120 Z2867 120),(R (R Z6841 u44 44) u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4123,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,Z5108,Z1134,Z1134⟩,⟨Z1871,Z5856,Z1871,Z1871⟩,⟨(R u113 Z2934 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4371,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1321,Z5253,Z1321,Z1321⟩,⟨Z2187,Z6136,Z2187,Z2187⟩,⟨Z3080,(R (R Z7370 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z550,Z4663,Z550,Z550⟩,⟨(R u76 Z1458 76),Z5496,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2411 109),Z6458,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3467,(R (R Z7716 u44 44) u108 108),Z3467,Z3467⟩⟩,⟨⟨(R Z932 u84 84),(R Z4823 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1606,(R Z5650 u62 62),Z1606,Z1606⟩,⟨(R u120 Z2660 120),Z6690,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4171,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,(R Z5136 u62 62),Z1167,Z1167⟩,⟨(R u102 Z1972 102),Z5976,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2986,Z6989,Z2986,Z2986⟩⟩,⟨⟨Z354,Z4426,Z354,Z354⟩,⟨Z1356,(R Z5296 u62 62),Z1356,Z1356⟩,⟨(R Z2240 u108 108),Z6252,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3206 u128 128),Z7513,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z618,(R Z4704 u62 62),Z618,Z618⟩,⟨(R u93 Z1491 93),Z5526,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2510 113),Z6502,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3547,(R (R Z7825 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4847 u62 62) u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1712,Z5697,Z1712,Z1712⟩,⟨(R (R Z2757 u38 38) u56 56),Z6793,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4207,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1199,Z5178,Z1199,Z1199⟩,⟨(R u39 Z2003 39),Z6012,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z3018,(R (R Z7088 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4494,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5426,Z1394,Z1394⟩,⟨(R u109 Z2321 109),Z6368,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),Z7573,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z714,(R Z4763 u72 72),Z714,Z714⟩,⟨(R u93 Z1527 93),(R Z5570 u62 62),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),Z6570,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3616⟩,⟨⟨(R u20 Z1009 20),(R (R Z4887 u62 62) u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1812 u103 103),Z5737,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u102 Z2780 102),Z6820,(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4314,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u120 Z1236 120),Z5222,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨Z3047,(R (R Z7121 u44 44) u108 108),Z3047,Z3047⟩⟩,⟨⟨(R u76 Z499 76),(R Z4548 u62 62),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u20 Z1418 20),Z5454,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2362 109),Z6415,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3394,Z7638,Z3394,Z3394⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4799 u72 72),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1565 29),Z5605,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2603 113),Z6616,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3684⟩,⟨⟨Z1095,Z5068,Z1095,Z1095⟩,⟨(R Z1840 u44 44),Z5782,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 Z2873 120),Z6857,(R u120 Z2873 120),(R u120 Z2873 120)⟩,(R Z4022 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4134,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1142,(R Z5113 u62 62),Z1142,Z1142⟩,⟨(R u102 Z1951 102),(R Z5866 u62 62),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2950,Z6963,Z2950,Z2950⟩⟩,⟨⟨Z308,Z4379,Z308,Z308⟩,⟨Z1328,Z5262,Z1328,Z1328⟩,⟨(R Z2210 u44 44),Z6146,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7494 u44 44) u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z556,Z4671,Z556,Z556⟩,⟨(R u29 Z1473 29),(R Z5501 u62 62),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2424 109),(R (R Z6468 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3512,(R (R Z7751 u44 44) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u20 Z941 20),(R Z4827 u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u80 Z1644 80),Z5658,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2668,Z6719,Z2668,Z2668⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4183 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1172,Z5142,Z1172,Z1172⟩,⟨(R u102 Z1976 102),Z5986,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2990,(R (R Z7009 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z360,Z4447,Z360,Z360⟩,⟨Z1360,(R Z5301 u62 62),Z1360,Z1360⟩,⟨(R u45 Z2299 45),(R (R Z6268 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,Z7520,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4723 u62 62),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z5532,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2514 113),Z6512,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3570⟩,⟨⟨(R u20 Z997 20),(R Z4853 u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u102 Z1749 102),(R Z5705 u62 62),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u120 Z2764 120),(R (R Z6799 u44 44) u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4216,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1203,Z5184,Z1203,Z1203⟩,⟨(R u39 Z2039 39),Z6020,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3030,Z7099,Z3030,Z3030⟩⟩,⟨⟨Z459,(R Z4507 u62 62),Z459,Z459⟩,⟨Z1404,Z5431,Z1404,Z1404⟩,⟨(R u109 Z2325 109),Z6382,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R (R Z7581 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z746 u16 16),(R Z4769 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5575 u62 62),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),Z6578,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩,⟨⟨(R u20 Z1015 20),(R (R Z4892 u62 62) u72 72),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R Z1817 u103 103),Z5744,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2815 120),Z6824,(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z3982 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4322,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),Z5229,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2157 u44 44),Z6086,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3051,(R (R Z7145 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z503,Z4568,Z503,Z503⟩,⟨Z1426,Z5461,Z1426,Z1426⟩,⟨Z2382,(R (R Z6422 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3422,(R (R Z7645 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4806 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),Z5614,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2613 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3710⟩,⟨⟨Z1108,Z5089,Z1108,Z1108⟩,⟨Z1848,Z5838,Z1848,Z1848⟩,⟨(R u120 Z2882 120),(R (R Z6866 u44 44) u108 108),(R u120 Z2882 120),(R u120 Z2882 120)⟩,(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4142,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,Z5121,Z1146,Z1146⟩,⟨(R u102 Z1962 102),Z5919,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2973,(R (R Z6975 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨Z340,Z4402,Z340,Z340⟩,⟨Z1333,Z5267,Z1333,Z1333⟩,⟨Z2215,Z6184,Z2215,Z2215⟩,⟨(R (R Z3103 u108 108) u128 128),Z7501,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4686 u62 62),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1483 29),(R Z5508 u62 62),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6476,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3531,(R (R Z7778 u44 44) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R Z983 u84 84),(R Z4835 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5667,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2688 49),Z6734,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4195,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1184,Z5147,Z1184,Z1184⟩,⟨(R u39 Z1989 39),Z5994,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2995,Z7057,Z2995,Z2995⟩⟩,⟨⟨Z369,Z4459,Z369,Z369⟩,⟨Z1370,Z5306,Z1370,Z1370⟩,⟨(R u109 Z2313 109),Z6352,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3259 u128 128),Z7535,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z688,(R Z4730 u62 62),Z688,Z688⟩,⟨(R u93 Z1499 93),Z5539,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2518 113),Z6535,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3577⟩,⟨⟨(R u20 Z1001 20),(R Z4858 u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u102 Z1755 102),Z5712,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 Z2771 120),Z6806,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4234,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1209,Z5191,Z1209,Z1209⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6046,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨Z3034,Z7105,Z3034,Z3034⟩⟩,⟨⟨(R u76 Z486 76),Z4527,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1409,Z5440,Z1409,Z1409⟩,⟨(R u45 Z2330 45),Z6396,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,(R (R Z7590 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z759 80),(R Z4773 u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1535 93),Z5580,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2556 113),Z6588,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩,⟨⟨(R u29 Z1057 29),(R Z4897 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1822,Z5751,Z1822,Z1822⟩,⟨(R u120 Z2822 120),Z6833,(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R Z3996 u72 72)⟩⟩,⟨⟨⟨Z261,Z4350,Z261,Z261⟩,⟨(R u93 Z1286 93),Z5234,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,Z6119,Z2170,Z2170⟩,⟨(R u64 Z3057 64),(R (R Z7156 u44 44) u108 108),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z531,Z4580,Z531,Z531⟩,⟨(R u76 Z1442 76),(R Z5471 u62 62),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2386 45),Z6430,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3455,(R (R Z7668 u44 44) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4811 u62 62) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z5635,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2617 113),(R (R Z6642 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3719⟩,⟨⟨Z1118,Z5096,Z1118,Z1118⟩,⟨Z1857,Z5844,Z1857,Z1857⟩,⟨(R u120 Z2889 120),Z6893,(R u120 Z2889 120),(R u120 Z2889 120)⟩,(R Z4039 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28238 ok28238)
