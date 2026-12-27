import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s29037 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 846771849111306380) (lf 100062001020958) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7718215763) (lf 954863182198341686) (lf 7718215763) (lf 7718215763)) (node (lf 9224480056519836713138) (lf 1130537662861443182) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13356032135) (lf 1144021519011135528) (lf 13356032135) (lf 13356032135)) (node (lf 93694038668630720082395158) (lf 810740298346299432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827027) (lf 139654620758080) (lf 1827027) (lf 1827027)) (node (lf 141303956300009) (lf 140747421188116) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1482901) (lf 116561319460928) (lf 1482901) (lf 1482901)) (node (lf 680003) (lf 819749695416352812) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1130531058946473992) (lf 7315726437) (lf 7315726437)) (node (lf 3162391) (lf 140753863868472) (lf 3162391) (lf 3162391))) (node (node (lf 8412526037914533249156) (lf 136353803845699) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035269) (lf 963865983540789294) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 1130511269750145062) (lf 7449976939) (lf 7449976939)) (lf 3490125))) (node (node (node (lf 1597575) (lf 94560953065502) (lf 1597575) (lf 1597575)) (node (lf 1071961176664260774) (lf 112155421147166) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762089264516544363790356) (lf 136351656296502) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028021) (lf 936823494652919816) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11476787339) (lf 107214061174830) (lf 11476787339) (lf 11476787339)) (node (lf 1405158271937331240) (lf 900812290893873192) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1810645) (lf 963882476886474828) (lf 1810645) (lf 1810645)) (node (lf 14020088513050675347516) (lf 7674728330355460833316) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12282159251) (lf 918844288233209928) (lf 12282159251) (lf 12282159251)) (node (lf 112713432342661) (lf 900814488709169196) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 1130531059214909452) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 8781695121958818873412) (lf 3309861) (lf 3309861))) (node (node (lf 6715398561535624495238) (lf 1144052852273938499) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388921925) (lf 95663954706478) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127639757) (lf 138004682096696) (lf 139104127639757) (lf 139104127639757)) (lf 3359067))) (node (node (node (lf 4630814725) (lf 6442999838) (lf 4630814725) (lf 4630814725)) (node (lf 92487031301390908245950482) (lf 117654187327518) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003847) (lf 109956397858880) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975260727) (lf 9076861008551869251592) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5301854223) (lf 900827139937992756) (lf 5301854223) (lf 5301854223)) (node (lf 1126004373065187498) (lf 1117009267095404584) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 17047478486) (lf 139646433230926) (lf 17047478486) (lf 17047478486)) (node (lf 9445881521099734106302) (lf 140748494929956) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 120958896734348) (lf 963882476215304259) (lf 120958896734348) (lf 120958896734348)) (node (lf 1035937878814244998) (lf 1144008871808450604) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 1130534357884059662) (lf 16577798375) (lf 16577798375)) (node (lf 3178809) (lf 1153049061244076102) (lf 3178809) (lf 3178809))) (node (node (lf 7046897705) (lf 94562295316510) (lf 7046897705) (lf 7046897705)) (node (lf 130305886871693) (lf 1144050656471924782) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503584176538450182190) (lf 140754334285892) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3260771))) (node (node (node (lf 4764803079) (lf 107213658521640) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337364) (lf 7822194198753371848744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603593) (lf 16643637312) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775440055) (lf 9002947934765865107470) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1225023080049508360) (lf 107214598307894) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 4362592287) (lf 7527055302971760164908) (lf 4362592287) (lf 4362592287)) (node (lf 942147) (lf 138555109113952) (lf 942147) (lf 942147)) (node (lf 3416479) (lf 140748629147686) (lf 3416479) (lf 3416479))) (node (node (lf 29140078338053) (lf 16644595790) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120437257) (lf 810743596881182766) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353596925313064) (lf 1130538756333289492) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3260741) (lf 9076861061328427384936) (lf 3260741) (lf 3260741))) (node (node (lf 11745468587) (lf 954858784151683102) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 918833285265195060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248919785) (lf 138004279394392) (lf 17248919785) (lf 17248919785)) (lf 3285391)))) (node (node (node (node (lf 548871) (lf 3506557) (lf 548871) (lf 548871)) (node (lf 1062952877763625100) (lf 109955995140126) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309215443) (lf 1135007169977516086) (lf 16309215443) (lf 16309215443)) (node (lf 68727329300565) (lf 140754334695542) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9740205152082650513412) (lf 900827139401121836) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 855784546461073558) (lf 7896026211044618059816) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056403) (lf 963880277192065096) (lf 2056403) (lf 2056403)) (node (lf 136905708437736) (lf 7674728322658879438870) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14295670933) (lf 10939531328) (lf 14295670933) (lf 14295670933)) (node (lf 1728707) (lf 9297978762848117375020) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1130538755527983112) (lf 7852630117) (lf 7852630117)) (node (lf 3293463) (lf 8707755023276515573828) (lf 3293463) (lf 3293463))) (node (node (lf 88858040197222780681601030) (lf 138549404860512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044949476249747652) (lf 1144009971319963694) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726091) (lf 1130531060959739942) (lf 15906726091) (lf 15906726091)) (lf 3539279))) (node (node (node (lf 1335443) (lf 98960543219742) (lf 1335443) (lf 1335443)) (node (lf 8781505959233624260750) (lf 1135019264605519902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364932) (lf 9298113876334496874550) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461525) (lf 882780299661443080) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5167489029) (lf 95668451147822) (lf 5167489029) (lf 5167489029)) (node (lf 1007679) (lf 918826688195428392) (lf 1007679) (lf 1007679)) (node (lf 1826911) (lf 136353132838988) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 7674737337554715590692) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429905047) (lf 109957605818435) (lf 14429905047) (lf 14429905047)) (node (lf 8412634141899923931268) (lf 918828887218683948) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1130538755796418572) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 936857580050448454) (lf 3260711) (lf 3260711))) (node (node (lf 8486322024707295297670) (lf 810740295393411102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 954858784957300782) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 891820486613844036) (lf 15906676909) (lf 15906676909)) (lf 3490139))) (node (node (node (lf 11074084997) (lf 16644595742) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 16643784734) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 1135017065582231616) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 7674584201973245181964) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9597698182) (lf 98962489499700) (lf 9597698182) (lf 9597698182)) (node (lf 4094074925) (lf 1117010366607048744) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 1117010369559838804) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002361) (lf 7305793449980110340134) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10551960982613777399822) (lf 136353132675139) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 44535120453701) (lf 963864884700430380) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 1130485979774369812) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 1071971067906162768) (lf 3391803) (lf 3391803))) (node (node (lf 128104447402149) (lf 954857684640038942) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886822541) (lf 819754094670823476) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 1130533262130511942) (lf 17114718439) (lf 17114718439)) (lf 3211625))) (node (node (node (lf 2617434119) (lf 92364211552291) (lf 2617434119) (lf 2617434119)) (node (lf 134702322458773) (lf 9371720700947792756776) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549287205854937160) (lf 116554675683392) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 140204310323415) (lf 9076861011850404134926) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 945853788350218387) (lf 1135007169977434147) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4228243487) (lf 783720899605282860) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 137999849668635) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 107758045659192) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414891845003001860) (lf 139651063988302) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333810761) (lf 819750793988456494) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835915977) (lf 1130511268676403222) (lf 136904835915977) (lf 136904835915977)) (lf 3211591)) (node (node (lf 15772016811) (lf 1135002771930857502) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412365) (lf 136351522078772) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753462198504) (lf 138005219033176) (lf 140753462198504) (lf 140753462198504)) (lf 3195253)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 7449468967) (lf 117653516058654) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369477) (lf 1117002670965063734) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028083) (lf 1152998479547695112) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11342520453) (lf 963864884029186092) (lf 11342520453) (lf 11342520453)) (node (lf 1107989974220062870) (lf 954855485616947240) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321749) (lf 954875276826361932) (lf 6510321749) (lf 6510321749)) (node (lf 1024123) (lf 891795195497594902) (lf 1024123) (lf 1024123))) (node (node (lf 117110136283269) (lf 16644333632) (lf 117110136283269) (lf 117110136283269)) (node (lf 55531042086981) (lf 94563235004460) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 1130494775330652172) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 8560226106682844512324) (lf 3440927) (lf 3440927))) (node (node (lf 100617059377319) (lf 139646433230915) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044949476249747592) (lf 918829986730311726) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792478765) (lf 1130538757541249062) (lf 68726792478765) (lf 68726792478765)) (lf 3473749))) (node (node (node (lf 1409359877) (lf 109955995164702) (lf 1409359877) (lf 1409359877)) (node (lf 532527) (lf 6443089950) (lf 532527) (lf 532527)) (node (lf 9003002017000365523092) (lf 9298122883533751631926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513108) (lf 891787498916200456) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11610988677) (lf 136351120121902) (lf 11610988677) (lf 11610988677)) (node (lf 1548459) (lf 1117004869048827944) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 9372081008709192351820) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513899808129212) (lf 936838888352776228) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10134659209) (lf 1135017070347386952) (lf 10134659209) (lf 10134659209)) (node (lf 47834058006599) (lf 1117004869317263404) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 137998239203342) (lf 7047274535) (lf 7047274535)) (node (lf 3195179) (lf 1153035867104346182) (lf 3195179) (lf 3195179))) (node (node (lf 7046766631) (lf 963862685005709342) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947140) (lf 963865984212058158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 107760394633284) (lf 139104127590605) (lf 139104127590605)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 139651063988254) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 139654620758046) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 963882476215304256) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086115580952630) (lf 1153035863212032012) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 95667109314694) (lf 1135006073083625524) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548469) (lf 1134999473396383784) (lf 1548469) (lf 1548469)) (node (lf 843877) (lf 1135043459767304276) (lf 843877) (lf 843877)) (node (lf 141304291885304) (lf 1153029267886997542) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 352291) (lf 1144026466477916236) (lf 352291) (lf 352291)) (node (lf 48933703852103) (lf 136350985355308) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 1130512368053829652) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 1153052360450097232) (lf 3375425) (lf 3375425))) (node (node (lf 127554691580068) (lf 1135001672419213342) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854107422429315212) (lf 918833285130879028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452463) (lf 140754334302278) (lf 140203773452463) (lf 140203773452463)) (lf 3342697))) (node (node (node (lf 10134560903) (lf 963862685005709347) (lf 10134560903) (lf 10134560903)) (node (lf 1098977826827436180) (lf 783718699374067752) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 761931) (lf 117654187327552) (lf 761931) (lf 761931)) (node (lf 9372063017957968363734) (lf 7305793440084505690132) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1243022085866012676) (lf 109964249595968) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 17114325175) (lf 810742495222071340) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 1130484879457419272) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 108857557303352) (lf 3293449) (lf 3293449))) (node (node (lf 99517145063557) (lf 116561319559252) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485877828) (lf 7896026214343152943150) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241449) (lf 1130531059885998102) (lf 15638241449) (lf 15638241449)) (lf 3342663)) (node (node (lf 7315234859) (lf 918833285130780702) (lf 7315234859) (lf 7315234859)) (node (lf 6510223439) (lf 963869282746941492) (lf 6510223439) (lf 6510223439)) (node (lf 140753327947984) (lf 1130534363923857512) (lf 140753327947984) (lf 140753327947984)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 105015105872015) (lf 139646432968734) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972254741) (lf 1117004869988352054) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 7674584199774221926408) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2885804043) (lf 1135014320024813612) (lf 2885804043) (lf 2885804043)) (node (lf 35737953558569) (lf 7527172394363048755240) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369941) (lf 1144026463994495052) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 9076861016248450646038) (lf 2056435) (lf 2056435))) (node (node (lf 47832447049751) (lf 138546787147840) (lf 47832447049751) (lf 47832447049751)) (node (lf 97926681079912863791333380) (lf 136350985093164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1130512367516958732) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 1062957271447437380) (lf 3178789) (lf 3178789))) (node (node (lf 127005875314855) (lf 139654621061246) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772262603) (lf 9298077843139431333934) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 138002668585016) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3211609))) (node (node (node (lf 2483134469) (lf 5235040286) (lf 2483134469) (lf 2483134469)) (node (lf 532521) (lf 116554675683358) (lf 532521) (lf 532521)) (node (lf 52232775721031) (lf 1135043457754038326) (lf 52232775721031) (lf 52232775721031)) (node (lf 9298262528114529304756) (lf 1153035862943596552) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1171471) (lf 98966985769012) (lf 1171471) (lf 1171471)) (node (lf 2056383) (lf 136350716772392) (lf 2056383) (lf 2056383)) (node (lf 8523604047) (lf 117654187327566) (lf 8523604047) (lf 8523604047)) (node (lf 14093884496544365527102) (lf 9002947946860493013028) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 253979) (lf 112163272900684) (lf 253979) (lf 253979)) (node (lf 98531217821732469624815622) (lf 963864884029276204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 78071231373326) (lf 7986798663) (lf 7986798663)) (node (lf 3195187) (lf 140750776631366) (lf 3195187) (lf 3195187))) (node (node (lf 3825541157) (lf 1144006672784883742) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939107644646129676) (lf 136351119573038) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 1130534361507938372) (lf 1957999) (lf 1957999)) (lf 3539297))) (node (node (node (lf 1105927) (lf 878300894658461736) (lf 1105927) (lf 1105927)) (node (lf 64325255864357) (lf 774711499179786280) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108003719927611542) (lf 1144026463994478656) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204444672231) (lf 1153011674090078222) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 663567) (lf 918834384642531382) (lf 663567) (lf 663567)) (node (lf 2072765) (lf 9372080988917983051816) (lf 2072765) (lf 2072765)) (node (lf 876647) (lf 1135024762163822678) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 1153030367398641702) (lf 3285391) (lf 3285391))) (node (node (lf 1400995) (lf 117653516173379) (lf 1400995) (lf 1400995)) (node (lf 48933166964745) (lf 1144050656337707052) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621353597059760168) (lf 1130531059751780372) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3547567) (lf 140753058463832) (lf 3547567) (lf 3547567))) (node (node (lf 127554691563656) (lf 95661806960670) (lf 127554691563656) (lf 127554691563656)) (node (lf 61028197556239) (lf 136351521964084) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040960209) (lf 1130534362313244752) (lf 16040960209) (lf 16040960209)) (lf 3309933))) (node (node (node (lf 11208351879) (lf 136352529449000) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 9297942731852075089960) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 16643784768) (lf 1827037) (lf 1827037)) (node (lf 9372063017957162926262) (lf 1153029266679037972) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14295408787) (lf 10939383872) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 1116991675177533484) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 1130511267736879112) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 1098992666072973368) (lf 3457297) (lf 3457297))) (node (node (lf 125906229502117) (lf 1144030862041055299) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 9371765740242601426990) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016041) (lf 1130538756467507222) (lf 16712016041) (lf 16712016041)) (lf 3293515)) (node (node (lf 90673421238057828838834188) (lf 1135006070465789982) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432137) (lf 1144013269855109172) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 1130534364192292972) (lf 16443662515) (lf 16443662515)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 1062952877763674276) (lf 136351656099870) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430150867) (lf 963870381587300406) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 1130538762373087342) (lf 2007157) (lf 2007157))) (node (node (lf 7305658333200028598407) (lf 94568939257900) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407855638) (lf 819747495453573160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 1144052852273938496) (lf 1827019) (lf 1827019)) (node (lf 141303956283625) (lf 9076861015148939018260) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1745045) (lf 117653516058659) (lf 1745045) (lf 1745045)) (node (lf 1614019) (lf 7822239236948668891180) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1130533257969762312) (lf 7852597349) (lf 7852597349)) (node (lf 3211543) (lf 7674737355146901635140) (lf 3211543) (lf 3211543))) (node (node (lf 8412526040113556504708) (lf 1135024762163740739) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455598217) (lf 95663954591790) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960523) (lf 1130512369261789222) (lf 7449960523) (lf 7449960523)) (lf 3359055))) (node (node (node (lf 1204363) (lf 94562496643102) (lf 1204363) (lf 1204363)) (node (lf 1071952929991475342) (lf 954875276826345502) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632852) (lf 1135007169977630774) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205973) (lf 140746615619592) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13624270987) (lf 900827139535339566) (lf 13624270987) (lf 13624270987)) (node (lf 499739) (lf 1117002670025539624) (lf 499739) (lf 499739)) (node (lf 16980353229) (lf 1117010369022967884) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675216444) (lf 882795692824231972) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14429642899) (lf 109964249645128) (lf 14429642899) (lf 14429642899)) (node (lf 125908377215173) (lf 900814489917128748) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 1130533258238197772) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 1153049061109858372) (lf 3162407) (lf 3162407))) (node (node (lf 8486322024707362447522) (lf 1144052856904466556) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928551710789) (lf 136351119425582) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 138005084799032) (lf 130307900154029) (lf 130307900154029)) (lf 3391835))) (node (node (node (lf 78582687194285503361908741) (lf 13087014942) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 12282405043) (lf 136353803845662) (lf 12282405043) (lf 12282405043)) (node (lf 47834326425623) (lf 954873077803057216) (lf 47834326425623) (lf 47834326425623)) (node (lf 65428660084791) (lf 7674485122781442850828) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5301985295) (lf 918833285130903604) (lf 5301985295) (lf 5301985295)) (node (lf 4362575925) (lf 9298113868637915480104) (lf 4362575925) (lf 4362575925)) (node (lf 53332555800657) (lf 138555109113934) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445881521099733975230) (lf 9076861023945032040484) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551816850382935736334) (lf 112161125564492) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8486466154191170060422) (lf 954857685445673004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 1130537656418992142) (lf 15638257863) (lf 15638257863)) (node (lf 3211577) (lf 9076861042636729712710) (lf 3211577) (lf 3211577))) (node (node (lf 7046766601) (lf 900814488306286622) (lf 7046766601) (lf 7046766601)) (node (lf 130306155323589) (lf 9372080992216517935150) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503516619794991923246) (lf 1130517868967493702) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3309923))) (node (node (node (lf 1543626759) (lf 900812289282998307) (lf 1543626759) (lf 1543626759)) (node (lf 99517816152213) (lf 774711501327269928) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 138546787237952) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775308983) (lf 1153035863346249742) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1543675923) (lf 136351656099875) (lf 1543675923) (lf 1543675923)) (node (lf 8523358271) (lf 783720898397323308) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 139654620758112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3449251) (lf 9076861025044543668262) (lf 3449251) (lf 3449251))) (node (node (lf 55528894275589) (lf 138546787237955) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745221) (lf 1116991675311751214) (lf 57730333745221) (lf 57730333745221)) (node (lf 16712016103) (lf 140754333892628) (lf 16712016103) (lf 16712016103)) (node (lf 3293509) (lf 9076870070726705397868) (lf 3293509) (lf 3293509))) (node (node (lf 11611234443) (lf 963865983540641822) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929432590) (lf 918833286473154612) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906709713) (lf 138004547862616) (lf 15906709713) (lf 15906709713)) (lf 3309935)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 112155286831134) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1144014369366474806) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300533) (lf 5239505895649074839560) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11342520455) (lf 918828887084204067) (lf 11342520455) (lf 11342520455)) (node (lf 1107989974220161190) (lf 819747497601056808) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056395) (lf 1144024264971239496) (lf 2056395) (lf 2056395)) (node (lf 140754200477928) (lf 8560172038198548529174) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12147925125) (lf 6442999872) (lf 12147925125) (lf 12147925125)) (node (lf 1613893) (lf 9371765739143089799212) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 140754333794312) (lf 7315693637) (lf 7315693637)) (node (lf 3326231) (lf 8781541999571487998020) (lf 3326231) (lf 3326231))) (node (node (lf 88859811120685952419553314) (lf 138546787385411) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 936859236700815496) (lf 7527172397661583638574) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9224444023324234301610) (lf 1130533259983028262) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375445))) (node (node (node (lf 7158066364012550996100) (lf 107214597963806) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362461229) (lf 1144026463994478622) (lf 4362461229) (lf 4362461229)) (node (lf 990909030104334484) (lf 9371900852629469298742) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664461493) (lf 8560172030501967134728) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5167751181) (lf 95663954616366) (lf 5167751181) (lf 5167751181)) (node (lf 94905178124558540946620442) (lf 7822338313941447966760) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 1135019264605683788) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131228) (lf 891802892078989348) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118209782145171) (lf 109964249792584) (lf 118209782145171) (lf 118209782145171)) (node (lf 8412670170696942895236) (lf 7822338316140471222316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 140754333827084) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 8560226107782356140102) (lf 3309863) (lf 3309863))) (node (node (lf 1384489) (lf 819747494782369822) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 1117009267498057774) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484301) (lf 1130512371275055172) (lf 16980484301) (lf 16980484301)) (lf 3539291))) (node (node (node (lf 13221568645) (lf 138546787147806) (lf 13221568645) (lf 13221568645)) (node (lf 16308953267) (lf 138546787385374) (lf 16308953267) (lf 16308953267)) (node (lf 103366625961301253300994070) (lf 1144024264971190336) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798732086116386390070) (lf 936825693676175372) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 95667109314694) (lf 107214464090164) (lf 95667109314694) (lf 95667109314694)) (node (lf 8389107765) (lf 9298122875837170237480) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 9298122900026426048596) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249067261) (lf 7674728331454972461094) (lf 17249067261) (lf 17249067261))) (node (node (lf 86441664369572064459407374) (lf 136353133649996) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 48933166964805) (lf 1117010366875484204) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 1130494775867523092) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 140751447720016) (lf 3506491) (lf 3506491))) (node (node (lf 128104447402121) (lf 963864884028997662) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132676) (lf 1116992775226048564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 1130534361642156102) (lf 16040911023) (lf 16040911023)) (lf 3228009))) (node (node (node (lf 4764917767) (lf 107213658636328) (lf 4764917767) (lf 4764917767)) (node (lf 846776247694688404) (lf 6715398561528040243240) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1549291054346977352) (lf 136353669611584) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 140204310323383) (lf 7674584206371291693076) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1220629) (lf 1135007169977540662) (lf 1220629) (lf 1220629)) (node (lf 8523341871) (lf 1116988376642601004) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 16845045787) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 1044942872669356088) (lf 3178761) (lf 3178761))) (node (node (lf 99517413531813) (lf 963886874261880899) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852041) (lf 7379517380278345973806) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835915945) (lf 1130512368188047382) (lf 136904835915945) (lf 136904835915945)) (lf 3227975)) (node (node (lf 8633859947400709554314) (lf 1144009971319816222) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465229) (lf 1135006070466002996) (lf 5436465229) (lf 5436465229)) (node (lf 130857723298000) (lf 17180876888) (lf 130857723298000) (lf 130857723298000)) (lf 3277173)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 7449468943) (lf 6442975262) (lf 7449468943) (lf 7449468943)) (node (lf 48933972369429) (lf 918834384776822838) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641320661) (lf 7674485120582419595272) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13490004101) (lf 94564442988588) (lf 13490004101) (lf 13490004101)) (node (lf 9076653868811560468630) (lf 92365419708456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 963882476215320652) (lf 6510321741) (lf 6510321741)) (node (lf 1040507) (lf 8560181045397803286550) (lf 1040507) (lf 1040507))) (node (node (lf 1237015) (lf 16643547200) (lf 1237015) (lf 1237015)) (node (lf 46734412128261) (lf 954857684640202796) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 137998104985612) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 8781587035567761784900) (lf 3473695) (lf 3473695))) (node (node (lf 96218610196615) (lf 139651063988320) (lf 96218610196615) (lf 96218610196615)) (node (lf 1044949476249731208) (lf 7822338317239982850094) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792429645) (lf 140754334040102) (lf 68726792429645) (lf 68726792429645)) (lf 3359063))) (node (node (node (lf 2483101701) (lf 109964249595934) (lf 2483101701) (lf 2483101701)) (node (lf 4362444841) (lf 16643637278) (lf 4362444841) (lf 4362444841)) (node (lf 1098999269653250196) (lf 136351656443958) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040563618513076) (lf 8560181037701221892104) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13758472325) (lf 1135002771930857507) (lf 13758472325) (lf 13758472325)) (node (lf 2056381) (lf 9298077839840896450600) (lf 2056381) (lf 2056381)) (node (lf 6376054863) (lf 136353669611598) (lf 6376054863) (lf 6376054863)) (node (lf 9335178535360133824700) (lf 8560226089090658467876) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237129) (lf 1144024264971190339) (lf 1237129) (lf 1237129)) (node (lf 98531217821735768226848834) (lf 9298077842039919706156) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986864231) (lf 1130511268139532302) (lf 7986864231) (lf 7986864231)) (node (lf 3309867) (lf 1044943972181147718) (lf 3309867) (lf 3309867))) (node (node (lf 31338833174537) (lf 92365419511838) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344237589254090412032012) (lf 1117010367009701934) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 138001863344196) (lf 139104127590573) (lf 139104127590573)) (lf 3473761))) (node (node (node (lf 11074183301) (lf 774711505823563816) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579221) (lf 1144052852273938462) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951430) (lf 112156629106752) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204444672243) (lf 9076861010750892507148) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1006739465) (lf 1144021519816441908) (lf 1006739465) (lf 1006739465)) (node (lf 16980091061) (lf 1144006672785342504) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 1144050659022061652) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 7674737338654227218470) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 1144026463994478659) (lf 417827) (lf 417827)) (node (lf 57729796874311) (lf 1135001672419639340) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1130517865612050452) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 1153055658985029712) (lf 3408193) (lf 3408193))) (node (node (lf 1044928033423917192) (lf 1144008871808172062) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028331806791) (lf 98961281515572) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144045712696983726) (lf 138002668650576) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3178861))) (node (node (node (lf 11208302727) (lf 963877533915988008) (lf 11208302727) (lf 11208302727)) (node (lf 9002857884217955877012) (lf 7895990182247599030312) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778315) (lf 136353803845696) (lf 778315) (lf 778315)) (node (lf 9372063017957968363702) (lf 7674728321559367811092) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10182981059645083369476) (lf 112161125400640) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17114325167) (lf 7527082324569524437036) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 1130485978969063432) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 1044943972181000248) (lf 3326217) (lf 3326217))) (node (node (lf 125906229469349) (lf 136353669611587) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135164195684672269221896) (lf 819750796135940142) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835899593) (lf 1130533258909286422) (lf 136904835899593) (lf 136904835899593)) (lf 3457353)) (node (node (lf 3020201997) (lf 98961281417246) (lf 3020201997) (lf 3020201997)) (node (lf 53331750395977) (lf 9298122882434240004148) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 1130537662458789992) (lf 7986913395) (lf 7986913395)) (lf 3277175)))) (node (node (node (node (lf 1138823) (lf 13086752803) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 918844280247222302) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 9298077847537477845046) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706483601589) (lf 7231871349203642138632) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5033287691) (lf 1144021519279570988) (lf 5033287691) (lf 5033287691)) (node (lf 35737953542185) (lf 900812289685913640) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 1117009269511323724) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 7674593222366639472676) (lf 2056427) (lf 2056427))) (node (node (lf 10256632915856606773254) (lf 138551552344128) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97926681115941660810297348) (lf 1135001672419377196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1130517865075179532) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 1071964470836396100) (lf 3195173) (lf 3195173))) (node (node (lf 127004935774343) (lf 139654620758083) (lf 127004935774343) (lf 127004935774343)) (node (lf 13758980235) (lf 9371864819434403758126) (lf 13758980235) (lf 13758980235)) (node (lf 16980484331) (lf 16845045816) (lf 16980484331) (lf 16980484331)) (lf 3277145))) (node (node (node (lf 4630618117) (lf 13086867486) (lf 4630618117) (lf 4630618117)) (node (lf 1369129474180087848) (lf 136353669611550) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 65426915254343) (lf 1144050657008795702) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298276040562678857908) (lf 1044909887320686600) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2080497675) (lf 98960543318068) (lf 2080497675) (lf 2080497675)) (node (lf 1466539) (lf 1144006672785195048) (lf 1466539) (lf 1466539)) (node (lf 6375989279) (lf 136353803845710) (lf 6375989279) (lf 6375989279)) (node (lf 115457101795695841518534718) (lf 9076734923155465437220) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1220749) (lf 954875276826345507) (lf 1220749) (lf 1220749)) (node (lf 127008023060679) (lf 94564443078700) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 137998239465486) (lf 7986798631) (lf 7986798631)) (node (lf 3391797) (lf 8707908146763358076998) (lf 3391797) (lf 3391797))) (node (node (lf 7046766629) (lf 783720896249823262) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114897932) (lf 1135002771931267118) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438324303) (lf 1130537660042870852) (lf 69826438324303) (lf 69826438324303)) (lf 3162467))) (node (node (node (lf 1006706695) (lf 819747502097350696) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864341) (lf 7379472340983537303592) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553853078) (lf 116553870327872) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204444672215) (lf 936826793187803150) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 106505) (lf 954863182198366262) (lf 106505) (lf 106505)) (node (lf 1564735) (lf 6641611587432091074604) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 1135043459901522006) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 936839987864404006) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 117660831105102) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 9372080991117006307372) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 1130533258775068692) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178821) (lf 1108015258624950360) (lf 3178821) (lf 3178821))) (node (node (lf 1400875) (lf 900815587817930782) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 1135006070465888308) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248936169) (lf 1130537660848177232) (lf 17248936169) (lf 17248936169)) (lf 3162479))) (node (node (node (lf 13355835527) (lf 1134999476013858856) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508519) (lf 9371729708147047514152) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 138546787385408) (lf 1810643) (lf 1810643)) (node (lf 9372058511608756486326) (lf 891794095985967124) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12147925139) (lf 5235040320) (lf 12147925139) (lf 12147925139)) (node (lf 565315) (lf 9297969755648862617644) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 1130512367248523272) (lf 1597603) (lf 1597603)) (node (lf 3195157) (lf 127550328864824) (lf 3195157) (lf 3195157))) (node (node (lf 125905692565637) (lf 1144030866671910996) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035271) (lf 918829986595995694) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638012073) (lf 936838890701586468) (lf 15638012073) (lf 15638012073)) (lf 3375437)) (node (node (lf 95119232770189) (lf 1144013269854748702) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027423944) (lf 9372080995515052818484) (lf 14027423944) (lf 14027423944)) (node (lf 16577880275) (lf 1130537662727225452) (lf 16577880275) (lf 16577880275)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 1062944631225090188) (lf 1135007169977434142) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309199059) (lf 100062001102902) (lf 16309199059) (lf 16309199059)) (node (lf 68727329415253) (lf 140754334629998) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1122313) (lf 107213926957100) (lf 1122313) (lf 1122313)) (node (lf 93696104730988573316399126) (lf 7379517376979811090472) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056415) (lf 918844280381472840) (lf 2056415) (lf 2056415)) (node (lf 1153058410315284712) (lf 7674584207470803320854) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12147925125) (lf 117653516083264) (lf 12147925125) (lf 12147925125)) (node (lf 1630403) (lf 819749696624312364) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1130534357481406472) (lf 7047258181) (lf 7047258181)) (node (lf 3227927) (lf 891820484265033796) (lf 3227927) (lf 3227927))) (node (node (lf 1368103) (lf 16643784771) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 136351119310894) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 1130517866820010022) (lf 7181262891) (lf 7181262891)) (lf 3408207))) (node (node (node (lf 1335435) (lf 95660598911006) (lf 1335435) (lf 1335435)) (node (lf 1071961176664260750) (lf 112156629106718) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726246480931749908) (lf 1144014369366589494) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641205941) (lf 7305793433487435923464) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 909820592747806859) (lf 954870335063883822) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1007677) (lf 9298059825442386935848) (lf 1007677) (lf 1007677)) (node (lf 1810637) (lf 9298122895628379537484) (lf 1810637) (lf 1810637)) (node (lf 14020088513050138345532) (lf 8560172045895129923620) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12282159239) (lf 954873085252239432) (lf 12282159239) (lf 12282159239)) (node (lf 117111747289221) (lf 1117002670293975084) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 1130534357749841932) (lf 16443547813) (lf 16443547813)) (node (lf 3211559) (lf 9076861041537218084932) (lf 3211559) (lf 3211559))) (node (node (lf 8486285992611741450374) (lf 774711497837576222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336231399437) (lf 1135002771931119662) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 138005219033144) (lf 16980484325) (lf 16980484325)) (lf 3440987))) (node (node (node (lf 9463472261) (lf 16644333598) (lf 9463472261) (lf 9463472261)) (node (lf 12148170899) (lf 1135024762163740702) (lf 12148170899) (lf 12148170899)) (node (lf 65426781003799) (lf 109957605818432) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975162455) (lf 639588118806249484) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 43433863667727) (lf 963877534721294388) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362575917) (lf 9371900844932887904296) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 139654620758094) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099197104318) (lf 1044926379994841126) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960965571011592206) (lf 112156629106755) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1035945575395639430) (lf 1117009267363840044) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 1130538755930636302) (lf 15638257831) (lf 15638257831)) (node (lf 3277113) (lf 1044949469739286608) (lf 3277113) (lf 3277113))) (node (node (lf 57728185999369) (lf 918828887084204062) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724033677) (lf 819754092523339828) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718443) (lf 138001997561926) (lf 17114718443) (lf 17114718443)) (lf 3342691))) (node (node (node (lf 2617368583) (lf 900827139132686376) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573477) (lf 1116987276862521384) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287332425) (lf 139646433083456) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310421719) (lf 1044913185855569934) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10134659219) (lf 136351656992822) (lf 10134659219) (lf 10134659219)) (node (lf 4228309023) (lf 7822203208151649861676) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 1144052852273938528) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 891820483057057848) (lf 3482023) (lf 3482023))) (node (node (lf 88253503491431971867082756) (lf 138551552344142) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166948361) (lf 9297969756748374245422) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257865) (lf 1130494776001740822) (lf 15638257865) (lf 15638257865)) (node (lf 3342661) (lf 9076897092324469669996) (lf 3342661) (lf 3342661))) (node (node (lf 15772000427) (lf 95663954444318) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644899552838074382) (lf 9371864822732938641460) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17248919761) (lf 138004682096728) (lf 17248919761) (lf 17248919761)) (lf 3342703)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 3154468879) (lf 5235015710) (lf 3154468879) (lf 3154468879)) (node (lf 8929188018558074372242) (lf 900819986267308086) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 7674476113383164837896) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13490004103) (lf 107213927071788) (lf 13490004103) (lf 13490004103)) (node (lf 1107989974220161174) (lf 1116992774420742184) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1126021967398977738) (lf 1117010368754532424) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 140754200461544) (lf 1153029266813255702) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 14295408773) (lf 13087014976) (lf 14295408773) (lf 14295408773)) (node (lf 46734412161093) (lf 900814488306450476) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 666609712476880908) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 1153030369411907652) (lf 3359007) (lf 3359007))) (node (node (lf 88859811084653856798556166) (lf 138551552344160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560226109437932765320) (lf 900815588220796974) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 1130534359494672422) (lf 1941613) (lf 1941613)) (lf 3391829))) (node (node (node (lf 1089541) (lf 4496818206) (lf 1089541) (lf 1089541)) (node (lf 385069) (lf 116553870327838) (lf 385069) (lf 385069)) (node (lf 1098999269653364884) (lf 963870382258569270) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664330421) (lf 1153029265873731592) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11610988683) (lf 107214061436974) (lf 11610988683) (lf 11610988683)) (node (lf 1564861) (lf 7896125290236420390952) (lf 1564861) (lf 1564861)) (node (lf 6510338127) (lf 1135043459230433356) (lf 6510338127) (lf 6510338127)) (node (lf 9445872513900345131196) (lf 8560181053094384680996) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 963870385950048390) (lf 136352864206915) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8412670172895966150788) (lf 7896125292435443646508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 1130485979371716622) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 8707800060372300988486) (lf 3326247) (lf 3326247))) (node (node (lf 3825541159) (lf 92363272028190) (lf 3825541159) (lf 3825541159)) (node (lf 59929625468997) (lf 9298113871936450363438) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980484269) (lf 1130517868833275972) (lf 16980484269) (lf 16980484269)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 138551552344094) (lf 10000375941) (lf 10000375941)) (node (lf 16308920467) (lf 139646433230878) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151126) (lf 112155421147200) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798732086116386258998) (lf 140746884055052) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 11678113930) (lf 136351522775092) (lf 11678113930) (lf 11678113930)) (node (lf 8389107757) (lf 9371909852132142661672) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457315920) (lf 9371909876321398472788) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249067257) (lf 882796792335859750) (lf 17249067257) (lf 17249067257))) (node (node (lf 303139) (lf 1135019264605519939) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 9298122878036193493036) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 137998641856532) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 1153049061915164752) (lf 3522875) (lf 3522875))) (node (node (lf 128104447385737) (lf 94564442800158) (lf 128104447385737) (lf 128104447385737)) (node (lf 8117504253868195217548) (lf 9297978767246163886132) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718383) (lf 1130537660177088582) (lf 17114718383) (lf 17114718383)) (lf 3260777))) (node (node (node (lf 4765048839) (lf 954855485616750627) (lf 4765048839) (lf 4765048839)) (node (lf 1098981675319574692) (lf 783718698434543656) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1549291054346960968) (lf 1135023662652096576) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140204310192311) (lf 738671708655091732) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46732801122323) (lf 1144021519950659638) (lf 46732801122323) (lf 46732801122323)) (node (lf 8523341855) (lf 9297942734051098345516) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 1130480481410842632) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 140750642249784) (lf 3211529) (lf 3211529))) (node (node (lf 95119098552453) (lf 963886881576763476) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 7527091332868290822190) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016101) (lf 1130517865746268182) (lf 16712016101) (lf 16712016101)) (lf 3260743)) (node (node (lf 1417261) (lf 819754091852234782) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 1144013269854961716) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753462198480) (lf 17181925464) (lf 140753462198480) (lf 140753462198480)) (lf 3162487)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 16643522590) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158341) (lf 7822338321638029361206) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320629) (lf 639585919782993928) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13490266249) (lf 136350985904172) (lf 13490266249) (lf 13490266249)) (node (lf 35737953558581) (lf 136350716657704) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 136353132691532) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 1153030366324899862) (lf 2072827) (lf 2072827))) (node (node (lf 47830836371475) (lf 16644595776) (lf 47830836371475) (lf 47830836371475)) (node (lf 55530505150469) (lf 963864884029161516) (lf 55530505150469) (lf 55530505150469)) (node (lf 15906709733) (lf 882782497342185484) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 1153035866970128452) (lf 3490079) (lf 3490079))) (node (node (lf 127005338443943) (lf 138555109113923) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302231115) (lf 918829987938271278) (lf 5302231115) (lf 5302231115)) (node (lf 68726792429613) (lf 138001863180344) (lf 68726792429613) (lf 68726792429613)) (lf 3424599))) (node (node (node (lf 4630585349) (lf 112155286855710) (lf 4630585349) (lf 4630585349)) (node (lf 368681) (lf 138546787237918) (lf 368681) (lf 368681)) (node (lf 1761367) (lf 1135007169977778230) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618382004) (lf 1153030365385375752) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 13758734477) (lf 1135002771931029550) (lf 13758734477) (lf 13758734477)) (node (lf 1564851) (lf 9371864816135868874792) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 1135023662652096590) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 8707800041680603316260) (lf 2089087) (lf 2089087))) (node (node (lf 1220745) (lf 1144024269602144328) (lf 1220745) (lf 1220745)) (node (lf 98530627489893313900199942) (lf 9371864818334892130348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927751) (lf 1130512367651176462) (lf 7449927751) (lf 7449927751)) (node (lf 3457325) (lf 1062958370959065158) (lf 3457325) (lf 3457325))) (node (node (lf 57728185999399) (lf 136350716461086) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827885064449117683724) (lf 9298122879135705120814) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 1130531062973005892) (lf 139104127393965) (lf 139104127393965)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 783718705078321192) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864371) (lf 6420241649148895789096) (lf 64325255864371) (lf 64325255864371)) (node (lf 999917328870719638) (lf 136353132675136) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775538391) (lf 1153002877996924942) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 122893) (lf 100059853537315) (lf 122893) (lf 122893)) (node (lf 1548461) (lf 1135043456814514216) (lf 1548461) (lf 1548461)) (node (lf 942181) (lf 9372081013107238862932) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 891803991590617126) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 1144026468625399884) (lf 1351843) (lf 1351843)) (node (lf 44535120453641) (lf 1144008871808598060) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139051561) (lf 81369766256660) (lf 57731139051561) (lf 57731139051561)) (node (lf 3506497) (lf 1062977062656868440) (lf 3506497) (lf 3506497))) (node (node (lf 1044928033423917192) (lf 810743593928343582) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523106831) (lf 963869282075672628) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960233) (lf 1130531063778312272) (lf 16040960233) (lf 16040960233)) (lf 3195245))) (node (node (node (lf 13355786375) (lf 92369916264488) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675319459988) (lf 783718700582027304) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 680011) (lf 1135024762163740736) (lf 680011) (lf 680011)) (node (lf 9372063017957968232630) (lf 882786896731209748) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1220755) (lf 112155286855744) (lf 1220755) (lf 1220755)) (node (lf 139650796011694) (lf 810742496161595436) (lf 139650796011694) (lf 139650796011694)) (node (lf 1925315) (lf 1130494775062216712) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 140750776483896) (lf 3375377) (lf 3375377))) (node (node (lf 125905424130181) (lf 1135023662652096579) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455614661) (lf 1116992774823395374) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899561) (lf 1130534358420930582) (lf 136904835899561) (lf 136904835899561)) (lf 3195211)) (node (node (lf 7315234853) (lf 98962489376798) (lf 7315234853) (lf 7315234853)) (node (lf 6510223437) (lf 136351522226228) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 1130538761970434152) (lf 16577896691) (lf 16577896691)) (lf 3309943)))) (node (node (node (node (lf 1204359) (lf 92369915805726) (lf 1204359) (lf 1204359)) (node (lf 131404458745999) (lf 109956397858846) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135043605) (lf 9371864823832450269238) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 1153012773199069192) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9597722763) (lf 95661806960675) (lf 9597722763) (lf 9597722763)) (node (lf 11511056563710617616424) (lf 7822320299542938452008) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14832804045) (lf 9298113888429124780108) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 936838887815708708) (lf 2072701) (lf 2072701))) (node (node (lf 10256777044238822162438) (lf 139646432993344) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 117111747322053) (lf 1144008871808335916) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 76971719745548) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 140750642413636) (lf 3227941) (lf 3227941))) (node (node (lf 100617059360903) (lf 139654621323390) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053954476615417994) (lf 954858784151945262) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726093) (lf 138004279394360) (lf 15906726093) (lf 15906726093)) (lf 3293529))) (node (node (node (lf 2483200005) (lf 116553870237726) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 1135023662652096542) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 9372080996614564446262) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1098953083654438920) (lf 2023543) (lf 2023543))) (node (node (lf 2080497671) (lf 107214463828020) (lf 2080497671) (lf 2080497671)) (node (lf 2056371) (lf 7896161319033439420456) (lf 2056371) (lf 2056371)) (node (lf 8523603999) (lf 1144031961552699470) (lf 8523603999) (lf 8523603999)) (node (lf 141304358953199) (lf 1153035864822644772) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1810581) (lf 954875276826345539) (lf 1810581) (lf 1810581)) (node (lf 118210990497927) (lf 136350985207852) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 1130531059349127182) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 8781695123058330501190) (lf 3424565) (lf 3424565))) (node (node (lf 57728185999397) (lf 810742494416699422) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871749) (lf 1144009971320225838) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438094895) (lf 1130538759554515012) (lf 69826438094895) (lf 69826438094895)) (lf 3195235))) (node (node (node (lf 1543577607) (lf 878301994170105896) (lf 1543577607) (lf 1543577607)) (node (lf 64324987297813) (lf 7527046293573482151976) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 117653516173376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672183) (lf 882783598196326414) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 663565) (lf 963877534855512118) (lf 663565) (lf 663565)) (node (lf 4362592311) (lf 6715398563727063498796) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 1144050659156279382) (lf 843843) (lf 843843)) (node (lf 3318163) (lf 1153035864956862502) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 6443089987) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 810743594733699118) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282128667113555558440) (lf 1130534358286712852) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195205) (lf 140753326932056) (lf 3195205) (lf 3195205))) (node (node (lf 3154485291) (lf 918829986595848222) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 1144013269854847028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040927441) (lf 1130538760359821392) (lf 16040927441) (lf 16040927441)) (lf 3211631))) (node (node (node (lf 11208417415) (lf 1144006672784883747) (lf 11208417415) (lf 11208417415)) (node (lf 65424767508503) (lf 7379508369780556333096) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 139646433230912) (lf 1810635) (lf 1810635)) (node (lf 141303956300021) (lf 8560181044298291658772) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14295408787) (lf 13086867520) (lf 14295408787) (lf 14295408787)) (node (lf 581699) (lf 819749694476828716) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1130517864806744072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 17180590136) (lf 3277077) (lf 3277077))) (node (node (lf 8412526040113757855906) (lf 117654187327555) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912455614601) (lf 95662746632238) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835670185) (lf 140748495216676) (lf 136904835670185) (lf 136904835670185)) (lf 3391821)) (node (node (lf 103915460010125) (lf 100059853537310) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 918834384642506806) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1130538762238869612) (lf 16577880243) (lf 16577880243)) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3473789) (lf 155655) (lf 155655)) (node (lf 1062952877763674252) (lf 1144014369366392862) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295916691) (lf 136351656181814) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415221) (lf 140754334679156) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 4899282953) (lf 900814488306286627) (lf 4899282953) (lf 4899282953)) (node (lf 135801968320663) (lf 819747496393097256) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 9371864833728054919240) (lf 1728715) (lf 1728715)) (node (lf 140754200477940) (lf 7305793441184017317910) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14295408773) (lf 117660831105088) (lf 14295408773) (lf 14295408773)) (node (lf 1663171) (lf 1116992774689177644) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1130537656016338952) (lf 7047258149) (lf 7047258149)) (node (lf 3277079) (lf 8560181070686570725444) (lf 3277079) (lf 3277079))) (node (node (lf 30239724216359) (lf 16644595808) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035209) (lf 1135002771931004974) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 137999850078246) (lf 16040960235) (lf 16040960235)) (lf 3457359))) (node (node (node (lf 1597579) (lf 95662008287262) (lf 1597579) (lf 1597579)) (node (lf 1071961176664227982) (lf 136353132675102) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 1117009268034928694) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641074869) (lf 7674728314962298044424) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1155085) (lf 95663954444323) (lf 1155085) (lf 1155085)) (node (lf 516123) (lf 9371846801737359360040) (lf 516123) (lf 516123)) (node (lf 2072797) (lf 9371909871923351961676) (lf 2072797) (lf 2072797)) (node (lf 114852565098911132447113276) (lf 1153029267752779812) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429642887) (lf 963880284506996808) (lf 14429642887) (lf 14429642887)) (node (lf 8412670172896167502018) (lf 9298059827641410191404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1130537656284774412) (lf 15369543845) (lf 15369543845)) (node (lf 3227943) (lf 1153052359644790852) (lf 3227943) (lf 3227943))) (node (node (lf 8486322021408760414342) (lf 783718697226534942) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162629) (lf 1144009971320078382) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676941) (lf 17181925432) (lf 15906676941) (lf 15906676941)) (lf 3473755))) (node (node (node (lf 10000343173) (lf 16643547166) (lf 10000343173) (lf 10000343173)) (node (lf 16308936883) (lf 1144031961552699422) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 136352864206912) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975162423) (lf 1152999579327774732) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 95667109314694) (lf 98966986031156) (lf 95667109314694) (lf 95667109314694)) (node (lf 8389140541) (lf 963862685677174824) (lf 8389140541) (lf 8389140541)) (node (lf 12986944728738600517712) (lf 1144052852273938510) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 140748628885542) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399830) (lf 112163273048140) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1646665) (lf 9298113870836938735660) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 140754333843470) (lf 16577847527) (lf 16577847527)) (node (lf 3359035) (lf 1062963868517204048) (lf 3359035) (lf 3359035))) (node (node (lf 92919941079177) (lf 94563234840606) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323533) (lf 7527091336166825705524) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943791) (lf 1130531063107223622) (lf 16040943791) (lf 16040943791)) (lf 3178857))) (node (node (node (lf 4764852231) (lf 918841537642201128) (lf 4764852231) (lf 4764852231)) (node (lf 103915996881045) (lf 9297933724652820332584) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210438565960) (lf 963886874261880896) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310421687) (lf 140747018534926) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12013707411) (lf 136352529563702) (lf 12013707411) (lf 12013707411)) (node (lf 8523341879) (lf 7895990184446622285868) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 137998775836694) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 936856480001851448) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 139646433083459) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259970569) (lf 9371756733043346669614) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257833) (lf 137998776074262) (lf 15638257833) (lf 15638257833)) (node (lf 3162439) (lf 1153056760375722092) (lf 3162439) (lf 3162439))) (node (node (lf 11745452171) (lf 136351119163422) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 98962489589812) (lf 1712209) (lf 1712209)) (node (lf 17248886993) (lf 138005084799064) (lf 17248886993) (lf 17248886993)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154436111) (lf 116553870213150) (lf 3154436111) (lf 3154436111)) (node (lf 1744981) (lf 7896107283534492270646) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 630578720528236552) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 110512261111943) (lf 954857684640227372) (lf 110512261111943) (lf 110512261111943)) (node (lf 1107986125593821334) (lf 9371765736944066543656) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 1135017065582428232) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 7674737329858134196246) (lf 2056315) (lf 2056315))) (node (node (lf 14295670933) (lf 16643522595) (lf 14295670933) (lf 14295670933)) (node (lf 42336097181701) (lf 918828887084367916) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564549) (lf 1130484879725854732) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 936856480538820676) (lf 3408159) (lf 3408159))) (node (node (lf 88859811120682653817520134) (lf 139648916504672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044945627757707400) (lf 7822320302841473335342) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478797) (lf 1130537658029604902) (lf 68726792478797) (lf 68726792478797)) (lf 3424597))) (node (node (node (lf 872488965) (lf 13086752798) (lf 872488965) (lf 872488965)) (node (lf 385065) (lf 117653516173342) (lf 385065) (lf 385065)) (node (lf 1098995421161226388) (lf 1117010367546572854) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134705544077493) (lf 7674737322161552801800) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13758472331) (lf 136351119163427) (lf 13758472331) (lf 13758472331)) (node (lf 1548467) (lf 918826689403387944) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 1144050658485190732) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345000124) (lf 1153030367264423972) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237141) (lf 136352865214536) (lf 1237141) (lf 1237141)) (node (lf 1630279) (lf 918828888426643500) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1130494775464869902) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 8781587036667273412678) (lf 3162411) (lf 3162411))) (node (node (lf 2751782921) (lf 918826688060915742) (lf 2751782921) (lf 2751782921)) (node (lf 59928551661581) (lf 9371900848231422787630) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 107758045659163) (lf 15906480301) (lf 15906480301)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 139646432993310) (lf 11074117765) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 138555109113886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038389123694614) (lf 954875276826345536) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798700558169410289718) (lf 891789697939456012) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 11678113926) (lf 136351521988660) (lf 11678113926) (lf 11678113926)) (node (lf 12685058221) (lf 136350716919848) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401323098192) (lf 136353669709908) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17249050873) (lf 8560172046994641551398) (lf 17249050873) (lf 17249050873))) (node (node (lf 319523) (lf 1135019269370642508) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 9371909854331165917228) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1130511268542185492) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 9076861048134287851600) (lf 3350935) (lf 3350935))) (node (node (lf 92919873962120) (lf 136350984929310) (lf 92919873962120) (lf 92919873962120)) (node (lf 8707854109071898132620) (lf 9371765743541136310324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773485231) (lf 1130538759688732742) (lf 140203773485231) (lf 140203773485231)) (lf 3309929))) (node (node (node (lf 9597689991) (lf 954870334661230632) (lf 9597689991) (lf 9597689991)) (node (lf 1098981675319574676) (lf 7379481348182792060968) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 778333) (lf 1144030862041055296) (lf 778333) (lf 778333)) (node (lf 135805189939383) (lf 8560027921910960783380) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 46732801122309) (lf 109955995164736) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819292335) (lf 9371729710346070769708) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1130481580922486792) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 936857579513495608) (lf 3260681) (lf 3260681))) (node (node (lf 125905692598437) (lf 116554675683395) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745161) (lf 819750794927980590) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241481) (lf 137998776336406) (lf 15638241481) (lf 15638241481)) (lf 3293511)) (node (node (lf 3020251149) (lf 98960341893150) (lf 3020251149) (lf 3020251149)) (node (lf 5436465225) (lf 1117009267900710964) (lf 5436465225) (lf 5436465225)) (node (lf 140753462165712) (lf 1130533264412213352) (lf 140753462165712) (lf 140753462165712)) (lf 3211639)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 96218744414351) (lf 138546787123230) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610181) (lf 918834385984782390) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576213) (lf 1152999579059339272) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 900812293645844612) (lf 1135001672419401772) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339772813353) (lf 1134999473396121640) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820749) (lf 1135019264605536332) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 936831191771381782) (lf 2089211) (lf 2089211))) (node (node (lf 47830836371463) (lf 138549404860480) (lf 47830836371463) (lf 47830836371463)) (node (lf 97926681115943860034904130) (lf 94564442964012) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443580645) (lf 1130511268005314572) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 1044942872669519940) (lf 3522847) (lf 3522847))) (node (node (lf 100616656707719) (lf 138555109695612) (lf 100616656707719) (lf 100616656707719)) (node (lf 99740291179273090748661770) (lf 1117004869451481134) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792233005) (lf 138001997414456) (lf 68726792233005) (lf 68726792233005)) (lf 3178841))) (node (node (node (lf 1409392645) (lf 112163272884254) (lf 1409392645) (lf 1409392645)) (node (lf 532525) (lf 139646433083422) (lf 532525) (lf 532525)) (node (lf 48934106587207) (lf 1144014369366736950) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150688575524852891828) (lf 936823495189987336) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 918828891447050372) (lf 1144021519413788718) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564843) (lf 92365419823144) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 1144030862041055310) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902398014) (lf 8781587017975575740452) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10067542152) (lf 112155421147203) (lf 10067542152) (lf 10067542152)) (node (lf 98531217785703672605851654) (lf 954857684640317484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 1130517865209397262) (lf 7449927719) (lf 7449927719)) (node (lf 3244337) (lf 1071965570348023878) (lf 3244337) (lf 3244337))) (node (node (lf 57727112241161) (lf 1134999473395925022) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 9371909855430677545006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 1130533261996294212) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 878297596123529256) (lf 13221798021) (lf 13221798021)) (node (lf 31339638464533) (lf 6715389554328785485864) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 1135019264605519936) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775538359) (lf 7674584203072756809742) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 122889) (lf 900827140072210486) (lf 122889) (lf 122889)) (node (lf 16980091053) (lf 1144050656069271592) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 136353803927638) (lf 827459) (lf 827459)) (node (lf 3219847) (lf 8560181054193896308774) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 116553870327875) (lf 1368227) (lf 1368227)) (node (lf 57730333745223) (lf 1135043457082949676) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621353597059760200) (lf 137998642118676) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3522881) (lf 1071984262045827160) (lf 3522881) (lf 3522881))) (node (node (lf 127554691580040) (lf 819750793317302302) (lf 127554691580040) (lf 127554691580040)) (node (lf 61028331806735) (lf 98962489475124) (lf 61028331806735) (lf 61028331806735)) (node (lf 17248936173) (lf 1130533262801600592) (lf 17248936173) (lf 17248936173)) (lf 3244397))) (node (node (node (lf 10134610055) (lf 107213658783784) (lf 10134610055) (lf 10134610055)) (node (lf 1499191) (lf 1116988376374165544) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 1144031961552699456) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9150697582724241866934) (lf 8560172037099036901396) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12147925139) (lf 112163272884288) (lf 12147925139) (lf 12147925139)) (node (lf 1441187619047702584) (lf 810742497369554988) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 137997836550152) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 114355115524152) (lf 3408145) (lf 3408145))) (node (node (lf 99517413499013) (lf 1135023667417153620) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 9297978763947629002798) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016073) (lf 1130537656955863062) (lf 16712016073) (lf 16712016073)) (lf 3244363)) (node (node (lf 7315234829) (lf 136351521865758) (lf 7315234829) (lf 7315234829)) (node (lf 6510223433) (lf 1135006070466150452) (lf 6510223433) (lf 6510223433)) (node (lf 16443662547) (lf 140754334580840) (lf 16443662547) (lf 16443662547)) (lf 3342711)))) (node (node (node (node (lf 1335431) (lf 107213658325022) (lf 1335431) (lf 1335431)) (node (lf 855780147877691534) (lf 136352864206878) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632900) (lf 100062001217590) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028053) (lf 882780298319167496) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13624254603) (lf 95662008434734) (lf 13624254603) (lf 13624254603)) (node (lf 1405154423445291048) (lf 7896107275837910876200) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 16980353237) (lf 9371900864724097204300) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347548) (lf 7305793448880598712356) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 84023517546408279781031942) (lf 139651063988288) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125907840344261) (lf 7527172396562072010796) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 137998105247756) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 8707908145663846449220) (lf 3260709) (lf 3260709))) (node (node (lf 127005875364007) (lf 1144052854756982908) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 963865983540903982) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 138004547862584) (lf 15906726061) (lf 15906726061)) (lf 3342681))) (node (node (node (lf 4630683653) (lf 117653516083230) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 1144030862041055262) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 918844280247222336) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975260759) (lf 140746615881736) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3154370575) (lf 900818886352986164) (lf 3154370575) (lf 3154370575)) (node (lf 2056363) (lf 954855486422417448) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 138546787385422) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106334) (lf 1044925280483475492) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1810573) (lf 954875284275494988) (lf 1810573) (lf 1810573)) (node (lf 963880284776317062) (lf 1135001672419491884) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 1130533258372415502) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 9003056051943247773766) (lf 3424567) (lf 3424567))) (node (node (lf 3825541129) (lf 819749693805658142) (lf 3825541129) (lf 3825541129)) (node (lf 112713566560397) (lf 1135043457217167406) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538450182222) (lf 140750642700356) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3228003))) (node (node (node (lf 2617319431) (lf 92369916002344) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337380) (lf 774711500119310376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348821) (lf 6443089984) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775440087) (lf 936826793724870670) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 663561) (lf 100062001127478) (lf 663561) (lf 663561)) (node (lf 4362592303) (lf 783720897457799212) (lf 4362592303) (lf 4362592303)) (node (lf 876611) (lf 9372081014206750490710) (lf 876611) (lf 876611)) (node (lf 3391749) (lf 1044926379995103270) (lf 3391749) (lf 3391749))) (node (node (lf 29140078370853) (lf 16643637315) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 810743595673223214) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059530792) (lf 1130537656821645332) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3227973) (lf 140753461166168) (lf 3227973) (lf 3227973))) (node (node (lf 90068884478223274941366282) (lf 95662746484766) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100948774286038799349235726) (lf 1117002670830846004) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248936145) (lf 140754334384208) (lf 17248936145) (lf 17248936145)) (lf 3244399))) (node (node (node (lf 13355901063) (lf 1144006675268616232) (lf 13355901063) (lf 13355901063)) (node (lf 65424633159703) (lf 7822230227550390878248) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 138555109113920) (lf 2056413) (lf 2056413)) (node (lf 136905775554793) (lf 1153030366190682132) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220741) (lf 116553870237760) (lf 1220741) (lf 1220741)) (node (lf 614467) (lf 7527091331768779194412) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 137997836812296) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 1108015258624950328) (lf 3293461) (lf 3293461))) (node (node (lf 8412490009117514285188) (lf 117660831187030) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147913) (lf 954858784151830574) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 137999849816102) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457357)) (node (node (lf 130303739076749) (lf 918834384642424862) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 100060793143350) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 140754334613612) (lf 16309182643) (lf 16309182643)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p29037 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41a2861c66308b14306181832aa17f41e419c50bd84f23ac421e83390ede1eb439581ad210d42ee15d821ea16f0bf40d581cb1d36053c29e8279216e063a85cc1331d0942de396874f0ee20ce421e8eb0a12b15140e58385212942d601f841901c60c6c08e875b0e031fec38050b384f2063a852c30300a24292858d07f20f240a60a79028a03309ec13c90191d7542be2c08598a15b038c08e50ab81ae395a854c2fd04fe41748439079a0f21dba853c75d0ffa1bb404450a587920ca2845c0db1c9200c484550a38416032a850c0d701b6395c8158e48a11704ec7354eb58a16422c75a509f8ca613f284ec06120fd426e3fe87bd09c542660ab81a68fdb1fec3f650979d721a0c75e50958a3215fa849c76f0b861eb43f15091829e017c814c53b2051423e10885c2a11b0bec01a831aa117178475e501988a23a12328c1e90581193680c875c89b7194426d864ca11300d44005087829e14f40c7508590061ec426345c18b021702841c76f20f20632840c21b1d6d41fe17e853908760ce283bc6811d794186830872ca0a714c413c9053202641da83ec6eb011141ee7d28768a0f31eb439550778a02157283ac55d066e41ce80587c6a0e308440c6480185f6143c20b831a88b70c141bc880088b31164240845aa0df02047de506d8806115a835c5f50a4613f2834c1351cd5419e20c831aa0bf417482f811c8eaf0c0c3ab506580ba04740018088a0c709fc82950618e9e1f442ac505fa09a1db282ec539088e0ce282dd04500c241663e780890de31eb437842918a9a01d41a1428f851e0ad41485057808a40d2802c14d2009415631882470c69414e0a79050a037053c0d9818d20360222828c53100d2063a827c14f01c609e40c7811d0e5241363f0870684eb01ec1a0411182e20444138c275055e09c2825c1390d2612bc17686b71ee2051a7d1c0811f45412608184a108590b1616382c3058a2bea823c47f08f20bc4361463b8cba1b7231ac63b09d218d239ac7e70e694116297855ca08719f475e50418a4e060a81fc5f50c6540f62fa85230c6540ee1778288a073043c1375037813a031a81ac09d016d19e634b86950da119d633a84f10cf140ce0ab81a98a9e06a23a6c2ab0eb21d32409c28310261cfe3fc873ea06319cc338828708a940be2028600a05b1da43f4c7fd0fd140ae04e80c883c705640f1802aa05309ec0c75027803e13f2812c53d066f0bf419b502385fa01b419c50218e3e1fae3f087eaa03f090c160501d82ae152c27e501b819e1baa80cc7fd0dd91cde3f88736a02f156c80ac18d2027033c3e350118ece1fec375500f883e20143c7c7f90f1d2006025832a8bf713f434c85fb09191b8640086e10f621322806c4950d3d0c6617d831886670bf4199500b8ff61d9a542c27b1509059e0a681668d431a4435050078d32401a804c2fb0a0a0d7c18c50078bee1232802c2570a0e00f40b450038a0a0d8c2ae5001829e01a413c818d0e830a7c39187fb0e813ffe31686ae9ffb0e5424983b29ff7127418e83cc9ff31a5c25f866d0d853fde09c82e9018a05227fac6290c2e13f27f9c2cd0b2e1a921ddc7b50f6e1d521dac3b508e20eea7f8c695093e187c3594fef8dc61c42358c4a30d613fb634a86af0d6217d428e84fc8daf008c00e80c88dab003c36b86d49fd71a5c32986c3090218027f4c4cb0d723f9e40687ae9fcb0bcc3634fe38a320c9a3a2c52b0abd1bfe28381668dbb0bc436046d98dba1bfa10bc545034d02860508217018d1b4e3a087450da61b643f687cd0c9e13542ae4fcd801200047e64fe184960b027efc6270d113f76121828a8e871c6c3a1479b8db21e6c23446c78d2e1b1a7edc7e10e893f66181815500ae00aa7ebc40309193f567ea855c8df7001c00086fa8fb71fec3ed4fd58e361f227e9c52700ae0ca23b1c7ad0ec50d162a483448df703cc37d84688e371ff438d4fd186f63f3e2a18fc69f9b14142ae8f9306353f2e3f0879a9f3f096c5f7470d9f3e1c327e4c305067d3f1e18283409f7b0c147de4fc584ca14942fc86389f8712c425d8b3a9f6f3edc3864fc18b7208927dfc3df1ef71b9438946e98dd21c3234fc6910d3d1e1e7bd87869f7b15441a04fbb8a9e069a7dcc15703513ede40787ae820f03e4083802a9f6b07841124fb3893a10aa7d8c30506893ebe1828fad8aa20d127d5c1570aa206a237ec6d90dfa03ca3c1c80f0f053ea63f086fc8faf1fc43eb4f978bea18c237dcf970df53e9e34a86b09f4b1ff43ae4fa38aa2069a3c9c80f0f251b9637287868dd31ba43d784ca9f433ddc3d84f9f901e1ffa371c6e30f293e763b187ad0e413e6e2be83929f3311a43ae8f978ffa1e62360c6970d813e562ae8f938eba1ff43e4473d8e7a1fe44024f9183c208827c7c15902b60b027c6c1e1040d3e2e03b80c89f133df417b472f8da61cbc0ef4f8782d60b3c100473b90061cea7c2c307061212327c1c3ff08993e061218f7f83c20b3c1604f7d9eee1d4a3abc5230655033e3fd8722819b033400d80ce8dcf1b9c3ab47bb8da61eec2714f7b8fce20527bcc40308593dde40188009eeb1d447b9c80f0e193dc640b87158f6e1c52406c80f10193dbe16782029edb138c3e387fb0f753dae406880f0ea13da625684b11465133e25684ca899b04e425882e1028d11be267846f0999) (ReplayFast.packedGroup 6 0x5f60aa817c82ff05540bf41a182ae0682196c3030659162e34d858a8d5f1a5435746ad8d2a1ab2355c6950d550d0e1828342849f056c127440d86121032359c6950d650ca61818328864f0c0c193428780fa0a1a3cfc2f11ff11e560408faa8e8f0c0c7e944d5878a0ca21a0c2bb056e0a2a10bc1910199069e1a08133034d08261b18794831f14c40a78e19031d069e1a0821700e63a140d3806b1d5215447e38e85034e01ac754834106f23a847588347042e018c72b85511d3a01cc0ab80951cd642040d241a78682085c03981a709aa154483b4205840a0ac4104472d8cc61a22377c3630ddd0cfe03a8305086a0cfa10bc3411d0a3a6c03481a7042e14c474e84d5036a0d1c7588747060a3adc1a044d59d623a140d383050682085c74e84d51d36053c29881b504f24144396874f0f3e1f44801855d1d4213fc1bc845b081e11a475bc435087e0a4475d44d589aa0d047c081a68f3b01d47e344d5842e3a740d381571d623a141a0809506f23e8c750827705f63af47358eb70f3a135475082171d3a07041a0867d026a10bc850479d82ae069c1a08ea105f63e8c13b82171d623a143ce84d59d7614b421f84d520d139ae10b81c1068214ac3ca90688f3b085c7588e85034e055c7d182771d42141475e82fb068204d4735879d216a17d421a83449f7b00fc377470783621c1a7ddc5491f8d3e0603a8fbc9d73147c8524d7b85de3e023fdc74f0e591e5e0e0855a89b706d426d41a7868204d40d347678362053c3a2821120290d162a383448e0f053c1089016865712fc7f241a79cd6085c754852f1d3a3ac40d38e9b036a40647dd41a79d52085c74e8eb106ae39ac29782fd0682055c03990191d0a038c21e8d7b06723aec3b3876d0a9e1fec3f087970e0e11a4856840f0836106413b8eb91d42069c291830300960254195501982660d027ddce85087a413a3cac03f20063e4c377444d88ee1e542264e49836a40a470cd0130ab90a1e0ab82871f7535ee17e905e8fef107c3c6c7b10e47200c3c646ef85f6141483346d3806a022235ec2fd20e10c6e17d831a8cef053c0c744db829e14c48594451829e3ad410a9082868b1af433841a980fa055c14381a8868338647588345086a1bbc754821706de070c2a98d7b1d3a07641a08e8508a23aec33b875d1d36017c80c90290e5a1d3c26d46779d3a0d040948e8489b714b4369879f0fa21fdc234846b0e8a124426d4341886a1bbc754821706de070c02e86771d36053c2989019031e0d043914677886a1bbc754821706de070c0ab8fa304ee19dc7248e6a8cef01743fc867721591bbe10b836f05fa14bc03086ef0671410e28190448ff300c404443459c32392410b8eb11c32410c182836f1cd604dc03f87f900fe00c4182821703860224379874f0fa21d141a28eb6a0e310f419c50439c323aa410b8eb10aa60e441b781c303b22a8c54f843d08763a1475d812f1cd600c482d850320863ae27d6c14f20e11fe602f8fad1d351e563ca87f90f493fa6282852b0ab53ace21090850f19392606d813b1c911bbe10b835b03861d9c1a0c7fb0dd6422c04442179d661bbc2a18305042e0d1c7f483411c311f1639684e30e9e1f1283bc30520ed3fa63778fe900f642aa3dec5c309c61f743fe87bca12f01a4827434180ea0d0283bc34706813fa63778217068e3f3c75944db89b60a8417187e5895e3fa2005c53300151bbe74e90771c323ac437780731d3601c474287e51d5142562c085c2a0ef3aa410b83591d611f563fe87d48ddf1bbc75482171d620d2c7508eb3068e0d6470c8e9d212a3a6c036853d035a41dc75d843b04f640a4396874f0fee193c2f99096a0ef41dc75950958096072c04b4741836609ec3a090288fbf1fc43ef47ef83ee142c1d790ae81a3008c06846ef9d52085c7588e9d0dde3a6c1ac8e1921721f960d6853d00da10f43a3d04f20d11c2e2e1872d0e9e1f92377ceb1042e3acc1ac834b1c324254750411d901e1d1c155400b8b02193c3f787f70ffa1d3c3de870b09c6002c08e46778e0e1f843774217842e19dc03d8e5700ea42da33bc2170cee3aca862c0e3083200fc07950bf883611a285ec5f50ce142de06b8e188cef3aa433b807300e2016474d853d1d3a3a1417e90bc9f3f10f47cf4eb58a6a0f6c19b46779c323a7475480591d6a01f403b8127024a3a6c0d98eb121623aec83b8e9d1c3206cc72b8eb121623aec2a086770bea04bc75c853d1d3a39ac138803104b627dc05f901a9d6b386474e8ea900b23a14758843d1f3e3ad474d4f9f85fa3e7a75aceb51c31417e223827d20bd42867358e9d1d7209c412d841d14fd3e7e0d9853d217e1e6275ac07921551e6613c9086842f3acc8508e190f32428470c8eb30266085a3ceceb11d4239ac20c8e9d1d7209c42178f9e842f3a74754879d012a3a1410b8eb1087a01ac1c28ea105fa3ad4834421784ee09e410b4eb59d6a42d23ced0b91d3a01ac3ce8097002e012c0238ea11cd643147588e9b087a15140d38277218d1e7603590b68f330c142a1837f06811d760ab8fa28867198c14742179d36055c10b442f885e11ec21944d5883200fc23487990f3a1ff43d6875d0fea0c6c26a864ea16301b485850c781c6106408e84690e161d3c3cf50c59d3a09e429e806b05fa3ac421e83390eda1f84383811d01c6)) (q (ReplayFast.packedGroup 6 0x37c72050b386a6156a851cf95063141a6037809d214507ce2f38f66807300e40f98166a02b00fc12b81688cef01a413c86769fa314940c04faf88f2115a7c0c4e502fd1ff61678f8c86ff04247bc4343824603a219fc51b02fd063e20c831a806f04cc74c80371ca6011419f8e6900c6063c7a180750ffa3d841bf90190686025c77184350356083c77f827903121ca482690ad21791ff60c78f4300ea1ff42948fc71eb6063c7a190cb068e0de479285610f923e9485b47fd831e3d0c03a833f0ffa10d47c08faf1dc53e0621a8f811f911ff674c87fd1dc606c409a8e83212e3bfa7c0c34721651ff60c78f431d320cfc73480631eb61ff41a383791e4a0bec28280950eba09dc85a90bc8ffb063c7c08f42831f3a6419f8e6900c600dc72980451eb610f4834818f1dc601cc80c80971ec206ac0e3852f06ae3b0c19c85071fa1063e21e8063008a083c29e87fd1ec2405421e8339031e0d2c839cf4f1e4a146426a47fd8a7a0d5c0d887fd067141a61a38e99087a39a403190691ec214bc19c87691f4a41cc7a783831e4a42de3ac90bca0e7036473450699cd20e1c06c8f4ea02b1dc43fd90691dfd4006124828c9fa341cc8224f9d8436031a19fc03702ca394a0c7c43d06a20ce20b2c06f205500de74c8f5b01aa39a480a90d30356063c792804b026a3bfc74180e3006e3e7419f8ec304ae059438f8fa901e6103c20d90c10a463d9219fc1351d063bfc0d581c7039a3b8c7b08531216e425c19f8f429f3b012c0d581ed03e608b476181c7039a3a747718f6104a214c4800418fa1a606ac037803b1fa23e740f98ec3038e07340c78efe9f3b06ac09a8eff1d0610647ce8ec3038e07340c7cee3031e3d827cec51302ce3e7418d50d380de029c04b804b00923c94761820503e63f4452d81b91dfd3f461ae836306963d3c7e88f60a02b0354734806f1d323d6c04a9014a197070477f5015868e03747a7837d21960e1c09a8f431e4a3d84741806b087a00ec29790150ddd43462a2851b219f42640d281811af605fa866c5270301432e0258383012d4326293817ea18f1af421e879b8f361db2859c379216542f609a8e829fa33f447a150b9851e09e454450b78a7a04cc09a8eff1d324094741418f80d209e40c7505182ce0c640f69050a1673c947ad90b31cd201942988eff031e082413c8e8302623a627f9c5311fe542ce0da8efea15714c40db818ca153017c0db87f89d6f14f4036821107a63ada851c53d00da033c851818ca14b16bc2f550a18436152c7dc47f384361fca7fbcff71d79402629787c90f8e3e94805900907d60cda35ec06b0d794276264908b8e721ec2843c24304d542160f484fca107084c2e15081884e0cb283dc52f0a0a41d2838c75920d73e4c2ab5069835a1bfa833c1ad2161417e1d39008a0bb0bc4160505b8a02155a829c5491f61136e03484da9c9301947244ff39fe63ef21a2c5f50cfa0d12828c39f016d063e282818ea09f140c2ae4ebd80763af2821c50f0635410633b9079067140c6107818ca05f012c28c8328a04b10f484b501b973e04645b75019839601cc04b50178a8219fc85e5015a0f60ce2809c42b090e0f322b0c56109a2157a802c7c70aad3ffe21387569f9301d47e44ffd873602927fcc2bb05253fde7c98faa9fe7404c7d54fe39f56141401f87c91f4a0c6a7e9c52f066d3ef6032820f0a6206327d5c5050ab53e8e7428f9fa0f23aa275ec3a920113aee34685f50d153ade3fe8e849d6b140c2b04e499d6a14f410787fc901f09dc33d4803890210b23fec7710ff606323f9c54b03491fc63f88eab06923a8a3f8c35d06a23a7a1a1c54306851f9e2a790308fc3017c80d47c386b6416a383c5310e0d1e5e28087968ecf14c43b347c18a623922228c53508a11d0602f87408f7f01b47cf47b7836a414a26ac30309a91ed61ab90428f5b0c0c83547ab80da42a23ccc2fd20b91bfe0368798829b053437f47a98d223fca3d3c6951ffd1e961f48ffc828704e40a1414982720522353c6910d4d05960a6816482d305340b4431785f60c5a0a5c1390295051e09c8146828b04e40a24189829e062219cc2fd067106360a7818c8317053c0c546bb8d261aea35bc6930d6d1a8e34886a2866b0bf419a46a58d221a9235cc6930d711d661b18fbc8e2f1d6438b47498f6e1d223c0c7b70f691d3e3db87808de71d3c37947318f5a1cc2007c7ad001d1dbe3d6876e8e131eb4384477f8fce1dfa3b9c7e70ee51be63f386f88e73200c39c46df90061b7a021c80300851df6401877c8e97203c3a547a38fc21fca1cbc7f1072d1cce3fe873284831ff412046db8ffa1b6a271c7c309c51e863e084e28ef31efc27144778f5611da3bbc7a508ed1dd63d384768e971e8423b47498f5211da39cc7a308ed0e5e3bb83968e671dd41cb47318ef20e5a155c74b05551b7e3a482aa84831ce412041df8e66077a36dc73103bd010e36f8042801f1b6c0074eb58a7a01b41ea83369d63019c75a4ea980da421a148c30505213a861ac909c84eb0c1413a4e9d82aa410274dc699205d3a1603690248d631a543584e6b89763fda72bc1bd20091f461818fe2814301e405046018d3218020f5c15903d51afe34b86be8d871a5c36146c58d2e1b120d2c1570349068e0ab81a2873b0c1c1ce418382aa060a0c0c1550301) (ReplayFast.packedGroup 6 0x1cfe39f87109eb7148c1944f4f8b9a0bcc110807904493d0e40686b89e4b101c0744eff9eee1a8a771c4bb018a052a761c52103013a66080826e9d0705ac1364e6988061152729c079005539062d68fa69bfb20243c084c4902b0bb435b8f7102911e2606284bb0d2616f41f087850f121b9439c8717102a052c22286ba8e7b16f435c42618e7a09823fdc6b90f0e0f823dfc2bb04051d263a488168e9f1e3c20f47258c921ada326c54d0f39157e3a7880882fb14940be446b900e1dfc1db4391822618f4146421d8322087a10bc6e507bd07f637c871283e7017c1ac853d0112404419c41d3883200fc7cc831a8197146c02dc04902fd00ce7b38032806f14f40c640338066437402d80371c82032c02f80611dc63d0c10d82170f29032e0658f431ec2016c2a490dd00f641dc01b8e4103a63a0c018846b0de21f3c87240e781ce093a0e9c0cb1e86016c86e86ef006e074c734839283a700dc7208dfd00b643740e98ec300a601ec0fe8f628197074c7618f61006e3904197855f005a00d4018802f1e4a3a0c7298527019607cc86090d3078a0e42065cf610a5e00dc720835b0abe00bc729821d0416437404e87cf019601dc8768e9883e707cc83a421da1ba00dc720855f005e394c04e80351e4a0c0c0188e83005a3d841ad852f03a63b0c0aa81f300b6087419c876d0ee241343fd86f321563b8c03c864d005609dc07290651d31087601b8e410abe00bc72980311d0600d4792802d03a63b0c86e805b1bfa07f403b90cb1d3107f604e85270606055401580e701ee060c0fe81fb05820874065464d80f24282068c07701a204b22afc0371c823d841ad846b0de21f3c7b080371c820d6c297855e88d707cc01b80891c81074e01990dd006e0574235807903a511ae01b8e411ec600dc0ae803321ba016c04e8f9d03a500ce02d90dd1dfe1bbc3df80371c8211ac76180330fe63b8c02f81f3216a3d3c85e83751ec23c947ad864d1d063d9410590ab0e4a036c7d2871b1ca601348684f65a1ba3bfc03d80371c82032c04e8f6381b6394a77fcf4300b643743df80371c8211ac76180330fe63b8c02f81f320fa016c86e87f31dc614f401b8e4100be07cc86c47bfa1ba016c01b8e41068e1bbc86f8f428ddf01ec7dd446b80b600dc72090d708d60d1c7dd8f4306b60d548738f6088d71bbc74190e31eca00dc720805b21ba1fcc771805f0f7e3d0c86b8fbb1dfe3d8428185310a923ec421a81f31eb615743e487cd1f4a3f2c8448f2506ea3d3c3448ab907e211aa77fc1f3006e39041bb8f251eb600d485388008ddf016c77f8f2520b200dc720805b21ba1fcc771805f03e63d6c326c0310ff219343774effa1ae1efc7a1805b21ba3eec01b8e410fe63b8c02f81f306ee3d847b187f88f7f00dc72090f11d0600c402d90dd0fe63b8c29e90d71dfe1f8410580d100b643743f98ee30a7a00dc720805f21e23a0c01881f301121bac8058339086a033c75482770f7e435c0965043883a410a878c05b21ae00dc72090dd0fe63b8c02f81f30f7e039487986eb21e20222820c43504ee4102879c0e500b643743f98ee30a7a00dc720805f03e6033c8058ea9067209dc21a812ca1e300d40178f251ca602747ec50ef8dca1dd286bc05b21ba1fcc771807b1e8614f401b8e4100be07cc03b8e991ece3d841ad90ed0e56435a876c76f0d7a3d6a3dfc05b21ba1fcc7718e99006e390477f87bf1eb51fce03c87f2a1d714c4801407f80fe115a874c04f02fd134e29384d2a1cf17747a74f679ece016a872c0371c82070c2b050e380a6149413481808073141c01c50d38a4e015c19650599ec23d9e2ed8f669ec71bc43e785609cd3177c7b3455f83e6157a02dc05b21a6394a269c0572181063e7c9831880b7063c7b080371c82016c1b78f5a80b7438c0f980371c824394734805b0112439473490591e863d8c0c78f610a5607cc37586f10fb61f3c7d5855b1e4a134c27f908320e60f5c7a750e5a0b23d0c03d902aa1c741647a1818f006e390401980351d863c9429385eb20e70dd426a5059806e39040308f63031e3d8429581f320e600b40288f250a0a41642ad5073806e39040308f6303e641cc7348eb10ee21dbc37987cf0112063c2f5818f1ec207cc01b8e41006600d40188ec31e4a3a0c29383c5065a41d62138f5b0f6a3d92839c09d006e39040308f63031e3d8429581f302763a0c3fc86eb21b23b8c03c80c8a0a314ac1e99074831f00dc72080df1e9e036c72990e11e4a00d486e90bd1e8641cc0f99051009e01347618e830a26063c01b8e41006a41cc03090a6a0a300dc72080df1e9e036c72990e11e4a00d486e90bd1e8641cc03081f320a20222868c5130632059c1cf81ed2069414601b8e4101be3d3c06d8e5321c23c9401a90dd217a3d0c8398061013a07cc7b18dfd0dda1bac7d2871b019e3eb4771807921a23b0c2899050a1c314641c084d4a1bf0d647ad4fff80aa3ffa26ac05109a9063e0c78f5aa1a307248684fad8a6e3eb286ec0371c82035c73450db886a3ec285ec5432179436606790d7831a082c06643998732162a86ac743053d41ce01b8e4120e60d3c0288f24818f01dc06350d3806e036c72050cb887a3d6a85ec37b04e942de2a881a4a0e700dc720834706aa0d3c83941f3806e39040e190b51ec207cc7a750b5806e))) (q (q (ReplayFast.packedGroup 6 0x8b45c15201846a2a4a8ffc4a502812f9e3358be6a3eb08848fa8224a3fb0bcc34b866b0cce4212139c10104e542167c79085058147ee17082dd140147e611891f7846e2ba28f7c2df23dd474e17091d2a3eb01e484c51f3847208dc53151f1970608bc54951ef85ba2dca8f6c303060a0e220a1c119028547ae1188bb8a3d3014419651e7847208c453a51d587260e2403a8fb0a3a30c741e551cd818212ec0a451cb821e05025fbc5d109f9231e8e088c717e92f9e33384fc97c7064404a81d6918f2f5c8e591d10b1a231c4658bf70d9a47348ea91790e1e194c32c8be70efa41642d38af717c6126c8f2c0ab076f0fac1db51cb97ae15dc36691caa3c707941cc4f8985ba3e228f0c6e705ed477e11b8af6a3bb12dc0a451db84722a028ecc2d5016a081a8ebc2d5016a3e328eac5cd05e61b145f389f50952474e0608148a3a308c45b051cf8b9a17a28e6c2e113e9472e11885e90b9a2d828e0cbf92382338a8d9c57b2365472608c84b7028d471e18e91c5821210ba8e0cc7d0aee47048e2823915a6264c4c78231046e2ef45aa859f0b523a0a8e2c993131e185411c8231046e2b4c5de8b5502d641648e1c19503a1470663e91bf847208c411b8ad3177a2d540b581e11edd46f618e842ea37313f48dc819f051546ee0b984fca373195c33084fc9d073a0c15a9190a36f04ec13551b582020b440a051b3812a46c60b581d8a35f0b3c0bc91ad83c2080a8d5c5c70b9613f2804c34920111f9634987e4a2d300f48b4506b86de41aa8b2c53d22c9451e2989146a23f0b1c88f5111895a4442822c05f208941461a99050a16714bc8594ff786be3fda7f9c35f1fe541ee1a6907aa353189c8cc43278a460c9a8d3c4a11ec13e0e2558f82a34b14ac82d514d80c2453286cc2f121b1468e20190e6a2330fa488c4815897a205274cc2d11d3143ae0da90ea9d070b3c74150a986de42a2818c065206109060a9824083bf05440ef472f82a21cba36dc1510db50e5e17f83968e670bfc399473185fe1cc28cbc4bd232d1c961738724a3070b4c8c1514b80ea452a01bc06d006d42d625390b49f3b12647ce51a186ca4222821c03f208542f616690bc9f7b06c47de479980d61e6284ac3db0a6a084c84a50818a464202864c057219143f625390fc81970734065502f870a40ba74ec0571d39467e34a82d90d6616c42d0848d081213f28cec2f30ba206547c8519b8e8e3ae4100410d821a05028ccc2432071465e17686b6a21b0b4c084862d04dd40ee0c8903a8e4b12d43924327864e12948865195897a3dcc406814704fa1ada8c9c627085946468c884fd0d32091c7bf5191832a172c7c8518f820209c413585f9048a13f42e58e52a31b347c246518b899246267f386b69f07117c7c1421d85de08728c3c395092e11da8c2c47909023d863138f60a3071884356518185760abc0b582029ca70884112809d1ca51efe167816b0f7e3a0a8bfc5af040d45f632d8686a2f716d4358517985e61734360509f8cb2427a8bbc26b01f6078a8bac16b21f145ce33c8ddea2e31474898516f806a14143e1516d85e603328b5c4bb1f7e05128b4c41b04ba03ca855c05f215541ae282906b2111452e1be914aa103015484051678a9e42628b2c6bd20f219da53bca7704622a5270cce190319458e30f86ae88a301b422851618082144c0b3515f80f240aa813c021204d40562899014a2bb1414298855aa2b70e7c8acc5050631455e1ba915587861d1a8a9c33d08a94546027852103fe05fa8a7c389012d406e10a83db2036277a8a6c34f066d452e0228096a29312f40a451478a0206dc2ad51458aae3e4c75e4f759eea0bda85bc081216d450e14481ad04f229aa8a0c3c3040d44fe32d845283e710f40f9513d8a7a425a89dc4571f9144b628f804b070644b289cc52f1f5544de29783531fed44d614a82f68e0f01b43834039837600e219cc061067144ce3e48560a263161c80e512f86060c141c7512d87860ca2822c1b301111f661a690448ec71f643b18318a25712c488351298a8a0692893c2e105ed1e9e24f82d30f4d1e6e21d879b20fd44960c981951f61448e0c881d68b4f16742d384fca2430c241828454a23f12547c486a4a16b1b3c85a511d8d9e0b6425390fd1f4e184488b511b82b2055c10f511989260eda88bc5a50b3613f288ac6190c5613f2889c4f109ca18da888c0c107e205247db846ea21f159419d8388a21b148c7ff90c1221702cc0a05109890e120c22b5107829244167db84c8a20712bc2588a18a203064411150ff832e0a3a87ec2d90d5d43ee25390b4a1f3040413850f78aa61a2287ac5790d15089e0c981ce8447089c15b8222a1e716ac1e550f187fe1d2a876c5cd21c9436633690d897bf2f7c14a8c10a1cf040c215434183220d0411050e585e61b120d1c54f0345437e07a90dd881603a283bd07710094366094828ca1af0bb425e86b8a1a314840bf4fc181723f02361c65d0d85432e29285210d6542f62cb849b0d4d42d616c8fa68f53126c3d450a78d9a173431d50a181d610821dbc395076d41f624c86a2a0ef1e3c2115075833a40ea82cc5a90b3e13f2808c2e30d6d3e76165860d0d453e660f082f304493df6121826e87430e8420f4f679efa1a8a7b2c51f21813d8e31e8113051d3d86084842c84c308fc16582610d45) (ReplayFast.packedGroup 6 0x47e4936849b18a549b60f0845902461a24301869f0b1a1ff40588e52a4d701e49358044a3f30b3c8fc526b9f2224244869250a3230784167816b2322080a934c70f0291496e40886b6a4130bb492d517784860a220e7c7ff101a1c92022c079059e2434484804523e205ac0e78243032e09ac0859176839f01e402291f102d6242448682cf0202482413581d9048e46042a29058808b01e4484890d24ce05ac0e78045011645de0b582cf22ed499e03c91f0a41305ac0ab82cf00e601147dc84f322ef48247c382bb22ed492e67b81c11a01011e318826c808b05ac1678047008a492a206c40d0919499604281369f8312dc176872502323f02131c2630581498e3018688a4c30b3c0bb810b04d5497e121865d051507562be81d4a41302c4904525d833e35ec34c869b235e13f292dc1e1043e3e4405c85b9249e452292cc225043e152c92bc073213149468d785c70b9649448d55255826a09aa929c07918f5494634c9204a4130b3c09d80ad241209aa142c73f050946468d7859f2321493e7b890d6a3f70bcc8fd51af8b5246ba926c0b104011f4e3ed87d2a4973e1c15d826aa39712848e551ef8c82191c802c7bb200906860d18795034201f422c4989848647bc6bd869913114086810860ea4930b1c3514fc38cda1b1a03cc23700f23f0c5a892478c4248e636790fc9f87040411c92230c420b4c567816b1f8609aa83ec1950ace41f2911c10105a6488a8dbd1b705813f0e2d691809313090c6bd82ef0d3646e203cc0791312231a2cec59d07313a0e313810904e126267e181e1059e48e403c898d131208e4568816b2466080c0ca859f0b52416430a8e82a48718f42dc86baa47301e46705223894e43e40a081ff0d65478636791e0a3f717442e79204a3c316b48c151d38c4a05cc1384fc380f23f0a8dfc5af040941f6111905703ad3f960b8826a9f8708c45dd48c7846e2d4a358c5ab0d611cf625c873c915308c45de46e385c2473203cc07911521b8c35a88c704860bbc74c91f3032240ec1458b238252405c09991229033478440c48c78dc601e416391f3046e2c145a889cd167615e443a80c1102a18f47ef86891686180c83e4711824e0cf422c46e380f222a43718f7f05de090c16886970b9a0b040f387112076440409280c88e23090c74c82d1020209ac2928fe5003205fa371c8a900f21a7412888c71efe173411b8b0516462d444e68fc3167646fc366832b01821c4c388917916921b94371863d247146fe4e68fc323a5463e8cb8fc19ee2051a1c8d1970722051a7bfc23716a9263e2bc85e891c3056c90446a183c20bcc2e6917923ea153c7c84079931e0b3c4548239020201e412182ef1af63a6413586990d3614940aa816b10ee13f48d5819f1f2101e608082e303c20b3c163807902d63e1c35090f9040609ac05887ff101614742cf815b056a1b9c8c782f711c246544214079859e040445682c715162abc24d89b310ea1a8c03c8603056a3a6243ac2e3248d01e61678101115a2abc24d88750d4a1a8c2c68603235e3a6415e824700f1264e86b8fc1229101e63508877248646ac2c68078931f22a416781011efe263c4c98239237e2b4c2cf85a902d6464415a826a9eff0b3c08088ad058e1a5c17985cd242a3dfc03c8f8f0b1a167c2d491fb0472490c40586e705ee488c4c39190a4871a94350849b155d47e608088ac915347e44548243059e0404135816b23cd079634d81e5058147be16781790c4a09b2454d1f923de22a41638231177a2dcc4f29243248f1ffc4059245a32a4782921c101058e1a848f350f78c7a43da920c5770d1148d603780968d430b3c0b586a0a3ff154c0eb48ad816a47fa454d1f9059e48d42e485c5020208c445488ad177248f427e82470c2a09ba91fc6250ada1a3291ec1790c4a09c291dc6cd0c7548d691a91f8a473046491b833108ea113a91bc3ef06620f7a91ac69d04a21ad4463823123ce2ee436685790bd217bc2d783fa8d4309ac13891810c061a82919c57902d60742918c603245f100c824522d85d205222afc7a90abe4792915c4a518a5442e085910aa4531b343454fe584860b440808e9904d614948fe817f1fca013c90f5225a4022c5a0aec15d04d5439605f82e923b9231e46390e52449489e16782b504d6055482c85e8a44b47e48d991e6a4472b3c14c8c32a43b0fe4852521b82660e3a8dbc2cf03f646da0d2c07d03494706318826e81f703ec085802a80f346bc03c50e5a43643948e088c7243a488611b8b50a43b173417982cf03c23e6490e8f4f1fca40ac080921f88f2050290ec1e11f22153c8d991f4a43747044638f7f23e62f8e2bd8be2a4334324217521785a240e27bfc24305e61a5c7bf51d3939a474c59d46a18b1a1a82872d1c121ca231a8f2c49b0b2e47928c2c3ff230d449620e8fe2a1cb1b348bc86590b9a439431d832b0aee0bcc2f785e907f248548c2868d0c4a16dc0f491f504420254892838f21a6076290ac6cd22f219642e6863b05e607847cc91f51e9e40ac7c35213822604da8eac31f23a9484615d82b12109483e2be868ca41b091c300520b84da09bc029817e9fd7091c30a8fea8657196c195407983c20b3c7c882250ffa080c0ab809d00f205ac0bb90cf1efe13cc904c2450055481e470829910ed48161678f7f1f1e091c27e5203962e)) (q (ReplayFast.packedGroup 6 0x470252ac237046208e452a4449895611225fbc61317ed4b0627b84eb0c6d49de24f9276a57f0b8c1708a4ca57b04940ce828ea5771b5c95852b9820605028d1c4a1234538862908182951738845458a81052a2a4a95bc4a1085513a600980110191093e0c0801d09d2093a95ac29b18f14ace2d9861d0d594ac62fe824e850708fc1728282a54712e406192a2a55f127c21452538242494a956c6272071204e08c8812915b0b54456410d89420b54058810ca30b0bbc8c247c5829e1f140c552ab858e1a92954c6550cbe41622fdc54d0bf54a9e4c987fea54b16bc8ec52a38b7a49fa950c1350281021e177819105da12f481d8087051545ee16b917aa237009400f911aa53f16e4947529d85ae0b0294dc16f03a14a662bc81d6a52f196c83652958bf218ca2ffc5ff0816093a93ecc7924fa30ca949c24b05154a460c882ef2411097e11f825ea51f06441778f90a4df0b8c937528ba516037406f8e10a51b035c71c528b9ca2036c71c49939ee620344c952898c7a1162943c16d250b02440ec52838c0e426a70dce1b0b314a060aa815703a1458e24f9162a4ff0e541f583e0a4fb0a545fa527b812a04da355c61d0d553f0e1788fc2a4f3150c27e52778c3e1aaa93ac21d057640ea938cb53046e31ea929c2492075204e173864910261c92927c1e11f1a080c027922b8a3606028e4cf7320e946d69338f8ca30b3dcc40683910576264a866c663025210cc85b8458a0fb18542438ffa9cb70b7417b499385da264a725c2e523911cfe02b90cc8507046425b82830e7e051a710ce2117920a6c6024e21852e0a645eb4bf78c4613f2591c2070406013c7e849099866338c3248cd683e3392c71080d31cb501e62e78bf6808b01140f886cf24e101165918079121224340f891b505a6461402290fb21fa186431586b1235641f488b52258d9e31e2591c0451645484e09d90e88037006c00880b6a3fb12f41768146a3e70b4c316849f0d6545261769194a0eb0bb48a44feba4c201241354fb383ce02bc7fe4f8f8a36145c1384b23a3e64892353c5b90172088a341c4030c2b0c747d941f183e246140228079162e243411a8a9305de090c0c8828b20760b4474c91fd164507c692986150576484c1689185008a01e40808b1703e217347a7822518be40ac2af922b028107c603c8c0514260b940228b170c2a091415d815b2426461463e84bd24e207c434185b918be493c9264683a1f2301450982e5121a040416886830e1e3ddc3d48c53094a251c729814083e3091c15d823d02b6180c09c82cd121a1a44313862518d246ac24c8225017205243878f770dbe07c43534615a4a6484c30a927105a21a5c7c791850ca21b347f580791d32243483a52738182205230ac61524e301e463c526f90321ae27b3cf6705ed18568c2804500f230145098c7d05ca1852909d185056a0b6c1798079142601e463d804518fa461463c8615962e0b34168810104d6488c74c860312122434313861518d246ac24c86831dfe1c3a341c4bd180a45240a380b902260464909822318e2071c341526d82b2055c110526b85a2472c08790e885031cfc1405267844a457c110511b8192446a930c26b244605fa92ec195044546e612186250c2a46e2328c69b0ca147f6121819120760a2c097922323f94946885807d043d493617291cc809b01340278270a217089410f854b21313f5e24e8fd69fcb188436490fc928f1294168910a82170b440858fe49287250c4a3802aa42f189c90b52278c4e12841bf50e9a44643a41354391897a0bb47b9880d072146d625391b48d870bc4361522384d6149413752038efa1c8c1d98475083d46ee087921704e2091c8dd51f18e2a0aaa35dc8170d75479e25185ab0d6546de32e828ca31f15dc3465185808a01e49015167845a2c5a83ac62509fa427c2e486c08b3b17142ce4ec5891211fc2154e1f8b5a46b23fdc4b90ff5386e3eb87ca84d301bc039821e840b049483a4045808a488c02282690d2a129c2d6820484d3011415a80791d32188463c4205859e08148db8265857609941014205859e081413481408433479c8f84177859e05dc92640878c7a044c8c74045808a0ad4167921500f2317c929804524a201e48fc8c5309360ad474c810124c2021c10c82ef0eba0bcc63e8a13097a04e4484890d05b60adc34891cd072a1c3c39c83fd18f2189c63483ff18e21a0c03e82870246114c0158483015a0292341c75d026e11640399166810f494403c9253008a0b6c1798a1323f2314c16782b5020209ac74c860318fa2a4c92e91490e2a205c63c92670446189c86987130df21c3c7bb8717093612f409c8691010e1a0c34f858d0ffa17ac05383e701c206fc0e181af1d89021e15a8e990c4e31a4549890d230a386c0438c449c370ad474c8615020215dc1c7868b0a9a489a043c087061a387c0d68e1aa30b0ad474c862718d218540809261121a01bc04b8577244e1a2c32f8c5f230a31c2933c5b921ad49760608c5ea4a3011415a82cf24ce48560b5810104d548362b1868aa323102432a86152419011602280792322485463c5191a4d601e4484890d008a497403c8909121a0114928926b008a01e4484890d180a46443ae8c7d03c2494c8fa854f0a8a284c17684bd03c2089405c81490e2a205c63c870f1eee2424486872518e2) (ReplayFast.packedGroup 6 0x35d20c6c0690cee418c0c68fad1b4236941058b6a88d3071c099853b20163594234933f1b061af46c344698266071c6b28d7f057a0ae414481ab0a7615843e68fcb0fda121424484690a9a36446c38457087e09f404a8c0e88d34d04182869b0d3205543e284fd1b0214946c784691b2209f42f9864f087e361a234c6990d2e11a433d5341860a1a6c34c869702aa14a429687c509fa36446c085250cf6363c234c4351b0e105c234515d9b2e01b46bf50579b0a01b46e14fab8a92174a29dc7c70eb6071c0e681ab0ac236746c4853b1b8e3eac8588de09f5707340e381ab0f8e15846c4875b0a76371c29e806d1bea3eac0c6872b0ede1fbc21a915d0a8e1f1482b8db4a2bb362415f82b9044237c422880cd1a79415e3ad869905721a5c15e86710cf60a246fb867d1be6410c0988d589f5707346fa81c71b121a6c34b820b042237c45b5c5470ba51f1634d869902aa0c0c29384fc8f2f142420b83a7062d14ee0e681c71b121a6c15f848b090a0ae423f848902aa0c143cb8db50a7637d42fd84ff0a4214940b78de1085237bc6f9841710020c5c01d839f074e34846ea905706fa087c69e820f171d14ee0e681c70f2e36d417d83051b1236740d5869b0d320ae434b82bd02aa18f429d827b05162dac27e84ff0a4214946f78df30be61f146f88fab21b7082c2e94fab9b1209ec29d80750356062c39487a321b6193a3e2c2110b021f125b5cd8904f60afc15c8549044237c4108809516d51e5e1828d891b3a1a6c15f848b0d32121415c847f057a055429383790bf613f46fa828b0a9209ec1108df104222daa3a2c7451afe45746ca4745860a1a6c34c81550f2e13f429485491f561d146dc4eb59bf23fa46db47978a4214943cb85311d6a363a3cbc797209e37ea99fc52f0a62360a99ecde3225a374a99dcd871f7a34ea99cc5050a0636ea99bc1b100da3862032c0650362083c70c533580e601240e380968fb314143ec51fb86920e9c285833700020c6270cc5311c311aee25e82eb1cd616f438a86ba9c7f1a5c8fd4e3581820fc4968431b806a142c18d4e2d9c5a38fc71a4f4b9e963cc4786835d1e71435620d8a7e9c7f3c341b28f389c5b38b471f834f1e3938b61a583591c593d2e86a8f1d06923d2a86ac32f06a24cd2811c27921a93bd60d580888fdf14f48114763875e00ec3b187ee9ddb3bd41a58eec9dcf3bbc1a58ee6a66b3c541a58f30a5b307d48b048199032404276cc4af25b24042768ced906963b428c4c4b109963f9c8cb4eaf895e4622753ceaf06963a9a999c4af058e132c3d787b1101a3ddc80886a30c7a498a988c621262149de36485ab24ed4cc617986c0a65f15a41c452b38b6218a435950779f3a183483b414b85da052a873c4a121cd3fce0d88ff2a4db0b5c959414385ca050a39ec2eb0e7946a616891a8a33f129c8cf4e53a4da394a3c4c2ed0f1142e608990b89e8712bc7a184c8a65b0b3435150c38252430a90cc1090c4e4864741532b93fa1c9450c5329a64e249c22f8924a64f118c232896c868703dc1a15325895e12c42558a46a58f02fc963518b89620bb48c5532396d22e247e08b80a45b02fc9164e0d81ae035406c8e0c9c17037c06e8e0aa6434b9c265531f8aa213f298ecbad08be2ed298dcc6d08be31d298ccafd1f822c5298bc4cb262b037406c80df1c1547a60a480d909953916216842b0c5e385602883289c1f383c70a80db1c890f261e491e8a5ff124c2488aaa9c7738a497f8e3a9c1f035406b8e0ea627121c23e842ca6230b4c3594aef95de4c4425792d9a5b2205a8c4d18909953d0e7a187aea6232bbc987c4af20212bbe118823715dd4c3611b8a66a6030554980530b894e1aca984c2e30fc92ace24a849315654c1e15d824323e9472e16891ca9d37091c74d51f38b5a47ca982c239103d492e92581bf0386367242bc8610462215a981c4af09954bf697e8f17069e3cca980c15904054bfe1a68e30a5fb0d6c1b38f04a5f7124c2488c4ea5c3124c2488b92a59b4b3411c92e0a5f312542488976a2ef14842db404d809a40d21a1c40b0685145e094917681f704f47c280fa84db145c28d826c99bb12542488c6c927f19246394265859e099242fc493092224fa429c853046e217a669ccdd08be334a97bc2d3222a1aca97ac4af2315103612282bd048e1032470c2d111c209bc136815501f54bce25283ca8cf31b4433c84a709194bc616d811322094bbe25886e90289016e290805a868709141a152ed8c5e09b274dc61b1d354bae6048e4b18e947a628f91e8a5d301d40248096a5cf3edc0a35105896244140a352e5809248d282ec69704864172969c4ab099129b69698a6ca383470463952e38a4209c2970c23713494b7e24a849314514b761168b8094b3295452c52db892a124c62b52d98f02132a536c9c1045a276252cca6d045e08b452c4a6d95be08d453649a789e21394318404782aa056c02344f980ee01bc09b44ed89da08c411c89a689db276411789ac808f13e42768046a5af0fd44e252d587ea2cca969c237046226ea968c4b105c24b3e2658fb702914b364d6823513814b2e6358465188d26be1fa89aea593269c14c89d6a58f0ba489552c58a6e425a5c5c3f707ea2e2a64ec4950926124464e52c387ea31428e0c45f18d5441e25882e1220d17d613785f52446)))) (q (q (q (ReplayFast.packedGroup 6 0x14bc0d585610f8e402c35e8cf3041233c40728cfd065e0c2c1c785050d2a1a5c2ef8d051d621d8c6778ced013a00ac4988935125e23c449585b7892a4cca0ffc18d039201a40178d010a0a1bb429781ab21663fdc3e487c719da3e9480585b71a0a2dac8fd81ff0a42340a5b5c54b0d361a5c1ea85d3043633ba0ffc52f0d361a547e991fb0002340c0ff91588b6f06340e48069005e340428281ab21661f1c80587c91f4a14bc7fb8ced0dda1a6c34a83d320a247ec0008d031c9245620ffc1ff0b6d1bb60c681c900d200bc680867386ae33fa017c18d039234a45b5818d039234a403086730f8a153c6fa86ed0ee21bcc77a802f1a4237843cd840f01be434c1e28dd48ddb34a40c681c90ce61f142a78df50d361a641818527203a37c40cc81950a520ce47588799086a34f40688d708ce70184694818d039236d401a8ef50dd6402c3768fa50ce637848d08ea11be637d433e8df68ce70184375900b0ce637d429c8799066e35c403e90531be23ac41e98d3d1baa37dc2f28def0a161d8c8158d20a0a71a6c34b854b0ba6086c69e83d51baa41062ef8df68ce71a6c34c86970a9e4104339843503220ce429a85d31be116de1cf85b69a5306ac1ad8561031a414c3e2854f03560d6c03087c720161f3c37890631d421fe406d8d61027634a2831c061011200c4831812f1aad418e6b787991bd1414e0c6905301b6345c06b915f1a65414e0d5916ea0831a6434b854f0ce140de2c78316a0530d348214fbd86d233fa7cfc50506ce4232724c39f0a4207fc2db46ef9f7a3eb46ec8dc30dde34da395c5010a0637ec6ed91571b9911466c4805f1be23eb439580db1a421dbc29b852720e637846e386bd08a235c26b9cd890d360afc15c8697043e34f42e98e490a92371a5efc3651bc12dae1ac8de088a3362415f82b9044237c42288d3d00ee036c81b8d209147149c06d8d2120e6037c6ea418d80d206340eb45678d321a5c3388673086a09dc7cf418d8ace0632340cbdf188d06360aa851b181e2dac451818d00d21a6c34c87c509fa35cc6d580350d0240961b08dc31f57179c6e8468183561a6434b90251f561a046e850259b06373c848872b0de241126b9c48505721a5c15e84891ae600d41a79025051640a4820857d126a235c3248453124d41062bd892ea053364429e87e11c1208442ed8e02a04b35cc1a7847f09124094340867f0afa10a44928ded082e381a812c6990d2e3eae33881290ce53e7e7cf87ee9ae706ac34c86971b0214f46b98dbd1f5619c4339843504ee109c754907906713eae3408dc09ae736040d590910e561dbc7508db296d72dac451806902aa340428d85670f8a33e41858c0f19f633d434d869909fa35cc68484270a7a01b40d586990d2e3eac33890410ce53eae3408d0a9ae733d415c82bd0c7a09ec1458d730af6235a6b9ccfb069233f4617c5e71a15303e34d8699060a49e2451c8a31b2a1f145b585671b39228e03481d700d233dc6078d97069e055428d85671afe1a6c15f8699057213f461782211b4208444514c2f8bb6369a451c57b1145303e34d869902aa0c145b58d9d0a3649e25b5c06923fd239e1d7831891bb36146c08d8322ae362a369c3670da5193e28085588c9b37841ad8cfe831b01a40eb8567031914ee15f82b90442360c6e5827b0a7511a66e881f39b820d3c685418d82aa0af415c828900d2075c28d818d0d361a643e284fd060a0af415c82890356109c234857d0c9a33dc6bf8d671b36365c0f98d948c9b1214244830508ba19346b28d831b0e364421d827d11b9193618284270c9a35e46b790b11ad5193613c88e683e700d40f94469890a1224182845d057a0ae4144869711ae249c49a86491b4a364413c8d78884f109c67f8dc5069e36ca213c42719f20d646d5442786960d9467d418d8d361a6424286970a8219ec89084fc80d306ac0e38069068e063409984270c9a0af415c8289057e1a64242869709124cfc22a82910cf6151c11087ed08d2360c6b58dcb1b8a09e41088b7108c62dca234c35706a6361c99e84690c9d1fb66cd83571b2d193e03686ff1f5a35d229dc21116e9109e099818d00d2071c0e681ab0c9e1214244845d267e0af415c8289068e0a4429d8dc509a6365c6c18d6b1b9e09e421f9097185e354421386888c9f04cc0348347090a122489d453b86ae0d4c6c38d9b1bd24cf4036902908d31404830429185220d341ab8db2852337141b18daa831b04cc0e681c71b1236746b881ab031a371c29e81351bc240946ac418d839a071c6c48069068e06ac099818d0422083c6f886ef1a7906366c48d9d1ae20d1c0c686ef1be214dc09a8de11ab2425c21a843f052237d20c6cd891b3a35c413c82bd05720a241a382bf043e06346f881351ab211a429b9097086a0a42234cde1090a12245b9845708c62dc20c6c69b0d2e3eaa034c1cd038e06340d5853b019e36746c48069031304cc6b840698d361a5c034867704f23eb4294818921b637c20c6c53b019e071c0d5869b05721a5c15e85610f923e94099828908d214c47de818d0d32121434b84891ace34b46b7806f0c9e35e43f68d6b08aa01b433d8fad0a8e35d23f6c69b0916121423f8155060a15342fd87c50a4214946b48d731aee1e5c6b6837d04e9193e6b78485091218f413d90b108ae062c6b5821120a6) (ReplayFast.packedGroup 6 0x37842298d9b0a0a155c3e3900b0f3235bc90d81c11bc2155c3e4863d0d2e218c5538a9f154618fc345909b0bca177c6f185811bc909ee14581b31509083e03687c0831b367c0e28d0282eb06340ba851b065e001c34d8699090a0ae434b82bd09120554107863d08a615dc13d8d9b037e2b5c56488790c9213f45468545051509ee0c6820f02ea15dc242832f091218f4229800708763a843b48fa504f60a448d08d948523001c0ba820f090a0cbc0c684890c7a114c2bb851b03fe10ec6d1827b837e2b22107c18d0aee05d4034820f065e1a642428697091236f42a087e706b63602107c48908fe146c0ff842902ea0cbc03480070d360afc34c848505721a5c0aa820f0a821f9c27e85dd04420a4413d8d8f06b706bc2b342919b0e06bc42b427b882e21bc11788a4841f179c70441ff800e1a6434a90e31d8a18c20f9ce0121c635720e4cdc11bda4224703418d82ea0724003851b0bba01a434d82bf0d320ae40aa85e703e6219427e8545044206346c941f38bce07cc2a281af1b2507ce28d80690d361a640aa84fd047223c20e4c5dd0bce38120c6c21114dd05d6617851b065e001c34d82bf0d32121415c848900920e1c2ee92e5012e01c499a8229204e150413d4073882e10ec6644069868e01cc0ba818d0e8e01a40e485e703e507260e48355069e36b20e4ccfd069233e2034c073068e06343a3806902ea33ec8128daa831b05d40398069068e063426981c90333001c245847f079a45441e5418d831a05d40038053021248aa0c6c175033206340ff90e102ea0d1c003851b0afe14fc2a0854500e601a415c82bd0516083c6e7853b1b2d083e1078cfd06a233fa107c35506b2374a0ffc175000e06348a8807300d2122c23f83cb0393179c234418d800e122c23f818d21920f342f183d0833301cc034800703321cfc213419988fe12248c9418d857e0acc8bf417582ea01cc0348d011b8e0d64326417580e601a40c6835b02e906363398cfa80e701a4003804900e648ac39f818d0522371a0c6c00700e61cfc024922b00d206341488db4831b0d340cc407385720634037807100e60084034869b057e1a6415e8155039234d46c18d6b03fe371c28d84fd043e150410782931b9e09fc5b780c113ad07fe0c6807100d235ac0398d8300de34d400382b9057a07fc0da8279051226ac0608a868393063412882b900de01c40398007057e0af40e4835703fe0a246c381b51ade1bfc13c87291fb6087c14e823114d507fe03487ec8393063415c806f090a01c40398069000e0afc244821f039207fc2a0853f04f7117415c82bd052609ec6b28d751ace34b410783db035a29c213dc3671a5e34c413d8d4486cf0d9c6bf8d911b1a111c13e821316e10d9e80d8da11c0609ee0d68447217107fe15c82bf043e34f46c4820f1ae2362415c82bd228636720e4c18d00421a6c34c81550f8a13f428d8db503330d2c6f0418d800e01241a3809680d30d1c034818d033101a6034802f039236d401788a2839301a41a3836d06de07240e1832f000e05546d990c90a4e1f143a381ed08da14a42a4839f03fe37943e285290ab2017c3a3839f000e43240f687c90f8e1f5406790af065e1bbc8ab8de283ff23746c685811c36193a0e4c069060a0cbc1a3869b0916121423f815509fe1554280846d0bf623740e48dad1b6e17946e041c9800e0ae415e873f09a61cac313828b1b3637a413d8a8c833301a467c8347005e34047de8cfd000e432429382bf0566455c0c7c4d5040d01a60348367068e0d8c67f818d800e4ba2034c007005e2f7c680834725d100be0aa851b181d001e0c68007068e41bc003802f031a07240348cfb1b8e05d61b78dc481e3177c6e840d1825e3542003c175005e06340ff81c91b8e034403481ab0d321a540c78007236215843e487cf1f4a1bc47cf805d081e35ac31c812f1b9a10746a8400782ea00bc0ff818d01b6346402780d71a6a03440e48dc70a0a00d40d58183206a094409d839f1aa20c643b087651f521bcc07880070da5063e0ba802f03fe063406d8d19009e035c69a80d10392371c2828035035605bc81a839f031e15820bac0d103fe06340e481ab02aa0204236852502de05d40cc405d80ba1b4a0ccc19901b6035c690902b1a79066606d80d70332066e693902b1a85066601a85610f923e948ac91a1073e347c81a8d3a81a303440ff802f031a05546d5808108da05d418282bd0912036c06b8d171a66027409d802b1f1603a2068c1ff005e063424282bd0912055429387c508da06540cc819b0a9e114c06d80d71a3234d409d809d01a203a47ec46eda03a17aa236c69b0d320c1498f41ff805e06340e480690d361a640aa8d0119f60c142a887c509fa13fc290852502de05d468181ab19ee341c2b087cd1f963f6c3e48fa519f20bec040855119fe1e5c20b880119fa0c5c002803b073e0eb467682a11a0a14ac0ff42a18bbe342a0ffc1ab0d2e16e42c0909b0be607fc7dc827705422bbc23641ff857e0ae481a8224805f06340e4806903561a6c34c848509120cbc0178d010a5e1bb467f85610f8e402c35e8cf303fe33e418185270f8a40740ca81990a9e34142298eb101a233ba0ffc069005e06340e48d010a5e06ac67f820919e2014c0ff8cfd0dda15843e3900b0d7a33cc03e81551a1617946818cff1a02)) (q (ReplayFast.packedGroup 6 0x13f42ed8db907a621aa01fc003033201a4003869b0d3205540ba803f0a3607fc01f851b00d603ac0018069000e05540e98ec50d321a5431886390cfe09446e98ddd0832047a0e9c0eb0d361a6423f84890862376c226841d10de117201fc17500d600fc0758003033201a4003847f0912074c2928431052214bc18c91251bb50c6682f8f9322710a466ea8df3074e107455541d382ea142c035803f000601a40e9852f0ab63f8c3e484191f4a417c6e941d382ea142c2c6806b007e000c0cc832f00d2001c34d82bf0d320acc6ea83a71532219c18c838d0eb61d7c02487d702fe07b48578df1203a081c6b990691b1105d6035800300d205d46eb83391baa14bc7f184191ba505d603580eb00060cbc03480070d361a640aa8ec5052214940e9846909a2106454e886f02e9134634d86991bc2158c2bb886509f911a6003848b090a11fc244852f041244dc1b6cde322a24632148c06b01d63b14001832f00d2001c148855307122a7420c841d1bcd0a4603580eb1d8a000c0cc832f00d2001c1488467083a2a74437838906da001c34d869902aa4544290845d1a410a4600383a9155610746fd82910baa37ca107c6971bde405c019406b800e11fc244806b21c610a41074467800e37ec8a88d2683ff0e9c0ff8a9888bb159427e41ff90ce07fa226ca9d082e374a21cc58f1ed9083e107806b0006001c8718ddb065e01a46e98417153a2b0421bc5770711109e01d88e6867317846ef420f800e01ac871820f074e0ea419c836d083745442f08d2a86db146c03480070d361a640aa8dfb06da13f42a2853f1b163adc6fc436d90de105c6f1433987520e9c003806906662a741888313026a0ce46908ced00c240243ec4339800e45446f787c31a050cce001829f865e0e22148ce0107a62aa2107c00700060664433806915320cbc34d869902aa0e2428d81ff89fa15a45584189800e0e9c1d481819ab64544687406b9aae3534001832f00d2001c1598695057a0554762806b0a4a146c9118d5f07120d9a035c32f0d361a64242848900d6114c6b0843b10e62a7c5648175a65e13f2035c175087a01ac6a4853d050e352a0bacec5065e1a6c34c8485091205d422a82871a9606043f78d590ede1f3c87541818d361a642a084fd0ace21bc33f84171abd05d64398a9f09fa15041c4406b8d321a5c21a843d1a920a1c6a5806d00d60cdc7d1876f04ee1f3c33d90eb0a823562035cd530d361a6434b83d31aba151c27e867110ca15dc8f6400380d2001c34c86950522000c0c4852f0302149487181d31d8a18e4128806b0a0a400c10487c70f9a35348058fdb02ea358433e8d6282eb14bc19782fd0d361a642428697091218f421d820f08a621cc56688710666352c80e8d5d0b7647bc14f406b8302149434c8291000e438c0c4852f00060cbc034869b090a12240aa8d4f1b2a05d422a8d6900d610f435e916510e61db46c084fd209a153c856827d1b7905d60c085250522001c871815500d205d40018d4f02660cbc1c78cf900c21fe4375900b006e3a846de4181831214bc001829102ea0cbc03480070d3211fc34a8697091205542149339030236ec2ae87c70f9a402c7ed86bd1ad207fc20d8d4f02620e3c67c83671d420ce41288dbd086a365401b829f09ca203a0ffcdbb091211fc2148069000e0acc15e8a9d071e04c46a781ff1b2906060c48003052245bc29780690302105c20c8d071abe04c48018d770f8e402c35e418183124ce4148848908fe10a4297800302ea0cbc034800705661a5415e8a9d10da2b0c1c7804906da04c4137818114fe148421382091abd109e29782fd0f6a181c3e487c704121eec7d290371ab50db634b8ac50d2a2b0c297832f0d1e12142448455157a10ec21e8439086e35dc673904f1f9a1f2483d8fa5062e126c1ca873910224044548418980060a440ba832f00d2001c242847f091236d40c484291be6105c54e838f06da04c422a8d71087a2af21b6cd9d1be60acc15e8d5903ff09bc12d8a7e831305d46da800305220cbc034800721c63b146ac8419153a06241c741d38a4a07fa001c17524960a440ba8069000e000c871818906da074c0e08d4c86db001c03481750522000c87184470311074e003806902ea0a4400190e3031214bc2829070831336d46ac8419026635c421e90c709a2074a08fc43b0df61e6a001c29102ea01a40018db51be60624287843d03a604d46ac4003800607046d140038006047c14880690a5e06c46c08417218d047e001813300e735940da8d6680070a44244847f0852000c0ba868903821214197848908a636940398d94800714bc1488069000e0a1c00186bd06d9000e003854f24ae09dc244832f090a0a4414384550c7a0f9c03486950d2e1da43b68fa5209a3f2c213806b088e105c4008003023d111e0e08d94884f001c143836d8382359a08fc43d199a119c665811f092a4622148c06905220db42238db31b36070467585030a5e1a3c82787c90f8e1f3c7d2900b0de240a42138d57026a33fa223c1751bc1109e2978035211a017419c914d06320ffc2598395092e113201bd00b019e1a6c34c869710ca2a9c27e854f0a8e36046dc8e850b7a00da1b6c2911bd2379c29281ff0cfa37b21b3caa5153a183453e435b808a2a02148c5390c7a05d419782fd00d2001c24284891b66) (ReplayFast.packedGroup 6 0x17042df87bb15a6082c10884ad07be100485b8ce921dd00fe0038069000a00b47f487c91f4a00d48ac803b01ae0eb41d187c705f614ac2c08501000600fa02dc46d1a9500fe34a805b09720f7c01f86e515a21ecc265405b8fb61a3c43485c3156e1eec1058211095e132c20090b70f6233a439c403f89720f7c3c286e51eee1ecc7ce84cb06b500ee00180691b5600ec7f487c90f9e3e94378803f19f601a402e8d6b00b6373482180d080b7001c8718d510eb2371201fc0031b5601a40038dc5007e1d648718d50807f36ac6e69043026a354201dc0030382365a016c003005a37242f28dd0805b001c017802d1bde454469080db006e3402016c3050d361a640aa802d0a9213f429085df1bfd00b60aa802d007611b4290906f06fa063201dc0070362070c67a803786fa4ba2016c03f006e001c0168df922a2016c69280db1a0900b603480071fd21f247d2802d00be00d401d8d032296348a02fc02d00d2001c02f817f0a4a37ec4008de280bf01240278d0301b6348a016c069000e4344033802d22b500fe0348007057e0ae40aa8db71b7214842368d81044208443b38a6f00be0df467c403780d2055401b8eb50a4211b43a240378f923e940348007006e37e48a88d25007637943ac880103e500de2958305000e1a6c15f848b0d320acc242847f02aa00dc2a685fb20b214941038dfb2296340c8358de2806f1f1c0678037060a001c15f86990566121415c848902aa42dc2a8875d010211b482c817b1f62081c729812b08ad00de00382bf05660ae411080370bca081c6c5914b042242ac681403780d2001c6c98211215629bc1be8d0a800b000c03480070d360afc2458699090a0ae423f869702aa370c6d68305005e375401b80051bae148482c846d0bf614a42a48d85044237746ec81b104223fa453d8a6f0f8e0cec0678a730c92062a002c0031b8600bc2c685eb006e055434c869b0006370c182854909fa05e40178dd51b32070401f8ddb1b5a01a400385610f921f3c7d286f12086354c00285310a5a36146ee82871ada017409a8cfc800b376c6d68fa51baa141417d847f0d2a12246e984291002105c0028317158629fc2c79282807f000c6e1802f1baa0c146d680070d361a640aa852521c611b427e8d530a5236146cc81b50412374a01bcdad0006370c0178dd50a0a0664034800705660af40aa803f1a36019c6eb84271f4a1f2401b8ddb0a4a438c0be846d1fd636148a38cfc806f180c01b40678d361a548bb403f8006370c0178dd5000e013c0bf852522a2375c0cc803783ee376c6d6847f0d2a12246e98429082e2aac53085971585000e01f8003006e019c6ea81f783823662033c003007e0ce428d803f006e000c34d869902aa019c27e85451b0a06b46cc4067800e006419f803f0006019c01b82bf0566081c6cc800700420afc15c81bf035a33f46c28165044a44a2033c03f0006176c6ef403f806e001c033803f0bb603646a387f31b2606b46d3403f807e001c0fb83a7075207fc6f791511a4107fe033803f03ee0ea40ff41f780ce00dc001832f000e07dc06c8d3d0fe636240d78d0107124b920fbc06703ee07fe01b81ff01b2070469841ff806e000c19780070fe607fc027829f03860a4467a429f836200da148c06f229d07fe0d88d1083ef07fc01f8003033201a405382bf0566081c19782911bde07dc1c48b1e83ff00fc03380690bae0a446fb414f9a7a06c46974067807e01a40038067029e37e48a88d2503fe37c4148c52f0a0a45120ffc5e11c09053e033814f01be34120a7c03f074e16340338003033217ac034869b057e1a6415981550a36032c03583d51a82059410340678006066401f8067029e00fc003915103a600dc0ff83a90382344a0ffc3d3000606641978069071232120e9c0dd1a41053e0018199007e17ac033c3d300d21a6c34c81550a36019c27e89230aee2582033c3d30a8a146c034869b057e1a6415c81550aca01ac1d383a900ce362c11082111719019e003841a807f00fc6da80671b6e17846e04067800636b40e98db907a6074c6dc85350006019c01f8db50a3636b40cc80690d361a640aa806b029e0eac3f18d170ede027419b80590191074e03380070fe6360401b81ad1b29053e01f8db50a36000c0cc8069000e1a6c34c815500d6053c294853f0a8a36e46c08581211d053e34d86990d2a13f481389650b1e37042ed8db90a6a170c105821122523602035cc8512721172033c03f1b6a146c0018dad00d234cc1ea806700d61daa033c0670d361a6434b8e85066e0cd47588d810a5214e421a8db9203a36f449185770ce101ae3ef90951b72176c6e0403f888e00de01f80371a9e01ac09d8d1680d7029c0358007007e00dc6a78053000601a40a781ed03ee43446db414f857e0acc6e0829f029e296c2eb8206806f000c01f8dad000e00dc0bacdb722a2037468b414f82ea36b201bc0eb000600fc0cc8069000e1a6c34c86950d2e05542c6806b1b6a14bc280855b0f8e074c4328aa51532165c52d85eb03fe00dc80e8dbd029e36020ffc069000e11fc34a84890a4a05e421883671b75074e0358332829f402c06782fd029e3aa43f786430c921eec56c858f156901ae01f800300d2001c0aa851b00d636b434d869910ca13f429f81759b720f4c54d406b9b5a1a6c34c85651b82))) (q (q (ReplayFast.packedGroup 6 0xacc24282bd091209bc01f854108a616bc1078d5b023e378a01fcd9d1ab2378401d8d890a9e047c6fa403b835a42c475b8df50a8e37c2016c0df000a001c681915101ba33b2002c3e700021f142c680df007e00b40028cfb000e0004864858d057e0acc10380690606149c3e280df007e00b4680850100ca0274294832f00d633d401d81b1266e151c1058d090f56031c679406b807e00042c683e70a4e0c0c34d86990dd9019668083e70d361a6467780650dda33d2016c03f000e0004864858d057e0acc10387c500d2016c016854b02ca01ac69a8dc71b061404032406b805a001c00090c90b1a0afc159820702ca1f142a3854b007e14a4034806b07aa34bc6a28d3d029e01b4280855b0f8e033c805907f267501ae00087c5005a151c2a580072192163415f82b3040e059409982b9057e087c15e829300d603646978d2d04fe3512035cb6f045e2a1a016c58d007e00b202dc00700020de4974403f800e000406f87c50a52015c034848505721a5c15e802f0a7e15042a2803b070a134c04b92e500e241b4149805b007e017e1ea83d31a81016e6448c8b181a3f0450e403b99f6341467a858107a608448498e84806f121415c8697057a1224099828908aa19d2002c5490bd5000e15f82b3040d000600080df0009000600283e70332000c034869b057e1a6415981550002146c0178dab19f6032c01b8dc9040e0e9c01d8dcb00d60594033403b8bb6374201bc003005e17846e840018006000467d8005000636ac6e3805b1b920e9c02483e7033201a400382bd0912055401b8d1900be360c0d88ff310ce34d4037803a80bf000c0028dc700b60f9c02f85ea80cf0f5c69a405f8006001c00287f301b234d201bc5050ec6035401b8dcb0fe634d202dc0031b5614140028069000e454468c8ebd1f4a1f2406a8d35006e1fcc6e5852b0aad00de6c1933f01c90006002800702aa000401b805b1a0633e48a8852101e233b4236852b01ca33d202dc305000a0af42448155009201d403380d101e2016c691803b01b234fa02dc06701a203c46f181550d321a6c1828df90a9213f42928dfb082e016c282800507ce06641d48ebd1f4a1f2403a80690aae14c402f8d8a81e30c1400280070d361a640aa91510a4211b427e85290a9234946c680e583623fda068c3050d361a640aa8db71b7214842a484fc80cf001400381750a56001403480070a0a155c3e48fa51d7a03443ac806708ce438c0c040d1800e122c242847f09120db2033c0690a56001428285570f923e948218417062e04d40c4405b800e11fc2448ec521c610a201bc001000a001c6f7915103a50006182800500d21a6c34c8155006e016c0008db51be2152427e85251be637843cb87611f5204cc09a8d711ab2367412d90c4800300046dc81550d321a6c182854909fa14946dd8069000e11fc2448db30852019c6c08d95036a1edc6b481311b2a0acc15e8d4f2446096c86a4067800a001c3f980d91a6500060aa800108da1494002800700ce38043f980d91a85019e0aa800108da1494244847f085200141d383e7033201d402f841d082e04d46ab405f82aa11b429280070eba15447d8872d193501760e08d9a800300141d385010b1a0c141f3819900d2001c34d869908fe12240aa85eb0a9213f429280011b1e361c2148797082e01743af8aab09b21f5c2cc8233189d00060d8800080bb1e5c7d287c920b5000629885490a021a6c34b855b0f923e9482f800121b6386202dc00507ce0664034800719f20e9c9258393153100ee04e802b01ea04cc07440378b1a16e4002802d87ce17aa002c003000a00ec016805b1b8e00dc680405b805e33ec1c385dd007f00fc6e5402d80760014001802d1b8e000c7d540599b2e0ae415e85410a8a373c13d8d82805b00bc01d80591be236d401a8005005a142c0348007057e0ae43b18d2100b642dc040902b0449016e6ce8df11b1214dc10887e080b300ec0179041000900ee002803b00b236e42ef8dc080b300ec00280590006016c01b82a11a09016601d800500b2000c02dc0f11b950166042803b0aa6001403480072496016c298852d00be3e942b087cf0de201646c38de900ba0a1c6b7405f8aa6021492580692265016e2a98085249600b428080691f2a154c042924b060a00b428080690d361a640aa855b0f9e1bc402c8de50a9213f429285df03910166034802d0a02109c01a91a10eb2017c82280d70da6016c02c819a80b7001c0aa852521c6016a02fc0071b2a366c6d1875921c6353201fc0490b7201a400382bf05724cd491a8d831a6a08a410a8b8d0182276a01bc007006d00ee0028007007600dc002803b060a14ac01685b90a0201a400382bf0572055401f8cf90386156c3e387cd0f9e033c3808fcb0de2017c6c090b70aa21d74040846d04ee3ec429284351b7636cc85f8d4f01b641940298d171ad20394729405f842242aa01fc03f00d2154c9258fe90f961cdc3e48fa5000a00ec295802d0b721404003847f0d2a1a5c244831706363f8c1d6805f19e2438c214858d15862b142cb85e904762afc99986d0807f01a42a9924b1fd21f247d28007007e33fc3ac841719e2438c683405f8416084485b8cf4807f01a47f487c70fb61f247d282fb000a00ec295802d0b02140400180070d1e1a5c01a915907460eb406b803f10fa) (ReplayFast.packedGroup 6 0xc1477880e501be00c41828eab030a0c0c78281ab03a2047c11b8f3922c2176c09987191e6e3a4406785370ced047e09981351d2239ec13c901504ae1d0c14e40f1816e0f1c79a40e5860a0c0c78280df0062073479985310a0a3bc40d581331d22418426d40df80620d1c0108019012d03762f08f4a81a30c1418187f1034d031e75f81f51ea9027604e8f0f069a3d1204ec35306923c5a039cf4906923c6a018c303060a01cc04e80c70061032e08088bc818f179c716409da5fa0d641b783651e0d01ce018809d0bce01cc063409d86060c147164073860a0c0c039834b06ae38aa032c61f013900c60188064818f0c141818e3a813b0c0c18492ae81134c9c4bf846112e1016625f805880e738941b18e3280cb0c1418180651c5238c41a48e3680cb0c141818065060a0c0c787834f1e5101c62648fa1249101be25882e5264101ae03682110e163eb2034c031060a0c0c7a581ab1e060d8c79581cd03963bbc0d38ed30082144c0348f2f0a6e178479680050e32033c33b81331d1d01a618283031e060d8c79585db1e9500c60188305060601a471283511c4d01a61ae834b1c5d01961b083551e0900c61b2803080c305440a986de80bb08c448f405b818241d202cc305061244fa02bc305060615f404a838e80970b8c17b403f808a232a01dc3f107ea24e201bc3f1107500ce1fa883680630c14181836b06b23c0a017c3f923d900b63169198800f3ccc12b803d03723d040998e93000e1b6439081690a1a179479d400781c600f4862916901e63c1c79f840f00961d5a002c1f50372059a001c54d0f5900060aa86990d36001c034800106064324293873f0f8a094400280031ba63664016840f09a6434c0178dd500ca0c0c34d848b090a11fc6c2803108b617ec67e87411bb900c66c281c11b86415c85887671bba151c6ec402f800600140008d991ba61f14034802f0a8215146e18ddd20ce3612016c003000a374c00087c500d200b46ea802f0a821514018402d800600146e980010f8a01a40168dd90a92152c2a380319b86415c3cd8ddc805b00140018007005a154c000873f219216e48b98627214a434a016c003000a366400087c50a5201a46ed802d0382413a016c005000601a400087c5000e1cfc1288dd31bb6140c0168dd90f921fa430785f31bba15342a78dc30e0e3612016c5490a96151c6e19057007e3772001c001006e00b41ba8002805b00ec00391510bca342c06d8d2a800700dc01d80330062000c00380010e7e00b487180050f8a432403482bf0566015c86983c5040d015e30182510d2a1a5c2078627063a015c5678ad715aa2acc25784cb0f623ddc9248a9480af07140da8cf119f633d408f854f1a1100ee019800700021cfc02b8069090a0ae423f82bd09120e0c99a92e9012e134c7b08071154639a41448073191a304408c8a1e8067001c000852721920afc1598033070644b40c740338062001c000873f04a21f14293830300d21a6c245848508fe0554019803b005e11b42fd8d011b121d046fa403b99f6371c1c080588067001c00090c9057e0acc01980310006001c000873f005a438c3e2825100d2103c01b83811ab2340408f8df50a8e153c6c481b308a100de0008527000e432415f82b322aa063a018c003000e00043e28069006e33dc0188d9d005e15042a2838100b236948ae84d3081e1e6a01bc003000e00043e2852900ae01a41c192e9012e134c6cb8071081e431c6b34031800e000439f802d0a4e01a40aa8cf70062365c23683751afe134c0db8627154500c6003802d21c600046a68cf70062000c293830300d21a6c34c8061006e3694750879b0ee21dbc20786f30f9e434c8548089078635fc0c6901d234a368201bc06100021f1403485470a9e36843b38d7e8007001c00090c90006001c01690e31aae00046cd87c50a5201a43a3838307020dd467f8de11b8a00c40e2806101121bc43e7855b0a02378c2f28dec80070f141e18002805b000400390c9057e0acc0168033a1a60f148a0402d800e000439f82b3057a40e2002c03b00021f14002854f00b600cc00380010e7e1a5c02e8005005a19d4244847f1ec100b600087c5000a153c330854d006e00b202ec0010f8a001432f8033000e01a45518ab9063a0fac5584005806600ec2a980010f8a001c39f8069090a12247ef800500ba2b24551833b08a501760028033000e000439f803b0aa63f7c3e28069090a122402d855108a6323465d831d07d6328a002c005086a02740354005807600146f1805d00de37942eb8dec80df10d404e806b1b8a0f4c037409d805a00041bc8fc880d700b4035843d087604cc6bc406f800e00cc01d855300021cfc7ef8ab880d7373c21f81331ad500ce01d8553000e0004864852706061a6c34c84d321a600cc032d01d243900ce00090d309a600ec2a980072192487400090d3000a001c86480330b5e378a019c0010f8a151c0008527005a116c869803b000a001c864806900b616bc6e48d9f1b1642c4019405b836207046bf403f8be641fc816860e807700b4000803f070a001c6f0805b1b8e0f9c3e2873f0a4e432418180690d361a6424284891b3a00ec6c4901d0a9e37c46fa845307a610ec65d90a51fbe434a01fc02d00b6001400087c5000e1cfc86480690e8e134c01f85af1b9100fe084840f04a2)) (q (ReplayFast.packedGroup 6 0x1c418491a7012e0174994845f00ae08e443740c7a6520276182830307ce10da02ec2e1092a441408c805c812f00144938057047221ca038c251007d01b6493932925a50176036824300ba01c402b824300320b44080826b24c200046bd823910ad01c60198005061224ac24a84af234e3a64994860300e10176121800509ea13cc27580210032009c02e893505a2040434b808920ba09ac867816b032207aa02ec057048613cc275802100320b44080926104d600048678d7b0112017445b408985e2497a036c00500d900ce0028305218600cc036c8d700ae08e442e4033860a430c02c82c7000a13ac00c8303061201b424a8033126a015c873888112f60a6472d87530eaa3ddc3c092491f3a180c469810121f205fc42888ad096201cc4aa406d858e001418183091256015c873920712e2396c3a98f771f3a00fa019c00500da00cc14a82991182015c42c4033895e125416e82c7060a0c1c18183091cb6447c3a887550b1a3dcc40687812022132c31e83e708a6116423c811307961334019406d895e12541638005060a01b492486030112396c3a88f73101a404431e84590d12044c26685771065022624a82c700da1a942c692490c0612bc16e8005060e0c0c14c808900ae43e40b58833111246542cb87af1242132c1f392f2811312bc2758019020243e40bf881f115a465443387af00e70fd4265406d860a430c02c80050ffe202440587810dce01b40398299011224d402b888081130b742579195006e132a039c80d1ee60c14861805911da12bc808863d1056116408984cc80db396c17b82e311d901ae31391c480d3243425288f707ea01ac09f806880d72434250890108f20c14184891500d6117c483805908aa114c417891f022618f4825406b800a23c425084a7094a23dc486891b11fa12b448a8577072a240440d848f098e1ec43be87231eee01ac03683af201901b6002830505f20c0c78b83b1083e3c1429785930b1e1004802406b891e243400288f1094e246c47e84ad098e1ec43be87af0aee129447b83950d221284480881b060a0be418186090c1a181445e806b1e2e0ec4782852f0872155a035c48f08fe11e427d8021004e105420e874b01f63552034c91506061284480806b000a23c4182857700d202141c7406b9a2a347420c813d1a1901a625288f711fa0e5448684ad07ea129c48d869109422404247806901c21bd437b86f90e961df43d983b30822131a034c8fd018220ba01ec307060643ca01cc39507d61e22018c9550f52226a003c6390d190016044800500d20d44003803d00720c0c2ed8f130a6a00140348351000e00f401c8303060a0d1c0188ee70042006404b9019035604cc09a8ecb1d1239cc0399096807b00140348357000e022401883470042006418180970356027403585e50bbe3c7c7908535026601b409a8e8b1cee038c84b8ecf038e3a940fa850d04ae00f40b3803f0e3e119437e406980620d1c0108019012e0c0c00383051dca06ac1818007060a031c7838069011200c42f285df1e123c2c280852b0ab21f2406781350e363b2473881c71cae3a7a067c303000e0c140638f070a6200c4099806d1d0e425c09a8e70818f01a404ec5e7011101a61818007060a0d1c0188089000a00e477280210032176c7858097203206ac09981351d923a1c73880732589001e0028031068e008400c834b06ba001c0348096800f02240028363069600c41a3830500420064099806d012e027409a85e703563a4c73e80071d5a071c76b90970a6e177c79e409d800a02242f3806a811300c41a380210032025c002806d011206ac0028031060a0c0c04e8f0d06c604cc09a8f411d2a39fc0e681cb1d4e3b4412b9023202902760d5830506060d2c1ab8f23026604d40e58e8d1cf244f47684089860a0c0c7764073800a10d41818309256e0222036c005086a00c41818309011204d495b406b860601ac1a583571dd501ae18283031de60d8c7724039860a0c0c01c8f0706d23c0a01cc35706a23c42002c031060a0c0c06f81ab0072001404e81cb00da3b347a58f0f013a176c2f080731e320f4c2c0806a80db00e41a4800500da3d1c181809d060a0372036c039000a00c406f8303013a072c1a48edb00da073406881ab25b21c6406786ff02663a5a036cee906923bda002c0c701be00c400281cd1d8200e4078806d018e037c00280e503560c0c78e8f5d25b21c640678fad0bba3d7a078c0c70062037c00281cb1dc1031e2f3800581ca00e406f81ab00620c0c07880f31e2e39947aa850b023e177c7ab85350b020f6c109909500d6031c3ee8edf061e1c6c0e38efb000a3afa08fcf5901e703c4072803906060d3472e8f1901e60c0c01c834d01be00c40788e5d01ca3c6408f8ea31dd21c7472b81351ce9047e29781ab038e3b34818872701e71f7c84a8f1b0bbe3c72078c02700420322063cf550b0206ac03585c31dbe1f740e387d5018e42ba035c53500d503962f185e51eb20c0c01c834d1e3900e618283031e0a00c406f80e51daa072c799835f1e52071c755851300823bc40d58019004e03cc01c814d000a393c0f680f081e70c1401883031e0a037c0728ed51de2071c75581cb1e661c7c7d4871d0fae0d7c794851300823ce42ef85e5026604d479b8f351d2239ec0fa90af04ae038c18680f281cb) (ReplayFast.packedGroup 6 0x38fa0dbc005240906d600290848367001490841b1800a26220d5c00517cd069e0028e528337001484f4199800a44c20c6c00522e105e60029058827f00148cf4107800a46aa079c005223903460029116813b00142d34071800a4452034c005020d019600281e280bf001480e4041800a3fd201fc0051fd900f600284fc80570014015403b897e196c35f40378a0e3f5472b4035892a12bc01b403387fe126483b40318dce00be14a8e5a80430fc4267401985760ac41354005805e00640108033000a24ba013c73d1ee239aa010c03d00be00fc2608041004e00840648033005e0c1c184803502f219e401d80311cc500fe01e805f006600bc0348065027e0c14181838b007e404440b87150082016c424404180d208e4435403f860a18f40998458807b00bc0348065027e0c141f383f9007e132c3d78f73101a0104036803c808301a4017803d099a010471a895a808301a40178065261e00cc171843f2222258201fc02f06060c24873885e807b2124019c033005e00fc079885f25f20fe401e403f806600fc3d7802f027e02742654033807e1ebc002802f00d204fc07989250922132c03883e70066010401e8930807f0c14034802f00ca2034987863d1ee60634266811308b200fc26080d100b625920c7c62121f106360028833007e2134034802f00ca2034987863d0aee1b3c345406580ca268c01f899c80cb01a4428802f00ca25ec2488e3512d10196032899c80d300bc41784b1122a0064079891f12021244034818f0dd206320c7c3e707ea00f447b418d905e016c47e417d8c7a3e0a0a6c6cf0d6101b67b9880d099a01b4808403180620c1479883db1ea100d60188034818f124c9684097895e01ca033c4952659017e18283030af602541c6405d85d616f406187fa806f1b843524035806a017c6ec83db1a6d00d601883051b96019c6e14031805e0c0c18490e7006e00c401a85b910be0632020c04112720fcc491404187d20fb44904037806a00ea018c019123e006401b80410062176c8f64037800a24d2018c019006a255401883e912d100c602e8019006a255424980410b72132c3d787b10f061df44b4839507c200c42f8858d01aa4462018c5b9003200d44aa803712d20e5402e849309961ebc3c183e100821ec47bb85d50062078494682d50472080c0e6888080bb006404b4031806243ec4d1404180ba00d41f380190b72252c48a8041133901762ec85df00ba43ec034c03f1235017600c8069018e01744d140c7806a01a40be83e70b724c22034c5d90bbe43ea020c493261100de00c84f509e6174a01ac037073e006427a84f3060a0c1c181818f094a01a497983cd0bae3c547988f4d029a14bc2828041034e45440d590a3006a38e40e385d31dba082c99b4069818e00dc2ef85d921f600642dc80690332226c11b891e833312540c6c7e505c60bb44174069913208dc48d40418a0a01040dd90a2806f0c1c18183e725e616bc2c683e7007a00640c68069006e20447bb84950d4a0b341f8888c806f16e486b8036831b0fc44b4417b895a131a0a6c30506063c54798834d1e9904fe25780978962214202cc001057e0acc10140578746427200cc0570032016404b8057031a0b8400c86cd004e008406484ab00b203cc002803f027e05344b2897700d24734248845f02f5053616c86b1029904fe09f93291262248c16c86b107e203041fd8e5e831f0c1c18185dd0baa4bca0c6c019031a0014419418d860a0c0c01f857707120fe41c7814d1099062e26380dd8efe1eca00cc18b0d9643ec2d682d90d62129c00c8027016e050408080dc8317062c24a89968317015c4b08e35109103ee17980fa83130eec17b41818dca1ecc2634057804e0084064805710c208bc45085cd10c23e6411a888480af015c48a417f8b5643ea02bc057000a23c20bec4950926253a0bdcfb7098d05e62528f8482eb000486740f3820603ca0b3c5ad216905962d590b4829f0b5c2d686ac827b0b5c72040dda1fa4b0408180dc805f00bc4c3403d894600f2017c13d060a0c0c002892b0aee0e3c017814d8032009c25382d9216a16b405b92a0827f15dc897413d930e243402e898c818f0c1c18185af018d04c608188ac823f090c07140fb8b9a0892079c30306124ada078c2d9028103960bf827081c71884169826e81bf090c17891b681bb0c0c184849f0855034634a84a71f09032e0b5827080d30fc44b2403f800a01744788069060a0c0c1848577071e00fc09a842a807f001402e88f1019600fc128869d09d613dc31c918e819701744868495000a23c401f830506060c2487389011f3a20243c085770d9a0e2448f83e7260501b60899288807f001402e88f100ba0c141818577071e0e2401f808507ce125401f8069117a23f406584ad05a2050426580a70f6620bc06086f901c1017602e806c818f129405a83d080db01b400288c100ae08e442c406d818e00141818309125600cc873849500da2494067c7b11eee3e72063c2c700ba031c067849500660c0c184805721ce08e4439886f09563e747d08070819f001449588cb00ae21dc14d91271085031e02e830306121d4c7bb80c71196439c7ce8970818f1d543c087531eee01740198309092a4924301904900e212ac4b68f9d118901c626480c709950176002805d1066015c982405d8066))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12642084469896e21021e1c69105f60c0417f84990c1a0f0a1eec3dd02ca26121eec3dd02ca244a1eec4ab07ba0b6417d830102fe479c367860312e612443fb84c887bb05641ee846785c6211c888895e87bb0b641ee82e1222209cc4b343dd8312213a0c0c2fd05fe06041ee443b895610ea22dc30105fe04e484e42a586020bfc264845b0f5e0a94151874a88c306244cd445d91b205fc475445b86020bfc01482a705524272228c3f11071062e17d82ff09260fd40c5444d87e2258a223c231115510fe2e6928e839b0b6425381cd01e20154840832d0a3e0db221ec045119110ee18082ff213910e6053818b83160eca1eac8fb042f0c0417e82ff07aa030425d82a9042d10de17283d4886701a40158325085510c61e68429887e465a1f7c3ef0829109e4af83ef083b211c20a895e883708dc411441990960f544b14417909e259c20ac2e107a9104617d83011f3a183480743d581820f52207c2df05c2209a200c4bd0e950fb6301841e87c708c441343e1848643621eac2fd05fe12ec1ea43db8b1a0db21eacfbf23990f4e17e82ff07d60f7a1e6c13906020bfc23b8717028d0f2e7b991cd12c50f1e1639126878b1c5c8e64217842e1dd21e1c74f0eed0f060b7857103b107ee301932c821f472c08782d124d607ec13543bb83c20abc12482031f1a013c015422185de064411082bb010d01761d0847100b90ebe0f08107131e2c8a1d6c6cb21f50eae24d809687530bfc180873886830bbc1a04333863a127408190e70666404c2038405013a02bc049856507250e9e2bb83f907250d3e1ca81490e1e1c4c3be86f90dca0ecc070834f07bd0e8e5fa8ccf0c1a33821d0c2eb07e216f43f243678926025a0b4c25d204205a200bc01706cd0c0e00b83028127005c04941f5802e07d2114c0170451000e00b80028393005c0e441c5802e07120e1c0170385070600b81c080f3005c03c41bb802e06ea0d8c017036106ae00b81aa8337005c0cd4179802e05e209fc017027d041e00b810681e7005c07940d1802e034204ec017013901c600b807080d3005c0344041802e010201fc017007d00f600b803c8057005c015439d872a0afa199c333090e18521c6c49500410e2e24a8dfd1f390e1e7b9880d23fa3d8c8cb438582de46b21c1ca93135a01bc541438189461aca1bfc5ef0b0e17c2024c1d7009207420dec24921b900de0de803686fb195c125828c86df126c1ca847686db0b6498543678d9a48ec32e85c50b9207143434333893a0cca0f1c69903c507ae25281ea855b1b2c156430f893e0c3a15ec2f30579008e00a8022805b0b4c016436589464aca0a5c4bd029506ce15b81b2813f0f0404f435f8b46478a1adc2d12425070617781c086af0ad498342bf896648da0d9c2bf03650cfe12586008633187c917414d829a0c6218dc6c922c50c6624992ff02ae2ac40adc61f247105360ab849102b60b640a68ac084e70b640c4c6cb0d61056e0ad8131152a08dc532415b82ae056630f82d902063fc48de842f1d7203c20abc49509222b0c5598103152e22b4986415583c24a92014c189099100961fa806e802f0c640148017004a08c411c8855063622c2023c695253900960128318802f0c6400b802500530b54980402586be245c0ac81550b1a16bc479849b05aa0804053802506b6201a012c15b02aa1a9434f82cb0c0609cc45c4017802e0c6200fc2f30581005e11c815702aa0b5400b82c705860d8443d88d12466011a00bc15902aa0b5410080b52602163411c8361067e007c88d82ef004a00a41ab831b10f6216c43a801686af011c1ab402990fe0c6c4cc402582ae449c1a9875312a2267c7bb849b2555007e40e92810af2211200bc017003e00a401292ab092a126c4a1435386a6449a1b1c23f10250cfe0ab8159067d0d8616b8e1e86bf0c6416b85ad26010cd636585ad21f50c6619a885304720c621adc77f076e23e21abc8e5052a23321aac45f22090cfe179833e86a71d447b9880d06910d4614a834d858e3e24351434b892a49221a4d0750d4e435a19fc5cd04410ce624a84c8866f12bc35c417b87e205ea19ac31b066a08dc44a433586362442078c4a701e10cce1fc91d0808f056c0aa826b0212011a18dc57925010c6611a888283ab02540ea40c981920a8218bc12908650c3e30f8f78861312fc94b4307896212f425d8cc0860b0a5414142ad8b360ab4362847909063e9c158858a855b0ab415b8fa708fa162a181c1ab0db90be633481f6857b173436342b98c5a0dfa159c1911fb90a867068e0b1c26036c721429f844a066410f429d9eea051a149c06b0e8e3a0a148c1c724ad0a2625983ef06620f8a143c4a701ea050213fc46307ee11ba13dc6590ba24cc213cc39507d61be43bf86e501c20ecc1ef808506160cbc1c7427787421d2a11dc05b04673edc0104039827200e20f9c4ab03e5008e011801d000908a6334866500790856258922c842316d48eb420f895e12443708f9c8413117c1ff84c703ff1e3421141f7897e1afa049c093011a00aa0fac5870a9200f20f9c491099107ae19080b30799078e15e869505660004135863883a712c497384c6839b01441e4832d0a461aca04fc589013e0e72002c00511c1072600292f6838b00145fb41c3800a4aa20e0c005237101e60028078837700148dd41b9800a) (ReplayFast.packedGroup 6 0x3c405383b112920c74213892c87870ecc25786931302244c4238181098610721d9c99512260ecc4a483f508390ece16c846087630bec17f849307ea0ecc199c0dd09950106020849500120f0c1e5813907c60f541fb833307610f8e2588691092a04e41d4870f05fe0c043a587af07a50f2e1e18495109e20b442383cb2492180c82484810d9a43b41f143cb90121e041c6883887870f0c2588691092a04e41d4870f05fe0c043a587af07960f4e2588495079b0b848f443c3909e20b41e283c3108d0f264c0845f12e50cce15388ee85f30fd42bb85b6854f0fe4199418186020bfc09c8749079901060208009054e0f2423182f90272211c4188103105a060430191bd0aee20d41fa85b685f312bc24a869106020bfc39c8811079a0be441643cd85da10c21e4c041095e1254348830105fe20fc09c82ed0e961ce43d788110e1e132c35c83c920e90a9e1e2813905f20a9a1e2c83f08be20f2153c90508be23fa020c4af092a1a44004830105fe0a9c1e288ff105a119409c82ed079a23bc3a587390082044c3d7870f02020d0c09b84cb042a41d404983b1113e02e47d943c585f204e441e84651062211c2bb84510b6d0be616382e3095e1254348830109ba135c26f82ff0e961ce43d787ff102208c41d5838d0d4a1ae411b85c30fa642ba153d22f0c0612bc24a869106020bfc0c0882d02721d2c3d783ca830312bc24a869106020bfc92487ff030208dc3a581310272208a0c0c4af092a1a4418082ff0ffe20243a5878102720eac41a4041895e1254348830105fe1d2c39c87ff10223e7445d88bf119e492498786030c7a4902004c0090082060415382f887630fd447a42a787a61254257869305f60c0417f83b1213a132415382a30f624bd47bb863d0d46180c1e2922f046208dc4238827104649040aa8daf0fa21a221e9c693107e12541d843c987ae256202ac0551ffe3d941b642f985f201040c083c5905a0bb41f242f983020104349800905c60f141e983c902060be441e43d3907e25ac1d88493128204c411b889087930b8c20c83c9061e119a1e4c693107a0ec421d88ad046e223a1e2c4af0d26124422d883f1096062c4234181808200244be8181130a062e36780f30cbe48320c0c98b121621044ae82e3097a04e43498301004e22ac0c08945078a0dba0c0c15508ed03161e4836c80830024062818b0082262c4be8991121612fc19a86cb21da224c11588aa808303140c583d3132a266c16c84bf008225cc248884709621184365894921f6166c2d282290d7e257c2dc818085f344444ab40418d9643ec87e859b0082172417c43e5a22223ea15cc4a705710f4e00480c51301062e4c2818b108d0f2e1c688fa867319b415e417f8ffe0f4c3a540c5801205fc19c83cb1232242c48284950d220c0417e82ff097e1b34876803b11f6227c2dc882d095a031409c90ef07c90f2e1e5898307bb12fc4c582fd05fe1b34876803b12c622d420785b9109612b406283e51ef605221e9c4bb12b906061f4818087970f4c0c583cb107d0f4e4be84bf0d9a43b422343cb83160f0e118865b097e0af44134339801205fc19c89a087630c0417f81390962427219cc9910316213a0bfc6cf067243ec0bf85ab12a505fe19c83b102fe25021d8c2d922c643f487d83b1031207321d8c6110a3a0bec17e803b03ea3c1219cc39f05f60c0417f90b502b648e407986cf0b1a073421d86030786107c3c8877f07620ce44be82a513210f0e4b582a512f10ce61f383f307d22564152910f12650a962e4803a831712c423f411b85fa0bfc006c4ad07bd00261ee8009001a046c21d815b1309046e4a2811b0f06257425983d30182210208dc4a705f60bfc3bd878b023611b41dc858d21f61b3c4c2411b85f60c040758103084225ba006c3dd001a20d447a811b082a24da08dc3f1126d00361ee84ab00120fd4249800d0206073417d830105fe131c6d88daf2115003624982fb05fe10e4078400987960f0c255843d0d22002447a83f506020bfc263882d0f5e04e43a540098956138400680090602137426b84df05fa0bfc1638411046e0ce415287af0f621e0c3c98f770892112c352823104fa046c38187050e121f543ef87f50b32192c1fa818b261203541ef85c2878711341e5843d128a11a4022884108da04e425b84a1078511a634882fb06020bfc4208139096e1dd43bf8469076511b605380ab02820b54449446987d62572226c3cb0202040c226896f08da2322226c10302021134075843d095611fc41e84ab05f60c0421087230f620fd4262444d927a11b446143cb85f60c044a6898b07ea12ac24983cb01d6040c75989748797262c24984ab07ea0bec17f844d098e1ec43be83b30156225c16a8141094225d41e5884a889b262c24984ab07ea0bec17f8438887b125424d8944887710ec4b78497128910ee248849312791046348845a878725bc1e188c887bb0f7421e84ab082211fc208843d1232106e170841992c60fc420c4411882204c420d882c882310ec41e843d0876212c24a882d082220a48fc841a887710f423489750797124409c84ab08760aa422683cb0f5d113622684c68877124421d4469827212ac234447f827211a617f83010d22125439c87b1067110f64c58469108204e423f896f078610f223fc131121611de11b889288db)) (q (ReplayFast.packedGroup 6 0xbfe01880c722f61b3c16b818902aa0f2417f40c7850e031c1ee831f092608dc596431f86421ad418f87af046e0e9a1eec287018e00c40b3832107ba1ad418f87af1ee60f8a1eec4931945031e14383dd064208dc59689cb0862031a1f4c19b26610f760188335194e124c65e8e35148d0f261f48bb2850f00c4143816518e50a1e0188c51050e2c541e48c7706ce1ebc7b9840f14210f2605583f509261b2c87d8a110b1a12c426587b10efa446462e428782ce31ca0ccc0b1005503f620380fc80630a1c63a8237169a08c45da823915960f2466f803118624a445224031850e31d41e48cdf19b208e45658231176a08dc5a68155148a32940cc836717e61ee4161803087930a1c63a8237169a08c45da82391596336c1e2d19d0b9a0bcc2bc86cd239e1b043298178877f08dc5a543ab8326022c94c43018af24a1a17fcc7704622eda143c2ff04160a1c1df8c7112062c545088c5d07564c941f8830118ed0efe11b89cb16922ce424a8e34875731c45088495083231ca143c2ff02aa10041638239050e2b1c5208ca105c201145f88cb9097603048e687131ee61b943a8927f0b724a3c89a8c2c850f100411c82d505fe07840aa8495050e0efc99283ab0642132c3d787b11ee620341e48f77078a16e41a592ab261e180c2c683dd0c7a49042bc83fb0bd50eae1df82c713622b3455683ab0f5e1ee44c986e705de0bdc8a48a88850f12540f0869705e603ec16080b9050e1b3419092d11485100617f815518e22844628849509620fd42658c730f5e10647b9841085ff0bfc21c840104622ec44f184951c6a2e7a200cc711702284410a870f1ee63ddc3d78c71142212c424a84012586132a21ccae704622c5221bc2151ee61ebc258849300e510c64e580c11671109e366918e884b05e48da44218e620ee220ec00f0771106e2e682f303c2499c3fe44198b9a48ec6018c5d082f00847db924c880347e40988400882b12542658fa10f51104663b840f80b63172200cbd51f3a319a1f7c70d1f390fa602e8cba87cb12c43748214874f3dcc1d343e394860b841eeca43239a32ea1d3c3a713950f5e2e187df07750f267b9880d078a1ae486b84b9145d0f1652391cd19790eb630787eb07590f0e34c8fe0869f03041f5834e877f0b8c1708a46877b1e8c1d6400b8fae0eea001c00300150eee00187788773000c27143b18006426a1d6c0030f41003e001800e8753000c36a43a7969e016c59c41fda0ea07f4070431f80420c7a1c8c0b5237d0dd62bc8fde867f4a8c3c3873c86430fc41fa8c92863f132c2578cbc80bb0fc402e421384260382180c003059a0bb424a84cb0fca1ebc3d88f73101a3ddc02d9197265a1a942f985330a1216443de42ff846e4b7217ec17907750bee083822485270fa42de9308850f078417985cd22f23e4493385fd0a9e05e47c640878486021a07ec0fd0c29066616a816b235a07840bb8f87020209c413582b5048a091c28e92090332069a10bc2b7072107d6365813c8303102401e417f8d0a15b419f803c827f46448c1862101a2197c343406b80d63a0c31385270d0e463c346819b052615e42e2835f2191046e32f8655007903163018f7c8013171415640038006261400180c512de00244c584990d22210409c830105fe046c464817f1f39046e0018044801305940018841027203144b782fb06020bf417f89450876073409f897d096e00244c886c921fa43ec08d86110c3a3dcc3a58da903ea18ec72588de8013000c0628009027e25f442084b708761a4c0c0413f8d9e031421d8003128a21044b7811b027e264415280f2827f04e418082ff0d26100208dd0fb0b1a43f430182fb06020bfc3bd878b0772109405380eb01e103160018841000603144ae40918122494c045802a818b000c0ad898b018a000c48583ef054e24a2062c139128a10f41f5821680ff3fbc2274041863a0e9a001c00900820ec4001807f095e1a4c08d83c9027e124422f8287018a0f12143c3f502ca250209fc4af0d2625ac09f84c303020f1209fc8ff107a105409f411b80120ec408d8491098623fc41e841512ad031609c80c48237046c48988471c6a257a08dc3b1000601040c5807f92ea12444b184af0d260fc403f83a90f0a046c060884a80ff04e44254003800624744b383f1082d000e004804107620f0c1ee82fb000601fc1e486c921fa43ec1e2851d0c2204e425881f50c7604fc14384c307d236fc793845d07520f5c1729268850f0a1c21b88da850f04e42488216827f256422f895680ff0b6425384bf075a01fc19d86cb0b36034487e803f0812401c22b809f079501fe1d684bf0d96166c2d290fd045207dc2a481f51f8e17dc03f40c589960ea43d8405585b203c414380ff0055000e16c81cd00aa0c841ba800321f61b241e484bf067a03141cd83bf050e00aa062c4a70d2a0f3c246840b0165000e02a81cd077a000c36486a9079212fc19d813e800707342d083bd00aa0c7c25390fd0006031425f833b200e00f2062c05506ee1a2c1e4405585b2015419380c501e10f7616c8189039a0bec17e86cb1e190f5609380b3079704bc07840b3815e02cc01543c3934225d422f899513060f7448c43b180820ec40ad89190836212a1d9c0dd0f490ec602083b30762246417184188763002402083c3076612bc08191a31226) (ReplayFast.packedGroup 6 0x27a402e8a34852747841a1822707660b8c25787af0f6220347bb930f0d7218f42dc82930696180c74c86890ac60d5a149c239136d089e0f0822681b347e418787b11eee0be406c8293066708c44f440d98686078406c82279f0e089c0bb849685f30d0c08080f1015a02c401582f9044e0362187c367144d089e0b5808b044d036611c89b48017002c06c849509260ccc098810319620c3c6574333892212542238cd518de08c41088bae81b3002c16a80d92346128409881030616050405383a109620ebc62c844d18ca0ccc3d243af896238d464c8bed07ea0b0c96884cb046202e43dc8ba704721b9c0f08abb224e087414a8c248743117451540d9801603641d0910314322f7463783af171248b43878f771f3a059c64143af82aa28648818c5907ea132c3d78f730f060cbe63280c1072a49341ef8c0b065e430a1d0c00b01b20e841d783e304622d9a1f1c231175e059c1f18bc2875f05541d743e387a63e721d7c3a11c6a002c06c8bed1c6a12c41d743d38ffe20247b9878107a50ebe65b8c9907ea059c26580cf198d0e8600580d9147e27ec51b80210f623ddc7ce842481b303646404329a49a319206cca511c6a3312005c2d500160364238848f09260ca40988103021a0504056827d144e12bc21d8c950182016c40a87130c7a1b94241432981b21244005820f02aa10e2107c4930922326a06cc00b041e0b5406c91a3094204c4081830b0282029c1d0823b075e078411d84af08764c2496884cb0b7202e43dc82250dce0bbc19443b386ce008451043a194660ecc51340d98016083c21a80d9074208ec0aa83af84622e8a1d0c15505f30be411889de81b3036411d84a30f5e1ec43dc8f73101a3ddc373821520ea435c05e80030652330c2078ba286532fa40178c2081b3036451980210f721b9c17c8a4f081e27dc501802f858600ba17cc3a113cd036606c87b11eee0a4e21e8a3a81b30e34251400b85aa002c2508131020604341878141014e02b413e80d9092a124c5148c9707e2030493281fc84fb049c1d740d98016468c098810d245e148c194860302060c3c10784350526106426882c304fa11dc92480d923921ffa149c293098a28d417c8a20852715dc1f18411146a0a4c4f443e38b6e08c41fa89dc8017002c24a849107c605540b38cb500ba2eb21f1c1671939002e10783e3001622b409a8155016a08ec06684310462059c5d24431847608c45af84311739002e267800b09a308ec21a8be107ea11dc0b38bea801707b421a82c3001609f60b382e303c208ec64b80970f5e1ee44c98f73101a1b9c17784cd232e0bdc13e8c22899f10d420c400b88ee0fd40054419847608c45c883f502ce11dc5d243e387c622b409a8155019a133c20c89f30742275220cc0b508621062267c9e100ba28b220cc41900ba059451a4431895e3e744048781262d0f8e10783e3098a27cc5168a2107ea025c3d887b91eee1b9c7ce8430898b0b541f880210f621ee47bb86e708624aac2db858d0af2493a107c20f142a131409884c309263152262c2d5098a125424892fb18da02d42da8f8d18b601745bf44c5841e2854261c23b18c112ee0a08199815a066225cc9d900ba2832207c2d503c20bbc1e185ad06c20db4292863687bb16b47c6420f87ba083c0988103245e0c3c301844d25b612bc11d84cb17a6103c631420f897612e41ee84bb04762f4c62d84bb0476083c0b38c6289771254248816718d912e61ee823b09722f4c11d84af0976316a25ecf9d18c512ee0aa816516fa318c1f7922c89730f7411d8bd307ba08ec17684af089a316c26587e508ca1ebc3d885b918823dcc4068f77042a41d48fe91971f3a2df405c81130c7a318c0f08711221212e409d80ad016200ac20580e9056a3ed225cc0a500a90f764f783dd0262040c9178a0b061e180c2498097142e103e3d882cb1dfd0f76507849107ba28341d0802113b21ec47bb82111f3a285a1eec3dd081d111e248844689470d9c64a4497815a00aa242c495092632c2241c3df08ff0cbc22c400b81b241d440a870f0e2a3ddc40b834b25563e7486b85f30c161604857893b0a66002a23bc4b12612132c96887af0f621ee405e8f770dce000e40691971ee613341a592ab078e17cc2849149000511b662b8c4f1f3a2f42234c385020d119e0b5836088c316b41b6445d946e0ece1d9802088b71ec47bb92ab069608c42c6860309da1efc4ea445197260174648444f83c20802226c3f107ea3132225c4910926288a223c493193d10f61638f9d0d4627dc301823922ea26d221dc3f107ea325221ccbab00ba32ca218c43105fe27e2218c2e30fca16e416182f704720a54218928f02ce2812218c2ff136d0f8e1f1840f04621062212c16714a510660b389e88823059c514440f82ce285a1f1c4ed07c627bc11889d487c70f8c50c8401846227aa1f1c3dd046227741fa85790b6d0f7624a8a0f14163e747d080968793078425f82f30b9a0af4332866908490efe2e6832a875f048c01543a780ca0b02190c2d524290c7e06682a0834f06ac8bc40c7820e069a018c0c718e200c41188bb1008a335c17f823716910bfe36782d70b5a053c9368611075d0ab62e682ad21da11e48bc86590ca60fa406886aa850f49b40cd40dd8926119418684c701ba0ed2063c2ff018e0a1c0188165077d))) (q (q (ReplayFast.packedGroup 6 0xf7616b83dc85ff478417f42ad8d920ab222ec00300610a9636682a488b7078410e42b385de0aca03bc077205508262488208853b0b8414e445185ae16b4359443d85be0b8c17089ea88770b4c03886ae83cb198c0f24425941631640138c4c883b0c4c188841c88332ddc06f8b64882330243d48afc881f12b42588a0c881310543d4859708e611aa127c22d1631092e169862b0d59060e8c886250079014e0c18053009e03c20dfc1e1049506be127910a835b06b476381af1c4506b60df81ac834343340d043a7a5620e9a1f0c199027643721e7c7472336080a007c0bd0176003a1e5cfa70d5a127c889424b833a092c16042fd833e0f2a125c24b033e0bf2074c2bb01d201921e5c66f051d0f2602e8a52835306a422a41bd867a020a095c199027604ac0de43778d160ddc34643a1824e04da1bdc79520661162003cebb000d036e1bd8e1701b6391a1bdc0d701aa38421bbc525023506b60d68e1c840f046c3454201840e1484100435f891217fc16040a5805606640524347892a124c5cc41e582364ac40f243398ae24a6a196c57925350ade1f883f71881030e06182b71419030e06080c313b10c8e25f90ec863f150c22c42f9897e1b243614229897e0ce20fbc403097e196c18486cd045207da15bc0bf16f908ce22b822988a6049c7dd421b87ea32ba0f8c3f507c9039e2bc84ec803f1a5c0f0801e80f70b54015819900f5034e16a819900ca01ee07f81408033434c100400380060b5400c807b09420434184810304fa02b40a040c989624b3a03dc0030032196c25f82d5019201ec0938123025e0664456814107f611ec09984531f760cac18f407b8032000c32d845901a601d409b80030032196c22c80d300f601d406480e7037304ec15040e78cb60cbc1fd80b50d9a0be2064c0190006196c25f82d50e22034c0918199025e22b40a0813308f6114c07381b906ee1a2429180c9065906e600180190cb61c44069812303320b540978141097e11ec22980e708fa04cc1c98f9b0ae606e4064c013019106e609184bf04fa0194052916d019a1b1c0dc922b0401039e1bd922881a7196c25f869705aa0cbc22b9109074210242058199028203fc0158065014a45b406686c70582086c18b80e68033000c19a8018812f049c09181990795006600184bf05aa0064250810d0262468c081922f061e0c8c0a080ad04fa41b4734903f067a0e8200cc00305aa025c1e48019193a0334069843d1ed210ec26540d38c6a327425f8a1518c20f8c22680d3018239847e185df0f3d006600183e105aa0f2404b8c9d0032034e50a8c610466106204bc40f000602d44568155020204d4173809701a607c41a38451259507c615084bf07f2177c7e1868081a702d498a80b501a607c42d78155097e177c1c891d906be0adc11c86c7045205bc53b40d38c6a4b2c1f183f91df1025e00182e7115a03fc05a80f5012e04d4080812f0b5e129420784bf0f3e104406983e707ee0f3c340848722a5034e212879f02aa02d406983f90d02114623282311755109631a92cb18c20f8c1fc83f11ea5104672680db1c45103e00182d5079210442128c9d081e10f63d78f73087a08c44f3443d842a10c671a8ba2884b327420787af1ee6285410a8b84883308545be924d16d1104605a88ad05ce04d4707440182d63dba00cc10123f2327416a840102d645d400c826b20aa1474101440f88de132401083f509622882200c239046213b471a8a7087c72f6463f860d18d50ece861906f062d0ebe17187af248a1ee2187c30f23450e8616a8101068612ea197c47b1f5d0c3e7ad922e85f344243438fff0b5e0f4204bc09700550b9e0aa80cc80d30e6c0344293a4561cfc1c7422f847208bc5c4426380f61162113c00104c506c61fb83f5190d05de1f883f51931034e71c8e6301a6394204bc0651ff9002e25e8c5a8007002c8fc8003012e12542498447057232c204bc00b23f2000c04b84b102ee31641fa84cb0f5e3dcc3c1832f000632040bbc00b0006025c0bb8e3504622e9a0bbc00b0686089c00180971c6a08e455d40979432100450c8343044e01b611c89b88007002c1a1810123f20b54001848f092a124c0a080ad016200ac0368177012e4bea0bbc10108060ae47228711192e18f49394097801647e400184930922114400591f900060d0c113823925fd01b6249849508960ae4514400380160d0c08091f90006100c250810d23963914056809304fa04da001c00b23f2000c036823b012e06c47b9821516f9025e0058097000601b411d834323f2089c0bb81b18f5e0d9c6264177836203667b9880d23fa465c089863d0526116204bc00b0006130c036d1f91416025c3d787b1101a1df47bb8a15097247e45058a0f141a12bc0d889fd05ce1adc31e81e123c2285c8c8834302ee01b43fe858d02f240342b1926280db029c05687a500560c343888a088007002c8fc843501b2000c20c823b0686089c036836704722aa2036c1b1095e1ebc7b9880d00d90a4e3ae83488007000c06c823b001647e425187af1ee608545d1400381b208ec00591f90526128c11d84350f5e1ec43dc8f73101a3ddc373907521ae02f40018cc28527036411d800b23f20a4c3d784a285270d0c34a8d7b044e20347b984af00db0d243ae806c81b3002c8fc825101b2478414983b308b6) (ReplayFast.packedGroup 6 0x26c1cb42b998160efc601417d822605f2136c23b1601099e08c83f700dd093e25689c683af06542b581d6843f02741cc41c18ca207020ddc2bb056209b4905405f88e60b440fc821f044a171c02f862f037506a60d4910a83f30aec27581b283a749540ec408f8326023c04141a584ce10ca0b5ccd51f8230a20aec57d03b1046e3d482cd0b2e046a0a2c3990079045e08b803082371ffc403811d0e6a08f40ae81f8822f0514025811b022e10dc0b541178462045c212411b82360692052c79501490696127804a82d7000c5364145806211744a384a505a20d0c0808141015e02cc13e81370116296208dc2310095009e62d802718dd045e36681d281bf0f2451a40d185a218841c085b10b42046c8c8803d07aa0c7c3444089892a124451e404b804a2d7401289d50112012c0b38b65092a0342044c02501122d72068ce3516bd022601284d6809700945b1402d88ca137a012c02d01a20ae404480df00960b3c08080251efa180c1e9834a804b125422e8101115a009471a8b6e804b3f0408c80251735012e044802d01a20ae406f843d058e0b3c24a882513d612bc08b89e102123a0c31392ad262648f40b591990576091c4eb92c9223e0d34025926f0b1a160428487510b72162c406803d261e14a432083ac822f0b1c22e845f006a13b42c691810641037e16789d92206037c5bf86272332489c99140df97120bb409c889d092a1a4422e800308be07cc1ff932325ea3d0c882912b0f624274121863f0c8a160c08b811501761c8c08088ad1d322dec30180cb883a107a044c02d01a20ae404480df092a01ac0d280a908ba0b8424a845f03e644143d881191eee0d2c11c81010c06032c53540df8112125422e80df00d605145bf408993b20b1c03586cd03a627844f181f30f621ee47bb86e706960c0c301858d0f7e02244eb92c91cb5051622f89d90962030c0a28b7c81bf044c08c80df16d10ae601680d1057229b420c84d5092a38d45d344199712125411d8b7c87e7125411d84b1082a0bb409c869108be0ffc01a92f5225642742ca85910c7e191405d8420857301ac15c41a58d9a090c32e82f103490ae653682b9092a1b340e9803107e6117c2318b8f07a6120c8c743f385c24414089811901be13fa15cc2b900d62dfa15ccadf092a1b340e9803103e61ebc3d88f731eee0b440808e4b265a03145b441d3854a45f401d85c5030503761f980dc81a303440e9802d0c4e042406591e1170e08e453c41d381a211742558003059e00b408091e1115a22cc4f48b87175a13f498e8b9902720b841ff83f5098e074c3d787b10226046408a81171ee620343918b77083205247be8bc30176180c34991971e86107c3a585330c7e160c20e40d1805a034453691a9244e00c4923806b16ee3f045e140d1805a29b49238b8709fa018e71a8ba4805b00b44f38b85092a10c2016c06313ce2efc0688bb308be2eac27b802d17823f045ba40d1970a0ae45d58491086102a671a8b9c80c714044f38bbf170a2ecc031849309222e5c26d8baa80c722bc17084b10272132488391050f62018c08a81190efa1c8c5ba80d1005a2f045d5869325ea3d0c1ff86450c7e427404d858307b2170c3ee873307520ec420e841f07ea02a428483b48a032e14001823715d513fe11b8adc82f712fc25c4145828a3edc0bd44fd892a12445d644fb87e22df2024c1d10092388227bc6cb0f4d093e001824e89eb3e840f944f38ade4752275c17325d9138e6398463188d10462088bfc89c3117c2318c4289bf0fdc26344dd88be2fba26dc2d30c5a479a26ccb4508ca2c9226bc23715b5135611b8a550af216dc1f88ae285bb12bc16e82c7092a447c72d834d24de14243a887550b0220343c0930f004217cc32383d688670ba4771436b8d9a17342f74369893a10ca140c1212001061e11f81871c9604641404015802a0044096435d86ba0da41b58e2a89a70e8c78044d18b6618a41b644cf84fa4422262c0090a9e088a24bc4971f8d03e612480f91e49014e1768f73101a41d48fe80b902264404921805286a70b0c1a9428582320a14725421d820a2fd2029c2ef043900fe16c84a72196014a004c00922f243b423c803e84970e5425940d180121b2c12590470cd6034210bc2bb042d054e2ba816f03b1041695a8ace81ef03dc082802a82a305440a9811c897b073c3d444b3896643c225dc5cd22f219648fa44b98d9a1b0a251c0c10b721fea133c71704cd127e324830484cb099459144978a9241bc111443b85aa007a0b4c51102d10c0e24a92aa84971b2c004843b0357139418140d18cce06ac068824a8607172418141fb9eee07ea143c3f1192106a60f3802a829f002409e814f24da0a1c23c8496811318ec04481a901bd069e00486cb034e16947d344978c221afc2e4803c878b1b342e683c524761a82247c479057912263a583951621121e0f3846a8907180c1a5440985760ac413743a5814e0e94204428b927e301a0d2c68b051a0a2c2bc8563034911de1f88c96882b0fd420a44738b964972235c2ef203d102685080f0843b06447fc821c837f00040df43238d960c8a1b7c493081106a62a581a4814b06a4229406580ca0292133c69106dd08262558208844f099c11342878d920a1a09fc6cf027d07ce22f81f280d71b3403543d582460f52087c2bb021d)) (q (ReplayFast.packedGroup 6 0x50405780b3000a0d0c3018a1109ea019a06cc2d10486494c2438205021600aa038c07100360912038c01b1429015636690ec803701c400d924700aa08dc66e405580aa08dc0384055827e006c0c7924701b200c4038810105a203dc36690ed08f205041ad82bb00aa1734366811900de113491f859d07d104fe00d818f248e0364018807102020eac03e823701ef021c6048c0111aa302c16683f2810f0b947e0811906aa31ba03ec2d10d9a060c876902b243d006e038801b046e1244635401b80e208dc00a80d9006212c408082d1238213243d78f730f26392c043807d0312006a03ec01502020b44159807c803703c407b801b2055021e8e081a9010e05f463740e3831e0d0c08082d1128e12949308141056a0aec059812709f2496409b40d980e208dc21a807101c604fc0c78cdd01b205c417682e5057105c609f8cdd068612c408082d10142055c62d84a508ca050462080b3015e024c1d0415798c61054626412d82e24a12087cc83082a316206cc10100f2063c08784b109921ebc06c84b109921ebc7b9843506520ae2087c4b109921ec47bb9191031e04fc08082d123a6034419080b908e6071c0d9813725e20bea071c01501c63374138835681c700541a18101032a038c19592fa81c70c8c09683430202038c965832b0af602540e681370726044c0ab40e385ca4444630407180e20ac40718031021e063c0d682e103960e5a0e9ce351601072e22f8e35166d06b6087818f00e20ac40f140e380e20ac4080810f031e01e40e0810100e20ac41a1810f031e01e40f182d1035a038c10581cb03a60d9c5998a5d11160a6416e41d381b21eba0e5c23914d106b603882b1021e46440808079031e078c0d682e1096215e48e980d1020e072c05c92d102920f9c38785eb1eee163495592d4839704048e98579031e0ac41688473038e06cc09b81d905f6044c86982b5099a01bc74c870f07ce0d743018f770726492459341ad85c2063c258810105a2132488391050f5e02e40898137038e06b41c18299229229a20e3d1d308e606cc08382fb04460ad4148826a821f01c41d68b1880e3491c00a80710062043c58c82e1038e0b8488391050172044c08c9275160d01c6923832305a62c641708071038f12448888b36838309b458540718646040492382d316320b848828113096213243d7801505a204dc5ac880d1ee601c41a482b5038e072c0e9418f82020b4412182ef03823df2071c947094a49840a082b5057602bc059827d04d204da068c34302020b444a384a5028202bc059827d05f9027e08084a71fca03c4310818f01c64c4420482b5048e148404f83af01a2013414f43af898210321d6c2b11c6a2cf21cbc4b1099244143d781191ee60e5a159c2430bea0aca1ccc17321f10e5e3718b00865703c41ea80b305fb022c09b42d382020b4408784d90686005404a81371632044c09384cd1ee61ebc5ac8367166212940598140856312542488b4683932c4c22f8b14836b4c6458e419585a61a540e48f7d0c32090c91182ef02520bf40da40f78b9a1b2c262933080e320347b989930692079c0f48195032601c407b840884e30bbc13841bb875e4614584419b8b9a1b342f641838d9a03ec8bc82bb056207a4911819a80f3464432d832b0ba2173c03c81831f1e1a220a2c5790ada158c0dd810702890d36628845f189d0a2e58e823b162109c60c8851682fb090c159817d2075043e1a68b4a802b0054087869505a60a2c08080f121d20ad415d8270870708e452b428b84860a2a0abc3e700dd043e00a810f02ad0e0627182a718fe105462a429d8042271a0abc157002a0a7450a8cdd06af301c17280a118c10d3622f8b44853b040416882431fd50a2e0e48fea83bf003c0ef410fa3960d6c0878243056a09c692c82692055055e966823904e2055c71a4271847208dc52f414d84720532122c237139d078e57e8417162106b625884c90f721b9c11c83c72619015602a8a828353300460584910516462a096cbff0476302a072c6e3184502861f880c1019101f6630924d180d01de08c829c80ab08d457e40158202005409b805501e20d6c03b82b50576494202ac69505a2090c102848721d2015200ac101026e028400a91cb24d6043c03b82b524a10056050812d0da2040409b8015024e039416881ad069a0ad403e40e5820204dc00a81270686028407291cb24d6468c05982b500a240d40d440e5820204dc00a8127025a040436882d103c60ad4168812d0da2040405081e30576055c09b811324a2039405c902b0b724a2c1f3838325de4c244dc41e386b6498427480da80fb0d3484c82bb0b96039200ac101026e0284168801524c20ad4122807c8143090c17782d1025a1b440808e9906b649ac91181e30c6217d423592930142036a0e4c243040a121c07b412d84e20bcc08080f1094e0d6c15d8247039101f600a812d24c213e403e90ba84e3040413841c9a4ce17442e7807900e24b8c0e4434da4c209bc4d38011213103968fa822509ca269c27480e4864344ac88382e5082109c62e682f305a209c4190835b244649ac0a08f97091d0c8615d835724ce472c4d342718b9a0bcc7be8271081203ec8fa84e91f010c7e24881f307fe1fda04dc13909921ebc7b987b105da3d0c97a907523fa01842c085330c7e11141dd909d07b2) (ReplayFast.packedGroup 6 0x3ddc25289ef142e12547ce932d141e180c50a8103054e48bc216842f141228441fe830b07ee03c41988a0c81e3118c3d987730f5e1e4c22490f706e102de3d987730f623ddc50c8bdd190612547ce932d18de180c08182a7245e10bc62580310616319423183f701820cc497783730226499204dc02d02ca026c05b80f11901009617680c107e2473401088150e2611c431e86e5004903c617681650222040c15380f1188e318415b80a701824734010911103fa1c4c23883590dca0032088cc6b0922130a05bc09b02ca00b43d78f73016e016c63040b7805a0594640409b82ca2854016c237005a026c05b81110962046c1538273023d046e0be87ae8223091405bc09b005a08dc0029277016e046c15380170242044457d810b1611046e05b802d013608dc3d78f73099a1b8c08983090062392c00b8b00816f00b404d9277046e274405b838d138d02de11b802d013600144de87b90dce00bc00b89be813700b411b809b016e273c258811b054e047e59283f7099612545ab411b846e00b405b89cf05b20d948f38617030608c411c8145005e2d645758b0714ca041c11040b7813600b411b800502b20b1405b82e104620a9c0908afb02361d4417b829b023d04862588495071a132c1fb8b20823f00b40ac8237000a2bec5768b2714ce00bc1fb8b0908de064423183170061046e11b802d0136056405b8f730dc62cfa05bc9d313a212bc24a84cb07ee0a9c4e1409b846e1ebc7b9809b02e6273a04dc7b11eee1ebc4068f73005a08dc1cf800502b20b14118811f09621b8c08d8691092a0d2c18186030a1248bc0188b41016e026a08fc0050f721b9c3d7880d137a274c4dd802f05c64c3c19b89bf022f18f42dc8341259900b611b8117023e0484016812102ca0ac471a8005167e0f4c09641218242047e25287af0f623dcc7bb813f0dc6047c002812c827f1ee437387b11eee00144de89c9005e3e7411889bf13a226ec16c81a6822f08dc08b813f024200b601681838ea205f67b981738dc62cf2016c4b1028a08c40178239168a2bac5328b07092200b45f18b24828b001457c413f846e045c090800502ca0ac471a8145027e1c3a0b8cbe314c1051625882b1079904fe7bb812d825a2cfa090c9c909220a7208bc237000a1ebc3d88f731eee045c37182150242046c096caf51f3a2cda090cf730dc608dc08fc1651679046e3d78005058a2d6c0dd8aec822f1ec47bb8005137a27244e78f9d02ca2742088c4cd0226044418480311c96005c07241118dc608c40888031077e2e92088c1f31969042e7b98751005d033e06781f282130b8c01440f9802e275a07bc29704bd038e17682e91711036609080f881a3204438787b1016e1322063c125026d03167b9880d016f10a48fe409f8b9a0dac366819b0a2a0fa203bc29500ed022695e82ef050200aa043c49d091a0e6c1b4407d8046306203cc1030942412421586231c2901465728b93082a2eb2019c3f5050d009623f800c80471c947b5802e8037117c019401588be0e2a002c01b04a20014012807d00a20054043807900fa008c002806b04a2045c012822b08be118c21a931b21ca1c3c0fd8088810f01e4128810105a201f40118005022e12ac012801508c6117c04f81dd02020b4417481390c4e48648d491cb242e029c11e822b06ea18f40578691059a046c36f925b010d02be6418fc11811027e21a90e50e1e3ddc115931b01ee0314996407980f200541288005022e008c21a802500d6027a03cc251000a045c00a8023086a009404f91a900f1027e11881c88113109c621408798de31648e38c4a80fb008c1288005022e10d401281011fca047c1168079846206d2038c0871801017e0f88b2a80a3125411682311635013638690e4804709440028025045a0944002802504622c6200dc00514d900561288005258e0092002c005002a48641d591cb234e485c8158405056a017a00ac01b046e005450a401b939e00560028109002a189c7419219022210240b991cb234e485c0118405056a031a00ac01b000a01440188079002a013424a823716ad013625884cb0992118c11b8b2507ea0a9c598401580f20b840288031000a042400a807105a2006c25887af0f623dcc7bb8e4b029202e4239804d01f619d474d805f056a3a64301834b046e2c2203cc051000a006c258807900fa125463f407d89920e0458c407980a200c40028109002a01c43d78f731c96301a028c0052396029c08480150942006c2588403234648bc068807906160144301862f0c3602dc81a8e450226041c0f3847300be03ec2bd803d05b61b442f4837f028e16341f3870f0efa3ddc1da900d195901e68e584a10212100c0688137012a3912038c2d101b20004843404d83f2186c204401b800a056c00291cb0c5a042400a8399221a102415a824709b6013417d4005800a08dc002801b00e2027c0c7810113a227244df8079006207cc3d7880d259a1c941d5807d13a501e60c789bf10420404105807913a60b7414c89a50af2034496b85b6800b006c038809f0112063c08082d11382283c4fe8a17059a00140578a11095607cc20a87af0f62282c4068f77128e1c9499686a524c22864301858d048e1b340a2868c815f006c038809f142e270420780e3082a282a002c10105a20eac2bc807d025a440c20a8a0b094a)))) (q (q (q (ReplayFast.packedGroup 6 0xdc02f84930052002c50b84b107ea132c3d78f73046a2a5c0298c09249a318a029c4b109260fd426587af03e22e1c8538053021d01ce25584b1142100de096805f092600a4255815b216a163403980ab006e0fd40f884cb16fe1ebc1568c6f230a01c201bd2390c0603cc2b18529216a163436784ab000a00fc24981f308be0ffc06e87b10e46108c7608f59006e3bf2039c493141e02ac0f987b10efa0edc506405f8052002c50584b100be4b6c0398bfd01de05ec04c40ef8052002c505805f00e62ff42588c5725b600145e88c51019e313c00b8099821e08ec0ab407389624b6c17280a102ad017e014800b1416017c5fe815b25f601cc17c8c5904763132039c0290016314450592fb189e0d340f992c70f5e2dec156918518b1017e014800b1416017c0188319001600a450582e525f60284626405f9c963f047b98c590f5e02240f98c4e80a30b240af80f6805301440148109096208dc249805f01de01cc161849305c212c43d787b91ee61b9c2668149224e044c05c8b07053607c4532927515d5017e2498109046e046a028c029046e002c5984029821212c411b800b0052047c2498073046e04240028029058a002c08f8121013200c4077849305c212c43d787b10f723dcc7bb86e7099a0524893811301720a6c028922f0612180c0e0834b0289014624984b1022e05147ce805f14c249d4028411796123e7458140ef892612c4077802e813308dc08480290016047c24984b100e6001401482c5021212c411b800b023e048403b82e102721ebc3d887b91ee63ddc37384cd0292449c08980b90536045c0818137027e0514348834b0606180c12a825b04b2163c217874d1d3a40bc04c820d0e5e39b473787c708c6158209fc005058a12c409080770926074a08bc493022e05147ce805f027d05162498a6703e249d457641218926046e002811a823f2ccc24a8e35165100a6014812c81df1d543c080728053056c08f82c3021212c403b8121092608dc00580ef0052017c581823902e22b92014c11f0586042425881210926001401f82e10272117c0f983ff00521ebc3d887230d9e48e47608deb0c06095c13b820881df0b0c258807709260fd426592d10f5e1ee405c8f730dce13348938113053603bc02f8b03027f298493a8ae481df12c424983f509961ebc7b984cd022a0b0c3dc86e7224e4b44002803f05c204e422f83ff0d9e48e43018209063e095c12980ef061a35f408e8887213a02642c2820d03bd0486090812d831600c2090c23700160424258811f058608c457082ad166a01dc57f91850f5e07cc0ad8b2a823f042411b800b000a2bcc249811b9c6a2bd208bcb09019e2c0a084c237139e08dc1278237001627141fa8005137a124c26587b90dce00bc11889bf1376042485389d282130b8c7578117261103c6257810881c30b7c4f440b784622e6204dc3f11441022616c831a80cf117c64d402d83e63242012c6cf01e6158c330868a802b2fec03b8c3c801700b400580151382009458d849500ce00c425f8b190972078a033c015005a009458d8495000a2bc44e0800b019e2c4c58c82a7002e2c341338afc804b09cc0054015801600b4002801504e600940448cdd004212fc2078c610996015411684fa804b002c1398015005a00c401282a704fe02dc6204025806207cc1398cdd0042316a00ac00b005a00143d787b11ee63ddc139801500ce0094044c4bf04e61a5c153922f23463f5c0fb8325207a0e6c2674025896248b425f800519ba00941f18c61265a49345c382291811009625c8055004a2dfc7ce8b8680cf27bc50b82c91f3a12543519231141d005601887af1ee6019c7258005005a002c3d88f7704e612ac91687930f061ad42528089002a026c153838117b2243c63f8c61188e0b2424a86a50d4603041988289057e16542c8860708ea112429983bd0c95026e016800b04e600c400287af1ee61ec47bb84ab00ce48b42528089002a33741f1932d18fd00562558017214e13ec5bf8b87002a012a044ce4b095648b4604802516d2125416686a3019e180c6008c070206200c02a4067801609cc3d88f77005a00144f78a170592033c24a86a3141e2854301860702060a9c366842f14123a742318ec11d02057c0b08168804b2f4c9268bc4801700b400580250f5e026c58d838d16210096016800b13822c741768f73239a2c42005c02d2206001404d800b00ce04e40788089054e046c15b869305da132c2378471092a2f6c6318c4918fe0b24060802500b60ecc08987130e2a30248b586f9047e0d6415581ef01c102260788005005a440c04d800b00ce337401084cb09920f9c1fb8cdd02720e7c632869305da31045e98c6318b63e7430687ff1ee62034916814923fa465c86b8b7d017202ec089863d0a663ecc884811103d61d2c044841317fe452413040f1800a00b4881809b001600c413f80f1054e312424a811e81e303c4018411f854e0adc265411b9906312c24a83f7099503c601680050136002c05b81f318b502de1f88021071a11bc66e8463054e3122033ca17071a2832005d103073e1ebc3d88f73101a3ddc05b80f1245a41d402d919721ae02ec29981110016046c917860300ce318a08dc80d1ee647f48cb81390d2600c42228739092a318a005cf7700162f4a088c5830b861cc43f140f18f62) (ReplayFast.packedGroup 6 0x1dc064822f0c062de405c8a7b26260364032805f8116031a021c1490016003c0988215086e010c7b98fc10f5e09fc11882d5028a02b40818bfd00be30fa030c0c70331017e06c81990126031a021c437000a08c462c4027801e056c16c8027000a002c0ae814508ba03740218fc1170a2e5c5ba849307ea03647578239033218f40928a76808700145e04027801e056c0ae823102b1003e007802700be13f411d80370016117402180a916f9009e10a8f730f5e0014005845d03e608c4013405f800a017c0258bc3175e033c0a4405f842a3dcc3d78005001611740f9823118dd010e02582ed0d2612c409c804307fe117c067909d2256441497a8f43170e160c08a86450c7e00ca007c00f0b5605941b686030016001406e845d000622b40758063087200146699111196d003e0ab8031094e12c409c80050016059c22880dd0c060184349806700964b845d58b97115e2e1422f83ff01de017c1fa91071db23d0c84e8311062603b4322863f0b06003c1dc4067886e02fc033820f225501860ab8005088e334c9638bc080870bb434984b10272124422f83ff04764bd48958f43213a191405d8110806702ec05e83670f62124c11d82ed0d2604e416180f100c2035406b90830fba0ea41d886db062a058c36f8253008500160398005059e1a5c01982f30b9a106c8d781e11f22167c93381b7089e153c113921f057900ce019804b046201cc00291f90066012c039800508ba12ac055849502b201ac0be87af1ee608545058a0f08be03f2055c033009601cc002815923c2285c21b8c5680e702ac039800b0b9a3e6405c83c5066a1174255803302aa0b540af8f8d028a163464e84dd0992441c3d8810f13f102ae039800b078a00cc5ec409b85aa06647c640738066012c00583350462002c019814f13de0ba40508bd280c7124402fc1f307fe117c0ff40338016017c24a803300e603ec09883c508ba12ac031808909961ee4373802f046203e2044c3f50135018e22e84ab006603ec02f849500e60b0c03b82311c6a0f1400b8b6e80bf002c07d8033011201cc09883c5066602dc249823100c500ce0ab800b01f601cc3668031078a033401988ad016a04d406d403381f60f1402f84ab193a02ac0678033018608c44f040c381ee02a2055c0fb00be32741e2812101c2132c3d787b91ee61b9c017833300be1b34072814705e2197491d84b90156044c08b407382ae042407d80890016040c09883c500e61134005814f09961ec47bb87af1ee603ec12880cd002e1b3406181731cc6395416586a307f6180c12e920f085e1cfc72c410982ae058408f800b02aa00c408f839f01f6094406680c30d9a399c22f84e10aee042208fc00b04a233740ab807302fa1ec47bb846d0f5e00c407d844d023e033c50783c507ca2dfa08fcf73142e31b46318139023e47320bec157006207cc26583f5189d05ce9758a1682e3180c1ed83b481f7002c19a80fa82d30a040cc8125824a43fa0b0c4a703ea002a0aec1310015055e001800a81c30b8407040fb8016000c0188157092a033c0ae81e102c205540b48c9b14760fd407d92d082d3002c0ae82d5028a057e0f082f302bd058616a81e105e6000c01880cf18d605140afc5cd24cd05760ae8157092a08c421889e682bb055c00580030062033c6358b850262056662a84371429055e0058c7f149e055c2498491195a04c466841579c6a330a0a7d2db026233720a4c45d001503f60358a0f0d221ebc50680cd01860e5469c84b280d304e40d240418aee0fe4020831d01fa0e2403a80b31ff601a483e414589424ae209fc3f51825027e11f82e5050902762bc812d078a0bcc8bc85cd04f6263c1d58653013a3ec404f83fb012a0e3c74e815c825b196c3454109800e04b4627403b8076171415284bf0aee15b40c08108825b13941fc84f282430fd423b411f8552092a015c27d21be00aa08dc29705d2061a04fd0a706d6027c0f485790975045e08b828f06fa0a340c682af05763f1410141178b8a12040bf410f9eee0c0a004c2d70b5a1b2c1e580088213196c119803a81f702e407d40f7892a1a4417084b102720b0c96884cb041a1ec43dc86df1eee1b9c9248255224d021e34b84bf08060c240918127010d03be22f831e81c70aec13240098d96002206ec2e101c502ae27781aa80bf1b3c0a7405380962d8201bc1ed0015006616a88ad0282128400c4029857606ba005c029006e2c6406e84b100a6124c1fa84cb0f621df43d78415015600a401b800b094231fc16c805e81bb00dc0148a14813303041ce405f80be00c48d1830b0f4a318202fcf73142a12c420a8c7f09260262005c0370052002c06e8a1518aa12c48e092fb03e210545c28c7f0646017a06ec02900164bec01b800500a6037431a83e301560fd41b7846f142e31b43d881f11eee480c5c38235061a2a5c624809517c638f406b832081bb014c002802900164bec01b840f09921ec43be8a15015607c402f82d90d9643ec87e858d222644640048b7c8133285472581f1180e2e140d3805f89863202029c00b0052315401bc0290016001401b8b0f13822bc4249813909620fd426587af0f623ddc0298b1b0d220b2c7ce86a31626180c82483fd0911014e01480371382002c587849303e22b7c156828a806f00a4005805f006e1134055836e806f)) (q (ReplayFast.packedGroup 6 0x1600080051705002e0008c78800b01347ce4003800200140018bbb1772059c8fb40058462000e0008c7b1706129c001813d22cd000e9128001801e002c006801b02aa0014005814900064b7c013800100660fd41fb89f1143646cc11c89ae80670b8c255800f03c23abc26586490f6227b45028f77060608e42c6840113550006013800505c6003c005800325be078416a800113e20fd411c87e5253e26a2013c0050292002c00192df0046009c50289ff14060fd411c85b70af226aa013c2e3001e078416a82ef01121f942dc928f1f220084933819d033e004c227820102e9000e0058003004e124c22591f313e1009e0058167004e000c00282e300660fd45134033801605247578649140647844f640278006129c34a800505c6003c00582d51af627c424983f50fca16e40164003800a0524007800b0046000c17f8a0280070944253800b05aa000c00782ef027a0d8422883dd005a013c7e8834502d100160058149004e00140ae91f90086285a002c00f00160524019800503c20b544f780018202421c000846a8067009c0a48033000b0014505932b1fce0d9a019c2510016003c0f082d502920bbc50b8043005f040c0a280d900ae0662013c00b001e0844007800b005e129c16a836108a20f745058525015a0fd40308026805f124c5054027829212ac00284cb0f5e2034995401b801a003c0058149000a006c515815d23f2084451f89fb019e294a00dc00d029212ac007800b03c20b54002849307ea132c3d887b91eee1b9c50c801b14a60c0c924858d0c063e340568203004e27ec200806c804f003c00582d50292001401780cf140e28fc03081030a4e10ba00dc005001a003c0058149092612ac1fa84cb14321ee437382d5094e0d8422883dd0a4a02b411c80611372281c233802f13f50036007800b02aa0524005800d0926124424a801b1f82009c60a8c1b17fa056c8f9807d178d009e013800d0036002c00792910299009e007800b001a0b540a792fb028a1344056806080370034249800b05aa05240078005090a111c0a284d118b202b400d8c1d1c963dcc657875123c200bc5f2401b80160b54030400d82720524255800f0016078416a803704160014006869305da3f04013823b0e46006c02e806300ce00d49848ed925a2132c01985b90a6618fc05c80bb0f5e08947b980c5056a47f408a84450e96160c08885c30fba090436d811d058e2f344748101242e0ec4137816b06220fb201ac01b0292003411d8fc1027d00ce11d81491f820bb43498139095600dc007820b26123b6496884cb0a6618fc3d780351ee6031460d91fd022a111401985830e95019e031805d0036052400680271eee0bb411d8fc10016003c1058c1918720d9c92480350c0608e45e591751519018e02e801b0292003401387230efa3f0434981390956002c01b800f0416059c60c83f506ce4c2476c92d10f5e14cc31f80bd01763dcc06291fd022a11143a585830066018a02ec01b0016003c0a4800d004e1c8c176823b1f821a4c09c84ab03c2082c002805d00ce23545fe80af07ea0d9c0648eaf0fca1ebc01a80bd0176191431f8f73018a264c5e291fd056a045422292171d321d2c03886030b06032a033c1491f82301a02ec167180d006e005800f001a052411d81e105de264c3d7805d0035018e0a4800b08c230644718bcb0c5a309c20e83a502e203ba00ac07b00260192006c00f001607840a48005001a019c035801500c6046403783f5036208e45f291b31569018e0028c3d179e0b1c1e986a50b1a08e42008a8e802b003c005800d00ce01ac0a484ab000a0944161807700c6005460e83d3019e49241fa8c2b0c064b4411c8103021a412498980b9151e101c1d5806480d738d4002817725a208e405c845b1575019e0068e3500160524002816700ce046410d806e80cf003c00582d507ba02b41b084a708a2149403080051849018e2558005058601dc61d406183c20bbc1e181070043078417783c31f22067c0df81790405003603081390292001405083f10182008415492ef0f5e00341ca8c58801b1e0c255874b08860032030c00518c9017600582d5028a02b408184a1001e078417780d900f6015e13480c680970674904402d8b5a11440f0928f1645006e1b3802c801f003c00d805713d2012c005845d019e27844f3800513d605744ec89dd07ea039c2db40578016003c00d816713cd010e4f780cf141d006e021800f001611740318495003608c400582d5028a029c081815d05d6282c1fa83670fca3abc3d986490df227f410980d9010a018200dc0630016117402e8057115a47e40758a2d003627ca02bc4af0d26019c11881f30f623ddc3d7880d019e117c1ff849500160b54002932b141627bc0808f7d0c061a8c80680ef0546015a033c231141d018e005800501be01740b38a328087003c00282311431009e25880d0801f009c007804300961284258800500160574081845d05aa0d1c06e8141015a02840318fc100ce00d41b384cb16da03640cc80c701262e2a01ac2cb0d2612c409c87af0f62203406281511eee1ae435b80350d46191431f85810c160f5a033c4a100160b54081814102ba2e645c38b7706ce03643d7819904720e1c0cb8a7880c7001406e815d068e002c0868103009612c45e18b8917360f4c16583f50696) (ReplayFast.packedGroup 6 0x8424583a68057000409b80950431008e16a847b0816034c1af400d8002000c01882d50012002c00b801f001a1164884832f09020cec0108141016204ac1f0819901d20dec12681790046162c01e8025865a0862011c0030062002422c833b0ba6139c01191a306f204da011c6392481008607f80f500c9007e00e81270e22023433181bd05ea06840a981e4802f000c01880090aee1b34096401582da0752006c45722120cbc20580148017059c004c001000600c4006800900161b440aa801724fa007c16a8635021a05148d1830f015a40f42918711252a00aa00bc001001a002400586d103c20b54001803105de0f0c010821d002e007e91784d2802f18cc2d48b228017003416a80030062007c25f82290b9a0af495d8f98801300040068211000600c404b81e105aa002c00484610b5a0d841ee8b23009e1494056806124fa005c081927b061d005e00086370bf200ac0c98bf514920d4c671400980120036006800a802700044f28a25149a0cfc518400d800247aa003c0010dc648b45d0400380020114000800717ae0004003800313ea00340098bc904723f04540802d17f1004e00090a713ea2fe45eb91df00024a448ed400d80022fd4003c0010026003400b80070006008c0aa80330002000c0038017001a004c01181550049008e011803f0002009616584b7006d008e00083c5004a29340118a00804b00041e282cb0d2204e425b8077182e30dc24d8c1f072a0fac37180c10e1e1c4c40a87390dca11041ef4013801a000c00b801302aa009411b800102aa00d2009c0010006003400b90a7257e001c009803f214e08dc0008b2f16762d54017839507d6128a017c00116aa08e41108a628027000485392bf05de0b2c16a81e10786004c0178041144a26cc51c849b053618347b3402f83c20b54177802e8083000411c8abf15a64a9c7ce403f80022734512855f1461009e00087ff1ee61b8c11b8b3a801b00040068017000e0b2c6198a49096e01da006c003001a055401f8016801b000400b80070d3a009c1d192210002036400182ef05aa00340a28a4919c6012c0cc4027802e009c01fc23700022d4201ac23914c5009e000800305de005c00382cb05aa078400683c3257e00840828f67093632a2010d28f03220ce408340178002001c001800b002e2c5c0108c05004e314c50984b7023200d4301860d18d201048248c4507fa120402a8c7d0c92317c060833100fe050a01ac00100423014001800b002e2c5c5098c5f0182050c38787150e76205c0288a93005a1c9463e402d8d9a0272013c001180a009c301860d18d241242408055097a31f2013c001003742f400d88068043000400b8b170016001c001802118a64804012c4a50756494c0c88579224602cc0e8804901223a747d980a307a1008601088070f510086000801b8efe479462f40178002002c003800305aa078450983c502aa31f4629849b0036301432480170c06183463484a102060514217842d015a0f3c1b1809f080e024c54581852531005e165801680370004001800703c20b54177801b0c1a00bc634401b8002000c003800b02aa314c62f83951426030424d83c518fa0b2c17684b702721a4435187ff1ee620343a5814b088a1ada009d28f03220cb4083400d8006173416a81e1087610fc010815f04923d3c04d80131d86113a003c001000600340138007003630d424f8a4a8037000452588c7000205546558cbf0dc61c4c37280990472323c5f18ad0800f009c00680070006009401a803f01e6158c01c92cd000200b400d40398ac6470a01bc077003500d600182ff000d00b6000864906c6027c545818503a1009e0008027180a284c7e0800c804f000463d8025804a001a006c001000e000c006802719ca292c00082c3096e429c03b8c34804f000c00082ad05fe3dfa006c00118f60ab463e4007800e009c000800d001f4884005400d800212d435a8435001e49f4006802d05864afc40c402d800230141b18a12804f0004670400f85aa000c17781e10786129c02384610b5a0d8401680e302de041a003c001000e003c7bf8c7c801f00040078ce1000249f4001800b004e00ce11b89cc804f000436591790c7a0a0c00dc2371609003e000800f24e1001e0008ce30002001c670400f85b2129c0d38002800f0024001c0010006001c0074017839e1a8a003c00100060114003400f808a014a003c00104622f5a002c0010089000e00180050002009a001c0010066000c002801b000e2ef47e08b7323ee00040078218800f000400b86cd16e60c1431e90f50431000e000800505c212dc09c80030d2200cc4538ba907fe183424c8007177a0d447ce823716e61ffc4028ae91ee620343a580c50f1e085c8ee814721ae465c20f92a5017a02ec08a85830c8a18fc20e8b94800f0004001800500662ea41ff84b70272006c34e869104a21b345d086e30e2e461c11c8b9514ea001c8fb403384620012003c579072205bc00340278462279200dc00123d60012006c0011211001600080031426002c0008b8322ce00040068c7d17060014634813118a6126c01c8c5e801f0b540a2810301b2017c0cc400d80022e0c8b38001170602fc25b82d5000a31a40988017028a314c60280a721ca126c08d800d0e262a4c1fe857900f209e462f400d800212dc08c806918bd))) (q (q (ReplayFast.packedGroup 5 0x48bc18c80010c06004c58b8c7b0036314a009c2c50c06004c00a8001004e1a8c24d8237165d005600088c680270004019400d801e001c000800d162e2f5c6348c7b18a6183400d400d80020034008c027046e2bdc5a98f9d1685003e001803103160022006c001007e292a005c001162e2f5c5098c7b180a317c5c182c903ba04e41728691047e47c49264009800e00040074007800600c400482d5000e003400581c31f1a04ec27c902a801700340f08007000600c400482d50016004c099812f0246066404d844f0402050400c859f08f611e422984e900223b0a009c2e7000600c400581e105aa116419784e90dae40ac04d8145089e08040a0859f21a63b0c09a801183ae15e413a82070bca0e4a006c0cd000d002e0938262800f002416a80030062004433186550386002c00381e11f1a026c10180b10276048c86e82b500520e1417d40078002002c00a800300620024008866305aa0bd48198007024600940f240078016004400180310012198c00a82f5005a008c32f863d001a04dc3ce8001115a1154254802f0026001c38a8817232e22a2005c009000600c4008800b002a198c0e1800d05aa0074958801703c205541d58f8d00b2029c16082db000200d411c89b315a22abc55b802b1541005e000801d002a000c01880090022198c16a82f503ca005c0408024802f0004008800905aa00740018031002a198c17a81e5024e005c0458218802f020c1e081a280230034001803100120b540088017003e04cc09181990136113c150859f0bc617941bb401f892e116200bc001000600c4004801105aa005c09781230332050423e80650602086200bc00300620044004800d0766005417a802300160b5422c9109065e00847e78fc7115a050427884e500f218e43444011801a000c01880090022049c22c9109065e01d400f8016806b000463d8c531426317c622802b89360c1c1a7401f85aa02d409885af07a20c9c86085190d11005e00683fb037204da00ac00300620024366803b0259003600482d5000600c400681e1002a198c32a801703863e3404d8203016204ec00f812321b9007e0f082b5005202541e082fa802f07840088127067a023404782930386080a00ac00d000600c400482d50e2200540998123033215dc7c682a10bca1a2a00ac00300621c4400681e105aa1164884832f067600840a0812b07c2066415a824d02f2499c234910a801b00040018031001a04a400482d5002e007c17a8023025e048c0cc814108f2029423e8065002a0862006c00300620b540048017003e003433182f5005a00aa017c0011706284c62f86bb18f900b616a80ff01ea) (ReplayFast.packedGroup 2 0x41c11f873b0dbe01440ed8a930072087c0e240138022003c0038009000600c40008c6914262f5c00983bf02f6002a009c00118be31ec63e83ef00b50046000800d0012001c00180310022040c34183b30066000411b8af716762c1408586e28023003c003800100660004008400d8012001c0018031001a)) (q (ReplayFast.packedGroup 1 0x3c0068009000e000c0188011162e2f5c5098c7b059a04e43488013020648bc8d18623010e184c34186031d3a31f41d98c5f05da016c0058c050e1e) (ReplayFast.packedGroup 0 0x50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29037 : (runProg 6 (evenMask 217) (s29037,get4 s29037 0) p29037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [12] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h78 h80 h92 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29037 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1142 u88 88),(R (R Z5253 u79 79) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2089 45),(R Z5656 u96 96),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2942,Z6692,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z130 65),Z4312,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1381,(R Z5347 u112 112),Z1381,Z1381⟩,⟨(R u109 Z2318 109),(R (R Z5751 u60 60) u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3083,(R (R Z7277 u64 64) u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R Z4528 u96 96),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5446 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z6008,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3422,(R (R Z7731 u64 64) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z933,(R Z4683 u60 60),Z933,Z933⟩,⟨Z1856,(R Z5536 u96 96),Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z6412,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4193 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1196 u88 88),(R (R Z5277 u79 79) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2158,(R (R Z5684 u60 60) u103 103),Z2158,Z2158⟩,⟨Z2985,(R Z6831 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z232 65),(R Z4380 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5377 u112 112),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5802 u112 112),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3180 u64 64),Z7523,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z541 76),Z4556,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1751,(R Z5465 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2555 113),Z6080,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3495,Z7755,Z3495,Z3495⟩⟩,⟨⟨Z983,Z4731,Z983,Z983⟩,⟨Z1925,(R (R Z5561 u103 103) u112 112),Z1925,Z1925⟩,⟨Z2768,(R Z6520 u92 92),Z2768,Z2768⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4235 u79 79) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1278,(R (R Z5298 u79 79) u112 112),Z1278,Z1278⟩,⟨Z2203,(R (R Z5709 u96 96) u103 103),Z2203,Z2203⟩,⟨Z3012,Z6876,Z3012,Z3012⟩⟩,⟨⟨(R u8 Z309 8),Z4432,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5400 u60 60),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R Z5831 u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3259,(R (R Z7551 u64 64) u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4599,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R Z1814 u103 103),(R Z5487 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),Z6156,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3581,(R Z7786 u64 64),Z3581,Z3581⟩⟩,⟨⟨(R u24 Z1007 24),(R (R Z5211 u79 79) u96 96),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1960,(R Z5585 u60 60),Z1960,Z1960⟩,⟨(R Z2809 u56 56),(R Z6568 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4272 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1330,Z5320,Z1330,Z1330⟩,⟨Z2244,(R (R (R Z5729 u60 60) u96 96) u103 103),Z2244,Z2244⟩,⟨Z3034,Z7149,Z3034,Z3034⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4496 u112 112),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1556 29),Z5422,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2502 49),(R (R Z5866 u60 60) u112 112),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3331,(R (R Z7617 u64 64) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z900,(R (R Z4640 u60 60) u103 103),Z900,Z900⟩,⟨Z1831,(R Z5516 u112 112),Z1831,Z1831⟩,⟨(R (R Z2654 u56 56) u60 60),Z6228,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3637,Z7835,Z3637,Z3637⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5228 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2001,(R Z5617 u103 103),Z2001,Z2001⟩,⟨(R u120 Z2877 120),(R Z6632 u108 108),(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1147 u88 88),(R (R Z5258 u79 79) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5661 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2963,(R Z6712 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R Z165 u12 12),Z4332,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1407 u92 92),Z5357,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2323 109),(R Z5762 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7354,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4534 u96 96) u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5452,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),Z6024,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3428,Z7736,Z3428,Z3428⟩⟩,⟨⟨Z957,(R Z4702 u112 112),Z957,Z957⟩,⟨(R Z1865 u108 108),(R Z5541 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2713 113),Z6428,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4203 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1200,(R Z5283 u79 79),Z1200,Z1200⟩,⟨(R Z2183 u108 108),Z5691,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2989,(R Z6841 u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u8 Z260 8),(R Z4402 u112 112),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u29 Z1476 29),(R Z5382 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2382,(R (R Z5808 u60 60) u112 112),Z2382,Z2382⟩,⟨Z3195,Z7531,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z548 76),(R Z4571 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1761,(R Z5473 u103 103),Z1761,Z1761⟩,⟨Z2575,Z6096,Z2575,Z2575⟩,⟨Z3503,(R Z7769 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z988,(R Z5195 u79 79),Z988,Z988⟩,⟨Z1937,(R Z5567 u112 112),Z1937,Z1937⟩,⟨(R u120 Z2773 120),Z6535,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4244 u60 60) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5304 u60 60) u79 79) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2210,(R Z5715 u96 96),Z2210,Z2210⟩,⟨Z3018,Z6951,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4451 u112 112),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1505 29),(R Z5405 u60 60),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5840 u60 60),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3291,Z7588,Z3291,Z3291⟩⟩,⟨⟨(R Z748 u16 16),(R Z4611 u60 60),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1819,(R Z5494 u112 112),Z1819,Z1819⟩,⟨(R u113 Z2613 113),Z6172,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3591,(R Z7799 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z1019,(R Z5215 u79 79),Z1019,Z1019⟩,⟨Z1969,(R Z5593 u112 112),Z1969,Z1969⟩,⟨(R u120 Z2818 120),Z6584,(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4281 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1353,Z5326,Z1353,Z1353⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5733 u96 96) u112 112),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3042,Z7165,Z3042,Z3042⟩⟩,⟨⟨(R Z455 u77 77),Z4505,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1567 29),(R Z5426 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z5902,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3341,(R (R Z7690 u92 92) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z907,(R Z4648 u103 103),Z907,Z907⟩,⟨Z1835,(R Z5521 u96 96),Z1835,Z1835⟩,⟨Z2662,Z6256,Z2662,Z2662⟩,Z3644⟩,⟨⟨(R u93 Z1083 93),(R Z5233 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2032,(R (R Z5629 u60 60) u103 103),Z2032,Z2032⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6648 u108 108),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1155 24),(R (R Z5262 u79 79) u96 96),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2138,(R Z5669 u60 60),Z2138,Z2138⟩,⟨Z2973,(R Z6730 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z181 76),Z4347,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1411 u92 92),(R Z5366 u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2330 45),(R Z5789 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7363 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z505,(R (R Z4542 u60 60) u96 96),Z505,Z505⟩,⟨Z1729,(R (R Z5456 u96 96) u103 103),Z1729,Z1729⟩,⟨(R u49 Z2531 49),Z6052,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3463,Z7742,Z3463,Z3463⟩⟩,⟨⟨Z967,(R Z4707 u112 112),Z967,Z967⟩,⟨(R Z1869 u108 108),(R Z5551 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2743,Z6444,Z2743,Z2743⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4215 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2187,Z5696,Z2187,Z2187⟩,⟨Z2993,(R Z6849 u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u78 Z290 78),(R Z4410 u60 60),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1486 93),(R Z5387 u60 60),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z5816,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3208,(R Z7539 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z593 76),Z4584,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1770,(R Z5478 u60 60),Z1770,Z1770⟩,⟨(R u49 Z2579 49),(R Z6128 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3519,(R Z7775 u64 64),Z3519,Z3519⟩⟩,⟨⟨(R u24 Z996 24),(R Z5202 u79 79),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1945,(R Z5572 u112 112),Z1945,Z1945⟩,⟨Z2777,(R Z6543 u108 108),Z2777,Z2777⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4252 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,(R (R Z5311 u60 60) u79 79),Z1307,Z1307⟩,⟨Z2235,(R Z5719 u96 96),Z2235,Z2235⟩,⟨(R Z3024 u60 60),(R Z7015 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4462,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5410 u112 112),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2490 49),(R Z5850 u60 60),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7596 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4618,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1823,(R (R Z5500 u60 60) u112 112),Z1823,Z1823⟩,⟨(R u113 Z2617 113),Z6200,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3614,(R Z7814 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5220 u79 79),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1975,(R Z5599 u96 96),Z1975,Z1975⟩,⟨Z2831,(R Z6600 u64 64),Z2831,Z2831⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4289,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1357 u92 92),(R Z5332 u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2299 45),(R (R Z5738 u96 96) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3046,Z7248,Z3046,Z3046⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4516 u96 96),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1592 93),(R Z5432 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),Z5964,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,(R (R Z7698 u92 92) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z923,(R Z4656 u112 112),Z923,Z923⟩,⟨Z1839,Z5526,Z1839,Z1839⟩,⟨(R u120 Z2667 120),Z6272,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3651⟩,⟨⟨(R u24 Z1099 24),(R Z5238 u79 79),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u8 Z2039 8),(R Z5638 u112 112),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6660,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1191,(R (R Z5267 u79 79) u96 96),Z1191,Z1191⟩,⟨Z2151,(R Z5677 u60 60),Z2151,Z2151⟩,⟨Z2979,Z6798,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z206 1),Z4364,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1418,Z5373,Z1418,Z1418⟩,⟨(R u45 Z2335 45),(R Z5795 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7390,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z531,(R Z4547 u96 96),Z531,Z531⟩,⟨Z1735,(R (R Z5461 u60 60) u96 96),Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z6068,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3488,(R Z7749 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z971,(R Z4726 u60 60),Z971,Z971⟩,⟨(R u109 Z1905 109),Z5557,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2757 u56 56),(R Z6504 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4223 u79 79) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z5293 u79 79) u112 112),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2194,(R Z5705 u60 60),Z2194,Z2194⟩,⟨Z2997,(R Z6862 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z300,(R Z4426 u96 96),Z300,Z300⟩,⟨(R u93 Z1492 93),(R (R Z5394 u60 60) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2396 45),(R (R Z5823 u103 103) u112 112),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3235 u64 64),Z7543,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4592 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1789,(R Z5482 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R Z6141 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3555,(R (R Z7781 u64 64) u108 108),Z3555,Z3555⟩⟩,⟨⟨(R u24 Z1000 24),(R Z5207 u79 79),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1949,(R (R Z5578 u60 60) u112 112),Z1949,Z1949⟩,⟨Z2787,Z6556,Z2787,Z2787⟩,Z3764⟩⟩,⟨⟨⟨Z88,Z4264,Z88,Z88⟩,⟨Z1322,(R Z5316 u96 96),Z1322,Z1322⟩,⟨(R Z2239 u108 108),(R Z5724 u96 96),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3030,(R Z7094 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4479,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5417,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2495 49),(R Z5855 u112 112),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3324,(R Z7604 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4627 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1827,(R Z5507 u60 60),Z1827,Z1827⟩,⟨(R (R Z2650 u56 56) u60 60),Z6212,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3620,(R (R Z7822 u64 64) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5224 u79 79) u96 96),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1993,(R (R Z5605 u60 60) u96 96),Z1993,Z1993⟩,⟨(R u120 Z2869 120),Z6616,(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4304 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1368,Z5338,Z1368,Z1368⟩,⟨(R u109 Z2313 109),(R (R (R Z5744 u60 60) u96 96) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3050,(R Z7256 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4522 u96 96) u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1659,(R Z5440 u60 60),Z1659,Z1659⟩,⟨(R u113 Z2519 113),Z5992,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3395,(R Z7709 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z927,Z4671,Z927,Z927⟩,⟨Z1848,Z5531,Z1848,Z1848⟩,⟨(R u120 Z2672 120),Z6288,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3668⟩,⟨⟨Z1120,(R Z5245 u79 79),Z1120,Z1120⟩,⟨(R u120 Z2068 120),(R Z5646 u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2928 113),Z6676,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1143 u88 88),(R (R Z5255 u60 60) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5657 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,Z6696,Z2946,Z2946⟩⟩,⟨⟨Z139,(R Z4326 u96 96),Z139,Z139⟩,⟨Z1383,(R Z5352 u96 96),Z1383,Z1383⟩,⟨(R u109 Z2319 109),(R Z5752 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3089,Z7285,Z3089,Z3089⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z4529 u96 96),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5447,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6012,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3424,Z7733,Z3424,Z3424⟩⟩,⟨⟨Z934,Z4687,Z934,Z934⟩,⟨Z1857,(R (R Z5537 u96 96) u112 112),Z1857,Z1857⟩,⟨(R u49 Z2693 49),Z6416,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4195 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1197 u88 88),(R Z5278 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2159,(R Z5685 u103 103),Z2159,Z2159⟩,⟨Z2986,(R (R Z6838 u64 64) u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z233 65),Z4384,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1471 29),(R Z5379 u60 60),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2363 109),(R Z5804 u60 60),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3181 u64 64),(R Z7524 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4560 u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1752,(R Z5468 u112 112),Z1752,Z1752⟩,⟨(R u113 Z2556 113),Z6084,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3498,(R Z7758 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z984,Z4732,Z984,Z984⟩,⟨Z1930,(R (R Z5563 u60 60) u103 103),Z1930,Z1930⟩,⟨Z2770,(R Z6524 u92 92),Z2770,Z2770⟩,Z3735⟩⟩,⟨⟨⟨Z61,(R (R Z4236 u79 79) u112 112),Z61,Z61⟩,⟨(R u93 Z1281 93),(R (R Z5300 u60 60) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2204,(R Z5710 u96 96),Z2204,Z2204⟩,⟨Z3015,Z6893,Z3015,Z3015⟩⟩,⟨⟨(R u8 Z310 8),Z4435,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u29 Z1501 29),Z5401,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2446,(R (R Z5835 u60 60) u103 103),Z2446,Z2446⟩,⟨Z3260,Z7559,Z3260,Z3260⟩⟩,⟨⟨(R Z745 u16 16),(R Z4602 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1815,(R Z5489 u112 112),Z1815,Z1815⟩,⟨(R u113 Z2604 113),Z6160,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3582,Z7789,Z3582,Z3582⟩⟩,⟨⟨(R u24 Z1008 24),(R Z5212 u79 79),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1962,Z5586,Z1962,Z1962⟩,⟨(R Z2810 u56 56),Z6572,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4273,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1341,(R Z5322 u112 112),Z1341,Z1341⟩,⟨Z2247,(R (R Z5730 u96 96) u103 103),Z2247,Z2247⟩,⟨Z3035,(R Z7151 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u1 Z408 1),(R Z4501 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1557 29),(R Z5423 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),(R (R Z5867 u60 60) u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3333,Z7625,Z3333,Z3333⟩⟩,⟨⟨Z903,(R Z4643 u103 103),Z903,Z903⟩,⟨Z1832,(R Z5518 u60 60),Z1832,Z1832⟩,⟨(R u120 Z2659 120),(R Z6232 u64 64),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3639,Z7844,Z3639,Z3639⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5229 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2002,(R Z5620 u112 112),Z2002,Z2002⟩,⟨(R u120 Z2878 120),(R Z6636 u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1148,(R (R Z5259 u79 79) u96 96),Z1148,Z1148⟩,⟨(R u109 Z2122 109),(R Z5662 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2964,Z6713,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z175 76),Z4333,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1408 u92 92),(R Z5358 u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2325 109),(R Z5767 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3103 u92 92) u108 108),Z7356,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4535 u96 96) u112 112),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1712,Z5453,Z1712,Z1712⟩,⟨(R u49 Z2528 49),(R Z6028 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3430,Z7737,Z3430,Z3430⟩⟩,⟨⟨Z958,(R Z4703 u112 112),Z958,Z958⟩,⟨(R Z1866 u108 108),Z5542,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2731,Z6432,Z2731,Z2731⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4208 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1203 24),(R Z5284 u79 79),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2184 u108 108),Z5692,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2990,Z6842,Z2990,Z2990⟩⟩,⟨⟨(R u8 Z263 8),(R Z4403 u112 112),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u29 Z1483 29),Z5383,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),(R Z5809 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3205,(R Z7532 u108 108),Z3205,Z3205⟩⟩,⟨⟨Z554,(R Z4572 u112 112),Z554,Z554⟩,⟨Z1762,Z5474,Z1762,Z1762⟩,⟨(R u49 Z2576 49),(R Z6100 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3505,Z7770,Z3505,Z3505⟩⟩,⟨⟨Z989,(R Z5196 u79 79),Z989,Z989⟩,⟨Z1940,(R Z5569 u60 60),Z1940,Z1940⟩,⟨(R u120 Z2774 120),Z6536,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4247 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1293 93),(R (R Z5305 u79 79) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2211,(R Z5716 u96 96),Z2211,Z2211⟩,⟨(R Z3021 u60 60),(R Z6984 u92 92),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4452 u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1507 29),Z5406,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5841,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u120 Z3292 120),Z7589,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z750,(R Z4612 u60 60),Z750,Z750⟩,⟨Z1820,(R Z5496 u60 60),Z1820,Z1820⟩,⟨(R u113 Z2614 113),Z6184,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3595,(R (R Z7802 u64 64) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z1025,(R Z5216 u79 79),Z1025,Z1025⟩,⟨Z1971,(R Z5595 u60 60),Z1971,Z1971⟩,⟨(R u120 Z2820 120),Z6588,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4284 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1354 u92 92),Z5328,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z5735 u60 60) u96 96),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3043,Z7207,Z3043,Z3043⟩⟩,⟨⟨Z459,Z4507,Z459,Z459⟩,⟨(R u29 Z1568 29),(R Z5428 u60 60),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),(R Z5926 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,(R Z7691 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z920,Z4651,Z920,Z920⟩,⟨Z1836,Z5522,Z1836,Z1836⟩,⟨Z2663,Z6260,Z2663,Z2663⟩,Z3645⟩,⟨⟨Z1091,(R Z5234 u79 79),Z1091,Z1091⟩,⟨(R u8 Z2034 8),(R Z5630 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z6651 u64 64) u108 108),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1158 24),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2140,(R Z5672 u103 103),Z2140,Z2140⟩,⟨Z2975,Z6740,Z2975,Z2975⟩⟩,⟨⟨(R u76 Z182 76),(R Z4351 u112 112),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1412,(R (R Z5368 u96 96) u112 112),Z1412,Z1412⟩,⟨(R u45 Z2331 45),(R Z5790 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7364,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z512,(R (R Z4543 u60 60) u96 96),Z512,Z512⟩,⟨Z1730,(R Z5457 u96 96),Z1730,Z1730⟩,⟨(R u49 Z2532 49),(R Z6060 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3464,Z7744,Z3464,Z3464⟩⟩,⟨⟨Z968,(R Z4708 u112 112),Z968,Z968⟩,⟨(R Z1870 u108 108),Z5552,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2751,(R Z6448 u64 64),Z2751,Z2751⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4216 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1212 24),(R (R (R Z5289 u60 60) u79 79) u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2188 u108 108),(R (R Z5699 u60 60) u112 112),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2994,Z6850,Z2994,Z2994⟩⟩,⟨⟨(R u78 Z291 78),Z4413,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1488 93),Z5388,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2393 45),(R (R Z5820 u60 60) u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3209,Z7540,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4587,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1786,Z5479,Z1786,Z1786⟩,⟨(R u49 Z2586 49),Z6132,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3524,(R Z7776 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z997,(R (R Z5203 u79 79) u112 112),Z997,Z997⟩,⟨Z1946,(R Z5574 u60 60),Z1946,Z1946⟩,⟨Z2778,(R Z6544 u108 108),Z2778,Z2778⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4254,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1310,(R Z5312 u79 79),Z1310,Z1310⟩,⟨(R Z2236 u108 108),(R (R Z5720 u96 96) u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3026,Z7029,Z3026,Z3026⟩⟩,⟨⟨(R u8 Z354 8),Z4468,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1533 93),(R Z5411 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),(R Z5851 u60 60),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3318,Z7597,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4619,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1824,(R Z5501 u112 112),Z1824,Z1824⟩,⟨Z2628,Z6204,Z2628,Z2628⟩,⟨Z3615,(R Z7816 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R Z1038 u88 88),(R Z5221 u79 79),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1983,(R (R Z5600 u96 96) u103 103),Z1983,Z1983⟩,⟨(R Z2839 u103 103),(R Z6604 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4292,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1358,Z5334,Z1358,Z1358⟩,⟨(R u45 Z2303 45),(R (R Z5740 u60 60) u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3047,Z7249,Z3047,Z3047⟩⟩,⟨⟨(R Z483 u12 12),(R Z4518 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1594 93),Z5434,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),Z5968,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,(R Z7699 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z924,(R Z4663 u60 60),Z924,Z924⟩,⟨Z1840,(R Z5527 u112 112),Z1840,Z1840⟩,⟨Z2668,Z6276,Z2668,Z2668⟩,Z3656⟩,⟨⟨(R u24 Z1107 24),(R (R Z5239 u79 79) u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2041,Z5641,Z2041,Z2041⟩,⟨(R u49 Z2895 49),Z6664,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3930 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,(R Z5268 u79 79),Z1193,Z1193⟩,⟨Z2152,Z5678,Z2152,Z2152⟩,⟨Z2982,Z6808,Z2982,Z2982⟩⟩,⟨⟨(R u1 Z207 1),Z4368,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1424,(R Z5374 u103 103),Z1424,Z1424⟩,⟨(R u45 Z2337 45),(R Z5799 u60 60),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7493,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4548 u96 96),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1736,(R Z5462 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z6072,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,(R Z7750 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z972,(R Z4727 u60 60),Z972,Z972⟩,⟨(R u109 Z1906 109),Z5558,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2762 120),(R (R Z6508 u92 92) u108 108),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4224 u79 79) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u24 Z1223 24) u56 56),(R (R Z5295 u60 60) u79 79),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2197,(R Z5706 u60 60),Z2197,Z2197⟩,⟨Z2998,(R Z6863 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u8 Z302 8),(R Z4427 u96 96),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1493 93),(R Z5396 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2397 45),(R (R Z5825 u60 60) u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3237,Z7544,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4593,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1799,(R (R Z5483 u103 103) u112 112),Z1799,Z1799⟩,⟨(R u49 Z2590 49),(R Z6144 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3564,Z7782,Z3564,Z3564⟩⟩,⟨⟨(R u24 Z1002 24),(R Z5208 u79 79),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1950,(R Z5579 u112 112),Z1950,Z1950⟩,⟨Z2801,Z6560,Z2801,Z2801⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4266,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1323,Z5317,Z1323,Z1323⟩,⟨(R Z2240 u108 108),(R (R Z5725 u96 96) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3031,(R Z7120 u92 92),Z3031,Z3031⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4487,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1553,Z5418,Z1553,Z1553⟩,⟨(R u49 Z2496 49),(R Z5860 u60 60),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3325,(R Z7605 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4628 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1828,Z5508,Z1828,Z1828⟩,⟨(R Z2651 u56 56),Z6216,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3632,(R Z7825 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z1042,(R Z5225 u79 79),Z1042,Z1042⟩,⟨Z1996,(R Z5606 u96 96),Z1996,Z1996⟩,⟨(R u120 Z2871 120),Z6620,(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4306,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,Z5339,Z1369,Z1369⟩,⟨(R u109 Z2314 109),(R (R Z5745 u96 96) u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3051,(R Z7258 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4523 u96 96) u103 103),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5441,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2520 113),Z5996,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3413,(R (R Z7712 u92 92) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z928,Z4672,Z928,Z928⟩,⟨Z1850,(R Z5533 u96 96),Z1850,Z1850⟩,⟨(R u120 Z2673 120),Z6371,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3671⟩,⟨⟨Z1127,(R Z5246 u79 79),Z1127,Z1127⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z5652,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨(R u113 Z2933 113),Z6680,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1144 u88 88),(R Z5256 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z5658 u96 96) u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2952,(R Z6700 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z141,(R Z4328 u96 96),Z141,Z141⟩,⟨Z1386,Z5353,Z1386,Z1386⟩,⟨(R u109 Z2320 109),(R Z5753 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3100 u92 92),Z7312,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4531 u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5449 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),Z6016,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3425,(R Z7734 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z936,(R (R Z4699 u60 60) u112 112),Z936,Z936⟩,⟨Z1860,(R (R Z5539 u60 60) u96 96),Z1860,Z1860⟩,⟨(R u49 Z2700 49),Z6420,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4197 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1198 u88 88),(R (R Z5280 u79 79) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2161,(R Z5686 u103 103),Z2161,Z2161⟩,⟨Z2987,Z6839,Z2987,Z2987⟩⟩,⟨⟨(R Z244 u77 77),Z4396,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1472 29),Z5380,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5805,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3182 u64 64),Z7525,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z546 76),Z4564,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1756,(R Z5470 u60 60),Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z6088,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3500,Z7761,Z3500,Z3500⟩⟩,⟨⟨Z985,(R Z5193 u79 79),Z985,Z985⟩,⟨Z1931,(R Z5564 u103 103),Z1931,Z1931⟩,⟨(R u120 Z2771 120),(R Z6528 u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4242 u60 60) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1286 93),(R Z5301 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2205,(R (R Z5712 u96 96) u112 112),Z2205,Z2205⟩,⟨Z3016,(R Z6894 u108 108),Z3016,Z3016⟩⟩,⟨⟨Z320,Z4448,Z320,Z320⟩,⟨(R u29 Z1502 29),Z5402,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u64 64),(R (R Z5836 u60 60) u103 103),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3261,(R Z7582 u92 92),Z3261,Z3261⟩⟩,⟨⟨(R Z746 u16 16),(R Z4603 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1817 u103 103),(R Z5491 u60 60),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),Z6164,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3585,(R Z7797 u108 108),Z3585,Z3585⟩⟩,⟨⟨Z1009,(R Z5213 u79 79),Z1009,Z1009⟩,⟨Z1963,(R Z5587 u96 96),Z1963,Z1963⟩,⟨(R u120 Z2815 120),(R Z6576 u108 108),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4276,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1342,(R Z5324 u60 60),Z1342,Z1342⟩,⟨Z2253,(R (R Z5731 u96 96) u103 103),Z2253,Z2253⟩,⟨Z3037,(R Z7152 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z434 65),(R Z4502 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1565 29),Z5424,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),(R Z5868 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3335,(R Z7688 u92 92),Z3335,Z3335⟩⟩,⟨⟨Z904,(R Z4644 u103 103),Z904,Z904⟩,⟨Z1833,Z5519,Z1833,Z1833⟩,⟨(R u120 Z2660 120),Z6244,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3641,Z7846,Z3641,Z3641⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5230 u79 79) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2003,Z5624,Z2003,Z2003⟩,⟨(R u120 Z2880 120),(R Z6640 u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z1151 24),(R (R (R Z5260 u79 79) u96 96) u103 103),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2133,(R Z5664 u103 103),Z2133,Z2133⟩,⟨Z2965,Z6723,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z176 76),(R Z4340 u103 103),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1409 u92 92),(R Z5360 u60 60),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5776 u60 60),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7361 u64 64),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4536 u96 96) u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1723,(R Z5454 u96 96),Z1723,Z1723⟩,⟨(R u49 Z2529 49),Z6033,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3460,(R Z7740 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z959,(R Z4704 u112 112),Z959,Z959⟩,⟨Z1867,(R Z5543 u103 103),Z1867,Z1867⟩,⟨Z2734,Z6436,Z2734,Z2734⟩,Z3708⟩⟩,⟨⟨⟨Z35,(R (R Z4211 u79 79) u96 96),Z35,Z35⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5285 u79 79) u103 103),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R Z2185 u108 108),(R Z5693 u112 112),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2991,(R Z6847 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u78 Z281 78),(R Z4404 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1484 93),Z5384,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2384 45),(R Z5814 u60 60),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3206,Z7533,Z3206,Z3206⟩⟩,⟨⟨(R Z564 u79 79),(R Z4579 u60 60),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1763,Z5475,Z1763,Z1763⟩,⟨(R u49 Z2577 49),Z6108,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3506,Z7771,Z3506,Z3506⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z5197 u79 79) u96 96),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1941,Z5570,Z1941,Z1941⟩,⟨(R u120 Z2775 120),Z6540,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4248 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1299 93),(R (R Z5306 u79 79) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2212,(R (R Z5717 u96 96) u103 103),Z2212,Z2212⟩,⟨(R Z3022 u60 60),(R (R Z6991 u64 64) u92 92),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4458 u60 60),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1509 29),Z5407,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5842,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u120 Z3295 120),(R Z7590 u108 108),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4615,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,Z5497,Z1821,Z1821⟩,⟨(R u113 Z2615 113),(R Z6192 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3596,(R Z7807 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z1031,(R (R Z5217 u79 79) u112 112),Z1031,Z1031⟩,⟨Z1972,Z5596,Z1972,Z1972⟩,⟨(R u120 Z2822 120),Z6592,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4285,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1355 u92 92),(R Z5329 u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z5736 u96 96),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3044,(R Z7208 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z469,Z4512,Z469,Z469⟩,⟨(R u29 Z1569 29),Z5429,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2510 113),Z5956,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R (R Z7696 u64 64) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z921,Z4652,Z921,Z921⟩,⟨Z1837,Z5523,Z1837,Z1837⟩,⟨(R u120 Z2665 120),Z6264,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3647⟩,⟨⟨Z1095,(R Z5235 u79 79),Z1095,Z1095⟩,⟨Z2035,(R Z5631 u103 103),Z2035,Z2035⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z6652 u64 64) u108 108),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,(R (R (R Z5265 u60 60) u79 79) u96 96),Z1167,Z1167⟩,⟨Z2144,Z5673,Z2144,Z2144⟩,⟨Z2976,(R Z6741 u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z187 76),(R Z4358 u60 60),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1414,(R (R Z5370 u60 60) u96 96),Z1414,Z1414⟩,⟨(R u45 Z2332 45),(R (R Z5793 u60 60) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7369 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z525,(R (R Z4544 u60 60) u96 96),Z525,Z525⟩,⟨Z1731,(R Z5458 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z6061,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3465,(R Z7747 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z969,(R Z4723 u60 60),Z969,Z969⟩,⟨(R u45 Z1873 45),(R Z5554 u112 112),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2752,(R Z6496 u92 92),Z2752,Z2752⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4219 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5290 u79 79) u103 103),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2189,(R Z5700 u112 112),Z2189,Z2189⟩,⟨Z2995,(R Z6855 u64 64),Z2995,Z2995⟩⟩,⟨⟨(R u78 Z293 78),Z4415,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1489 93),Z5389,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),(R Z5821 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,Z7541,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4588,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1787,Z5480,Z1787,Z1787⟩,⟨(R u49 Z2587 49),Z6136,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3531,(R Z7777 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z998,(R (R Z5205 u60 60) u79 79),Z998,Z998⟩,⟨Z1947,Z5575,Z1947,Z1947⟩,⟨Z2780,Z6548,Z2780,Z2780⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4258,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1311,Z5313,Z1311,Z1311⟩,⟨(R Z2237 u108 108),(R (R Z5722 u60 60) u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3028,(R Z7052 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4469 u96 96),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5415 u60 60),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2492 49),Z5852,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3319,(R Z7598 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4620,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1825,(R Z5502 u112 112),Z1825,Z1825⟩,⟨Z2644,(R Z6205 u108 108),Z2644,Z2644⟩,⟨Z3618,(R Z7818 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R Z1039 u92 92),(R Z5222 u79 79),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1984,(R Z5602 u96 96),Z1984,Z1984⟩,⟨(R u120 Z2867 120),Z6608,(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4294 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1359 u92 92),(R Z5335 u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2306 45),(R Z5741 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3048,(R Z7250 u108 108),Z3048,Z3048⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z4519 u96 96),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5435 u103 103),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2516 113),Z5980,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3392,(R (R Z7704 u64 64) u92 92),Z3392,Z3392⟩⟩,⟨⟨Z925,Z4667,Z925,Z925⟩,⟨Z1845,(R Z5529 u60 60),Z1845,Z1845⟩,⟨Z2669,Z6280,Z2669,Z2669⟩,Z3663⟩,⟨⟨(R u24 Z1108 24),(R (R Z5242 u79 79) u112 112),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u8 Z2045 8),(R (R Z5644 u60 60) u112 112),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2921 113),Z6668,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4190 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1194,(R (R Z5269 u79 79) u103 103),Z1194,Z1194⟩,⟨Z2156,Z5679,Z2156,Z2156⟩,⟨Z2983,(R Z6817 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z221 65),(R Z4377 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1434 u12 12),Z5375,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2360 109),Z5800,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3158,(R Z7514 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R Z536 u12 12),(R Z4551 u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1749,(R Z5463 u96 96),Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z6073 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,(R (R Z7753 u64 64) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z979,(R Z4728 u60 60),Z979,Z979⟩,⟨(R Z1920 u103 103),(R Z5559 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2763 120),(R Z6512 u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4227 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1254,(R Z5296 u79 79),Z1254,Z1254⟩,⟨Z2198,Z5707,Z2198,Z2198⟩,⟨Z2999,(R Z6866 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u8 Z305 8),(R Z4428 u96 96),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 Z1495 93),Z5397,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2398 45),(R Z5827 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3242,(R Z7545 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4595,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1800,(R (R Z5485 u60 60) u103 103),Z1800,Z1800⟩,⟨(R u49 Z2591 49),Z6148,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3566,Z7783,Z3566,Z3566⟩⟩,⟨⟨Z1004,(R Z5209 u79 79),Z1004,Z1004⟩,⟨Z1956,(R Z5580 u112 112),Z1956,Z1956⟩,⟨Z2807,Z6564,Z2807,Z2807⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4268,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1327,Z5318,Z1327,Z1327⟩,⟨Z2241,(R (R Z5726 u96 96) u103 103),Z2241,Z2241⟩,⟨Z3032,(R Z7130 u108 108),Z3032,Z3032⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4492,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u29 Z1554 29),Z5419,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),(R Z5861 u60 60),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3326,(R Z7611 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z883,(R (R Z4631 u103 103) u112 112),Z883,Z883⟩,⟨Z1829,(R Z5510 u96 96),Z1829,Z1829⟩,⟨(R Z2652 u60 60),Z6220,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3633,(R (R Z7826 u64 64) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5226 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1998,(R Z5607 u96 96),Z1998,Z1998⟩,⟨(R u120 Z2872 120),Z6624,(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4309,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,Z5342,Z1370,Z1370⟩,⟨(R u109 Z2315 109),(R (R Z5746 u96 96) u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3079,Z7259,Z3079,Z3079⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4524 u96 96) u103 103),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5443 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6000,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z931,(R Z4675 u112 112),Z931,Z931⟩,⟨Z1851,(R (R Z5534 u96 96) u103 103),Z1851,Z1851⟩,⟨Z2674,(R Z6399 u64 64),Z2674,Z2674⟩,Z3672⟩,⟨⟨Z1138,(R (R Z5247 u79 79) u96 96),Z1138,Z1138⟩,⟨Z2083,(R Z5654 u96 96),Z2083,Z2083⟩,⟨(R u113 Z2934 113),Z6684,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1145 u88 88),(R Z5257 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5660 u60 60) u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2953,(R Z6708 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u8 Z160 8),Z4329,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1406,(R Z5355 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2322 109),Z5760,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z7353,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4532 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5451 u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6020,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3427,Z7735,Z3427,Z3427⟩⟩,⟨⟨Z941,(R (R Z4700 u60 60) u112 112),Z941,Z941⟩,⟨Z1863,(R Z5540 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R Z6424 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4199 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1199 u88 88),(R (R Z5282 u60 60) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2182,(R Z5690 u60 60),Z2182,Z2182⟩,⟨Z2988,Z6840,Z2988,Z2988⟩⟩,⟨⟨Z247,(R Z4401 u112 112),Z247,Z247⟩,⟨(R u29 Z1475 29),Z5381,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5806,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3183,(R Z7530 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z547 76),Z4568,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1759,Z5471,Z1759,Z1759⟩,⟨(R u113 Z2558 113),Z6092,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3501,(R Z7765 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z986,(R Z5194 u79 79),Z986,Z986⟩,⟨Z1936,(R Z5565 u103 103),Z1936,Z1936⟩,⟨(R u120 Z2772 120),(R (R Z6532 u64 64) u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4243 u60 60) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),(R Z5302 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,(R (R Z5714 u60 60) u96 96),Z2209,Z2209⟩,⟨Z3017,(R Z6900 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4450 u112 112),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1504 29),(R Z5403 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2457 u16 16),(R Z5837 u103 103),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3263,(R (R Z7587 u64 64) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z747 u16 16),(R Z4604 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R Z6168 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3589,(R Z7798 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z1018,(R (R Z5214 u79 79) u103 103),Z1018,Z1018⟩,⟨Z1966,Z5589,Z1966,Z1966⟩,⟨(R u120 Z2817 120),Z6580,(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4280,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1350,Z5325,Z1350,Z1350⟩,⟨(R Z2263 u60 60),(R Z5732 u96 96),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3038,(R (R Z7157 u64 64) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u65 Z440 65),(R Z4504 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1566 29),Z5425,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),Z5890,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R Z7689 u92 92),Z3339,Z3339⟩⟩,⟨⟨Z906,(R Z4647 u103 103),Z906,Z906⟩,⟨Z1834,Z5520,Z1834,Z1834⟩,⟨(R u120 Z2661 120),(R Z6252 u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3642,(R Z7848 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5232 u60 60) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2030,(R (R Z5627 u103 103) u112 112),Z2030,Z2030⟩,⟨(R u120 Z2883 120),(R Z6644 u108 108),(R u120 Z2883 120),(R u120 Z2883 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1154 24),(R (R Z5261 u79 79) u96 96),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2136,Z5666,Z2136,Z2136⟩,⟨(R Z2970 u60 60),(R Z6724 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z177,Z4343,Z177,Z177⟩,⟨(R Z1410 u92 92),Z5362,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2329,(R Z5781 u112 112),Z2329,Z2329⟩,⟨Z3105,Z7362,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4541 u60 60) u96 96),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1725,(R Z5455 u96 96),Z1725,Z1725⟩,⟨(R u49 Z2530 49),Z6036,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3462,(R Z7741 u108 108),Z3462,Z3462⟩⟩,⟨⟨Z960,(R Z4706 u112 112),Z960,Z960⟩,⟨(R Z1868 u108 108),Z5544,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2742,Z6440,Z2742,Z2742⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4212 u79 79) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5286 u79 79) u103 103),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R Z2186 u108 108),(R Z5695 u60 60),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2992,Z6848,Z2992,Z2992⟩⟩,⟨⟨(R u78 Z282 78),(R Z4409 u60 60),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1485 93),(R Z5385 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),(R Z5815 u60 60),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3207,(R Z7538 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4580 u60 60),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1765,(R Z5476 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6120,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3517,Z7772,Z3517,Z3517⟩⟩,⟨⟨(R u24 Z995 24),(R Z5199 u79 79),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1943,Z5571,Z1943,Z1943⟩,⟨(R u120 Z2776 120),(R Z6541 u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4251 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1304,(R (R Z5310 u60 60) u79 79),Z1304,Z1304⟩,⟨Z2215,(R Z5718 u96 96),Z2215,Z2215⟩,⟨(R Z3023 u60 60),(R Z7002 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4459 u60 60),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1531 93),(R (R Z5409 u60 60) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5844 u60 60) u112 112),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u120 Z3301 120),Z7591,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4616,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1822,Z5498,Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z6196,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,Z7810,Z3613,Z3613⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5219 u60 60) u79 79),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1974,Z5597,Z1974,Z1974⟩,⟨Z2828,Z6596,Z2828,Z2828⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4288,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1356 u92 92),Z5330,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2297 45),(R Z5737 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3045,Z7209,Z3045,Z3045⟩⟩,⟨⟨Z479,(R Z4515 u96 96),Z479,Z479⟩,⟨(R u93 Z1590 93),Z5430,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z5960,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3355,(R Z7697 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z922,(R Z4655 u112 112),Z922,Z922⟩,⟨Z1838,(R Z5524 u103 103),Z1838,Z1838⟩,⟨(R u120 Z2666 120),(R Z6268 u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3649⟩,⟨⟨(R u24 Z1098 24),(R (R Z5236 u79 79) u96 96),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u8 Z2037 8),(R Z5635 u60 60),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6656,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1186,(R (R Z5266 u79 79) u96 96),Z1186,Z1186⟩,⟨Z2150,(R Z5675 u112 112),Z2150,Z2150⟩,⟨Z2978,(R Z6747 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R Z190 u72 72),Z4363,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1415,(R Z5371 u96 96),Z1415,Z1415⟩,⟨(R u45 Z2334 45),(R Z5794 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7370 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z530,(R Z4546 u96 96),Z530,Z530⟩,⟨Z1733,(R (R Z5459 u96 96) u112 112),Z1733,Z1733⟩,⟨(R u113 Z2550 113),Z6064,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3467,(R Z7748 u108 108),Z3467,Z3467⟩⟩,⟨⟨Z970,(R Z4724 u60 60),Z970,Z970⟩,⟨Z1894,(R Z5556 u60 60),Z1894,Z1894⟩,⟨Z2754,(R Z6500 u92 92),Z2754,Z2754⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4220 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5291 u79 79) u103 103),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2191,(R Z5701 u112 112),Z2191,Z2191⟩,⟨Z2996,(R Z6856 u108 108),Z2996,Z2996⟩⟩,⟨⟨(R Z296 u72 72),Z4420,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1490 93),(R (R Z5392 u103 103) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R Z5822 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3234 u64 64),Z7542,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4591 u103 103),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1788,(R Z5481 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2588 49),Z6140,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3547,(R Z7778 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z999,(R Z5206 u79 79),Z999,Z999⟩,⟨Z1948,Z5576,Z1948,Z1948⟩,⟨Z2785,Z6552,Z2785,Z2785⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4260,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1321,Z5315,Z1321,Z1321⟩,⟨(R Z2238 u108 108),(R Z5723 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3029,Z7087,Z3029,Z3029⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4476,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1535 93),(R Z5416 u60 60),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2493 49),(R (R Z5854 u60 60) u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3320,Z7599,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4623 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1826,(R Z5506 u60 60),Z1826,Z1826⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6208 u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3619,(R Z7819 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z5223 u79 79),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1987,(R (R Z5603 u96 96) u112 112),Z1987,Z1987⟩,⟨(R u120 Z2868 120),Z6612,(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4296 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1360,(R Z5337 u60 60),Z1360,Z1360⟩,⟨(R u45 Z2312 45),(R Z5742 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3049,Z7251,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z488 76),(R Z4520 u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5438 u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R Z5988 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3393,(R (R Z7705 u92 92) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z926,Z4668,Z926,Z926⟩,⟨Z1847,Z5530,Z1847,Z1847⟩,⟨(R u120 Z2671 120),Z6284,(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3665⟩,⟨⟨(R u24 Z1111 24),(R (R Z5244 u60 60) u79 79),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u8 Z2048 8),(R Z5645 u112 112),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2927 113),(R Z6672 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4192 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1195 u88 88),(R (R Z5274 u60 60) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2157,(R (R Z5682 u103 103) u112 112),Z2157,Z2157⟩,⟨Z2984,(R Z6829 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z227 65),(R Z4379 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5376,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2361 109),Z5801,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3179 u64 64),Z7522,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z538,(R Z4552 u96 96),Z538,Z538⟩,⟨Z1750,Z5464,Z1750,Z1750⟩,⟨(R u113 Z2554 113),(R Z6076 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3493,Z7754,Z3493,Z3493⟩⟩,⟨⟨Z980,Z4730,Z980,Z980⟩,⟨Z1924,(R Z5560 u103 103),Z1924,Z1924⟩,⟨(R u120 Z2764 120),(R Z6516 u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4231 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),(R Z5297 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,(R Z5708 u96 96),Z2199,Z2199⟩,⟨Z3011,(R (R Z6868 u64 64) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R u8 Z308 8),Z4431,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1497 93),(R Z5398 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),(R (R Z5830 u103 103) u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3258,(R Z7546 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4596,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R Z1813 u103 103),(R Z5486 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),Z6152,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3575,Z7784,Z3575,Z3575⟩⟩,⟨⟨(R u24 Z1006 24),(R Z5210 u79 79),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1957,(R Z5584 u60 60),Z1957,Z1957⟩,⟨(R Z2808 u56 56),(R Z6567 u64 64),(R Z2808 u56 56),(R Z2808 u56 56)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4270 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1329,(R Z5319 u103 103),Z1329,Z1329⟩,⟨Z2243,(R (R (R Z5727 u96 96) u103 103) u112 112),Z2243,Z2243⟩,⟨Z3033,(R Z7145 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4495 u112 112),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u29 Z1555 29),(R Z5420 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2500 49),Z5862,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3330,(R Z7612 u108 108),Z3330,Z3330⟩⟩,⟨⟨Z894,(R (R Z4639 u60 60) u103 103),Z894,Z894⟩,⟨Z1830,(R Z5513 u103 103),Z1830,Z1830⟩,⟨(R (R Z2653 u56 56) u60 60),Z6224,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3635,(R (R Z7829 u64 64) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z1065,(R (R Z5227 u79 79) u103 103),Z1065,Z1065⟩,⟨Z1999,(R Z5614 u60 60),Z1999,Z1999⟩,⟨(R u120 Z2874 120),(R Z6628 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4310,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1380,Z5345,Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R (R Z5750 u60 60) u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3080,(R Z7264 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z4527 u96 96),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5445,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R Z6004 u108 108),Z2522,Z2522⟩,⟨Z3418,(R Z7725 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z932,(R Z4676 u112 112),Z932,Z932⟩,⟨Z1854,(R Z5535 u96 96),Z1854,Z1854⟩,⟨Z2678,(R Z6408 u92 92),Z2678,Z2678⟩,Z3675⟩,⟨⟨Z1140,(R Z5249 u79 79),Z1140,Z1140⟩,⟨(R u45 Z2084 45),(R (R Z5655 u96 96) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),(R Z6688 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29037 ok29037)
