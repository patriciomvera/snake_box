import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s38283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1024123) (lf 828739301008605196) (lf 57349)) (node (lf 6641602578041397330052) (lf 864790088998453300) (lf 1107986671322398776) (lf 6641602578041397330052)) (node (lf 2056363) (lf 954857687458938924) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 85222218137622) (lf 1728715) (lf 1728715))) (node (node (lf 900812293645844612) (lf 3473689) (lf 9002749779680795328532) (lf 900812293645844612)) (node (lf 7181033515) (lf 1135039058432458864) (lf 7181033515) (lf 7181033515)) (node (lf 1630279) (lf 8265006136212335362102) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 138004547862576) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013723795) (lf 3227975) (lf 891795194960723990) (lf 12013723795)) (node (lf 35737416622121) (lf 9298239962830412316700) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040648847) (lf 954875279644983372) (lf 16040648847) (lf 16040648847)) (node (lf 62129722466349) (lf 1099005862830047336) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 253979) (lf 3506559) (lf 9076843009546522525732) (lf 253979)) (node (lf 101717107957911) (lf 7822230227550390878248) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 1130494775330652172) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107241) (lf 7305658325498614562824) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1089541) (lf 9335178535360133824700) (lf 1098955282677628940) (lf 1089541)) (node (lf 127004935774343) (lf 918839888039215168) (lf 8781623065464292442182) (lf 127004935774343)) (node (lf 12953559197) (lf 7896026214343152943150) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 828752501791981604) (lf 15101305037) (lf 15101305037))) (node (node (lf 9887797112474035109892) (lf 3227941) (lf 891794095449096212) (lf 9887797112474035109892)) (node (lf 59926403915789) (lf 8855193845887406506012) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 8265105215404137693238) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 1130531062167699512) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136348821) (lf 3359063) (lf 8781695096670051434518) (lf 117110136348821)) (node (lf 12148170899) (lf 7379508364282998194206) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078755400) (lf 8855446079352376918102) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091565) (lf 5460866824533992112136) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 8117414155484147122316) (lf 1134996726765027356) (lf 891803991053746214) (lf 8117414155484147122316)) (node (lf 9076653869361651925142) (lf 8855337967672552390696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1130537656284774412) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564533) (lf 7969822176946659196936) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1351813) (lf 8389533793) (lf 738668409583337486) (lf 1351813)) (node (lf 31338833174537) (lf 963880277192015939) (lf 1071984262045827152) (lf 31338833174537)) (node (lf 4228243487) (lf 9298167915131978907694) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 91269867372582) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980775231620) (lf 3359023) (lf 9003056024455457079316) (lf 7527046286980775231620)) (node (lf 1062952877763674252) (lf 7822230220953321111580) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119310502125705) (lf 7896125303430559924288) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911015) (lf 1062958374113345606) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447049751) (lf 3342691) (lf 972867685371478052) (lf 47832447049751)) (node (lf 93091568025198314593337364) (lf 7822320294045380313118) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 1130493675550572552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503584177088541573222) (lf 6124985639985762959368) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1581215) (lf 89620801896478) (lf 1062950674377408560) (lf 1581215)) (node (lf 4362543145) (lf 6641611587432091074604) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 1130534357884059662) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 1107960283043332104) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 9076861011850404134926) (lf 10134610055)) (node (lf 92919941079177) (lf 1135023665269669972) (lf 9076870068527682142312) (lf 92919941079177)) (node (lf 581699) (lf 9298059832039456702516) (lf 581699) (lf 581699)) (node (lf 843811) (lf 1130537658029604902) (lf 843811) (lf 843811))) (node (node (lf 1433743) (lf 3473719) (lf 8560036930209727168534) (lf 1433743)) (node (lf 91277957943850287122169870) (lf 864776898818342940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162573) (lf 1008911878103760960) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789159081) (lf 134150821412944) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5972877333) (lf 3252619) (lf 9002902910864219226148) (lf 5972877333)) (node (lf 9002857885867424759956) (lf 1008893186406088734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 1130531058946473992) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584211049) (lf 8559964864919107715080) (lf 7584211049) (lf 7584211049))) (node (node (lf 1351717) (lf 900814488306475052) (lf 1071984262045827120) (lf 1351717)) (node (lf 417835) (lf 8265006130714777223212) (lf 417835) (lf 417835)) (node (lf 1007709) (lf 1130522263658627092) (lf 1007709) (lf 1007709)) (node (lf 974953) (lf 9002677717688710758412) (lf 974953) (lf 974953))))) (node (node (node (node (lf 90119) (lf 2056435) (lf 1071933684510490636) (lf 90119)) (node (lf 8412526040113556504708) (lf 1008905283517022260) (lf 8707908139066776682552) (lf 8412526040113556504708)) (node (lf 4362575925) (lf 8855446056262632734764) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 1130522263792844822) (lf 1663131) (lf 1663131))) (node (node (lf 11476770955) (lf 3440925) (lf 828743699055116308) (lf 11476770955)) (node (lf 11745452171) (lf 138546921832515) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 7822320307239519846454) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13134604257418583777316) (lf 138005084799024) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 1946329107) (lf 3457353) (lf 8781541974282720559126) (lf 1946329107)) (node (lf 62125695672361) (lf 7379454321087469649950) (lf 62125695672361) (lf 62125695672361)) (node (lf 130855441318030) (lf 1008918475173527628) (lf 130855441318030) (lf 130855441318030)) (node (lf 110016824881924623630434348) (lf 1130534364192292972) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1269899) (lf 774708756574732316) (lf 891803990382477350) (lf 1269899)) (node (lf 135802505339063) (lf 7084369471799921393704) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415303) (lf 1130504670935449612) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175186152) (lf 8707610875103090622472) (lf 16175186152) (lf 16175186152)))) (node (node (node (lf 1409392645) (lf 8523849841) (lf 9076842996352382992396) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 963875884313002048) (lf 9003056051943247773766) (lf 8486322024707362447522)) (node (lf 16980091061) (lf 8855301942174068244526) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 90170356006948) (lf 16980353237) (lf 16980353237))) (node (node (lf 10537246859) (lf 3211559) (lf 9002902902068126203924) (lf 10537246859)) (node (lf 90673421238059478307651596) (lf 7084324429206577840156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 9298167919530025418806) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 1130534360702631992) (lf 7986864231) (lf 7986864231))) (node (node (lf 954862087519248530) (lf 3359067) (lf 747687701318516772) (lf 954862087519248530)) (node (lf 16308920467) (lf 7527091324072197799966) (lf 16308920467) (lf 16308920467)) (node (lf 5839151123) (lf 1080981566769725526) (lf 5839151123) (lf 5839151123)) (node (lf 130307497500845) (lf 630578717843881992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10551816850382935736334) (lf 756694358199435294) (lf 972868784883367974) (lf 10551816850382935736334)) (node (lf 1515577) (lf 8855392010868080934952) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 738675560569667598) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576181) (lf 9076626821371245559816) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2617319431) (lf 925761) (lf 9002749776382260445198) (lf 2617319431)) (node (lf 26940786647049) (lf 109959619084355) (lf 1099008059235991632) (lf 26940786647049)) (node (lf 12953575599) (lf 7084369478396991160372) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 891803996086911014) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961448981879698046982) (lf 3211569) (lf 738672805482364950) (lf 9961448981879698046982)) (node (lf 26941189349391) (lf 810733703289798684) (lf 26941189349391) (lf 26941189349391)) (node (lf 15638012041) (lf 918839885556187200) (lf 15638012041) (lf 15638012041)) (node (lf 9076870068535266164902) (lf 1098987171132375110) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615985488007) (lf 3228009) (lf 1098968476816900132) (lf 100615985488007)) (node (lf 134702591025331) (lf 9298059819944828796958) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771155) (lf 1130494775062216712) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175194347) (lf 666607517010395144) (lf 16175194347) (lf 16175194347))) (node (node (lf 1843357) (lf 864783498371137576) (lf 108857020432432) (lf 1843357)) (node (lf 101717107974313) (lf 7084360466799689891884) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509781) (lf 747682760227078164) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975031351) (lf 8707908112678497615880) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13355901063) (lf 3293449) (lf 7305586274501646270484) (lf 13355901063)) (node (lf 128104447402121) (lf 1008923970718318659) (lf 128104447402121) (lf 128104447402121)) (node (lf 15369609417) (lf 7896161325630509187124) (lf 15369609417) (lf 15369609417)) (node (lf 1925349) (lf 101165472088112) (lf 1925349) (lf 1925349))) (node (node (lf 11745222791) (lf 3440955) (lf 891795194289455126) (lf 11745222791)) (node (lf 131403384971407) (lf 900805695837372444) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285601153036) (lf 8265096218100487585864) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1049465172316979368) (lf 1044953869060997208) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825377289) (lf 3449251) (lf 1062939679261327396) (lf 3825377289)) (node (lf 1499191) (lf 6420241649148895789096) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 1130534357481406472) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584210993) (lf 738665108900970504) (lf 7584210993) (lf 7584210993))) (node (node (lf 88255274378863047984037892) (lf 1080958479508570156) (lf 1108015258624950320) (lf 88255274378863047984037892)) (node (lf 1548467) (lf 7527172396562072010796) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 1130533258775068692) (lf 680011) (lf 680011)) (node (lf 7986815033) (lf 7969669056758351577100) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1335429) (lf 8389566557) (lf 8707691942095406694412) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 98966986276916) (lf 972886377069412422) (lf 88859811084653856798556166)) (node (lf 4094074925) (lf 1080958477025542188) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 1071941933532561430) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624500363) (lf 3359007) (lf 1062930883168043028) (lf 13624500363)) (node (lf 1417261) (lf 7379409283991684235292) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 9298059833138968330294) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 1130512370469748792) (lf 15638241445) (lf 15638241445))) (node (node (lf 5704491029) (lf 3244369) (lf 1044917583902015510) (lf 5704491029)) (node (lf 11216124835161333678120) (lf 7084324430306089467934) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53331750395977) (lf 8855401042256591503444) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873069) (lf 1108015261108060268) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10478164980977407000588) (lf 864776894858919964) (lf 1098969576328527910) (lf 10478164980977407000588)) (node (lf 100617327796375) (lf 7822284270745919422504) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164759) (lf 972862741059141644) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662547) (lf 891787497708060680) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10000343173) (lf 1040481) (lf 6124994650483552600078) (lf 10000343173)) (node (lf 1384489) (lf 1080969474624847936) (lf 9076870049835984470086) (lf 1384489)) (node (lf 1564735) (lf 900815591442022446) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 1044925283906158628) (lf 16980353181) (lf 16980353181))) (node (node (lf 10537246853) (lf 3424553) (lf 1062930883168305172) (lf 10537246853)) (node (lf 130303739125925) (lf 8855211860285916020764) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 1135007170112225334) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 1107986671658254392) (lf 7986798631) (lf 7986798631))) (node (node (lf 1237015) (lf 3490139) (lf 7969741127546529169444) (lf 1237015)) (node (lf 31339638579221) (lf 7379562407478526738462) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916691) (lf 1135030259856408672) (lf 14295916691) (lf 14295916691)) (node (lf 8855504637150434525356) (lf 7969624018563054534664) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 86441664369572064459407374) (lf 819744752982736926) (lf 8560262118987189125158) (lf 86441664369572064459407374)) (node (lf 3825655861) (lf 8855401018067335692328) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 891797947900542990) (lf 5973401673) (lf 5973401673)) (node (lf 139104664330421) (lf 8707754990291166740488) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 7305739393590442262542) (lf 4764852231)) (node (lf 57727112224777) (lf 1008918473160097859) (lf 8707908156658962727000) (lf 57727112224777)) (node (lf 12819226783) (lf 7527136372163099492404) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 972868789379727398) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10671480971) (lf 3375413) (lf 7969732112650693017622) (lf 10671480971)) (node (lf 34637904994319) (lf 8855256896282189807644) (lf 34637904994319) (lf 34637904994319)) (node (lf 7181279307) (lf 9298113881832055013440) (lf 7181279307) (lf 7181279307)) (node (lf 7047028777) (lf 118757658394704) (lf 7047028777) (lf 7047028777))) (node (node (lf 819742003734659206) (lf 3244397) (lf 7969822192339821985828) (lf 819742003734659206)) (node (lf 103916265447573) (lf 918821193858514974) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007239381) (lf 1130504670667014152) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175194287) (lf 9002677715489687502856) (lf 16175194287) (lf 16175194287))) (node (node (lf 1335331) (lf 1134999476013858856) (lf 1107994367903711280) (lf 1335331)) (node (lf 101717040857256) (lf 8264952087519248678956) (lf 101717040857256) (lf 101717040857256)) (node (lf 1008925627905638600) (lf 137998641790996) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 135805928259766) (lf 9003074032256896827400) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 4899020807) (lf 3326221) (lf 6125057704176870785044) (lf 4899020807)) (node (lf 128105521160329) (lf 117658683949142) (lf 128105521160329) (lf 128105521160329)) (node (lf 15369576581) (lf 963869284760207412) (lf 15369576581) (lf 15369576581)) (node (lf 1990887) (lf 138001997414448) (lf 1990887) (lf 1990887))) (node (node (lf 1171593) (lf 3350935) (lf 1071939182068629526) (lf 1171593)) (node (lf 855780147877691534) (lf 8855392004271011168284) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832738445) (lf 9298122893429356281928) (lf 14832738445) (lf 14832738445)) (node (lf 16040960235) (lf 1130537661385048152) (lf 16040960235) (lf 16040960235))) (node (node (lf 1261038683465875464) (lf 3391869) (lf 8560262117887677497380) (lf 1261038683465875464)) (node (lf 30239992635415) (lf 8264916056523206393896) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 1130538755527983112) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722695729) (lf 7969732104954111623176) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 95119098552453) (lf 94566456254508) (lf 8707755016679445807160) (lf 95119098552453)) (node (lf 1564851) (lf 8855337969871575646252) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 1130538756333289492) (lf 1810643) (lf 1810643)) (node (lf 958521) (lf 7305649320498383061004) (lf 958521) (lf 958521))))) (node (node (node (node (lf 1204363) (lf 1139548161054703836) (lf 9002902897670079692812) (lf 1204363)) (node (lf 96218610196615) (lf 1135007172595253302) (lf 1098987168514834502) (lf 96218610196615)) (node (lf 8389107757) (lf 8855247898978539700270) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 747687708499165220) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143932939) (lf 3490079) (lf 7969822183543728963604) (lf 42333143932939)) (node (lf 26941055082509) (lf 711654511487467548) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036103) (lf 918834387998048310) (lf 14430036103) (lf 14430036103)) (node (lf 2007269) (lf 972878684984377400) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670547) (lf 3424597) (lf 8560262110191096102934) (lf 117108525670547)) (node (lf 3557187603) (lf 7379481342685233922078) (lf 3557187603) (lf 3557187603)) (node (lf 1513262256791060552) (lf 1008922873220038740) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104396091621) (lf 1108016360619688046) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537312397) (lf 954848888547205148) (lf 7969822193439333613606) (lf 10537312397)) (node (lf 135802505322647) (lf 864783495888109608) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571270) (lf 1130533258238197772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 1062924286098276360) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074117765) (lf 8523620417) (lf 6125057700878335901710) (lf 11074117765)) (node (lf 57727112241189) (lf 1135012667535679552) (lf 1071975465952673872) (lf 57727112241189)) (node (lf 8523358271) (lf 954858786970566702) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 1130533259848810532) (lf 6510338079) (lf 6510338079))) (node (node (lf 13758603405) (lf 3391789) (lf 8560262109091584475156) (lf 13758603405)) (node (lf 130303739076749) (lf 9297942725255005323292) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564270279) (lf 8855337980866691924032) (lf 14564270279) (lf 14564270279)) (node (lf 15638257863) (lf 972886381565771846) (lf 15638257863) (lf 15638257863))) (node (node (lf 5838725143) (lf 3408225) (lf 9076545771971115532324) (lf 5838725143)) (node (lf 64325255864357) (lf 8265006123018195828766) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089988771796639890) (lf 698134917183275016) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1957999) (lf 9002641686692668473352) (lf 1957999) (lf 1957999))) (node (node (lf 8191210140077751713934) (lf 963857187447791646) (lf 891813885987192880) (lf 8191210140077751713934)) (node (lf 4362543157) (lf 1008898683964227624) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 972862741193359374) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513849524) (lf 1044909887320621064) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 9597689991) (lf 3293443) (lf 9076689875064563744782) (lf 9597689991)) (node (lf 57728185999369) (lf 963886874261880899) (lf 9076861052532334362712) (lf 57728185999369)) (node (lf 11806208975238779568176) (lf 8855301945472603127860) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 1062940781927301158) (lf 843877) (lf 843877))) (node (node (lf 11745222791) (lf 3506485) (lf 747680004737122326) (lf 11745222791)) (node (lf 34637770711055) (lf 7896071240443822080028) (lf 34637770711055) (lf 34637770711055)) (node (lf 1925323) (lf 9298122889031309770816) (lf 1925323) (lf 1925323)) (node (lf 128108608430249) (lf 129752774836304) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 963870386419851398) (lf 3285391) (lf 891802891542118436) (lf 963870386419851398)) (node (lf 103915996881045) (lf 8855401012569777553438) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 137997836746760) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974385) (lf 6789077433839769534472) (lf 1974385) (lf 1974385))) (node (node (lf 1351843) (lf 810742495423397932) (lf 130849266335792) (lf 1351843)) (node (lf 499763) (lf 7379562415175108132908) (lf 499763) (lf 499763)) (node (lf 123159866671304) (lf 1130512368053829652) (lf 123159866671304) (lf 123159866671304)) (node (lf 974965) (lf 6789068428839538032652) (lf 974965) (lf 974965)))) (node (node (node (lf 13490004103) (lf 3293455) (lf 738671708118220820) (lf 13490004103)) (node (lf 1044936279962468488) (lf 1135030262339436640) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 116561924391044) (lf 1080962875072053300) (lf 116561924391044) (lf 116561924391044)) (node (lf 1990819) (lf 138003205521456) (lf 1990819) (lf 1990819))) (node (node (lf 1543675923) (lf 3506497) (lf 7969822184643240591382) (lf 1543675923)) (node (lf 1071961176664227982) (lf 963856090620674076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13624729743) (lf 9298239987019668127816) (lf 13624729743) (lf 13624729743)) (node (lf 16040943787) (lf 1062977065811017832) (lf 16040943787) (lf 16040943787))) (node (node (lf 1261056277933637640) (lf 3359103) (lf 9076770951952484466724) (lf 1261056277933637640)) (node (lf 93696104730989123407855638) (lf 8264925063722461151272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511405016791359471638) (lf 698140415009931276) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584161873) (lf 9002749773083725561864) (lf 7584161873) (lf 7584161873))) (node (node (lf 125905424130181) (lf 1135002774548742190) (lf 1044936275599687736) (lf 125905424130181)) (node (lf 1466539) (lf 8855355984270085161004) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 85222217875478) (lf 1827027) (lf 1827027)) (node (lf 860217) (lf 9002749775282748817420) (lf 860217) (lf 860217)))))) (node (node (node (node (node (lf 90117) (lf 1040507) (lf 891789696731316236) (lf 90117)) (node (lf 8412526040113757855906) (lf 918833290969448500) (lf 8707836081472738623544) (lf 8412526040113757855906)) (node (lf 2056347) (lf 8265105209906579554348) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 137998776270870) (lf 2056403) (lf 2056403))) (node (node (lf 1138699) (lf 3490073) (lf 6789149498030877360148) (lf 1138699)) (node (lf 11745468587) (lf 131952335110256) (lf 11745468587) (lf 11745468587)) (node (lf 56630687899719) (lf 8855301946572114755638) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258149) (lf 130852286480432) (lf 7047258149) (lf 7047258149))) (node (node (lf 14161207443) (lf 3293511) (lf 7969885235038023893014) (lf 14161207443)) (node (lf 62125695688745) (lf 1080949680932519964) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040845455) (lf 963882478899740748) (lf 16040845455) (lf 16040845455)) (node (lf 59930162339885) (lf 1108013062084804712) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1286299) (lf 3539327) (lf 9076861023945032040484) (lf 1286299)) (node (lf 135802102669491) (lf 8264952085320225423400) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881991) (lf 85221546786828) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507124990184) (lf 747672310303211528) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 872488965) (lf 8523800687) (lf 8560262104693537964044) (lf 872488965)) (node (lf 100617059360903) (lf 918839882200670272) (lf 9002983994349209714758) (lf 100617059360903)) (node (lf 16980123837) (lf 8264961095818015064110) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 1130504672546062372) (lf 16980386013) (lf 16980386013))) (node (node (lf 9887797121270128132100) (lf 3260709) (lf 7969885233938512265236) (lf 9887797121270128132100)) (node (lf 90671650296583557193433100) (lf 756690507761254428) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453641) (lf 8855401025763917086774) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 1062950677531951160) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136283269) (lf 3408215) (lf 9003056025554968707094) (lf 117110136283269)) (node (lf 16308936883) (lf 8264952079822667284510) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 9298167937122211463254) (lf 1728595) (lf 1728595)) (node (lf 132507057627309) (lf 5534653800828964536328) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1302559) (lf 1134992876326379548) (lf 7969885243834116915238) (lf 1302559)) (node (lf 9076626847213796245654) (lf 8265060171711282511912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1107970729880502284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852433461) (lf 8560117987306438590472) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1105927) (lf 8389533761) (lf 7969732108252646506510) (lf 1105927)) (node (lf 57728185999399) (lf 1080973872671359048) (lf 1099005860212703312) (lf 57728185999399)) (node (lf 8523341871) (lf 1008901982499110958) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 137999849750566) (lf 1843423) (lf 1843423))) (node (node (lf 1171471) (lf 3408175) (lf 9076843000750429503508) (lf 1171471)) (node (lf 8707709974640019669132) (lf 7896017197248293535772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 8265060184905422045248) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 1130533262130511942) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615985488019) (lf 3424613) (lf 1044925280483147812) (lf 100615985488019)) (node (lf 93091568025198314593222676) (lf 7896107270340352737310) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308436063486623764) (lf 747672307484549128) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13503521126143666995246) (lf 666607514862911496) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1843359) (lf 86869874860062) (lf 1071957873766367280) (lf 1843359)) (node (lf 532537) (lf 7527055302971760164908) (lf 532537) (lf 532537)) (node (lf 6510288969) (lf 1107970730014720014) (lf 6510288969) (lf 6510288969)) (node (lf 8523800663) (lf 8560262102494514708488) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 6051207677487115059220) (lf 11208351879)) (node (lf 128104447402149) (lf 1135023662652096579) (lf 9076897090125446414440) (lf 128104447402149)) (node (lf 614467) (lf 900818889976905780) (lf 614467) (lf 614467)) (node (lf 876579) (lf 1107976778201088038) (lf 876579) (lf 876579))) (node (node (lf 96217938911371) (lf 3506487) (lf 8781397859094644441110) (lf 96217938911371)) (node (lf 91277957943849737030778894) (lf 7822320292945868685340) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12249124504285802504266) (lf 9298239982621621616704) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1080992019110461640) (lf 138005084799056) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3825393673) (lf 3375481) (lf 9076689887159191650340) (lf 3825393673)) (node (lf 9002839869819446395028) (lf 9298239963929923944478) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1062934733338279944) (lf 1761367) (lf 1761367)) (node (lf 62129856913489) (lf 8707538817509052563464) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29140078370853) (lf 918828892922937388) (lf 1108013059601662000) (lf 29140078370853)) (node (lf 1007659) (lf 8855301941074556616748) (lf 1007659) (lf 1007659)) (node (lf 778323) (lf 1044920335634071572) (lf 778323) (lf 778323)) (node (lf 974937) (lf 6051207673089068548108) (lf 974937) (lf 974937))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056427) (lf 1098955282677366796) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1008905279020490804) (lf 8781695115361749106744) (lf 1368103)) (node (lf 4362575917) (lf 9298167914032467279916) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 1044920335768289302) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13624254603) (lf 3473693) (lf 891794094777827348) (lf 13624254603)) (node (lf 15772016811) (lf 6198817663272125448220) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 7896107283534492270646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 135250333057072) (lf 15906709733) (lf 15906709733))) (node (node (lf 29139004465171) (lf 3391821) (lf 9002902903167637831702) (lf 29139004465171)) (node (lf 62126769446957) (lf 7527028273677414498334) (lf 62126769446957) (lf 62126769446957)) (node (lf 130856783528078) (lf 1080976069211586636) (lf 130856783528078) (lf 130856783528078)) (node (lf 110016824881924623227781164) (lf 1099008061853302892) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1286173) (lf 783715955829489692) (lf 91264834207782) (lf 1286173)) (node (lf 101717107859607) (lf 7379517376979811090472) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 891797947766325260) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175169768) (lf 8781397851398063046664) (lf 16175169768) (lf 16175169768)))) (node (node (node (lf 2483134469) (lf 8523849825) (lf 9076861010750892507148) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 963875879145463872) (lf 9076843028238220197958) (lf 8486285992611741450374)) (node (lf 12684992669) (lf 9298023799943902789678) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 137999715794980) (lf 14832803997) (lf 14832803997))) (node (node (lf 11610988683) (lf 3227943) (lf 9076689878363098628116) (lf 11610988683)) (node (lf 90673421238057828838834188) (lf 7379472334386467536924) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333810761) (lf 1008906380545622070) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 1098979474550980664) (lf 7449927751) (lf 7449927751))) (node (node (lf 954862087049461892) (lf 3391835) (lf 6789149506826970382372) (lf 954862087049461892)) (node (lf 8929043885775664726162) (lf 8264961087021922041886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438002440724053245970) (lf 1135024762298269782) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104127393965) (lf 6789032397843495747592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10551960965571011592206) (lf 774708756708950046) (lf 1044926379995037734) (lf 10551960965571011592206)) (node (lf 35737953558581) (lf 9298113868637915480104) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401685) (lf 1130493675953225742) (lf 5973401685) (lf 5973401685)) (node (lf 134706483601589) (lf 891787498379329544) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4764803079) (lf 794689) (lf 9076536752677232869390) (lf 4764803079)) (node (lf 57727649128485) (lf 954875282128011340) (lf 1108015258624950352) (lf 57727649128485)) (node (lf 12953575583) (lf 8264961099116549947444) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 1130512369261789222) (lf 1826975) (lf 1826975))) (node (node (lf 1215988393071165446) (lf 3244337) (lf 6789140491931134230550) (lf 1215988393071165446)) (node (lf 61026184060971) (lf 7379517370382741323804) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107668906121) (lf 7896161332227578953792) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 1130537660177088582) (lf 1908841) (lf 1908841))) (node (node (lf 118208171532423) (lf 3309929) (lf 1107975676205858852) (lf 118208171532423)) (node (lf 99517816152213) (lf 900806795349000222) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443416787) (lf 85221278351368) (lf 16443416787) (lf 16443416787)) (node (lf 132507192090799) (lf 7969660047360073564168) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 15101075613) (lf 864783491928686632) (lf 972886377069330480) (lf 15101075613)) (node (lf 106115288719529) (lf 7379508371979579588652) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311441764553) (lf 1130494775867523092) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805995245751) (lf 9003056017858387312648) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13356032135) (lf 3326217) (lf 675621313334919188) (lf 13356032135)) (node (lf 101716168319113) (lf 1080981565829988419) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758963845) (lf 8265096207105371308084) (lf 13758963845) (lf 13758963845)) (node (lf 1990885) (lf 101163324604464) (lf 1990885) (lf 1990885))) (node (node (lf 11745353871) (lf 3473723) (lf 82468741185558) (lf 11745353871)) (node (lf 105015105872015) (lf 918820094346887196) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906480331) (lf 9298113886230101524552) (lf 15906480331) (lf 15906480331)) (node (lf 1080992019110232232) (lf 1130531064315183192) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5972860937) (lf 3187075) (lf 1071946878650286116) (lf 5972860937)) (node (lf 31339772698647) (lf 7379472340983537303592) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 1098963530357309448) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129856716849) (lf 6789140484234552836104) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88255274414891845003001860) (lf 1080958476085649452) (lf 1108016358136594480) (lf 88255274414891845003001860)) (node (lf 1548459) (lf 7822320301741961707564) (lf 1548459) (lf 1548459)) (node (lf 1007699) (lf 1071941933398343700) (lf 1007699) (lf 1007699)) (node (lf 7986683961) (lf 6125057699778824273932) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1138823) (lf 8389566525) (lf 891789697402585100) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 98964502765620) (lf 1044943972181082182) (lf 88859811120682653817520134)) (node (lf 4094074909) (lf 1135001672554086444) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 1130534358420930582) (lf 6510321693) (lf 6510321693))) (node (node (lf 7453250302387237781643) (lf 3408159) (lf 1098959680723877908) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 7895918118056491204636) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512007) (lf 900819989488533558) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 101165472284728) (lf 16443613413) (lf 16443613413))) (node (node (lf 5704687637) (lf 3342675) (lf 1062931982679932950) (lf 5704687637)) (node (lf 11216124835161333661736) (lf 7527046288075924013086) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62127843418185) (lf 963886876946251860) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127639757) (lf 1108015258960576620) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10478164998020038606868) (lf 900805692213190684) (lf 1107976775717486630) (lf 10478164998020038606868)) (node (lf 135801968418983) (lf 8265006128515753967656) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976533143) (lf 1044920335097200652) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880275) (lf 74772159791112) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11074084997) (lf 1040449) (lf 675618012652552206) (lf 11074084997)) (node (lf 26940786663461) (lf 1080969471201927232) (lf 9076897071433748742214) (lf 26940786663461)) (node (lf 4362592311) (lf 8265060175009817395246) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1044925281758674980) (lf 1826911) (lf 1826911))) (node (node (lf 11610988677) (lf 3457321) (lf 1071938082557263892) (lf 11610988677)) (node (lf 130303739125901) (lf 9297933718055750565916) (lf 130303739125901) (lf 130303739125901)) (node (lf 12101532535098593321030) (lf 7822320312737077985344) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 6912794663) (lf 1130538758749208632) (lf 6912794663) (lf 6912794663))) (node (node (lf 2080563219) (lf 3539291) (lf 8560036937906308562980) (lf 2080563219)) (node (lf 29140480991253) (lf 7527136360068471586846) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 1135039055949430896) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368015970476) (lf 8559919828922833928200) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671546511) (lf 864780749256523806) (lf 8707836071577133973542) (lf 10671546511)) (node (lf 4362543159) (lf 963862687690440744) (lf 4362543159) (lf 4362543159)) (node (lf 729175) (lf 1130512367651176462) (lf 729175) (lf 729175)) (node (lf 134705544077493) (lf 9002902895471056437256) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2617434119) (lf 3195139) (lf 7969822180245194080270) (lf 2617434119)) (node (lf 31339370061833) (lf 1135019264605519939) (lf 8781695132953935151192) (lf 31339370061833)) (node (lf 1581121) (lf 7822284277342989189172) (lf 1581121) (lf 1581121)) (node (lf 15101321433) (lf 1130522264866586662) (lf 15101321433) (lf 15101321433))) (node (node (lf 11745222795) (lf 3391797) (lf 8560027923010472411158) (lf 11745222795)) (node (lf 61027123601455) (lf 819740902544556060) (lf 61027123601455) (lf 61027123601455)) (node (lf 1679563) (lf 954868682575216704) (lf 1679563) (lf 1679563)) (node (lf 108807456308923179341512744) (lf 138003205521488) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 963857191810515078) (lf 3342701) (lf 8560118002699601379364) (lf 963857191810515078)) (node (lf 101716973625493) (lf 8265096195010743402526) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 891797947497889800) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040943791) (lf 6051207670890045292552) (lf 16040943791) (lf 16040943791))) (node (node (lf 303139) (lf 92369916510248) (lf 118753162035248) (lf 303139)) (node (lf 105565532897448) (lf 810742499382820908) (lf 105565532897448) (lf 105565532897448)) (node (lf 123159866687700) (lf 828747553519894548) (lf 123159866687700) (lf 123159866687700)) (node (lf 135805928128694) (lf 9076861008551869251592) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 4899282953) (lf 3162383) (lf 738671705970737172) (lf 4899282953)) (node (lf 828755251310133384) (lf 117656200593475) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15369674957) (lf 8855446060660679245876) (lf 15369674957) (lf 15369674957)) (node (lf 1892515) (lf 10402529328) (lf 1892515) (lf 1892515))) (node (node (lf 1155209) (lf 3375425) (lf 1107967979624464406) (lf 1155209)) (node (lf 1071961176664260774) (lf 9298113862040845713436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15906480269) (lf 963880279876485192) (lf 15906480269) (lf 15906480269)) (node (lf 15906726091) (lf 1108004263508508699) (lf 15906726091) (lf 15906726091))) (node (node (lf 1261056275651919880) (lf 3416479) (lf 8707836070477622345764) (lf 1261056275651919880)) (node (lf 65424633258023) (lf 8855211866882985787432) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 698136016963354636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584194641) (lf 8560027915313891016712) (lf 7584194641) (lf 7584194641))) (node (node (lf 125905692598437) (lf 864786796906020910) (lf 8781541992974418231352) (lf 125905692598437)) (node (lf 1564843) (lf 900814491930394668) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 738675561106538518) (lf 1810635) (lf 1810635)) (node (lf 7852597337) (lf 738667310071709708) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1335435) (lf 1139548161054703804) (lf 9076689873965052117004) (lf 1335435)) (node (lf 127005338443943) (lf 100066497904694) (lf 1107994367903793222) (lf 127005338443943)) (node (lf 8389107741) (lf 9297969756748374245422) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 1130494776941264932) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217674763) (lf 3522847) (lf 8560117993903508357140) (lf 42334217674763)) (node (lf 59926672416805) (lf 6641584557038233780252) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789254) (lf 8265096208204882935862) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443547813) (lf 972878682836893752) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136283283) (lf 3473749) (lf 8707836062781040951318) (lf 117110136283283)) (node (lf 7717953587) (lf 8264925058224903012382) (lf 7717953587) (lf 7717953587)) (node (lf 1513271052884082760) (lf 9298239993616737894484) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507057823949) (lf 1130538762373087342) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12684861589) (lf 963856087936163868) (lf 8560118003799113007142) (lf 12684861589)) (node (lf 135801968320663) (lf 7822320299542938452008) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 1071941932861472780) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852679221) (lf 1098953083654111240) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1155205) (lf 1024113) (lf 738668407435853838) (lf 1155205)) (node (lf 31339370061863) (lf 105564056043584) (lf 1098997064119550032) (lf 31339370061863)) (node (lf 4228309039) (lf 8855401021365870575662) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 1071946881670430756) (lf 8523604055) (lf 8523604055))) (node (node (lf 13758734477) (lf 3440941) (lf 9002983966861419020308) (lf 13758734477)) (node (lf 846771849111306380) (lf 783712105525526556) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15638012103) (lf 9298059838636526469184) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 1130522267014070342) (lf 15638257831) (lf 15638257831))) (node (node (lf 5838921751) (lf 3514795) (lf 828752495148138532) (lf 5838921751)) (node (lf 64324987297813) (lf 8855301933377975222302) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 698136016694919176) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 8707502788712033533960) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302685) (lf 1008893184392585246) (lf 101160438923312) (lf 1302685)) (node (lf 3825639465) (lf 9298239969427482083368) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 1044920335231418382) (lf 5973385289) (lf 5973385289)) (node (lf 1103514964915290292) (lf 1062924286098538504) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10134560903) (lf 3326211) (lf 1062927584633421838) (lf 10134560903)) (node (lf 89464347826474012186542088) (lf 1008922875703066708) (lf 8781713156148537688168) (lf 89464347826474012186542088)) (node (lf 12953575609) (lf 9298023803242437673012) (lf 12953575609) (lf 12953575609)) (node (lf 876645) (lf 1130533259983028262) (lf 876645) (lf 876645))) (node (node (lf 1171591) (lf 3359031) (lf 6789149499130388987926) (lf 1171591)) (node (lf 61026049777679) (lf 8265006121918684200988) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 963875881829974080) (lf 1663115) (lf 1663115)) (node (lf 132506789388489) (lf 138004547862608) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7896026205551422750854) (lf 3342703) (lf 7969885242734605287460) (lf 7896026205551422750854)) (node (lf 134702322458773) (lf 963857190132301854) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482325) (lf 972862740790706184) (lf 16443482325) (lf 16443482325)) (node (lf 62129856946281) (lf 7305586267904576503816) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1368227) (lf 864785697394393132) (lf 1044953867785797680) (lf 1368227)) (node (lf 499755) (lf 7527136367765052981292) (lf 499755) (lf 499755)) (node (lf 778333) (lf 85222083919892) (lf 778333) (lf 778333)) (node (lf 7986913385) (lf 7305577262904345001996) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11342520453) (lf 3375385) (lf 7969732111551181389844) (lf 11342520453)) (node (lf 1044936279962452104) (lf 1135030259721961539) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 125358017413252) (lf 1135006070600597556) (lf 125358017413252) (lf 125358017413252)) (node (lf 1089999768121016482) (lf 127553751547952) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 10134659219) (lf 3547567) (lf 8560117995003019984918) (lf 10134659219)) (node (lf 26941189365801) (lf 8855446047466539712540) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040681615) (lf 1080973870188331080) (lf 16040681615) (lf 16040681615)) (node (lf 9224444023324234301610) (lf 1130533264412213352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1261056277933621256) (lf 3383707) (lf 8707908128071660404772) (lf 1261056277933621256)) (node (lf 93696104703966975552176150) (lf 8855220874082240544808) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215052822) (lf 738675560435449868) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584161841) (lf 9076536749378697986056) (lf 7584161841) (lf 7584161841))) (node (node (lf 99517413499013) (lf 95668451393582) (lf 1062950674377605176) (lf 99517413499013)) (node (lf 1466523) (lf 918828890439909420) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 828744803063103510) (lf 1827019) (lf 1827019)) (node (lf 729145) (lf 9076536751577721241612) (lf 729145) (lf 729145)))))) (node (node (node (node (node (lf 286725) (lf 1007723) (lf 76971183046668) (lf 286725)) (node (lf 8412490009117514285188) (lf 954862087988478004) (lf 8781623057767711047736) (lf 8412490009117514285188)) (node (lf 9224227824150015983770) (lf 8855401020266358947884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 972862741730230294) (lf 1728667) (lf 1728667))) (node (node (lf 1006739467) (lf 3375389) (lf 747678907372978196) (lf 1006739467)) (node (lf 11611234443) (lf 131949851967555) (lf 11611234443) (lf 11611234443)) (node (lf 47833655336967) (lf 9298023804341949300790) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315693605) (lf 138004682096688) (lf 7315693605) (lf 7315693605))) (node (node (lf 7748434236364146507923) (lf 3342663) (lf 8560181045397803286550) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 1134992876461064220) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783528134) (lf 8855446073854818779212) (lf 130856783528134) (lf 130856783528134)) (node (lf 68726792233005) (lf 1130538761970434152) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1302683) (lf 98966985793588) (lf 9076870031144286797860) (lf 1302683)) (node (lf 105015777091751) (lf 9297969753449839362088) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653084887) (lf 137998104920076) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507124990184) (lf 7969741112153366380552) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1409359877) (lf 115457101795695841518534718) (lf 8707836057283482812428) (lf 1409359877)) (node (lf 127005875364007) (lf 954868685058244672) (lf 9076770970644182138950) (lf 127005875364007)) (node (lf 12685058221) (lf 819750798149206062) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 891802896575283236) (lf 15101304989) (lf 15101304989))) (node (node (lf 9887797121271134789642) (lf 3309861) (lf 8560181044298291658772) (lf 9887797121271134789642)) (node (lf 90673421238059478307651620) (lf 6420241642551826022428) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333745223) (lf 963870384271835190) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 1130533261190987832) (lf 7047274567) (lf 7047274567))) (node (node (lf 810733704834072708) (lf 3424599) (lf 9076843001849941131286) (lf 810733704834072708)) (node (lf 12282388627) (lf 810734802801426462) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 1008923972731666518) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590605) (lf 6051162634893771505672) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 34636696838159) (lf 89620667678748) (lf 8560181054193896308774) (lf 34636696838159)) (node (lf 9076653869361651826838) (lf 918826691416653864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1130538755796418572) (lf 1777753) (lf 1777753)) (node (lf 112434676543674628493180980) (lf 8707691939896383438856) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1006706695) (lf 8389402689) (lf 8560027918612425900046) (lf 1006706695)) (node (lf 57727112241161) (lf 1135017068199903304) (lf 1108013059601662032) (lf 57727112241161)) (node (lf 8523341855) (lf 1080959576537169966) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 828753601303609382) (lf 15101321375) (lf 15101321375))) (node (node (lf 25840603750411) (lf 3457327) (lf 9076861015148939018260) (lf 25840603750411)) (node (lf 1062952877763625100) (lf 8264952078723155656732) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15638143177) (lf 8855355995265201438784) (lf 15638143177) (lf 15638143177)) (node (lf 16577781927) (lf 1071965573368102982) (lf 16577781927) (lf 16577781927))) (node (node (lf 118208171532435) (lf 3178857) (lf 1062939679261065252) (lf 118208171532435)) (node (lf 101716973740197) (lf 8265042151815214858270) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262711230484) (lf 747682759421771784) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 13503584177088541573166) (lf 6789068426640514777096) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 15101075615) (lf 774711505823563816) (lf 1098979471933243440) (lf 15101075615)) (node (lf 466985) (lf 8264925065921484406828) (lf 466985) (lf 466985)) (node (lf 794713) (lf 1130538755930636302) (lf 794713) (lf 794713)) (node (lf 8523800631) (lf 8707836055084459556872) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 675621311187435540) (lf 13355835527)) (node (lf 101716168335497) (lf 116559172321364) (lf 9076870070726705397868) (lf 101716168335497)) (node (lf 680003) (lf 8265060178308352278580) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1130538757541249062) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911367) (lf 3359035) (lf 9076545764274534137878) (lf 96217938911367)) (node (lf 96218744414351) (lf 8265042150715703230492) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052440094493458444) (lf 1080969472141819968) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1080992019110461608) (lf 138005219033168) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5972877321) (lf 3408249) (lf 972867685371740196) (lf 5972877321)) (node (lf 9002857884217955877012) (lf 1080950780444147742) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 1130533257969762312) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856913457) (lf 9002686722688942260232) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29140078338053) (lf 963864889196724268) (lf 1071986461069115440) (lf 29140078338053)) (node (lf 94905178124558540946620442) (lf 9298023798844391161900) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 1130531059751780372) (lf 778315) (lf 778315)) (node (lf 974905) (lf 675616913140924428) (lf 974905) (lf 974905))))) (node (node (node (node (lf 1106053) (lf 2072701) (lf 7305739392490930634764) (lf 1106053)) (node (lf 30239724216359) (lf 1080962877555081268) (lf 8781713129760258621496) (lf 30239724216359)) (node (lf 4362575901) (lf 1008900882987483180) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1130531059885998102) (lf 1810525) (lf 1810525))) (node (node (lf 11476787339) (lf 3490077) (lf 81369229557780) (lf 11476787339)) (node (lf 15771984011) (lf 6641539521041959993372) (lf 15771984011) (lf 15771984011)) (node (lf 12027736550504384708614) (lf 8265042165009354391606) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443580645) (lf 138005219033136) (lf 16443580645) (lf 16443580645))) (node (node (lf 1946329093) (lf 3457357) (lf 9076689879462610255894) (lf 1946329093)) (node (lf 62126769446953) (lf 8264898036627138740254) (lf 62126769446953) (lf 62126769446953)) (node (lf 130856783495310) (lf 1135019264740130892) (lf 130856783495310) (lf 130856783495310)) (node (lf 139104396091627) (lf 1130537662727225452) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 33537050976269) (lf 810737553593761820) (lf 972868784883105830) (lf 33537050976269)) (node (lf 135802102669479) (lf 8264961092519480180776) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 1130512367516958732) (lf 135804250415255) (lf 135804250415255)) (node (lf 1990771) (lf 9002758780282980319240) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2483200005) (lf 8523849793) (lf 6051198666989325418510) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 1008911880586788928) (lf 9003074066341757288518) (lf 8486322021408760414342)) (node (lf 16980091053) (lf 864786794422992942) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 972867689868099620) (lf 16980353229) (lf 16980353229))) (node (node (lf 13758472331) (lf 3309863) (lf 972858889278717972) (lf 13758472331)) (node (lf 90673421238059478307602444) (lf 7527046286976412385308) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933703852041) (lf 9298239977124063477814) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 1130537659237564472) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230220957683957892) (lf 3440987) (lf 7305658340891777351716) (lf 7822230220957683957892)) (node (lf 1482805) (lf 8855256897381701435422) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 9298240000213807661152) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167116) (lf 7305541231908302716936) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10551960982613777399830) (lf 783715955963707422) (lf 1062940778772955174) (lf 10551960982613777399830)) (node (lf 31339772813353) (lf 954855488435683368) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288983) (lf 747682759824424974) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461525) (lf 7969885227341442498568) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1543626759) (lf 7584096321) (lf 6789149494732342476814) (lf 1543626759)) (node (lf 31338833158153) (lf 963882476215304259) (lf 1108016358136594512) (lf 31338833158153)) (node (lf 12819292335) (lf 819754096684089396) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 91269867634726) (lf 1843297) (lf 1843297))) (node (node (lf 1215997189164187654) (lf 3309873) (lf 7305649325995941199894) (lf 1215997189164187654)) (node (lf 26941189316623) (lf 7896026204447548293148) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044953874296258696) (lf 8265096213702441074752) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584161865) (lf 1107994370387132486) (lf 7584161865) (lf 7584161865))) (node (node (lf 118209782210711) (lf 3342697) (lf 7305739405685070168100) (lf 118209782210711)) (node (lf 134702322573477) (lf 7896125284738862252062) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916693) (lf 137997836484616) (lf 14295916693) (lf 14295916693)) (node (lf 16175194343) (lf 8559955857719852957704) (lf 16175194343) (lf 16175194343))) (node (node (lf 1843393) (lf 1008898686447255592) (lf 1062958370958917680) (lf 1843393)) (node (lf 106115288703145) (lf 7527082324569524437036) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622509769) (lf 85222083657748) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805189939383) (lf 9076842994153359736840) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 7305658333200028598407) (lf 3195149) (lf 7969669061156398088212) (lf 7305658333200028598407)) (node (lf 128105521160357) (lf 1135024764781297750) (lf 128105521160357) (lf 128105521160357)) (node (lf 15369674953) (lf 954862085505450036) (lf 15369674953) (lf 15369674953)) (node (lf 1876131) (lf 138001057775664) (lf 1876131) (lf 1876131))) (node (node (lf 9597722761) (lf 3506491) (lf 972859988790083606) (lf 9597722761)) (node (lf 131404458746023) (lf 7896161312436369653788) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980237) (lf 954873080621727816) (lf 13758980237) (lf 13758980237)) (node (lf 1080992018976014504) (lf 1062968269717995608) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5973155861) (lf 3219847) (lf 1098968476817162276) (lf 5973155861)) (node (lf 65424767508519) (lf 7527046293573482151976) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907527) (lf 1130537656016338952) (lf 65427317907527) (lf 65427317907527)) (node (lf 7584194665) (lf 7305649318299359805448) (lf 7584194665) (lf 7584194665))) (node (node (lf 88255274414894044026257412) (lf 1135001675037114412) (lf 891813886658396216) (lf 88255274414894044026257412)) (node (lf 1548443) (lf 7896107278036934131756) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 1130534358286712852) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 958569) (lf 738667307924226060) (lf 958569) (lf 958569))))) (node (node (node (node (lf 1204359) (lf 114852565098911132447113276) (lf 7969885229540465754124) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 864791194952532022) (lf 1062958370958999622) (lf 88859811120685952352403462)) (node (lf 8389107765) (lf 7084360467899201519662) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 1107970730551590934) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3440927) (lf 7305739396888977145876) (lf 1155085)) (node (lf 24741897609229) (lf 8264852999531353325596) (lf 24741897609229) (lf 24741897609229)) (node (lf 118210990497927) (lf 7896125297933001785398) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941733) (lf 101163324801080) (lf 1941733) (lf 1941733))) (node (node (lf 46732801187861) (lf 3375445) (lf 1071939182068891670) (lf 46732801187861)) (node (lf 1466419) (lf 8264916051025648255006) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 8855446078252865290324) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639725) (lf 1130538762238869612) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10478164998020038606860) (lf 900805692213452828) (lf 7305739406784581795878) (lf 10478164998020038606860)) (node (lf 105015642742935) (lf 8855301938875533361192) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 1130531059214909452) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577880243) (lf 972852292208689160) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1122437) (lf 8523751521) (lf 6789077437138304417806) (lf 1122437)) (node (lf 31338833174565) (lf 1135012667535654947) (lf 1044953867785797712) (lf 31338833174565)) (node (lf 4362592303) (lf 918829989951537198) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1130531060825522212) (lf 6510338135) (lf 6510338135))) (node (node (lf 13758472325) (lf 3506473) (lf 1098959680724140052) (lf 13758472325)) (node (lf 103915460010125) (lf 774704906270769180) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101460473106039095304) (lf 7896107289032050409536) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040927463) (lf 108862053679174) (lf 16040927463) (lf 16040927463))) (node (node (lf 5838659603) (lf 3318163) (lf 8707610890496253411364) (lf 5838659603)) (node (lf 64324987412517) (lf 7822284265248361283614) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 10402881584) (lf 14430134419) (lf 14430134419)) (node (lf 9298226494919463764140) (lf 8707493781512778776584) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12819095703) (lf 864777994370547742) (lf 8707908129171172032550) (lf 12819095703)) (node (lf 3825655849) (lf 8855446054063609479208) (lf 3825655849) (lf 3825655849)) (node (lf 53332287332425) (lf 85221681266702) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513980628) (lf 9076689871766028861448) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 9076626824669780443150) (lf 4764917767)) (node (lf 57728186064937) (lf 112161125810252) (lf 9003056061838852423768) (lf 57728186064937)) (node (lf 4362575921) (lf 7896071253637961613364) (lf 4362575921) (lf 4362575921)) (node (lf 15101305049) (lf 1044926383417786406) (lf 15101305049) (lf 15101305049))) (node (node (lf 1171595) (lf 3424565) (lf 8781388851895389683734) (lf 1171595)) (node (lf 61026184060943) (lf 7379562406379015110684) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 8265105220901695832128) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 127553751547984) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 963870386419851410) (lf 3162479) (lf 8707691955289546227748) (lf 963870386419851410)) (node (lf 134702591025317) (lf 954849990877544478) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443449557) (lf 1130512367248523272) (lf 16443449557) (lf 16443449557)) (node (lf 16040911023) (lf 6124994647185017716744) (lf 16040911023) (lf 16040911023))) (node (node (lf 319523) (lf 783720904101576748) (lf 127550328799280) (lf 319523)) (node (lf 105565532881064) (lf 8264961094718503436332) (lf 105565532881064) (lf 105565532881064)) (node (lf 119311374647496) (lf 828743703551475732) (lf 119311374647496) (lf 119311374647496)) (node (lf 1112522164304265398) (lf 9003083039456151584776) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9740205152082650513412) (lf 3211535) (lf 6789140490831622602772) (lf 9740205152082650513412)) (node (lf 1044936279962468516) (lf 1080987066810892384) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14295867525) (lf 9298167918430513791028) (lf 14295867525) (lf 14295867525)) (node (lf 1990891) (lf 16844980272) (lf 1990891) (lf 1990891))) (node (node (lf 9530605704) (lf 3408193) (lf 7305739397988488773654) (lf 9530605704)) (node (lf 1071952929991475342) (lf 954848891365916700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097464460) (lf 9298167929425630068808) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726059) (lf 1108004265991782488) (lf 15906726059) (lf 15906726059))) (node (node (lf 1261056277933637652) (lf 3506557) (lf 8781623046772594769956) (lf 1261056277933637652)) (node (lf 65424633159703) (lf 6715398561528040243240) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 698139315498287116) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584194609) (lf 8707601867903835865096) (lf 7584194609) (lf 7584194609))) (node (node (lf 99517145063557) (lf 900815593925050414) (lf 9076689898154307928120) (lf 99517145063557)) (node (lf 1564827) (lf 7822338316140471222316) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 747682760361295894) (lf 2056413) (lf 2056413)) (node (lf 7852597305) (lf 7969732107153134878732) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1335443) (lf 1139548161054572732) (lf 972854491232206860) (lf 1335443)) (node (lf 100616656707719) (lf 900825489529700416) (lf 8560262136579375169606) (lf 100616656707719)) (node (lf 12953559221) (lf 810743598894448686) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 90170355744804) (lf 8389369885) (lf 8389369885))) (node (node (lf 42333143932933) (lf 3178789) (lf 8707691946493453205524) (lf 42333143932933)) (node (lf 59926672416781) (lf 7822176177757792567324) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 8855392018564662329398) (lf 1646665) (lf 1646665)) (node (lf 1876133) (lf 1130522266074546232) (lf 1876133) (lf 1876133))) (node (node (lf 99516339626117) (lf 3490133) (lf 9076770944255903072278) (lf 99516339626117)) (node (lf 92487031301390908245950482) (lf 783713205037154334) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513271053890756684) (lf 1080980467258097748) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507057823917) (lf 1108019659154571380) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12684861581) (lf 1008895937198424092) (lf 8781478932684030279718) (lf 12684861581)) (node (lf 7010591510958326464662) (lf 7896107275837910876200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1130534357749841932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566549) (lf 7305739390291907379208) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 11074183301) (lf 1024097) (lf 6789140487533087719438) (lf 11074183301)) (node (lf 26940786663433) (lf 105561572532288) (lf 1108004263508508752) (lf 26940786663433)) (node (lf 4228309023) (lf 963865986225324078) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1098968479434702884) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293049477) (lf 3457325) (lf 9076770943156391444500) (lf 95118293049477)) (node (lf 1062952877763674276) (lf 7084360458003596869660) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13490512009) (lf 900825487046672448) (lf 13490512009) (lf 13490512009)) (node (lf 16577847527) (lf 1044943975603830854) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238650327059) (lf 3162467) (lf 891802890870849572) (lf 30238650327059)) (node (lf 93089501971846011145191444) (lf 9298023791147809767454) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308438262711230546) (lf 698139315229851656) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69826438324271) (lf 5534689829625983565832) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12953313437) (lf 1080953531370700830) (lf 972878680487821360) (lf 12953313437)) (node (lf 3825639465) (lf 1080956278002286632) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 1062934733740933134) (lf 5973385289) (lf 5973385289)) (node (lf 9298262528114529304756) (lf 1071931485487497224) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 8707908115977032499214) (lf 11208302727)) (node (lf 89464347826477860678565896) (lf 1008922871206674499) (lf 9003074085033454960744) (lf 89464347826477860678565896)) (node (lf 12953559225) (lf 864790092957876276) (lf 12953559225) (lf 12953559225)) (node (lf 876647) (lf 1071947981182058534) (lf 876647) (lf 876647))) (node (node (lf 11745353871) (lf 3408183) (lf 7305658333195195957270) (lf 11745353871)) (node (lf 91276186993368266130636814) (lf 8855301932278463594524) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 8855446067257749012544) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 130852286480464) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1543675913) (lf 3482023) (lf 8560181053094384680996) (lf 1543675913)) (node (lf 6936804533563976614036) (lf 8855446048566051340318) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832803989) (lf 1130522262853320712) (lf 14832803989) (lf 14832803989)) (node (lf 62129856946257) (lf 675614716265152520) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1400995) (lf 864785690951942188) (lf 1062968266563715120) (lf 1400995)) (node (lf 516147) (lf 7822284272944942678060) (lf 516147) (lf 516147)) (node (lf 761939) (lf 972862741596012564) (lf 761939) (lf 761939)) (node (lf 7986913369) (lf 666609716033650700) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 13490004101) (lf 3408153) (lf 8560027921910960783380) (lf 13490004101)) (node (lf 1400875) (lf 123156242088032) (lf 1400875) (lf 1400875)) (node (lf 125358554284164) (lf 7379562420672666271798) (lf 125358554284164) (lf 125358554284164)) (node (lf 1876069) (lf 138004279394352) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3162439) (lf 8707691947592964833302) (lf 12013707411)) (node (lf 35737416622125) (lf 9298167905236374257692) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845511) (lf 1135017065716875336) (lf 16040845511) (lf 16040845511)) (node (lf 1941613) (lf 1071984265065775208) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 3408255) (lf 8781695104366632828964) (lf 1269787)) (node (lf 93696104730989123407757334) (lf 783718702595293224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 1130493675819008012) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129454063665) (lf 747672308155727880) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 125906229502117) (lf 819754099167117364) (lf 1071957873766563896) (lf 125906229502117)) (node (lf 2056371) (lf 8265096202707324796972) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 891797948437413910) (lf 2056415) (lf 2056415)) (node (lf 7047159865) (lf 6789149493632830849036) (lf 7047159865) (lf 7047159865)))))) (node (node (node (node (node (lf 548869) (lf 2072827) (lf 972854491231944716) (lf 548869)) (node (lf 8412526037914533249156) (lf 963869287243235380) (lf 9076770962947600744504) (lf 8412526037914533249156)) (node (lf 1548349) (lf 963864886713696300) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 972859991139221526) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 3391773) (lf 9002758786880050085908) (lf 9597722763)) (node (lf 15772000427) (lf 138549404876924) (lf 15772000427) (lf 15772000427)) (node (lf 12027664485213765386246) (lf 864791192469504054) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564517) (lf 134150821412912) (lf 7852564517) (lf 7852564517))) (node (node (lf 1220629) (lf 3408201) (lf 8707754997987748134934) (lf 1220629)) (node (lf 35737416605737) (lf 7084306415907579953182) (lf 35737416605737) (lf 35737416605737)) (node (lf 122059348295822) (lf 9298167931624653324364) (lf 122059348295822) (lf 122059348295822)) (node (lf 110016382146554406048989228) (lf 1071986464089030764) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1269907) (lf 711654507528044572) (lf 828753594659766310) (lf 1269907)) (node (lf 105015777091735) (lf 810740300359565352) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881943) (lf 828747552983023628) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175186156) (lf 8560036922513145774088) (lf 16175186156) (lf 16175186156)))) (node (node (node (lf 2483101701) (lf 1040509) (lf 8707908114877520871436) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 954868679756505152) (lf 8707908146763358076998) (lf 6715398561535624495238)) (node (lf 12685058205) (lf 8265006131814288850990) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 1130512369127571492) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887797121271134789636) (lf 3162407) (lf 8707754996888236507156) (lf 9887797121271134789636)) (node (lf 90673421184014633310388236) (lf 6641602571436743295004) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933166964745) (lf 8855446061760190873654) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 1071957876786708536) (lf 7047274535) (lf 7047274535))) (node (node (lf 954848892909928580) (lf 3539287) (lf 9076861016248450646038) (lf 954848892909928580)) (node (lf 16308953267) (lf 7379517371482252951582) (lf 16308953267) (lf 16308953267)) (node (lf 7718232147) (lf 9298239994716249522262) (lf 7718232147) (lf 7718232147)) (node (lf 139104127590573) (lf 6124949611188743929864) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 52228882882575) (lf 85770363232284) (lf 9076689888258703278118) (lf 52228882882575)) (node (lf 9076653868811560468630) (lf 8265096200508301541416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 698140415144149006) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664576213) (lf 9002839845076273135624) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1543577607) (lf 925793) (lf 8781388847497343172622) (lf 1543577607)) (node (lf 31339370061861) (lf 109962102554696) (lf 1071986461069115472) (lf 31339370061861)) (node (lf 12953575607) (lf 1135002772065714222) (lf 12953575607) (lf 12953575607)) (node (lf 1827031) (lf 1130504672680280102) (lf 1827031) (lf 1827031))) (node (node (lf 25840603750407) (lf 3178801) (lf 6125057705276382412822) (lf 25840603750407)) (node (lf 1433647) (lf 9297969746852769595420) (lf 1433647) (lf 1433647)) (node (lf 14564270217) (lf 9298077853035035983936) (lf 14564270217) (lf 14564270217)) (node (lf 15503777959) (lf 1130534361642156102) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782145171) (lf 3211625) (lf 1071946878650023972) (lf 118209782145171)) (node (lf 101716973740181) (lf 8855337962174994251806) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564368595) (lf 747672313188892680) (lf 14564368595) (lf 14564368595)) (node (lf 13503584177088541540398) (lf 7305577260705321746440) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1581213) (lf 783718705078321192) (lf 1107986671322202160) (lf 1581213)) (node (lf 106115288719541) (lf 783720901618548780) (lf 106115288719541) (lf 106115288719541)) (node (lf 729161) (lf 738675560972320788) (lf 729161) (lf 729161)) (node (lf 7986667575) (lf 8781623031379431981064) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208417415) (lf 3227913) (lf 6789077440436839301140) (lf 11208417415)) (node (lf 128105521160359) (lf 116556688949315) (lf 9076897092324469669996) (lf 128105521160359)) (node (lf 14295867593) (lf 918833288486420532) (lf 14295867593) (lf 14295867593)) (node (lf 1892581) (lf 101158828245019) (lf 1892581) (lf 1892581))) (node (node (lf 10671480967) (lf 3391803) (lf 828744798566744086) (lf 10671480967)) (node (lf 131403384971431) (lf 9298059818845317169180) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 1135012667670364224) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855486620552901755048) (lf 1044953871208480856) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5973155863) (lf 3424633) (lf 1044925280483409956) (lf 5973155863)) (node (lf 9002857885867424645268) (lf 1134993975972691998) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 1071941932593037320) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211025) (lf 6125057697579801018376) (lf 7584211025) (lf 7584211025))) (node (node (lf 88253503491431971867082756) (lf 1008900885470511148) (lf 1099008059235991600) (lf 88253503491431971867082756)) (node (lf 1564861) (lf 864785694911365164) (lf 1564861) (lf 1564861)) (node (lf 1007711) (lf 1062934734143586324) (lf 1007711) (lf 1007711)) (node (lf 7986815065) (lf 6789077436038792790028) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1204357) (lf 8389566573) (lf 7969822179145682452492) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1135006073083625524) (lf 9076861034940148318264) (lf 88858040197222780681601030)) (node (lf 8389140541) (lf 9298239971626505338924) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 1062934734277804054) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624270987) (lf 3522845) (lf 972858889278455828) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 7084261378811794538524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430052551) (lf 8855337975369133785142) (lf 14430052551) (lf 14430052551)) (node (lf 1908965) (lf 891813891691561016) (lf 1908965) (lf 1908965))) (node (node (lf 3557007381) (lf 3178833) (lf 972859988790345750) (lf 3557007381)) (node (lf 11216124826914795126824) (lf 756691607272882206) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1071978770662473870) (lf 8265105231896812109908) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057873101) (lf 1108015258624950299) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10478020865789331144716) (lf 864780749122306076) (lf 1044926379994775590) (lf 10478020865789331144716)) (node (lf 135802102669463) (lf 819747499614322728) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 85221547048972) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 828737101985349640) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 9463472261) (lf 1040497) (lf 6051207674188580175886) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1008911876090257472) (lf 9076861042636729712710) (lf 8486322024707295297670)) (node (lf 16980091037) (lf 7896107279136445759534) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 1044925280483049499) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293049483) (lf 3326247) (lf 1044916484390387732) (lf 95118293049483)) (node (lf 95119232770189) (lf 8264916049926136627228) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 1080963974583681078) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 1107986673805738040) (lf 7986798663) (lf 7986798663))) (node (node (lf 954862087519248516) (lf 3473755) (lf 747687703466000420) (lf 954862087519248516)) (node (lf 31339638579237) (lf 819742002056183838) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309199059) (lf 1080987064327864416) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007368016167084) (lf 630578719991365640) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10551960982613777399822) (lf 810737553727979550) (lf 1107976775717748774) (lf 10551960982613777399822)) (node (lf 3825655861) (lf 8265105207707556298792) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 85221681004558) (lf 5973401673) (lf 5973401673)) (node (lf 139104664461493) (lf 8560181037701221892104) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2617368583) (lf 3162371) (lf 828740400520232974) (lf 2617368583)) (node (lf 57728185999397) (lf 1008918477656555596) (lf 1108019656671526992) (lf 57728185999397)) (node (lf 12819292319) (lf 7379562419573154644020) (lf 12819292319) (lf 12819292319)) (node (lf 6510288977) (lf 137999850012710) (lf 6510288977) (lf 6510288977))) (node (node (lf 1215997190170861574) (lf 3162419) (lf 738672807629848598) (lf 1215997190170861574)) (node (lf 61026184060967) (lf 8264961085922410414108) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663051) (lf 8855392024062220468288) (lf 1663051) (lf 1663051)) (node (lf 7584161833) (lf 1130538759688732742) (lf 7584161833) (lf 7584161833))) (node (node (lf 118209782145159) (lf 3195245) (lf 828752496758816804) (lf 118209782145159)) (node (lf 103916265447589) (lf 8265060166213724373022) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832836821) (lf 828747552714588168) (lf 14832836821) (lf 14832836821)) (node (lf 132507192058031) (lf 8707529810309797806088) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 123158188507292) (lf 1080956280485314600) (lf 1098987168514752560) (lf 123158188507292)) (node (lf 105565532897460) (lf 7822230229749414133804) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622493385) (lf 81372115238932) (lf 123709622493385) (lf 123709622493385)) (node (lf 135805928259798) (lf 8781713103371979554824) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1122313) (lf 3244301) (lf 8707538824106122330132) (lf 1122313)) (node (lf 128104447385737) (lf 1135024762163740739) (lf 128104447385737) (lf 128104447385737)) (node (lf 14295834757) (lf 8265105214304626065460) (lf 14295834757) (lf 14295834757)) (node (lf 1925351) (lf 108862053597232) (lf 1925351) (lf 1925351))) (node (node (lf 1171597) (lf 3522875) (lf 1044917583901753366) (lf 1171597)) (node (lf 131403384938639) (lf 8265096193911231774748) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906611405) (lf 8855401035659521736776) (lf 15906611405) (lf 15906611405)) (node (lf 7449976939) (lf 1071975468972752984) (lf 7449976939) (lf 7449976939))) (node (node (lf 5973155849) (lf 3375485) (lf 1107975676206120996) (lf 5973155849)) (node (lf 65424767508503) (lf 7895981175048344272936) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232641372183) (lf 1107970729612066824) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129722695761) (lf 738665111048454152) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99517413531813) (lf 94568939765804) (lf 7969885253729721565240) (lf 99517413531813)) (node (lf 2056381) (lf 8265042159511796252716) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 1098963531162615828) (lf 1827037) (lf 1827037)) (node (lf 958553) (lf 6789140486433576091660) (lf 958553) (lf 958553))))) (node (node (node (node (lf 1335431) (lf 139104664527037) (lf 8707754992490189996044) (lf 1335431)) (node (lf 100617059377319) (lf 1008906383028650038) (lf 1071965570347958342) (lf 100617059377319)) (node (lf 4094009373) (lf 8264952088618760306734) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 1130538756467507222) (lf 8389369941) (lf 8389369941))) (node (node (lf 24740957888523) (lf 3473695) (lf 828743700665794580) (lf 24740957888523)) (node (lf 33538393350181) (lf 9297870667660967264284) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503909063) (lf 8265060179407863906358) (lf 15503909063) (lf 15503909063)) (node (lf 15906676901) (lf 138001057972280) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626131) (lf 3391829) (lf 1107967979624726550) (lf 99516339626131)) (node (lf 3691421747) (lf 774706005782396958) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078755400) (lf 9298167936022699835476) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 130307900154029) (lf 1130537662861443182) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 85837127663780156267462668) (lf 954852741669879836) (lf 828753596270444582) (lf 85837127663780156267462668)) (node (lf 135802505322663) (lf 9298023796645367906344) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 1062934733606715404) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 1044909887320358920) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 10000375941) (lf 8523751489) (lf 8781325797102559870990) (lf 10000375941)) (node (lf 22542605918217) (lf 1135012670153392192) (lf 1062968266563715152) (lf 22542605918217)) (node (lf 4362592287) (lf 8265096203806836424750) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 1062939682415673380) (lf 8523620447) (lf 8523620447))) (node (node (lf 11611119757) (lf 3375405) (lf 1107966880113098772) (lf 11611119757)) (node (lf 130304812884133) (lf 8264925057125391384604) (lf 130304812884133) (lf 130304812884133)) (node (lf 12101532535098123534344) (lf 8265042170506912530496) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16577798375) (lf 138001997496390) (lf 16577798375) (lf 16577798375))) (node (node (lf 3691241495) (lf 3375457) (lf 9002758795676143108132) (lf 3691241495)) (node (lf 31339638464533) (lf 7896071241543333707806) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 129752774959212) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007367613317292) (lf 8781280757807751200776) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14966579351) (lf 954849988058832926) (lf 9076861025044543668262) (lf 14966579351)) (node (lf 466999) (lf 9298167911833444024360) (lf 466999) (lf 466999)) (node (lf 6510288981) (lf 137998239399950) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980596) (lf 972852292208951304) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4765048839) (lf 3227907) (lf 891790796914212878) (lf 4765048839)) (node (lf 57727649128457) (lf 112158642372675) (lf 9076843038133824847960) (lf 57727649128457)) (node (lf 4362543153) (lf 8265006135112823734324) (lf 4362543153) (lf 4362543153)) (node (lf 123709958095064) (lf 1130531060959739942) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 10671480967) (lf 3473717) (lf 9076536757075279380502) (lf 10671480967)) (node (lf 25841409253391) (lf 7822284264148849655836) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 8855401031261475225664) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 138004279394384) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 963870385950048390) (lf 3244399) (lf 9076626836764408348708) (lf 963870385950048390)) (node (lf 134702591025301) (lf 8265105202209998159902) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564368533) (lf 85221278613512) (lf 14564368533) (lf 14564368533)) (node (lf 1080995317913796782) (lf 675614714117668872) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 417827) (lf 810742501865848876) (lf 129749620490288) (lf 417827)) (node (lf 516157) (lf 819749698637578284) (lf 516157) (lf 516157)) (node (lf 123159866687688) (lf 891797948303196180) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805122822326) (lf 666609713886167052) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 11342520455) (lf 3244303) (lf 7305649324896429572116) (lf 11342520455)) (node (lf 1044928033423917192) (lf 1135030259721961507) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 125358554317000) (lf 1008905281033994292) (lf 125358554317000) (lf 125358554317000)) (node (lf 1925283) (lf 118757658394672) (lf 1925283) (lf 1925283))) (node (node (lf 1204243) (lf 3440961) (lf 828744800177422358) (lf 1204243)) (node (lf 1071961176664260750) (lf 8265105201110486532124) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040681671) (lf 1008916276150272072) (lf 16040681671) (lf 16040681671)) (node (lf 16040943819) (lf 1130538760896692312) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573028832359645192) (lf 3539325) (lf 9002983975657512042532) (lf 10330573028832359645192)) (node (lf 93694038668630720082395158) (lf 7379481348182792060968) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 1130484879725854732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722499121) (lf 8781388844198808289288) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 125906229469349) (lf 1008901984982138926) (lf 972878680488017976) (lf 125906229469349)) (node (lf 2056383) (lf 8265060173910305767468) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 1130494776001740822) (lf 1810587) (lf 1810587)) (node (lf 860249) (lf 8560027917512914272268) (lf 860249) (lf 860249))))) (node (node (node (node (lf 729663413244969092) (lf 1139548160517701820) (lf 1062926485121794060) (lf 729663413244969092)) (node (lf 127005875314855) (lf 900825483422752832) (lf 8707836089169320017990) (lf 127005875314855)) (node (lf 12953559213) (lf 7379517380278345973806) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 137999715532836) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217805837) (lf 3195173) (lf 9002839851673342902292) (lf 42334217805837)) (node (lf 33538124849165) (lf 8264898035527627112476) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933703852103) (lf 954863185017077814) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 1044936279022436408) (lf 1892455) (lf 1892455))) (node (node (lf 117108525670533) (lf 3539285) (lf 8707908120375079010326) (lf 117108525670533)) (node (lf 12282405043) (lf 7084360459103108497438) (lf 12282405043) (lf 12282405043)) (node (lf 1513271053890756680) (lf 1135023662786642004) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 139104396091597) (lf 1130538762775740532) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 121506572181645) (lf 1008892084880957468) (lf 9002839861568947552294) (lf 121506572181645)) (node (lf 9076653869361651925158) (lf 8265042157312772997160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 1098963530625744908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566517) (lf 828737103596027912) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1220741) (lf 1024065) (lf 7305649321597894688782) (lf 1220741)) (node (lf 57727649128487) (lf 963880277192015907) (lf 1062977062656868432) (lf 57727649128487)) (node (lf 8523341879) (lf 8855446057362144362542) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 1107975678689460260) (lf 8523603999) (lf 8523603999))) (node (node (lf 112711552966797) (lf 3506477) (lf 8707908119275567382548) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 7379508363183486566428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906183) (lf 7822338327135587500096) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911047) (lf 1130531063107223622) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832446984211) (lf 3309923) (lf 90165322580004) (lf 47832446984211)) (node (lf 93091568025198314593337380) (lf 864777998329970718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544200349672429731860) (lf 738675560167014408) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69826438291503) (lf 6051198663690790535176) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 15100797085) (lf 1134996726899245086) (lf 1044936275599491120) (lf 15100797085)) (node (lf 466997) (lf 1134999473530830888) (lf 466997) (lf 466997)) (node (lf 729173) (lf 1071941932995690510) (lf 729173) (lf 729173)) (node (lf 1135041811574325428) (lf 1098953083654373384) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 9003074035555431710734) (lf 13355786375)) (node (lf 101716168335525) (lf 1080980469741125716) (lf 9076861061328427384936) (lf 101716168335525)) (node (lf 106115624304824) (lf 7822320306140008218676) (lf 106115624304824) (lf 106115624304824)) (node (lf 843843) (lf 1130534359494672422) (lf 843843) (lf 843843))) (node (node (lf 1302671) (lf 3424567) (lf 747680006884605974) (lf 1302671)) (node (lf 91277957943850287122169894) (lf 9298023790048298139676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388921869) (lf 9298167925027583557696) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108474212521) (lf 138004682096720) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3825393685) (lf 3277173) (lf 8707755005684329529380) (lf 3825393685)) (node (lf 9002857885867424759972) (lf 9298167906335885885470) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416725) (lf 1044920334828765192) (lf 16443416725) (lf 16443416725)) (node (lf 62129856946225) (lf 7969669054559328321544) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1466531) (lf 900814494413422636) (lf 1062977062656868400) (lf 1466531)) (node (lf 1007679) (lf 7896071249239915102252) (lf 1007679) (lf 1007679)) (node (lf 761931) (lf 972858891627593748) (lf 761931) (lf 761931)) (node (lf 7986913337) (lf 8707529812508821061644) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13490266249) (lf 3424537) (lf 8707601874500905631764) (lf 13490266249)) (node (lf 3154485291) (lf 123153758814275) (lf 3154485291) (lf 3154485291)) (node (lf 125358554316932) (lf 7896071254737473241142) (lf 125358554316932) (lf 125358554316932)) (node (lf 7315726437) (lf 129752774836272) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161191059) (lf 3211591) (lf 9076626829067826954262) (lf 14161191059)) (node (lf 62125695688749) (lf 1008892086894460956) (lf 62125695688749) (lf 62125695688749)) (node (lf 14966907023) (lf 8265096220299510841420) (lf 14966907023) (lf 14966907023)) (node (lf 68727060930605) (lf 1130534363923857512) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 237595) (lf 3441023) (lf 9003056033251550101540) (lf 237595)) (node (lf 101717107957927) (lf 7084360464600666636328) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 747682759690207244) (lf 135804250415315) (lf 135804250415315)) (node (lf 7583965233) (lf 6789149491433807593480) (lf 7583965233) (lf 7583965233))) (node (node (lf 125906229436549) (lf 864790095440904244) (lf 1098979471933440056) (lf 125906229436549)) (node (lf 1400987) (lf 8855392013067104190508) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 1130512368188047382) (lf 1826971) (lf 1826971)) (node (lf 13872483031964266987576) (lf 747674509326467084) (lf 13872483031964266987576) (lf 13872483031964266987576)))))))
set_option maxRecDepth 524288 in
private def p38283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ba9e7c58b27994ebe0ed87e5229e099c11586eb058e1d643a8916b0dde1aa43a153aba2d2459c8ac93ab275e459a9e6c163219d4ed601f93b4a79707543598212a793257c89753c78d764b7a9e0c7e522dd4ebe9db93af22de4efe3579334a75f4ebc897804b276e01d44348935119a4efc86793c1071a4f160b1914ea78725cc49c8650a7831aec0ed822d045e099c163913f277a453a9dfc6bb03b64b7c1cd914f045e0b1c89f93bd8eea4eee22b8310a75f012c9db93af00e94ede0108025276d4ee603a815d00424ede83c85570d1e4ed6262847ca763009499a53aba2ca1fec8a793ab225e1aec9d653aba2ca45649d893ab227e1fec8a7838f0d660754025846102d616cc83c848b2562240c0d98935208222b49d9c2cd04214ec68ac86b303aa4594025916f274a240c47e893512d622b4431821300ea0da41ba816b00424de48679079033203ec95892f902ae06dc2a68598a75f21ac478890512bd4eb696f93ab82ca433a9d4c16f229d4e9e0cc803725f14e9623086af0aca122a9d1c00d0d324e862aa847ca73f06649cec00d002a4e6e2ab8126a7331fb48b65397871e16343e953958d7a4e4e3f69391a57a45b29c7c00d002a15641ab812aa71b24d4456538b8fc245ba9c4c6750ead161e2c385810c15001e4ac8005a6022512000c067225e01a48ac86b300c241040018001000a001c16693690422068c45788f1120a122c2b1856502aa0e3c8b746638cc619749c3c2cf04214e16435938391e224144ac448788c2121a2d0c4bd2619167e2cf85f90b414e063c786990cf54dfe2ec848f0ba54df634c8555261d0d9e1ba8366a6f71ff43f9914f06ae45b29bcc02700463fca9bbc6af0ae2122a9bac1b7269d4dce49a8868a6e3016c04043a58d86017c24d43a387460fc41d2536f8d1a1ba29b6c04d010a002a1b3c1d506cd4dae019805f01014da60ea82cd042203249b3c8ab26cb258443b53638b16126a9b0c00f001a05429afc00d02a50d9e353805304250d8e1b383e906c54a76323848f0b310566035929c82ab056400a8154a6bb076401c82008f7f134c28347b981f6049239bc7bf0cd61ee2399c7370cd21cca45ec95d11794d6e3cf87a319a14d6613f82e0a6af1a7410453558a9a182a1c4c389070610129a9c44f08a208ba9a8c44d07394d3e07d8152a69b199c3348756a69747e48fe875b23f52536478894ca69325ac47e895883d3074c01582a103d14d1e07d812aa68b04841b047d78f1e1eea3e9c7d30ce21f5a8ecd1d723b21d6c8ea534383b64d06362822ea67f1124955533d8c3e188423f48ef87ca23ec47748df92d2237a99dc7c319554ce62978796a66f0774142801ea66b012c98d533386da084a4afc6b312b3118424448a388c2015c24547a58d0e07b43d288a312b2257a998c31f08094cbe01f8126a65b076c360867aa65724f443153298206160429c530989464c22993c6430a0d4c9613286c100ba08aa991c547261d4c8603a889f913e25b443248cb92c2232a98fc6d3042224f44a2531792d6231a984d309262e01d298ed301121d4c6e2308489263301d447e931792d6218a98ac7db1dc94c4e25784a11aa94c4614182f0923325a448c530f898e4c3601a847ca61719ec40487930c154c2623081d5114e23f410987c709154c1e26286e2a60b1ad43725303876e0f0c63e496787ca23cc4bd88e490bb21744b3530192d623f297fc1d303d14bf640487910c154bee3d8881ca5f303ec09352f7830210f409b81aca5eb1eb43d3867aa5e718f40c0813903564bc62bb92efa5322252976c83b104e34ba975d2eb19c233744148cdea5d74bac697882d1a594bae41b88431a61207e316881ea5d3201c40e881f0f1e1a4c33d41298252003c09752e783b200cc34d835504d6081a972c03f08f12156005885510a521fe4b4887ea5c71a3c23b52e18d22098c37352df83b60e2c133822ca5bb1a0c0f452db8b12126a2a5c54b0ab6182a96cc32708094b5e31384f4a5ab0c7c1cf52d3807e04aa968c03f259f157c09552cd81f6055a965c1d90082007a964c52d0c154b1e34a84ef08ed4b16313860a92ab25ac4aa4dbf9b8236fc30552c3a57e251a960c69d008211ea95fc96d113d4af63c787d4a57703f420252b981f600f41ad812a8127062404951eb8d421a8c8f548918032056a08fc11f11214ade362822ca56b076c11752b382020542958c0fb02a14abe269850aa55b03ac17b411f92f624da08cc11f0232007a955c28305ed4aa61d4845ea54f076c363822e90df2584437495192c22542952c78f0f694a8e31192a188524a7e403881ea53b1b1c116492192f6248294dc887127122e64b988b8a53321744925297883e4a2a94ac8d512d22222949c6cf03c6450a948c28305e51bb635b86e28dd71bac33386eca51f1af43e8528d83ba077c202528b85060b02944c8f5110f25cc443528783de109415d48d392e6234a942c5a90a4a1502941c34524f94a0618f927ca4ff103c2068ae6a4fb0a0c2128404a4f705fc30e819290c321844908576a4f30c5c1bc52778d3211f293ac89d127b25ac453485190a224f433248c592ba2312460c97b118149ce07d801ea4e314b42b0497192e625c2937c8f324db25ec44849799302226649d8898911b25ec4bc485f90be2232935c6fb07fe182a934c4d90a09) (ReplayFast.packedGroup 6 0x23941f2402fa2ce1aec0ed8001093a16341cd822d04d23dbc0b485d50aae41e2000d167005e0004032904100be3dbc03490cf00d644bc02193d9227e075411e82cd277221a449a88ad2766083c358836922de4ede2c487d2868f1ae49f04001805e459c8ac93c9000201748978059208244fc166804300b6433c35981d504e211841a391650ace122c4818935115a08541ba916f0d6e4b7a9cec0f31fe50d1e02e912f00b2410489f82cd0086016c86786b303aa09c426580f31fe60d1c83c9437042a0da41e981c72739214e33e8557261d0d1e07c802910a500068b3802f22b20d1c89786b31ede4f249fa913f00c24104021823d2766229c4b5886300ea4edc0009164a767075411e93b2a7eb3dbc867816522ca4edc1a39159225e010c9f280750d661184435886911e224d448288ad091604ec9e553d58c86195a9d6c78f0f9d0d1e7b78067219e4f64031904100ce433c9e482670d7645640218017001a00540ae9079271e0d1c8b6838d27590d1e7158e2907a20f4c114834706a21124163840505ce45ac9f9890112c221dc2ab80cd024e02140cc8ff2a7934f248a7805b219e50ec02e805b099601dc897914f219e0daca1353c9a29e45647b793d5229e010c00693f500ce44bc0b490790d6609040ea93b700ea4f24434916f126a1634456855727964be42e98369037e0552981c68b0de21e04398466386d64f2a017c6631ede459c981802ea88b076c0ac544383aa03cc0788ff320820214166804f042a4f7e9b380cca6071ae4261849b26064d8c2cb916522de510c8a7827126de4f7aa21c6b90986126c981859722de4d8c3f59164a6074c0ca20c27127cd4c0e867914f2876453c86784c325b64c0ca1fc0810062057c83c5303a19e453c8b782690746057c3ef930320f245b40e685590bb150f60b69078a877059c8b25439883e0aea017c6631ede459c01784c9285b09c4a14c03501014db62b18154a6d30a748b448538d66015c0ea8461010a0b349b6885b10b2214c478893512da24144568875091608540a080c8805f45648a79369005e132c8b28167219e03cc7f980f1227e4104a14808500a2076c35d822d04560e6c163916f28664e92017c081006200bc83c8ff302be433c078913f2082507ca14d12f047650a29b4c269225e44fc118914f26d2433c079942d1fe550de359805708c222bc47889050916158ca1ac5570ba94da6359805708c20dac9e588af01e603c44788ff32082241404293690272122aa19c0cd28634d94480542f8c0217ec2cc542da85250ae0789040a8531acc02b81d508c20b34042821126d222a445781a312da23c442989050916158c9a7815320f203dc014800aa84f44bc8a780f1227e410411d82cd17162ddc9a8844d284b0fe417854238dca19ec145874b05ed50861088311262f4c5c453541f8d7609a496fc4c925bd50760d98507283718042cc53ff80764ffaa0cd12f27064f2aa0bc45d06a20f52a0ac58d071e0552a09c3570ab21eeaa08c38f07a5503e1a883470809503630f81b70cad4cce0ea9332a7af0db41b593d722dd502e0b1816f219e4d8c8b254098ac61f4a9b1c6b926c5154e32a85530bb14d8e25f9362a80f1c8c3c354058ce6007aa01c46106ea4ddc9e5938da71a240aa00c68b007612ec9ffc4f308f54ff627893fb89da182a9f0c68f27c14fe6323860aa7ef194c2eb52db8d6e12fc96d53f5a79a453a9f9c6ab12b14e0e9c188aea79301241b68213114e25ac43193c900e94fc602593a487270e4c1cb8404a7df196499a46a980ea05bc0b2816b00424de48a790cf20f206641ab87b88cc7459c3548662a7db1f648b653eb82ba433a9f4c1db04594f9e35c84bb25bf1a3c37446a98d52453c96f912f27cb08f489f53e38abe0d5c3dd53df8fba45b29d6c7d922dd4b7e35d92df219e4eb49ecc16522c94eb60ae90792757155c34793b48d53094c89f4663a2ce4eac9d686a922ca198c3f1916ea6671ac499946638d52459435c868b27b244bc02493df10d621a4478893512b622b425d86e30eb21e048b5913f0d5a198c1678742a7c312ec37153d98d72076c9ec914f04ce4f6e1c6822ca7b34f54354c6b9097e126c2c58589219e011c9dc886b10d223c449a895b115a45bc34586e30dd21d643c0916b227e208c35487410fca198c8a78267225d4f269db93d4a75b459c9d693aaa75f1d649dd53ada2b21a2c9d6914f275e44bc9e08021004a4de49db907922ca13cc23f855f27c14f063599334a75f012c23081db0d764b7c13390cf045a0e348b793770fc623f48b2896b10c64ee29d6c04b0ff645949db807510d623c448293c90ff645949e093ad02c605a486790790b1a4b329d6c39b27994eae8b3916927564ebc8b293ad225e01249ef8869126a22b49ed83690092075435c93e322de1ac410893d922d60b3c89f53e38fa21e3c9f0c7ef22d94f7e35c8e2b1c5201d40b2816b00424de4867907909761a3c23e847b093614b42ae84ed27bb164c30553db809207544348935115a084c10786ad22d64f662809041059a44fa9ebc597219d4eb68b493af22ca1ae49eb93ad229d4f5e8b493af27ab05bc8b253d3910e224a9e8c28b08094ebe35c84bf0936162c2c490cf22de011c9dc886b10d223c449a895b115a4ebc89781d50d620dd410953af8d7212fc24d8589275e)) (q (ReplayFast.packedGroup 6 0x1d49bc819f0116161a117c55300960004254838b00ce076c7158e2902ae055400c800f01f604040d1907927da21ac43181b5036623c44b59041120a21cc9f9916b0d8208bc16382e701921014042845d1fe60f3c0ce927d0182070c23385d28aa7012c00084a90d4a11841c5806703b64f842b1848b11fa25ac43193ed20f203ec0258e2b1c52154c2c393b700424de4045801ea7db012c00084a904ae4f960128074a7c3175c9ecc1c302a94e5e9cb916e8b0b0004365827b04ee16148b4858927154f5e3ed916ca7930e343e9539389364e3e2c49363a6c645ba2c2cf6f02ba41e4023813100021b2c13d827704ae456423086a50952229c2ab803f22d2158c2e6848b11fa25ac431858500ea4de40cc812f024e0f3407f81cf0c92168a2c2c03f0aae076c00082571c521b142c2807526f24e7c0cc812f079a073c0779353037145a6000938b00021b141c69392914f00048ac84a90d4a118412b938f0ac6122c481893512964f2401093790aae4b9423e84f30cfa229c8b453c98002456435284610952158c24588fd12d6218c12b8074a76f000435284610952095c9c785632632122a9d1c86300e94e3e00085d50ab24e624a6c86b129a1b4a9b1c7e10001459e4a6886a914f1dc436948778aae4b942ec802f8c424fd2000c8a700023dbc017944122cd00069d193e522ce00bc35c8001093a38ac7148877219e01a424d93630c8e163c8b2868f271d21de43b93a306ea45bc9ec887706d24edc0174877a2ce44fc3478876a77b01a49b14877a2ce00bc35c8001093a38ac714887722ca059486780690936191c2c7938fa79a4da60b5907892b713fc305487790ee45bc01788a712b601a4867815d20f24e3c9f6495ba7460754024887722de1ac410988af11e2256c000849d22ce00bc35c86e30eb238ac714849b26c6191c2be90cf02ba41e42a9860b09f213dc820916b059a4da243bc001093a459c01786b92772433c9ec93a300920754017916725b621dc03293e1041d4ee60348597093521de455896110ee4e8c0249167005e4b6c0348065219e410416680cd010a05747f9939f20f14e8e897802f22ce229c13393e6914f4e8c89788a722de1ac48a793a3225e00bc8b386b9000212749dc805f09364f5ca21913ea75f189c2b048a7a772459c000849d005e1ae44539165229e017c24d85972779229e8b3802f2772017c96d916f229e4f249d1912f22ce00bc9dc805f26c6433c02992db22de1ae4000849d229e1a349b786e304624ccc89f88a712d6231c9d780f127c30b3482053b9a29e00bc7b793b91ede453c8b3940b005d4f3601f847d08f615749fa53b980d24f329d1d14f22ce00bc000849d277245949d18269287a01aca1353b9805e459c000849d00d6453c9b190cf2772459c9f0802ea7474e8c7b753e180d6502a9d1d167005e01aca05914ea6d3208c3a3402f805e010c8ac846122ce4da47b7805b00ba0164867912f2082075435993a30d6a1adc8b5916f05b615c41ba942ca7474da47b793a322ce09c496f53a3a2b200bc9b48f6f00ba44bc359805b219e010c2309167229e44fc11d8663115e23c448293a30d6e4f829dec167219d4e8e89f802f26d23dbc02e912f00b6433c8a7915900b24104021823b059a198c453896b118e4e8c000849d22ce1ba434593bd22d14e8e017936900ee3dba9b4c02f008600348ac8001093a459c7158e29094e459434793ab08f611f483c86270a8e4da434f86bb0d6a44bc8b581d5227e08f4167815d0422433c455806112c2410443b80cd010a3fcc27693f6a6d3456400084a722ca00bc00691670d1e127423e854708f6189c9d59079008638ac71486e90dc608c43ac93a304ce44fc89786b302ba433c0309041059a4ecc453896b118e0c3c9fb84ed09d64da47f9494f92da253a9d1c02f22b2000424e84a722ca4e8c8b687f1229d50b6a1b8214a7eb134c305450d806a09a404045098a1217ec286402fa2b2000424e9167005e4fd48b284a7285a3dbaa23c96b10e5255e4b08956a7eb000424e9167285a4fd2a1dc80f0e154fd67b7916700024eac83c943b0d7644bc89f823d02ba433c34f804b03aa1ad48b582cf042222ac4b088770d1e1274a23803b1fe64fd40d181b32082021406453f58002127489f8f6f22ce1a3ca1d86bb225e1ad48b593ab20f208f40ae90cf288e003c34f804b03aa0b3c10888af11e224149fa543b9ede50ec8b38001093a1a3c37482670462012ca23803b01ea003c89786b308c206cc9b0815306d2158ca1b93caa88f38ac714847b08fa189c2a384d327ed50fe98b830ea7ef161c9fb860aa877459c9d593eb20f150de45788f1120a1232a10c1d5284100be0179158a84f00c404053c58e8622bc478895aa73b06cc0a9402f805e4f147b7912f229e44fc11d86b300ae0754a139041059a0844455896110ee0334042939ca84f00bc9e280f11edd4fd623081530ac612329f0d16f0ae212329e2d12f229e44fc11d8057000212748b3806f04e61bac34787590dd21ad435b916b22de0b3c99988a712d6231c9dd53b582d241e2017d3b5005e45929dac00122ce129ca0f8f6e805f453c8b393c5005e45bc9da868d27931f7c8b653c5a19e459c8a78001093a4f149dccf6f04d250fa9dad1670d76453c000849d0dd209a47b7816920f2155c9da48e592f6) (q (ReplayFast.packedGroup 6 0x2352458c969116123a64b988e890af25cc42b490b92e6242a475c97b11d5236e4bd88da92232584488486d92da21b218ec96b0639213e4b5884e8d13250c344466592821992494c93f0cc917b649985ec922724b42f648ed925e17b2475c9290bd923a649585ec8a57244c29543e591da0f92473c8e907c9233e47583e490af239c1f2431d919e0c72005c8570015213e427800a90b32164005485b90b6002a95ec05127e54ade02b93caa54f129c9f8516f83b64d4a8b6c1d926ad45a60ed9324a2cb202499c41e98d0a07a24afc05712bd207e403881ea2b31aec9704105830e04123cbc8090f2d0a3e0ee828e8457076c115422983b608a20d0c183034108260ec8208840f0764103420383b2080a102c1d90409089e0ed82268df7202c37d481d900e207240dc8071035206640388188657077c195420183b208020dcc185037120864038820a29f019c95b512f8d864ee25cdc067278d214e03592a68b0f014402b9038858b0fe41f9839e8003000416291590b0e015c89781011736016c42992b72715214e16291590b0e015c8978b9b02020994429914ea0f314b42cc42c582020004162907922c90346068801ea27f196c3a150cf84ca0562162cb9b00021ff43f387f3229e45bc8b685970d860e3c95e42bf857e0fac1624e298be6142a5cdc101219e2e6c026942a97372e6c867912f227e38a2498c5ed07ca4fb4498513f8202014c89f4b9b800204049cb916922ca4f3c5cd5397a2d245948678167229d4dee01a84bd01014d8e04280cca63f1d443c45169820244fe2c3800120f321a49c54e2b847e4c7a434c4c10b120e922c3c101000245642c38869094a45949be916d0fea1f6c9cb914e90d300049eb913f000221a49c548af8de21cb2434d3e310d2453c2c3800122b21a9408093cf0b1a0e3c897823f263e45a2434c5870002456435283c5076e5064429c0010ffa38ac8b2458780020404867858720f205844294587a27e04048ac80010b0e1294429d39922c9161e86791590002161c897823f280645bc434867d0d02214c8b691650abe1e3c9bd87ba90d34564000823f0d4a118443488f1115e4f2c09d939e8b0f161c8a78101279e4d8a9ffc1b502a14fde34a93fea503113494053ed927623b29f5c0f10a1108b6132805d03b64c9436082e705da08b29f1c10100021a049be916ca7af1fdc8b253cf80ba09947f953c391e222ba715c7e922de1b142c68e2a845b08b49dac37f0809214e4298100a7334df49cc53a989a613d298fc1d5059e1d9498f539f8916240c49a894b0ef61b4a9cac035098e4dc2934c6f124d14e0e3529382a56f076c1cd92b6800b001436953938c02168a0cec19d01814e460ed838d0d8a08a28b5c4d30a0904be1a8819b025d3fce0ed8ff2a2d345a48b5491792e6245a944d28908b138a6714916490e71184439538f8d8a0e3495e5387a5fa182c9bcc1030a714d562ae9354a6d3075416d8210a6831d84369421383aa084a080c101227d1226230836909124f2a8b4d395000141063529384891322bc47884889c570e6c7154489920a12227b7c06703b60e6c9a04e2b80021fd49c84869920a0004354c6a512b104067b7810110d2158c3549159000205948678597173538a63fb800091fb196c36946a9800212c412b84610d4a012c24588fd12d6218c3f986a922d921de0cc812490d300047b7810110ee21a40b290cf00d205ac83c92cd071e2e6e3f3916e82b3076c0ac487780023dbc08085a50d964564266886910ee09dc000825709622e742b2916f0ace433c1c785a502aa16b42d58b9f281a2e6a43bd36902ca433c033838b259921ce2b3848a90d33dbc9d48100833f07549c3410190e645947b78e2b1c5221a424e81010b06162c2be90cf02ba21dc83c4101a0823dbc434849d10e645940cf9435020241e2820cf6f10e645948a793cf229e3dbc9da8869093a50d48b2486990e645947b7886920f241042c593eaa0833dbc8b2819f10e621a483c8169229e04060ae90cf26c601a43619411071e11741e88157257a04041b249258ae617b44928969125921a64399165271e45942c3914f10e63dbc43490cf00d203ec0ab838f26c521a6000804722d244bc43486710cce1b0ca0993d722dd21a6000825726f201d400086a710d224d445693c320814de69bc939f09724e4a0acc38b02b14f6e35393b2a7870194117487390e64592820d3b320814ede9e1891690e7161c8a78873225e45640008f6f033e4edc86793db27154f863528006a7b7012c00086a504ae5054a0881b308a64104166877b28414ede2c3914f10e644bc8ac8f6f009600042548257280645bc0ae90792732229e3c7869927c521ce8ac8f6f0096000425486a508c2067c12b81db0b0e453c43985630916240c49a88cd114e433c033838b045a0f4c11386c108a60b1c8b587650621229e00091590d4a11847b784a9009621cc2b1848b11fa25ac4318587229e076c0cf825702ba41e445385cb007e01d49bc939f033204bc1ab916d0fb645bc7f9c6c527b521ce2c39169229d161e3fc80008b0b1bcc305419f80021b2c13b8585219e019c0cf85538d8e162c117c4b90935067e00086cb04f61614867827700ce076c7b782571c5638a48ac84610d4a12a40258553045e158c2e5848b11fa25ac43193ed20f203ec01f92f9003e) (ReplayFast.packedGroup 6 0x85409f800b005250d44b653f1a6ce000407b93cb009a4e7c07992cd271702148bc53678d4e1acc8ae5339a25a128489953098ca61efa970c15f12d94b367fb84a11fe145864b4805f27b6126c3339160a2f30b3499c5161806a4c224b4c00112d245849b39043281a127c81f4969806a01744b0808104d225a28b0c00101ee4b348b0896927e21a3c138804d01e65104a05808528064b8424f913122f21acc1668571019a50c424652e18d1e500c026912d059a4e2c8b1837525c1500e35b86e8a7171a7c3745161806a017c4ae849b01021a7c11880f322c14b3600080f72716510496693f1009a500ca27849f22621acc331917f115a240c09c848ca89f059c8ad538b806a017c4ae938b01014c9602890cb218e4c94864544d8cfa11eaa25d0d121961ff48695449a18e013c86690d3219208fc9ab544386d641f2a20d141093e44f2a1ec6b7275950de0ed801ea85b0c940825307a60e454c895823f227550ae9b2800aa833017428654138d2a4ea2a08c55f24ed503602f895ca8173fc424f8ff4a59b500c966849f228208ec8985403a29a127c8a853f1a1a2127c8664e279c4a389c30553cba1a6128486640f7806a03da2c3c587207241f44af86b31202241448893c30a360c0c10a52cda25a453411d913c985f01444af890126ca032c0678085059a3fb20c6d15d225a08fc89e40f780b6020402d80f712ba0634118826904e244ac81e913b229a1acc166804f042222ac9b280cd12f702140798fee81ef063402d806f0002020407993cb185e03dc132903d22a644ec8a6877d0d4a01444ac89011222147c32685c511f7175c8a840f7846223ec07b897b27e219342eb856c81ef44a407b907d26ee0da496653f18b8a25ea07bc58708c240ec8948fed03aa257c83e8085005224141b4885b01ee055a617c2310262000424d912f12c24f6c34f935322fa30bc2d285d7039a070c3c48b4719de32e40bc863d086e21ec93681ac985f09d49f88c2f20864fce82287e720954fc689891330fce44e29f6c4dd0a3530be1189353009e0b348bf8211034622ac0aa9365070e033417c8085185e16cc7fa5353a07644a48a38fed009e4d4a9e5c05b010208c4079818d00024fb49e593b3273e23ec25085872266264c7fb53ed8002016c07980810462258424d869f22c2199c9ed93098bae194c28584d308f545868b093672612013c166821111564d9406680851fee12ac7fa497b92f6411481f90390efa4f8e9ba895e92f725ec28f890f127a4c049f1915d12be44ca9f1d26b225a161c354526b809e0b34353821092f749ac3be91330d6645fc4bd907ca7bf244428f53db8d7e126a9e5c265278f454c250914ca7674114250903ea73f44f42509142a7331a943be895926eb4c7428f5367a08612ac8225309a26212ac899517f809e0b341089367019d45f63be876b22f945868a084ab228541f64af8e33a71a4ada717c457284128fe1889317041d264e16680850d664ce247dd03f1fe20214896913d059a013c9d980cd01f64d940ab88ab06d2083a0c6c05b0102016c8bf818d04d203cc4c9895d0a121ad447d499392ba4ee44c980fb269e4dd40c285070c0e136c00f866d2799264e4ae823127664ddc0b6856d8b0e410c8a0935722610b46028935685934c244af418d8752016c9cc827503b64e7c9e3805b22fe4e6407983a904ea250c8b093cb0ff211840989143208a38bc71991811fee41f402886af010a00a44ac8901120a4d9406680cb05920b440d1815301ee216c0eb8a3f0ada06b44498857080e06340d08992a7af1a5423d53c7875209d49e393cb87361f4a9e3d3c722e21fa48bc53c78fd61ff48c053998752016c4b08274a2ff016c8bf895d0a121ad49cc88fb8bae194c3df88fb0dba11ea9dcc5f90c02141a9d9d13d207e44b483b8ff103aa0b340278029010a033443a93651156083c10883690cbe055c07b8854a73f03ec9ba850709b6007a8bfd39900024e7c250937d0fe245fa9cfd39900b60ea413a896122c345749be87f522c14e661d4805b00024e2c4ae850912861ad4347847b09a603cc27a93978f021b8a9c5c27512c225a2054c0a9003d4dde2c39073205a41c49abc95f0d660b349845353810a0b6c99cc0cd26ce08424b4c96922b612848b8532592be1acc166823b261324149e18210a60f4c1c8a1823b22654c1e121825522514bee360822a928717bc4a152e1a7be085296ec64d0bad49ae89e877d22b938ae32187be92f7068c4b9c36902a925b683e84a120ed25ae4ab874292d312ac24f915c92c31b1c24d495d8d72126a4a1c5f30a0d250635893088f4b074c3d2493f8d4e38aa49dc80b24d524d602293da926701249d9492f80ae500a496c46126ed198e02b86629257074c96e491d900e4bea47dc68f260d064e0bf8192835306040d441af830206ba40ac801102907b60e981ec83cf074c0f341eb83a607aa0cac17f0329065e0bf8196831f05fc0c7419182fe06420d8c181036106b60c081ac835706040d5421583aa0852107c1d5041d122e230848a84230754108482590062092246c4610919226e47d889a911f23ec44748f192762472441c93b1105216e478885a90e323c4438486b91e221aa42cc93510b1240e49a890290f324d443c490d92ba2432484c95d121122ce4ae88b28d1325a434448d592d2)))) (q (q (ReplayFast.packedGroup 6 0x44ce18f835c947f1b1411544c1801613042d28a3e8983130486a915d22b6033c9e787e722c5435625e800aa0e30c9c8b25049851619ea260c00b1612130243ad16f1915130643a84c0a08f0e2c0aa418d831a256281cc5ff0c12141a3a1c2d50e853fae2af847e9c5f19bc3964c8b8c9606e25cec6f912e7022414744c189824574265915a8983130426191708dcf1ff43f3913b279e452a067c0cf00161b9c26390428dcf033c81c8001001612f481f903b093a1dfc32793e2819f002c06786e7098e44c2373c00b173a00040679129093a132489980510dcd033e00584c9001612745ce895f120a4f0c48093650d6601442408c8b059a033c10a8973026e5122645c00b1716131c8a0497392e6033a5cec00b097a13248ae87f7147d2e2e3fb9142968f19340e74973834625cc10a4b438d6a1a2c3c086e496131fdc3fd9152947f131c25e915a916b45c443ac7f922a1174631086568b0f188c40c45219286195a286c94327a90e9603f800a81ef0664094400592b21d8c00240cb928a4c044af404d8de24e02005c00101ee002c065805d009a40bca14805d12c240fc02a823104d20994822903d20761a943be830d128a252498089110916159c821803502be40b42ab85d108f2193426e8520861b1b4c34087fd20924df4821404d8196017428680cb00ba0134a14418da63a146a026c00101ee002c065818d009a01744b08265061a0e9403d858710ea38bc8a948758bae07340e183c3196a04e459845878b0e454c8a886e78d4a1df44ac89010b8a4f7a2c3c16702be45c483d87f5282245da1d2d13b02ce0e922b6c11b02090e968a1913b22824df43fa9148861b45743fc914c831b0174a1490d300ba258486686a500a22564480891104ca512c864877d25ba147a065c0cb20760634a06903f207203dc817800b0002257c48089110ada28fc9f885870a360da409d830d074a070465a456d846209c45a340cb831a1b2c00580f700de00042b68b0908c2014437390c7225228fc0798feb010a2d0c12d88b511062e2c065887526ca24044ac84870cc2159c09a8855005205ea5c5c08500a204e4243890126ca2444066830327da4b325a1c16702be44c49d590708dcf2c2400080f7001606342b6940d12be240448885090d6a1a3c96686e709ba1d6428d4b09831a5034896913d059a03dc866804d0002002c99c80f322b63fc404293f1019a511c487864f0a3115b6118827116124c945a1912b02be059c9bb93ab0ad92d0e0289357288644ea584d40d219a44b489e82cd009a08c4138914d06d6083c4559365019a02140798ff0874b0e945a1813719150e9609d8139164d063600580f7000206348179039208a40ec3be823f074a40fc5c58b9d1612159c0e185d720852e2e0c680f72072002c822903b17160002677c213271a122a1d2c05f074930be09d848a971708fc3be86a7205e01ec03b83a5207e257c4b5c901260224444a29160874b08fc3538053074a4f6c825904706ce0b3c49f88ab0cb625aa5a3d4432079198e2ab847c831b002c07b80010cc62d1c0799449009a28fc0c68b8b22663fac89486a5010a1df44ac890126ca244406580cd0a3604e417d84dd09c233bc5f68035226a1c7423d4b8b88c201340ea936712be30bc47f8905026e04cc9e18215059a03148a18fed10aa00840149073282245243f9943522812d1e331800b01ee0004a24804d046201ec0798b471716121c48093011222251486a913322521a943be91618a361b4c26e944ca1ab41f409b8c2e971701342b3856d171644cc8948e2f8d4a1df44ac85d7120219349ef4b8ba0fa05046174b47a2ba44b489e8ff10d4e4e2a331c05f0cc650a251fca3f12da2c265ce8139161128fe5ce813b1715198e02f849b0d3e4f6c00580f7000208c433180f326a645f43c48cef027604e46478b4712db192c4b4c44f037123f616682108cc7434c86390d5009e0b6c3b18211115624f44ab894511fa1d0a005c0010016198c81c805d12c214349d9466381ee002c81789690002014c331940d207e1acc34792cd09ba25b4a0185d70dd6412c32687590ae2123498e851c92db03dc005902f000225a433193ab205a09c40af903c8cc74ecc82283a526fa412c3ed90488017002c02e850d001601744b0896901ee00049e580350102099433185d1261211e2331d3c70aae4b82005c96901ee002c4b686630bae07341ea83d3063e4df434793ab28060d941f383a68cc700044b49161001603dc079939f147e00044b49161001603dc079939f267211849d586631c5e44ea331c1d5009a0b343318fef20ea021407c802928560332331c23b0cc54ce602680f3000244b489e93391fe14fc626e92cca73f433486390c91fc6014499cd2cd059a1dfc04284dd019a511c48792dd0a394b3601a917f8d1e11ea4bdc7510a1125b6005916112d203dc000823104e225b44bd8271147f44ac9d5815f20e125ee00080f722c208c4005827112da013451f914d22761acc4bd9178947f4584118800b04e225a4331c00101ee25b4026836b147e1acc33188ad12061234966813922fd4b369d58e2f82be41ca51fd13d059a1dfc22b8a3e92db433486590c72192014435982cd0efe38ba005d16112d203dc00093cb009a4ce40ea936727e203cc966939f031a02141668461019a4d9448088ab091a) (ReplayFast.packedGroup 6 0x14c7e9926523d2515449e944b236e2e6c9f954558e8e483ca2980531fa601146d5886300ea014c7e992dd245e4fb486293ab24b212b4925545380a63f4c0108027004a460c862945184da1a449efc353040d1d1e0298fd30e8e009486293ab27bd513e96e92bca8971ab449953bb8672512a3a3d1e924ca36ac16a80531fa60114973886711961da49dd47458e8a19743a352e780a63f4c03a944f245e492c256925927564ef4973544f80a63f4c253942aa8171ab4011940aa89b05a4907544b8d0e07aaa24c6ab2883008c99a543589aa1beaa19c31f074150c60b490c4a85705a492c93ab218950a60d99126a83f014c7e984a327ce48baa0cd3ed2189505e356804928170b6c03a9395a65608426d5cdab272a497c0298fd323d208f41298249236e483c8c18b9b007a4fce1689126a7e31ae425f86e8a7db014c7e9815d02d6449c9de9258a7c7014c7e98b9b277a483c9efc16f24b14f2e81e922ea50308c40298fd31e2a3c4434882072766449c94093c780ce45f29d9c0531fa6058c0ae920f06a643129cac0531fa6095c8f45357897611ea9a9c6c7045536ae0298fd31b56460c12491e8a5bb014c7e9903d8946492a6d5c0531fa640f49078dab250346dc11e91e8a07b014c7e9825323d136ae11880531fa647a412b925f0d222e6c103912706a60b460ae90c484d70d3c940405381e60b44118903d241e09948db91e91b56449c029827124be1a9c1359183205600ac14c892b113a24f447e906104220b3c93292bf128e4d4c280922f2496264e3be84a10da50b4681582d125ba264c01a84c70101264e8f4804300be017402c922f236e264c83052dda3d20b4401a84c7010201748db8233047e460c92f86910dd61ba435a87869b5740ac1689395207a483c8f4823104d609c4132918324be46dc34182990d4e4e7c44e88a1257e24f4465894724d64184925877d0da60c3c2508daaa07b4b7481e82d127564e54973d3c7224d4b7681e8269236e4b9c9ab93b323d2013c96e9178a6af40f48f48f151e22091c11d918326ae46da9e3c15f21894e2e027938aa76740f434f82d123d2132c9d98231048e1ba43489182a7670b448f493b3283e46dc35986ad245e49949de8501224e4184029836b059a083a9d9c8ab26ca4ecca0f91b6a7670b448f486b30d5a48bc93293bd0a02449c8308053059a033496ec0f325b94e7e015829925fd4d9e2b1848ca6a70b44340937d24cd4bee48c891292d71a6c10342d185a212f44b54b6f8bde16724b5c2d100be25ac5b79183230b00cc040496b96de460c137925f24b209ac4b542d196de460c92c922f26a6497c25280f3230a08c413091b725ce0b448f45185a5f62dbc8c1803326ce081c2129184a6cf2dbc34e9182a30b4bec9459259245e4d4c92f84a5230a2dbc8c1803323d24ddc8db936725cd4dde02e8080a6cf08fc1668b76a6a748bc92c9353093e492a9a9d2e716de460c1378691230a48bc0799352a6af09bc019805d22f94d4e8f4902b010a2c2493293398d6a1ba297dd185245e2dbc8c1803324b247a407890612496014424f92fb24be09bc984c69104094bee352877d12b2240448893ed25814b9e0789060a30b132492f8b6f230649643f992670ffa4b9c9074beda57e251c3694b6f81e2492c8f48b6f224e4c2483092590b8a49645f6804f00a246dc91790cf097a483ca0c918497db2fb497d933924bd4bee92c91e909561df49cc851f245e243c49e926b25f54ce601a868f259a11f431384d301e613d286ac52d27f12dbe0798b6e97db47a424e84bd099248bc9cc925e96df078492c91e920560afc14c8b6f21aa492c5f6805f006a49640b3920f2822499c04082710fe6497a5f6c13124b248bc2cf8567093e2fb25b7d1e920560a640f082bf0262496425e84c900fe48bc2cf925f0ace092c5b753258c4e4ea298ec2710101032e06586d2a613092c119824724be46dc5cd920ea5f746dc867896aa5c3013c16686a728414b76042902aa5030ad410051858ffa497a6d5c2cf1b5648ba8c0c77d249545f635d869122eb4fa41158207250208128b4c69d040d43560b090c4a0970fcc16050458d3a0812821c7f324cd40fe32392aea07b1fe492f502f8fda499a816c6470b313fee3fb925e9b571404932496b8ffa483a45ac6a7048a0842164c6b300ae0b3c16448738d4a12844b5895889830bbc1d2c6c125690c3617792fa845b113c1d040cf865a04a2005c05510e5001e26080cf0016000486a903f074a40bc003830d208622d42848dab1b5208b40b0941720593fde0d181ce916b13041d2902f061a410c0b3903c861b131c0054007a05e015424e823104d20994822903d20761a943be800706190e9626080cf00160e948a7904b098e410c45a8b9b0fd640f245ac4c1019e0e9400584c72086453c9f944c18982132400546e78efe146a260c0cf00161274260848100a222d49e780f30dce46047fb86af010a25644809365019a0b1c8b485088dcf130400588b5019e131c028849d0d4a2564480936501e64f3c3738ffb010a2c240669175058e45a27fdcff50fce3fea8bad1850fce45d245ac00b098e22d28bbc2b30dea25ca8b1c4dd0e594586223845ea2a722f446747438cb61d0a373c6e722812c2602892bd05aa50ca45ac8b5161245c245ac7f7116945363be8763228d)) (q (ReplayFast.packedGroup 6 0x20c36080fd218a0d6c135944c86b7014c7e980fd27e509ae033838b27d103f6a33818d00a63f4c8f4825720c2020c36080451e2a3c4407e806701f608ac9f482ed05ce0e2c1c88405241e09ac8c180270d0601d443292bf277607ac933832d25a109ae01e8359040210ac3dc40fda8ce06340298fd320c247a4022912701fa0d6c1358021004e45a48c1426b80a63f4c830804523d209ac0c69467224e03f41ad825700ea219495f854f230600fc940892b20560a440298fd304ae066409481250032492c060877d08ce2e822a7d46700a63f4c830804523d2063489380fd06b600f48b4435ba4ce1a040298fd304ae0cb42ac8865257e153c0f5835a8a9f014c2a78fd28ab3014c7e980750a9f009c1add3b3230503f689380531fa603f41ab934081fb00fc07e92ce825f00f434d835b040d03f6893818d00a63f4c04186c11e2a3c44007801501fa08ac9f482ed05ce0e84202812f0ab24e820c6c083031a48bc03580531e2a3c443fb92590972258427b858301ea13c42a78663807611e2188c4b90cc506360298fd323d2095c830831124b246040c6431180a63f4c25486a520c201149c292e684d741848f4826b0cd20c420c6c0531fa60114a2c91830d4a12a4a0f84dd031a492aa0fc0531fa649942ab93b1a7624312973c23100a63f4c03a802702de518c8c152818d064e7a932c69d008211fa334c6cb0f150c46118875900a63f4c022925f0dc2098c1339183241e009c22b92e710ca219c95f88cb27760c4c93382992056014c7e9803b282250c2135c75920c247a404186c104d6497c92594690622483c5cd912700a63f4c022800d00d648bc3348249119b4a048c1466980a63f4c251945300ea218c43393011222121c28f85630ace193492c84c50bad0c460298fd3008a115c33480531fa6094c04186c11e2a3c4411582c7062223349b992e70042009ca0f426b81061b04135926528d31d44115526580a63f4c334c06724c909ae0298fd304ae1d6404186c1008a3c54788920f0cd208a4a2293e905da0b9c9178015001a51648c1826b080a0d14195866b040d19a690780531fa6095c3ac80830ea219a2a20c8cb061d09ae0298fd3008a51648c1826b288240aaa2cc6a509525162334c37f070a020c36080531fa601141158013001a01ac91784a90d4a19a48c19459804e1a0c4a646699e2a3c443349441205609aca2c54418d4a014c7e984a9288119a61008205069e19a414784048df31be414753a182ca49629a0c163241d49960b191268e8719d433487ba8107020c92f92651b5651a43a191830d061a849a093a1224e014c7e9894b26e651c25f6c6830d421d945f6939ea8e7008c02280748e874994041925f0ec251d492c947326e6252ca34874320564994041925f0d4236ac0298fd30da619f4340804124ce51042aa922f097211f2a3ad47310c624f49328dab00a63f4ca3a91b70092067c8f454758106497c932947528e64dcc4a5946924ca020c92f86a11b561b4c33e86810ffa0104933920f06aa097c10354758ec6492aa39d3a1224e014c7e99471a8e2010c0248045009646dc830922f0aa649640d980531fa605ac0b790c5241e0e2c9585471a8d2014c7e987432056008ca36cdab00e94e86a3480531fa61d0c81580231b56011c03a946d2306014c7e9804728d21d0c81592650106497c3508dab24965104a35922f0cfa1a04933804128e2483c3fe925909724e82a38d46d2306020c92f87432056492c02080531fa649946d59469008e51ac34092670cfa218c49e8355040e097c8f4819f236d51be020847ca8db020c92f92651b5651a434180531fa61d0c8158047249651ae01186a10ec625364a68074a8d3020c92f946780a651947e945838b0615f430547438106497c0298fd30e865196257924a90e736ac02980751fa51d0e4398dab00a63f4c0779061008a01d4077906124ca020c92f86a11b56218c9b98955129647a43b287430da550a60298fd302ba50a2a31c25f241d518616d88b4a8bf05bc9075459855e1012439d24b0106497c01080531fa6009c8c18025218a5164933868110e648bc93286a11b561d8c36989491222146c26e92c1097249640b2816f224e483ca2ec19901f6516e1a98124a8b31a74a2bc55f06b611fc05d820890e74994041925f0d4236ac0298fd30902012c4ac93351202008401380251222460c862869d24961d8c002851b10e61a0426e84cd24ce156423f54558fea499a821c55725c9256e2af904324b1001635080048107014c7e9895b245e40f4932895b245e47a46d58083059246da041d26512b648bc35580531fa6020c6d58f151e22018ca0c9183004e4cd2a0cc04122f94f8e01f941092b7014c7e9895b008e012489393e3236d256e4ad9418a89f1a1c9cf495b8106492c03280531fa63c54788944b12b600840138023230640ac34884bb08fa4b044ae855d09da4352a25c0531fa612b49d5925892b747a4932924b0ed636ac0298fd300ea219c488803f12b6146aa0fd18322fb098c8be495b89ba1a3c9ab474789f2256a0cfc6ad033d020e8f48dab24ca014c7e99061008a0b543a3920f28a6515449e9301288e512c8db86bb04ce033404180852056513c917806b288a08ac1c282f70506515c0cc803701821374925876b283e01d428d891110cd515e8308747241e) (q (ReplayFast.packedGroup 6 0x51fe17d827f055151f637e929e858b085c16282f2a8f7188c94f5479906220f467e54778d8a08a2a3ac535020951c624c87bea8df108c94f546d80c6089aa22d4450a1151a68978961073d519e20881e3077a0d0a9c4c67127114a4e1849292a8cb086411183d0a8c70a4c19e4979904a25e40d8545f812a0aaaa2ec6970405515e10682dca8ab1a6c34b8820a89b51341a154538b6e1502a28c42f253d513646a88baa8971d44070850aa88714942d48576a863136c06a8092a8571c74388867aa74310b49d0541f8166507aa14c1ef06b9507e055801ea82307bc139540d863e0d829f9c5fb09e94fb634a847ca7971b2c3ff53bb8c0213d29d9c3792763237c44a53a18c4649629c2c6c104514d0603182f6a6430e342ce531b846e463a97ec22301b20bc2973c88f123d4b7634b8206a4e707bc1af52678a5a166a92fc4970cf54966390929ea4971c8c05d82c0a45f038499f520f859a0dda467c317041a233c46282dea3d31af43e751b7a5fa1eea8c1c10f0325449e1b283f9057943161f982bca0c3246429e503d88920bda817c5490c1540ae18b88e49ff70cd41554fd38d7608a278acf0f02e13c4e34d82029e1f221c43e4daba52a0d0a4adc03d0401140e10b82f0861b1a4410140fd8d2202fe01982048143130ca06408380c249ca029c95b017e028404180531fa63c54788850309f603f40108027004a460c862869126aa11f207ec0fd01060284280922f00a63f4c92584a3061a51b207ec0830142256c280922f00a63f4c92584a3061a02fc07e8dab10ca218c95f930112be25648db865904c6099c8f49183241e4e7c01393bb03d640ac9338337218a00dca08495b861a02fc07e8dab0142014c7e9849d09761314917925912b6219443192bf2602257c4ac8487236e19642b381db00c6098c133912723d2460c907939f004e07ac8158337010e00ec93990c492b712741868dab00a63f4c03a80bf098a49640298fd328a6517a439c06101f64b2a2acc6b304210c46990939e861b020c0508053061a3f4a05fc0a10106014c7e980bf061b012c18840bf8142020c18880531fa621cc0108025218a008c815830d23061a7492f855906a602fc2ab895a8ab30c348c1869d24be483c3fa855890e7014c7e9925f09521a949c288728857018c260412d885604b2466c683004e219443192bf127a24ac0f588b5082209fc2a7430d80a63f4c92f88cd245e12a43528027061933be01393212501233605085010105153e3538049116a153c10940fd8142020c28080fc8a9f0c5c21d82e10913231446740fda45e03f48c180830142033c8db86b30912014c7e98027009236ac98d44898142020c28092dd245d03f6050808300a63f4c07e8501279503f604180a101fa0c46280922e81fb014c7e980fd218a009404180a1019e46dc359830d9b564cd216cc1b302b503f6186925f010603f405080cf236e00f4a2882d901f61acc0298fd3009236ac05081b3273a4ac42b1836919dd0c360298fd3061a483c0b490c5025e5152186c0830142033c8db86b300a63f4c6d5830d06a64ec2186c0a106220c348629429224e020c05080cf236e1acc0298fd3009236ac34e820709124d82188c05306223f4a07ec0531fa60284030912701fa497c188c15d218a0c36097902e85b3020c05080cf236e449c6d59443241d03f60508061224e003434893b3040d033e031830c8143153c07e91b700a63f4c83080451e1e3c4c01f80a1119a033c92c93ab24be0c448c18027207a1a0c01386a7008a219443192bf127a24ac0f58935116a084c18b841105ae0b6447288b705510c4607e91b70a9e00fc46680cf24b24eac92f85570d3a4994188847d09ba48bc24e924b12be240448887790a3523362a780fd236e014c7e98237048209148c1920f28a2497a067c54f119a497c925944b019d23360298fd30962033e06780a12056153c01f80531fa64184022807502ca05bc0139127241e51748c14559a8ae499a05fc20908fe02fc09440cf9ff6218c98080a12056153c01f80fd236e020c78a8f110d1e492ca25895f245e12ec9ab847d09da13f49aa40a18a9e00fc466925f0ab2504493380a10fe64962050c8cd24be153c01f85592822499c34080fd236e014c7e9824520c2021401180450aae11f423c869d09ba460c0508865207902860298fd3004621b495f80a103d6062c067455981fa46dc0298fd3119a497c1229061093a51cc431930125ce496425c8558a5cf3fec466c0531fa6008c2a7803f01fa46dc9d5925925ce48bc35984a7266a08dc46652e78d1e153c01f935709a6153c347803f097611f42ae9357012a13d22a7c0531fa643142a7944ca5a300e41025181866e079a2a7d0c50a9e497c8c091e8a59f1a74a37518181fa46dc0298fd3048a0094830804524d622b49b9903da8ca01d22a7c0531fa6009407e91b720c201142a79183046e4fb491786b323d223f44569373207a01d22acc95f245d153e8f4826d0d22020c35a80531fa6009407e91b720c2011411e93ed245e1acc49986e905a322b424e937300e903f60298fd301fa497c2a7920f1736449c2ac82d0a2eb227c0f5455981fa497c2a7920f17361562334c03d28a1156689380531fa64eac9d0454f80a63f4c07e925f02de50aa1adc263040d063634e804122e903f60c680531fa6) (ReplayFast.packedGroup 6 0x1dc433f825709521a944a64aa780de21445e08aa709c252f675a8ee18a0203d2553cbc10c1217dc27a8aa700de21440fc83ed07fe0b0407a94bd053a3b84a1dc4af0a023af2770c03f03062ab45f4846f17ea14045fcc1111bad2f0630485f709ea2a9c14e81f907da0ffc1608bc11dc21ddc3c58bf89dc3012c0c381891daa1dc412b9459259600025e0c04b09c23b54020877104ae51640004aa7853a21440fc802107da0ffc1608609030617dc1fd8bc103c2074c3428249273e2274a6284f528761184025831109463b8401f83651bb60cec5538bcd01320424427543ba98a0924342939f1142254414e806f01ea140475a8ec90eee1384a1d54c584921a149cf88a1119621bc4a8829d0042531405180090622127434686b5053a1b8c3ac870b107e0c4aa62c2490d0a0084270803f298a127425d831100963ad2a62c4e109ba4b8c2aa8ddb298705ac76854bd8a023ad25e0c851030e0624a5e92cb053a01bc1f683ff058218242fb8bc109ea000407a877717f21b842808be909463892a5ed4bd053a01bc1f683ff058218242fb94b9296613d400084e116d952f60378851297a033c07a54bd84c6530ca5e81f8a987530c13182671c41530ea618850a84719d4a1154c3819e530603780f4a93b0fec3028d7b1b26361c34886bb1fe619eca4e879690a30ffc1fa885101c20bdaa57c041006a34faa52c38b26c12dce6eb81691d1d2c4e01f8ab19b8e27ae0c3818502d205747108df307160542428c1f907da0ffc16094b9293e2c4c3af94af10a234fc4f58ab11e0e3862558d4b9295e21444f58d3f07da0ffc16081f916261d7ca4f802115622dcc95a94a504ce52f471054bf9196115c18954bd82d24c5aa52cd3f04f60e2c6f9815d262f00fc6e34bc189c200025b9c69f0d8e1aec7128e31009619fc254894c956352945b949eb9a7e08c4a59825704561aec7184851a95e52e4428823129660924125822b0d76357a428c68510a252bc1f683ff058207e4a5c8b130ebe1bbca4f81e91142254438384e11aae21441f683ff058207e4a5c8b130dde527c3af868503d222844a8870709c2232c452830f059e39340e9949f03f200841f683ff058218240c185ff007e376c28286c704562f04558809913d6127425d8bed1da927ae4f5818315622fc4084807110b12f066ed878504ce05a47494851a95e0fb41ff82c103f252e4589875f293e17dc2ff86090c0a24ec0108d7b1a721a1412492ff113a24f498b88511afe01240cf48518dde1d7c6bd86850042092497f92bf128e2274a5e8d930d76099c42849d982de3642428cd871af6074c00883ed07f600fc3478d7506ba19ec19b878d13b22f04428873f17a552f635086d3095212c46c58d91007e154ca5dcd7502ba35e298bc3ed07fe0b0498b8b73294a35faa57c03503f12f0e16a830e9627527c71d8b13006a359a589cd9b004209240f488a110de2c4c01f8dea9627366c30485f709ea3b742708609030e17fc2fb8605030a2f0c58980a3018a36fc0b5815d1dde3844282858b273952b635d822aa94b08aca1bc6bb0f094c5e167823d16d13c1e16786ad00920c3c98b821083f3061c0c492cb03f20fb41ff82c1030e0fd40c494a5295a3c1ca1b82f29e0f527c0c38189294252bca5d8f07059e50dc72c54bba942278c0c3818909c23b7416794371c9952bea5081870312366c16794371afd527ea57949f1b2d52be14c829d1c6d52aea5582d5059a3972a55c6090bfe17dc3028dad059e36faa52c3ed07fe0b0430485f71cfe52946c141f987da0ffc16086090bee07e473f8d832972529627a8e1d0542278c2708e7283f3061c0c492cb07ea0fb41ff82c1294a07e417894af030e0624a5d94ab003d52ee6bf8d731af60b3414d94a0a95752bc14e83ed07fe0b04a5781f9294a52ec4e2866d0c1217fca558506a977529430485f7297a13d4a5d54b5830e0624a5a54bd846252f20fcd4af07da0ffc16094a50c1217dc27a81f9046252eca5ecd7f046608fc6bd93091b2552ee0c38189053a278c27092cb1c9a08cc00041f98a02061c0c481f9053a278c27092cb1c9a3ad400f80010d66015c33681e908f622749a4c49d269107e60c381891b1e1ddca5c8d7b0536007c33c866d0ce619dc4e289e908f601fc0fc54b9830e062496554b7a65601d2a5ac1d9003d278e0c3818913c6007aa59d4b3046609246a254b39c3208f469f54b1a962092c11f8e18a96338c41198e54a95f0fb41ff82c1294a061c0c48d971cb2007c0ec866d1c6e0a6411989c529563b043598d9703b238dc14c89c5005619b4a56847b093a4cd403f8d62a95b18242fb84f4a95718242fb94a909ea11eaa54c4bd097609daa53c07f04ed52960c38189286d528e3529334a943061c0c489d5003d527e14d8d7a835704e40d5491d8c5210a448e418d8d8e01ac0c6549d86aa080aa4dc09f032907e6370827703b2007c0fc867a8e1f1c3c38d867a92f7123c075897aa933202c37b860aa92f184c8c15495828a052c00f549385120bdaa48c7190e1a19eaa47c7a90f5e19ea156c6710cce1eea153c2ad07b60a9a9c9c6472726143aa46c6370c722cfaa45c21705e9522606d84990a11521e2c18506a90b10bc40e54518c62514289acf7522f6091489a54838d36082217cc5e90a7d0bd617c83f305e95206070875105ed))))) (q (q (q (ReplayFast.packedGroup 6 0x52e4a5184c184ae1b2c30485ff0bee18147138cef17da012402280471d8a39246d88dfd019e13041c5827a845f251c0e887f70d46061c0c4822f1b724b2c7164db984ae33bc5f680451dde14046dc422f83a2251c365822f0f112a9e33a8734845f061c0c486bf25961f845538589045d369e12b8cef17da011402389851c2214046d346a38eb2095c6c88d6b25be35ec34180271b864dcc4a586d30d421a8c25c8d9b154e16249ed4dc380ea011c6e152df84ae35ac0c3818903b2007c01e8d7502ba370e4c28d789ad7061c0c492cb1ad519f6011867c9ad735ec6c58d35809651625fac6090bfe14125f8c057127d2c260428b089783092c94049478fee356c69c81d100120ffc0c383ed03124b2c15d8d3f05321a0c125928117da4afc6b389470de22f043ac86d30d461a9435387ed0ff235bc6a98d451ad6353c2c4938e97831a540c381890e62355c3be8bf113d22ab6235801e954f095c6d18e3f19de2fb402580451e323b342808dc28faf1f5c36086bd1cc51f5e78c86c51cb907e6378932c83a3074473d81f90fae1ff473447d783f2074473d8187030a1f5c0a8838f0fce3a2a3ebcdf903a239ec0fc87e71d1605846e688a70fe63a1a0fcc1d11cf607e43eb8aa7006a352a553c25104b2091470e8e691c8200f46e68185294a2f023ebc1d11cf607e43eb80351a9612bc7394985830e06142c581528faf07e401a81d11cf607e45278985004239dc6a58aa70fae01d2527c683008238723ebc865257e1f847458a4f0042010401f8e1d1b9a07ac196833b0fae3a1a527d2bf0042010470e8a4f03d52a9e0c38185009601240238e6f1c8237e42c5815b07360e2c74587e91cd1261634a800883f307e473b454f846209641288e6927be387214fc1870306049a0fcc1d11cf634d46c18009030e05f40c48e73003e07640ed866d1c3a390401586830d4e08e40fc89850da6251c4a2894b257e24f49b992ff03d60a7c14a8a4f27da4c3c25c8d4b1cde5124a39854e949f155c2aa8dcd06763a1a4c2c66d093a12bc250847d1a9639bc2aa88691d0e1f6c74541f983a239ec3bc8e7283a3061c0c481f903a2007a238caa7103907462388e7707da0ffc0ec82bb03f200243458d831ce6076470e802b155a0fb40c183fb275613146e6847d0aaa3a1c1b28687067626344eb809703d226140c1898d03b639040ec8e1d03a208c45fa81eb1a9622940788daf0212013c42c44719b06076470e802b03b607e4556800908e208c4527849d295213247378d4b00964e949d14a4f83b20fb41ff82bb0d16360c3718e730b4a060c2ff85f70cae193c4ce89e714fa027c4138a4f0e3e29e2238c5a508e2352c0fc8aad25bd4e960ed8e4100ae1acc0ec8e1d030e061449e930100164e942458df91d16158c0ad838f06d239a411a92b688e3360c0ec8e1d0056076c7208237009211c424e807510c64c0425d895f1cdd2ab60c38189280921be337873483f30084004868b07da0fec0208035007e38746a58dcd03f22ab4262886f1ce62fd472086e30dd2099c734835d2846155439b871f25c5508e3f88e869e171a2c9cb4bf597ea39bc35984a3266921be6e68d4b030a1a7c35d86b91c8239bc024815d1bf221bc2b1936106d24adc5e6c8ad12061232437c187030a054a238ce770bfe17dc32b8e730c9e12b45cf41f98462093411b8e691c822e6c35d8df903d2058473b41e9898a1ba2004c1f908e2010401a8e1d1a962ab4004823104a208dc73d8e410d1e131435d86e8801307e42388e7f1b062ab40208e1d054200d46a5802103d22284452886f26e62f3473d8e7309c212bc051800900e92f36020803f098a360c73f8e1d054237341f683ff058218242fb83fb09ea39cc97184e10aaa3a1c1b2833b17992fd69de8bc182ba37e2556c03f1b9a00d46a5816b1ced2546061903890a317fc283447190a211c40fc467d84ae528a238cd970042010401a803f293e38dc6b18de7049211c433e816b1dda057470789511df224ac44e893d030e06140b4936102a63a8c1b4858b07163b0495b8e5892a300840ae8e0f277a3b04025807509463b6233ec24910ca4afc97f81e70cfa1a1c1968f0b12a205ac776495187da155423b881f0e6d11c601a8d63008238dc124803f1bce0084238846f12a2219443192bf26024bfc0f392810d0e0cb477c8f0b097613147608eed254e1eec3c78f1092a3127403a816b00963bb425c8ec0929b060c4a68bf490a307e401a8850929b0444556485190a207e44a68bc11ab60a741f683ff058218242ff85f709ea355c27086570c9e2fda428c3ed07fe0b040fc8851129a2f0414e80210c1217dc01a84f51aae1ddc27080f5295e1a1401f8d3d293a2fa428094231aa6228425089511abe1c2c9718555101e35aaa4ec685098a12e46af8d5304961a944c992c303d1508e34281e1053a07a40f682312966092c19d86c11abe4dbc6b54bc1806a34e2553c68d0dc52536553894d1b1601bc7708850929b2a9c42881f9004253144a68d930d6a508c5e084a31b1d2f06010804b00ea219495f94b91af61a145e054239b2607e400883ed07fe0b041fa8231047a09241298d7f1af65274115869128455316010894d1b26363c25194c5046208f40678d7ea98b012c03a933510ca196435992bf1afe033c1318bc1a93e4bfc6bd494d8096) (ReplayFast.packedGroup 6 0x3c41788db5059a2da403d94a08aa7120408584c18c1217fc238c0f10a0d08be0c38189138a007a085c72f1aae042c75a804b129a07446c7822f0aa618242ff85050a0e11c44f18e4d019e277c11884c1000111c608581d1045e154c00483ff030e0fb40c4849d08e24b2c15d49e3847a4f024a6c18703124b2c350472f8e5e13740e8822f0216154c004860907fe061c1f685ff03124b2c15d8b728e5f061c0c4872f129a4b2c69f49df84c6033a4ecc0e101e92536397810b0c1217fc28283ed07fe078415d8d3903a20a64004822f0216154c345818703121e0435a93030dc611ac4f4801e88e31a2c238472f80120744117810b0aa61a2c1ff818707da06244a6849d09464b2c15d89d91d8a11c637887810d6a11c439749d98c1217fc39c8504929b0744117810b0aa6061c0c4894d1b16276412489de93b3061c0c489d913bf4b2c6bd49d98096002434581d107fe0fb40f08027057601d44318867260224446b38d9b0f024c0c5e5895f1afd25364ec81d113d609241f683ff03c20aec556810b13be278c5f4803f08de25345b58dd693bf0fb41ff81e105760744117810b0aa6061c0c48aab003e277c37089e98efe27a2555c3ed07fe078415d81d10216060c01f846b08ea2aac5f58bf916d70924011804b09812ab60c38189138a2db45568b6a93d70744117810b0aa6002430483ff030e0fb42ff85f70c0a0624a5c82bb1c4e2fb4a5981db13d64c5c00f4bed8096008c345944900ea38ec431878126064c0469e4ab18d761b924ecc1d1045e042c2a9829913b2218c9808ab129722fb26b3c76b0a352fb630485ff0bee18147138e2100962fb41338b9b1fe637cc4968e3e95632764431930103a20a641488009045e042c2a9868b04a62ac4a2494b91c761e049818d3d97962fb64af8e1897971ad40c3818903b6007c23586e296e74c0c2824ab18532061c0c492cb1c4927660e88299045e042c2a989d9009601240238e491c4a37f4a5a8b9b007a2dca4ecc1d10532008c117810b0aa601d411e825313b239247128e8f173619a46fe815d1bad27660e8830904a608f414c822f0216154c00481870312146c487930112b21aac9658e191c76276471049e19c763a9c3348dea8aa7364c6af8ed51d7a012c2518023030e06249658e31049213069f78310821708bc08584c11abe06240c381db003e00fc6f1815d1c16154c5f644c18012369c26049d984ce2d0a4aac9d91b0d1306004868b0312061c08581db003e074430483ff07da17fc1fd92cb097600fc15d89610a1613044f089551a7a0d746b38bcb05322ac25e5c18315562f2c0878ddd02de374a6b3cd7502d2361a69ec5ff0c0a099c0ac94030b392556363895504ce07a24aac6c712aa038495a49e183a2042c26085ff0c12142c0c4818703b6007c01f89e11bb6530c9de8aa582ba38024f0c189030e076c00f803f095a0384429935304ce25546ee81691d3125561fa83fb25b64ef41d044c18312061c0ed801f007e008469c8d571ace52bc3b5829927ce34f411882671a9e4604a5f88a0821707440c38189021634e46ab8d45098227846b382cf0d5a1dac9658d3f00560a6418788c9118e4afc4aa913f25fd13060e8818703124b2ca59410b801235ac34581d1021608c411e82532966391433493f11b9205ac728410b8982042c6bf804903a2061c0c492cb13c21a846cd874180ea4cac0cf44c18216363c6b584ad1b224eac9de94ba821735ac08584c11c9a12b472893ab277a37240ae8df48983042c24e8d6b0d72278424d80090d161d0476e84ad098127866b58da70011130677793ab277a13023a0c04907da0ffc0c4818725960aec24e802303a2060c1fa81850e720b3c356819f05e622a445592bf119624443a084ad0ed6508418784530532073c716864d0b92147426e84768e8306240c392cb0306000414c81e7154a5284087803f1bb5042e0e88d6b0d7200241ff818707da062496584bb0576369c0858049008e397470c8df5053244bc731882317e5042e0c481872596008c345807510c6219c4aa88cb1222042c7268e5d1c321dac14c83110a3e0c4c32d865910721d02085c02300ea219c4888863127a219495f8189030e4b2c0c181d5033e38ec14c81e713c2277c555801f007e37ac371810b0eb2215404c851b1db9369e3c083469ad708bc0e88d931abe3b5472a8d6b1dc23bf26b5c049047a061c0c4876b059e067c45588cb061e0a649658e3097db05ac7734b1384a63a7a584cd7f1cba39245848dac94871aac99a49478492094c71046a384ce1b92238c3ed0bee11c2350c027004635ea33ec04b26324a9a117c67d045e1a846ab84a11dc2354a350c22f0cfa12bc25494bc8cfb061c0c492cb045e12740e8867d1a72359c69f8d570eca0a641259281094212ac4508d531ab6232c18782cf1a8a25842c487e11add19f60c381890962095c25784a91da2363c76e80011d6a1d9414c92811142232c18782cf1c9a076c2a9801f1c0200fc0ae8dda898337ac0ae8e10845f07444a382570fee08bc6c88d8f0efa35ac96f8d7b0d06009c6e1937312961b4c3508ee11b3508be0c48187259607444a387f70cfa13041178da71b7108be0e889470cfa130411782570fee1b2c0c381891c5a00043be84b914862e8400f8b1304ed08be0e8894704ae1fdc3518023045e)) (q (ReplayFast.packedGroup 6 0x3b542548eb4845f00243788097128e0184031850f0086262c1178097002e002434a867a93171d6413586bd13163af46c58e491bfa3ad47668023095e52dc1b3498b84d6277c0118b0913163954705892f1e052c2634f84a91a6a01d443193732602252c3698681161237d470089411c292c2634f892d001638fc77a8f1d02c6155475783550559277e6c98d791afe368c254892e845f025c4a38061001a277c0118d7902c608bc6c349df84d6025c021850f128e018c03089e913be39ec4c589e31ca927a675e8d8b1c9237f475a8023095e01d4431893d06ce3b343f6878f1d91277e35284a904d64cd2026c04d1e0125464a884a91317128c76a49519d7a12bc75a49478a1e40e22a7c6ad033e084416d8dae8a1f025c03294c084d7002411886a30a9e27a428786e7012e01ac11886a30a9e143c373809713d2018c135450f8a1e39ec1288e1c8a1f095c1248e3084d7153c30485ff04d6143a2a7c6a302fa08c44a68d4b1abe1b9c1258d3e84d71a8c11889e90d82251c135854f04ae09247058e310d2e1b9c04b800d040e0d4c0ae8de28a9f1a8c1188df91cf6094470e86970dce025c006854f02ba37324a3c94704b2095c7344947962639ea351c2310d461b9c4f548cd96123902373c0390dcd1a8e345817d046218242ff87330d46352c69f82471a9e2d0c466894727e214124a3cd6f0fc6356a351c17d0e6608c43518e1d128e1a2c5a188cd1c7e2fd49f887e31c591a8e118824d049239a45a186a3119b0ffc1fa939126823fca351ce8b0d461f6474346a39d161aec34586a326de1e045fa84bf0fc639da399d4b31c82387411b8d4a8dcf1a5c15c82048cbf0fb42fb87330e621a4c40e41a7830e062433b801e82fb05f40d2c0f3012d05f630485ff00b2277a004c0091db104fe0d281a71261032693a92fe8013032400480f31b2d03266b1813f019104f60c3818903b601ac00f40c9827a38dc0138e7f049203246de804500ea219c48881890012365c01d818307fe0fb415e80c109ba1b9a09ec18703124b2c0048d97027a25440778dbc827b01a470780651b7a017c6b1804302fa04f472c83ff07ea197c73f82f1059a08f45bb84b902ca3bb232fcdbd1c1e05f409e8e590012365c01c82310cbe3be40b18ea31cfe0b3449a877d115622b44659373061e01d4148802522da0d4c6f3465f9c1e36f472c83ff07ea0fec25d826d1cfe0bc4751839d059a0dac60f417d82fa358c09fc4af095a2fac77c8eed1c1e4eac09f417da97212740048d970072017c76084a11df209bc98480bb259904f630485ff027a018c5f6413f82ba379a09ec0091b2e00e4a5a40c9801203bc6cb4009812a03246de8be917f22f046b1813d02fa2f046b180c91b7a025432f8ef90012008c024807510c64c0449e886503aa18242fb809509ea060c0c2806500c23b04707898b08c21acc95b848b04da050409f8b0b1516026442a465f9782358c011804900ea218c980893d02fa03246de818703121a9c10992cb00ca01847608c2f1c1d05f65e08d630046032469b817d1c6e197c77c84af04a21a0c69c8e59009251ac03a8cef119934e60648dbd012a018c004465f819236f404a865f17f3396403180968cbf38dc5f48bc11ac608dc32f4be99782358c04a8be88cbf2f046b180490d1e008c30485f7012a13d403a886326022fe432f847a97f312ec4af8ec0978303246de8095178103260648d630186182404a85ff0a0e017c00440c98186182404a85ff0192025c5f6c06b0a0d032672c813d012a03245f4c6090bee13d425184af1d823be434793570cbf003400440c9810a011472c865f1c1e008ca39886301920b3473f465f9cb2011432f8beb28e6218c980895f1d822fb449e821306d22fa25f6c6a70d623be478884bb225d2fae25184af095a3b0477c93bd1dd92fa64319301030e06144af8ec100d2054232fce59027b08f473f40c983aa511c49e8211041e032432f813d109d2f2e31f81ae978301640044b73894650ea5b6d49f054238725b5c67f048a1b4a5b4c83317712ab6035935293d718242ff809713d6277c07a4aab89424e624fac18703064e6a4f5c0db012d27a64f48e4104ae39524f4c23d048a39ea4efc05f0a0d275625194489317383c0b18ea2929b025c2a980db1a752286167943f033d21e6345872f8d6a4e5a2a9c0c301e908be0c38183004a1a84a2d8d748217013c8bc40978216025c0ed89f483a32f04066d4411141025e4ef83ed07fe253415d872f0216074400489eb012e52ac06694b10aa60a6443c8bc11142232c34a8035045e01fc23d89f513d21d6438f89ef13da20b418948799b760b3472a45539c320b346d440cd8c1217fc3c083470a0d025e0e889eb07ea0ffc178855307da253415d80090c12060c2ff8aab13aa262c14c80971c4a38646d4804f0a16033443c88ad1b4e3864a58926b1c612aae08589f5830e06244fa49eb8216061c0c489eb13eb00d400f49eb801217fc304810b0e5e0fd41ff82f10aa6362c4a68d7b03a235fc1198d73059a142c33689c700fe4f6c4fa85a113d6369c6c949eb83060614255877d25c2364422985c9039d2146304848110a125360858187031225324efc0f10215271626586e88e5f042c0c381890e5e25360ec8033003d1cbe7268d8f021607441ff83ed07ea0aec00082990466) (q (ReplayFast.packedGroup 6 0x13c47e431d88ca14aa0ebc1d7063924ce20b89329317190c95749858c861742395c41b0e5525b631093a886b71a441ad4961847e49aa496c0551259153e34b854e8a331a6428c4955808241124a8c42328f52536318948481fb09bc07e494789924b3249fc06b12c124d6020916c9267186ca4d492f8c364a24a4d492ba5824fdc15d48cd8c2e044420d8192916b085c9a84879a3a605948754851829a25b2411d2f103591f5e1f983e705791d0631e81390359140e22685028e5f0fe41f481ef05791cae30e81948d4304dc0d4466180c64d0a32fc83b1975196601f935527d91826395881e8ab31bf43c3454f80720ae4104437d89d613bc305437b86fa0f741bd4519807e3faa261c0a10c8e130c34785a1259a189c29693f48a1f189c260c4d321a90c4619d81ea81d301a44c2404390462eca005c00b02fa03a44a68009008650046a9404380862142074c17d001603a44a68009062213349fb4311801605f46ab8d5f1a961df40218d3b129a09ac004818303120c4409e8d45059a49ac45584f311960304148830e862300ec4a64043801605f402140e9862203a402f81a486230c4425c80e88623002c4a693f7001103a6260800b10f22532021c0ef1299002e004800b00861274345872f17ea002c00486090bfe0c4404b806501d2142a021c50f10f2010a287c0430623002ca00800881d31ae4345878109261b8a021c50f04d614641888097008600240058d8b004601d4431893d2072018c724819f01d23b12188c00b0622008c012854f0d4235d49d5866912a90c46188854f890221e2188c4810012002c04b831101d31bc43c086b501d10c46025826b00ea218c49e8865012e118428c800b0c1217fc2fb86050a9e156403393350cb219843558d9b1b7e3844188808510aa03e40b189e08ab3120446694ab0ab1153e04b806313c64cd43558e5c81d318242ff80e90ead1466005826b0012153c73787d70a321d044958e83116a197a495c0090e82153c73787d704d6290a45ac6b71e151d0601187411b0521e630485ff01de141a32fd3bf1d15146600584c51ce600242a78e6f0fae012c005868b04d60fb42fb8e770cbe025c6c180170046512403a867d1d06219c74586f10f021ad448892e90c9e1cb426e851881d303a4283465f8012197c2a78e6f0fae012c135818303121d0427980c105220ae470e807510ca4afc9f792fe8faf128c739454f8fae127445a80651b5e197c09e8e410092002c135800910f23a0c2a782db11564d94a0093631b051f5e45a80651b5e197c09e8e410092002c13580090fae39dc25f88791d06502c6c18741282d1f5e45a80690fad22d600580092802025a3ebc1651bf1197e006803b012d0d9e07082f0809b1e043ab400b8012002c026849d27ed04060ec8039003d0136080800b1cf609ac00481870306062434a803b09e64fdc23f80c105220ae4718802706ce39540ed813d003e3af4021806300ce01d46dd8e0b10ca218c95f930125fe4af449686871dfa3c0c3eb804c86cf009c037804900ea219443192bf127a4bfc0cf86590d0e3bf44998f011b76155428084cc8203002c0378009030606241b3865f0042009c27981008cbf0d9c32f800b116a24ac49748b58016197c45a892b807604f245ac65f06ce24ac0c381892596000476e8e731c9a1a0c45a492b84d6010c03580651ce624ac726492f9c9a0124739826b0a0224ae6da94b7126922d6024893e86cf002c01d800b001213cc32f813d116a002c1358183031203041488367125622949b98075009201140778dac86cf00240c4818301820ae4148813d04d6387470c877d0092228403a8e3b10c624f449a8366916b197c0058009030606240108027004a1a5427993f708fe030425c82b91c5a371c2af87f31c790d9e28083668cbf002c037800917ea1bc432f88b50042009c01284f30306062406082b91b8e1a549fb847f0aae1332080c0c10572040245ac92f116a3ad2497c03b04d624bc4328075009601140778db0925f4afc037826b001218240c185ff0bee18140c4869509e64fdc23f80c1099a155414882b91256389c71e804b0d4a1a0403a91671325197e135800903060624737804b0d4a1d0403a886526e64afc4a5892f09e6030452786d30eb2197a497c26b00120a4415c892b1c391d060c181890e8122d613594a286cf060c0c483671b511d0601080271c3a0d9e27982b90181002e13580970a1e251c031800b12a20d9c6bf8e49289239721b3c26b012e251c031800b0a1e25441b380610e82008c0128d831b1635e44ef8d9b1aea2fc40b186811b0e229c6cf47418d4e025c021826b00ea218c49e88b50e820b3c99a8e6e8e83025c021826b0d4e01d4431893d04260da498080611d8a3844497848b28123c621b3c097008639ec6c98e551dfa008c3a0400b812e251c031850f1316002c73d8ebd1b263954117c02313c5002e28789471316025c0308043001a09ac11788ad26e6240c03a8023004a362c6bc8d7513ea1a940058d90845f09ac2878947045e262c00486f1012e01840318043002e0fb42fb83670d4a4cd44ac802312021a546c18d8f13be24443be86bd25d2458c28d436784d6143c4a3898b00121bc404b806100c6010c00b86090bfe17dc3028e6f1b1639246fe8cef06ce389c76686970d7a27a433d498b96e6) (ReplayFast.packedGroup 6 0x18a440e54bb91b623941bb827d04160bc2a4fc42310391e86223949e8ccb1e6c3d08664a96f1e8c1a054b58d7219eaa59c83315fd52c6316871f2751454e37e881886630cdc198915305450cbe208832ea95f1e3c15687d0a957235447354a598e6528e4178c76a9433c2c611843f1885527e1e5845ea9370ccc1514dbd888a18fc22482170796526c44c898108be0fa41f5839f1b7a0bcaa4dc3cb088a18fc5e581ad018604c4a4d8502a93b10f446d926d06ee06a410580c305e1526e1fc88b4a90b1d44a455281a502222237cc2e90df151ee442888911ca2354a31432f910a222c47288bd065d51ce0199482865f0f8419782a2a8d716940ba546191062362149c29307c9516e65583170f3e043c1a05459886e1162a29c325080951263488206867f234c19f54478c3a293aa22c4130c3204540c94bf5887a2fd2a20c6670f6d50fe5c183af171945a60209168a877222446a833ca763050431e8379276206b2a11c8d51129505e1da83bb1895502e13e88e4a80b4a541a0540192ea217c5274e498c3a106c724872aa7eb0b0415e93f3807225aa9f8c7c50f8e34929f7cdd727a34f4c49953c79bae34ba9e0c6e104f54efe7c987791f2d4e960068126a74700fc1ae5345a5f24d129cec361007a0d7a9cdc03104e54e6631f844503594e5e21487b10c5220825e5c44517954e4e1db83c3190133a62e385bf19d123e647c8178a71f1d4495752ed8d221a341b14f11a5da3c446984dc9891e191c6e440eb81d64e3a5abc13b026e2d5a9c7c75105e94d963a89363a88a0bd29abc87f112907fe0ff8362a6a7136486a4ea3878a3a8a800d1c122760a848005351a7620dda9a2c35d24fa08129a1c21b05e94d063e48824a637202c9e847538ea61d5433d53198292050c00f5317883a3a9a6a9c8091aa54bc617b82f125931b049f4526b8c4e4b2237cc08d0df12fe65fc926aa5c316fc68752df9066310a935d26b1a614b6e370878897f3209c5fc52cd8a5a15842e593f6a57b14d43054d938f62364a941c895250321fc0ba525f8a16142426c925ea4fb0d7434d8360a4e7136439a526f80d2055a935c83319bd307e18f8c1ea30720bc5b05181905e30325f5c1211b260d8c1918bea9cbb18f42d58e5c82e3225443f8170a2f32604412516d8b7a14f42f484e2a2c709d413d805d256944fe39c8786a18b20bc57f4d9b86be0fc422f42a99b360aa2824c06102a1046e08d8360a08b1aec95a4ff38c9206e27f5cdaf1db13c765f08f199066303278ac619022216fc2a24f11905e34b2787c6c30fa13c2e21d844319553c063e385250b5205042bb4efd9b360a8a127c24f231d39264478e489df311042218b60854f222c45e82a69deb05ec2df8d149b5f20cc6d74eef8f8e3bb629288238c7a208a773cf0f02f53b7630c8edc9d7b3af48a1931b1f2d3af675e824504a244a2770c619081a3b7608881929db33b1466e434d87f20d3415e4ec987860f145c94ec5905e3382760d0c508bd34de40384251a6e0af42fb83551041391621283451c893af67b482391ef93abe08892849d4f112422f4ea3876e2e3274cc82f17693a3e46d83769d171b043ab4e7f9cfe32aa741c4250f5e1c9c40d4e7f905e329a73dcb61105e2d7273bc25304ae08f48cd4e519ca22252739c41b24f539be24885089cc71aec13d46fba8561bec33d4e5d8a4a208a72cc7c31941395618f839c9ca321fc0bc4e4d8d1a1e2a724c9771029391615884049c8338fc6a882551ac138fe6a68e6d04b239f271dc6d70cf538de7368e4304823532718c48f1c5b191c2824e2787f20aea712c61d119a044497392849c33106c78a927a86970d2c2024e1591b62212708c1b30125383e02d81569c17375c3e28d6e9c031f044124dfd922e21f26fac05d27d10e9602e83a49bd700c41b14de78506370e2288dc29bc704dc1bc4cef8c5633ba6ebc63f25ed373603393929b934ee42cd4dc787f20d926e1c75125591c2e2148dac8e131c2c32d87088e5f1c843974dbf8c8e24fa6dec7c11b771ce44124db983de0afa6dac723057d36c639094509b5f21246974dad8e3e207a6d4c48f0a11369e0ef8d829b4717bc9f94d9f87e20d72073c80b050e1012068c0e701a103960c3832124f9038e07280e29b3722f44454d97956e083454f422b80ce08aa08ec7b506c1045e08b811d003d364e21393449b2304ec0ba4d8f87f20fac1ff8d7a81c7038c00f4d8b994204e45954d8786461e5a47cc88311f11bee26c86fa9b070c8400f4d7f8dce0d926bdd28d209210126bcc0392611358e21a8d629aeb018c7f94d7380c64fa26b7d3b106f535ae0f782769ac710cc6114d538646101269bc4251a6d353e0fe82be9a9749bc22c4d45807611fa69fd27503d534f63c9867a9a7701741134d3985061094005928305750a3e046828e83f707ec15f4d37857a34d61a2840499df04840d04c2f850e50d260fc44f08092fe641f8ce097eb05045f6c63d03592fae0fb867a97d31d243a6867a845b0c7c1164bc183c209ea5bbc6470a152dce14182bc96d71d2c3a7867a96271a9c5b545df8bbe0be233ec4a70cf92c2e3079452800b128400249938d4a264a584c263278d0c463438310835718f40d541e98d1e07a2527c413230527d6212927293d300b48c049e184a234d24efc061273923f602494608a57)))) (q (q (ReplayFast.packedGroup 6 0x3e12690cf71048a44c212cd1711f8608dc8d842438486461c8c782591ef9090e6908f9704863e3a690c245048246fa5dac49b0ce214e24bed28d1b061012467c6710cce1ed2461c5f30a0922fe80382a1228122de8de9199059e48122e0c5c10b6e32ca43cc1a1003e17c408247578e023e540b4908e823b49f408e4755a1da3e540ae908e8e7721e47c94701a37a3e3c0b5908889830bf48de43ad89a602ec96b42a7813e1c041538932860705fc08a947b288909f62208740840f0bec1034171838e05c4a52420784fe0b7a0b8c207038209f4260830317722bfc5b08cab29e60eb40b8841f0eaa0c5c09b873b06ed1d56105820d1886112407093108e77043c20988dd11b6221c907927b1a6105c65dc8c0d03c632ac18b83ad03822d84a798aff08260cc40b8844901c2043c09b833d287623442f094ba860720bc260417182e20c0c1848bc48983081c0e0827d0ea905c6a50941702e22ee457f8c0d188632ac0f1827f062e52aa0b8c171152a2b3c55788c3156d05c63ab833112fa05c477a8b1a82e3104c40183310e762ed4260817117a9130669088070826078c13f88cf27661bf415288b7117e49b442f87412a42511431684c0976b2c54a808b2a92fb25f45da8ef582e2308a5dacbb51052302a5dac73b0826200c414827f119e32a23abcb0d16e22de44618b8c8eab34bc57d8bb516ba329c1d68170840f5294103827d2a291b3e1dd8bb4840f1d5c8628f110eaa1824223842308be201c3ab81c104fa3a64690928d1dea4a4c5b08d091886043c367861b1df20c0c5278207110a2224936887f123221743a08d250c8e4d44143943f1a3204a42df87a3211e1ffc0ba854126fe04c43e085230b4550fe32394230a5a516c3e68497026251ac2cc5351a51a101415d838101de5132949c82f0ead3bd607095169a4317dca5f826a8eab1d5c862827d1e22108ca81875708263a644178c0d03c64a4c08793b326a21a2c62186e501c21d5253ac1e3061244ec4ad90888eaf111c0e0827d1a5e29d457d8bb516ba111431f810f1e22201c211845f287e1824682861b149e2214444926d10fe1d045e581ad1a42030c0988207289a0a0c3ab42078846201c0f0820700724ecca1d800d05620c5404b84048eaf191c223842308be201c13e8bb514ea513414387570566516ca608ef4a8b7191ca11852d0f9a125c2d147578846206ca3785f30c52142c1568756a89b0aec15e80f30dfa09ac202832506fe53f4a0f543f888e108c22f880715f6043c209827d176a29d4a838c092a064d4461f80e127661bf4135943f05161d54a118d150f4636aca2254238c524bd440e4755844a1d5417a53b38846043c209881b28de1e6430694e106854d4621182fb04fe41cc094862928de207437e8799289a0a924bec82916bd05c618b810f26a225f411b8170a6a30c5c209810f1bae508c19e497d888a04dc9a845e78b6604e4941874085af1e8ca69427da94a25f41d483cb03824ecc5b0827d038e2bfa13eccab062e53cc0c081370826516c211920f24da236c97b81a906ee179c472827d05ae310c224949ca76725f41d483cb03824ecaa51c43f29e9483e44288d12a3925f6a7f81c112fa3c44a51842308be112421881c1038e25f4a8f8aff16c2310c655810f075e0c5c09b94df05fe30343048d090c36293c442926d11b6483c0d454dfa112537c8735521959e325c30d8a4eaa3f0704417897caa3b104c0878a4f068218343cc881caa37221493692f6a6a34d446eb497d9a5e2d746398ca729e653d2461c73b0c7e060418b843f10060bfc9e3827f12fa224c46154ff8f42108c7884367842e0d9a461c8c3104a53fc16f55198ae24322a8bc283287f10141bf82f0a82f505ca1f5515878a0efc5c14d8b827239425abcb571b15378e21e8de2aa0b1a6c3db54e5aa0a539463a55058f3e5412a89c697041154461df83c318ad081e4b582070d2e206a195c207002a19ac1954d3d9a7a182aa87c1df003a005c0a983a6aa1b3c4ca2e881897172e2c8a053b1887a4ec2198c17f03022a52197c17f065e0cc40cb550b80ce4acaa84c2391f714d0621f9340a9af043ca6b5507976a078c60455058f3a31aaa81cf1328ba206a0b8c43f0c7e04dc0b881acaa0309fc46754ff86ea06b2a7ec49900d953ee299860aa9f3086ca39530b8d864c2aa7bc113250953d66eb87c51bc7225446f8de2a9e710f42228caaa78f09fc20888569bc70c5c1d78de2882b105440a53b3905e31cc5ae8ca7278e0c5c22287c5026e4ecaa78c8d3068153be1d78340a9db22e442b8335054953ae2168404a9d31a643dd4e3b8dba38eaa69c41329a65112a73c3af06f14fee31393faa9cb1e8c68b4d918b663642a71c41302fe234446c88e510be178452754ab821e104c0bf943b067a1784a5554e1a52a293aa1dc413021e50ec52754dfa6c21ee2714c5ef1c5139663e28e58865320241948404a68318ec9a054dd8f322052260cc9b09823282a6dc48f099953664198c56a9af044c57754d58e461e2a304c42d0c1109d60ec81db04e9534e08a9404a8b7043c2098d3128b64a5493d54d18e3e2062a67c4230f4110e621984391955533609c8174a997221c0c754c98dc21e2aa39c27528e609e2a63c63d1a49454e3cc9152a98b1e3c3e84e999d322ee2a61c2670f1152fe37e946ea97b) (q (ReplayFast.packedGroup 6 0x5562043c049033e25846e0869d0d4e084c1b4880b0c0e100c2fe85f503b221cc78d930b1d8e255caab8d9d0a9e3c2458989452602228c09d8e1300c2021a4abc8632602502445148738092067c40488070fb6255a043c0490a9e021c78492cb162603ec4a58ded26e64f9216cc74512c255ac11886a70092084c1d98809100e1af470690412aae0b646e288730fb637c470b854f2a0a368270bc809100e54147864df18d3a202c403835503de3c346d084f30e6937163a283b300924f8470642d98092555c1b48dc51dca36943be8075004a37c41a9854f00a62c4c4a293011146158c09d82d91c2d3836ab586bd0d7e20244038ecf0fb63b2c6f2c3552a09255ea828f1690e71dc458947459d3a0ecc13684711ac2395c0248e7d0462202476b8eb30e8a3bfc2808ebf20fa278c1b48023004a4a3c6ca8de51e0a021c1ba88731c191d1635682cf033e1daca1088ab1222255c28f88390e893ace30385fd2a4a55c42834e9d893a0ecc13684711ac23a74759865f8cbe3afa759d2c1259e55ac1d9826d1cae11c46b082310bea180c61086bf126a0d541e483530ac2162c0aa85d70366262a74ec3b304da395c2388d61046238347598ebf184224d41a98e9c9d671274967826d08e235842538eeb0aae3a760ae8de4991f1d7c4504c21aad61afc77f8291009239f4450876b1dad0b6603080fb05b10eceab583b30d861af4a60465f89463b5a1d9d57b07663a743f28f048767308474e83f707fa55ac36b86b70db21ad41cf8eb307de0fdc22f83b3192620bc64743b3900e0ecc32f8cb89d670ff41fb839f03b21a44a5a85fd0c064b3c9998ecf2aea16643ef8eb2a667129c99985550fca1fc478f53338fca3bda610d57b1d3a11c40ec8d610d2252d46aa956b1a921acc02b8d4d046210041fb83fd0d6e1ad41cf8d7105e635a4999836d059e22b4610890326cd52d64058809296935de01180251aed1fd63fa8ee2a54f1fd46b64eb38aaa3b2a756c7e91d9d1d6eab5869d1016181c20185fd0bea076498586bf0fd23c6c3ad80529d3b11c4ab58e9d1d221ae413c4e9daad611c46a88231090255ec75086b70db21ad47368eb3259e55bc4568903254e3a742aa87d91d5955ee23886cb04f155e6a9692ceaaef15543da557588020fdc1798e711c963b1c1b682cf184330843e18c24aadf391c754956f033d55ce3408ee288e355cc30385fd08e155ce07895252ae31afcab5556f9d22015c723556d8ec639c435f8e84aad7202c40481d90d3a19eaab4c7e91cc94bfe14d92fe9feb0a6c7fa55678d3249c2ab2c6b50d8209daab1c0550ae21232ab0c11125023b72aafc13725ee0ebc94152c589a64b129f9c35527e555763b588a0aab70da449e92b6aaaf008caab55598092555e11e807491471acc451555582c6443a8ffc00123fe0cec84b42a783c60a9aa83d50718e5554e1f383e9225e24fc1ce555183c60eec89d554f8bf2195a6cdc41d1b351b3e3678c72aa9b094c1269144a74b00549d24ec1883e3b02aa5c1c7024d55260c89547a53619429dbc4231035183e3078635276e4a12938c61f0b9249c2aa2ce7327a606b2aa1ca4f27a61d02aa0c4231b5950d63899434a95b018ca5641b1888a06c2a9fc7c30af5545ea8b85089e0318f47804aab80a22aaaa5fc40d297d0c460168310a92f104ca4b43ff87fe002c37e83ed058154f60138000827f060409f54878c8e521a4a0c057128124be20b892ea8d301a4a344329830e0ca2803d007112554ee2c595209a6b191c69a553986be4f8c1ae5537882e0652a9ac3e7074152fe20b94be8027004c00680c0aa673e4c11b918aa9771a3ca5d46378c6e18e431a8b5aaa6317f4283552f8d3211faa96c55506c154ae21b8740aa530c8c3d58796aa4f24fc28455258bfa181c28555238c8e166aa90c0690935547e363867aaa3b00ec23d551796ee126a559c4f3156546ae128823723551bee33d82870df55456333849aaa0318042f98560a9ff10a441054fd87e20f9c1af54f581fe049aa6fc23304923e0aa52c1d92949534e31888209c7f3af41a78e7d1a9a0914721425584aa38faa60c5fd0c0e1412a5fc41b17c933be2138cee864314c4190502f80e605e2720c323205d307e0c28c1e84ab390412982571d41090e12a8242a89b0b3ca2654bb807611f2a52c1dd057952864188cbc90f3109c08b8da710f1527637e800aa8f70a6c14c901ea8d74b0423b92e50d320d8aa2dcd210f0909067c98241231551363569420a87f1a3c23e541b83ea00fc1b154178f8e44729d9c11102e94d46223844910a54a4e2208c24869b10941a6527d882e0c1c497518d8852523c41048c38bde230a73bd141231a08dc7ca42559cee49f411f82551efd49f673b8f8704763e8a553c66b154d49ee38c871f08fd483e2138da706c20d7c0ec8116a26344c47c282331ee144c6124823d226146c67b78598a33327840004f1183b23c428c7d2c106c515b65fa8a28816b02d400f4321864215b28b8c66d0cee1cd205fc697017d21be333886ea24f00d423d50c58f660d7a817c7ab22c915462a8902e82371eac08d5007910e0652788c1db04e53bd644389329b07484491a84a91f6d351621291269a6b506c2824d218d2a11da559c6951a89103e206840b081e2aca08fc11f03590d3e1a78d3484b30964690823904a2) (ReplayFast.packedGroup 6 0x3a22117c08722d208841aa80051aaa35b434d88a31ac10886002956b0d3a021c4058607080617f41fb85f507fa07641178d551aa21a6c6e0930b0d7e35846a4839f1ae20db4110422f800a55ac11786bb0d8e1b1475f8ead1d2108be002808712aa0a44ab5822f18423afc7388e911c961ad412980492aba3b1a117c005019655ac34f865f010e1b2c12a822f0dce0b246c68e711d22392c0118ded0fd20b3c76786bd1d8d0b26365956b0d3e021c4aa82910d3a197c4058607080617f42fa81d926161afc2af86a9059239b47548df11c8d0b26ab480490fd23a344508f1a845f021c4aa82912ad63b0c7408ea51cb61afc3ad804911423c22002c4811016202434e8dc52ad600141178d4d12c21dac6b086b51ad108be00280cb0cbe021c164877d0ed60b647848e5f1c1a1b9c117850485b355ac32f80870d6a3bec72b86e7045e3652164c005019655ac34f808722d2197c74086e71b0a008c1648e7d1c224cd2164c6b50ece3a12002c0cb2ad6197c04380050d920b247408e7d1c861b9c35a8d851d0a275471b895f0cd224046e8891102d6146c73c84dd12ad0b2632f956b000a1b24065869f010e0b2435a86bd1df6395c373823d0d524cd2164c04b2ad61a7c32f82c91cae397c16c825312b2391c48086691222372c6b3816b09ba394c4abc4c525810b26065956b010e197c11e82c91e123bfc37386b70a0a3c6c01189408d9312046f28d60800b197c00286c91a9a35246b4823f05911b2636584812ad61b24065808722d2197c0258e1105b2255c03a80230a0a1b9c6ac8e8092af218caad89568a0b36141648d9c85b3032c0438e5b1cbe1b9c4ea8d80800b1b2c065956b010e45a435e85051c220b6472d8e431cca1b9c354867d1ca600143f48e4685b355ac35e80cb16f6264c74687e905b239b24c9c04b0cbe264caac4b7b8d961a7404380250d521b9c0298de90fd21a4475249938cbe4102354c69d010e008c6bb86911b111416ab586bd010e45a46b887e91aa20d544c940cbaad61a7c34e865f010e181c2fe81d90dfa1aa46d28e131ac235343b7867f16f6355428286c11a9208fc0654b7b9a9a358420083f71b821afc6a487851ad20bcc11f8b7a9c27021c4aa86fd08020fbc1608e130c0e17f407685069c27021c4aa84bd01764b026d2ce132ad52e862e786568d531bf45d086a89b1336546d287e91b112e86ab58ba10d361afc3c24ba1aad637945d04e0d9d0a08f472f4ba18d3a20240ec8be90f091aa6354806f0dfa55ac7068c211c2e37942668ba09c2f1ddc3ae8e7d0d6a3a12709c69b1bc93836354806f0dfa55ac365876f174212442664ba18d3a197c04386070bea180c96092cf174213d412a93f30d224eba354c0871c1a255437e840107de0b0425c80ef0d513846037840108060fdc12a82571c7d383637e808712aa181c2fa92c1017613d26fbc5cb24c921ce12286a70efa21ca6f8c2cf1bd9228e3ed87f31ae2228c6ae4ded847a01249ca95588d53181ca98405180a21aa26f2c6b52981371699694c09ab30b247844b75907620bc5df4691807a4f7a32fc49d2582197c348849d010e1bac37486b516ea1b9c3c34b75810e255430385f50e4613d232fcd591b8a2dd432f8d609ab32dd46e293131ab212a475b4dc59b8a01642fe8b750c0e141a6e2c49d010e46125bac49d1b8a37945ba4b7b859e2dea6f2c08726d537166e28c218d36076434e8dc11cae021c4aa8e7d047a30826e2c49d09624b3c3f085fd03b217d4405860708061a749858ef70aaa1fb478f4db79016181c20185fd0bea076434e92cf2616155478d87db1e2d2dd60ec869d0bfa17d4405860708064c2c6b8869b1ac2356424e92cf095635742aa89938fb635b2110cd691a9210041fb82f31a9a08fc110469b83b21a44a5a4221859e2dd2043cdb71326021c12f81d904421a6c6e08e9102c637fc0b781691d7637642aa92b8844336dc4c9808704be100430381d900821a74ab58dc1043e088474881631bfe05bc0b48ebb1bb2155c97c80fb25624e9c9698e11241d370640588092a3d36de4c9808704be098c238880b101207646b08d511aaa1b1c33d869b254d264e04384811016181c40485fd0d3a4cb428247458aae54b22afc77d0ec63a121d9c6c50f9d021e1d98745010e157c3f68e6091472024451492d8bfa076434e85f51016181c201930b1cca157c3ed8e60800b393c2af8e610d0212a4025956b008200144c98e5f128a252c35e930126e6399449680751bee00946e583530aae4d1a6d0c8091e1d021e23883b3010e1d142af87ed1ad92c4e6ac84ab1ab925863be8d5891471b0c2c487ce810f1d1404388a3095201249c148a3810e24f44a287450d4e0ecc1188809100e228c6f287e7aad61a744058607080617f42fa81d90f7a1a047658ef126161f9c78f48a3810e24f44a288ad26e61d1435383b3046207642af869d2ad61ef4024867f0d0255cc7448ecb1e1a12bcaab84b927ee36823dec7bd095e1b4c3be956c8f7b202c30384030bfa17d475b8ee326164c52043c0490e8a08c404384af095239d44b0819f1dbe3adc2808db68abf20244038de4810f1d141d9808705b31fb4744869d1012201c1aa87bd0abe15546e8816b1cf1021e02487450d4e0ecc118819f05b23b7c3be808706aa0d4c78b8ded0d020094439c6d322ce))) (q (ReplayFast.packedGroup 6 0x3bfe3cf879d140929160058a4525191ff63fe8eff232208dc7cd501181ba0bc2801d087212608fc8604f79a2aa470414c9010948b076c008801703b22914118845d049e3de426480809ef310745228f0f9ef21174210841d03b6076478783bb1f0f365478fcf8f046e461a787c1db03b23c3c6ca823b04a63d9a787c01d002204940ed81e3046609244c48f40948b3c3c78d8421083a01bc78f8f79039a3e1c53c807f0c2629140878a4f0b860efc7734f879ef2073441e861d1e12500420a4f79941e073441e8a089e3f26840e6883d13393c3e0ed81d91e1e3c6e4e881cd1e2f20f44e64f0f88ba09ca786c1dd03be107ca52949d08092a06506879f15013c26504879f14f13bfe12482331f19265e08789969def004400e81cb02491f263e48ea89de3187c337498d8222044c4c64eef8b7a35a22b6c56d14293b964c7944514493b8e0c18807085e4a3276fc67303b619e43e783a29d8f275c3cf89ec9313275c08789889d7f20cc4e94eb3906627ba756c84b107a28da754c31729cd2db600586fd16d93a967528f5d21ee05a48354ea59d4a3d240b190969d4b057c0ae8f9e9d3b0bdc0fc82f09d1b191c24787be9d134a04739414182820ec43e3843d24f13a162d48eee9d03200430b88e885f3186c0888e1111162224486891905f213922ddc5bb0c2a151273cc61522d939c67388c83106632ba73ac68d254939c673281cb194d39964188cae86df4a141b787409cc3123ca914e0d8506383272fc28325563836178928b1c1a0aea72ec5bf0786558272dd2830359395e214881c9537186408a8a9a9a7704e472e436f9232225215bc38b1a75032601382370092032410942b185620adc202436b86de0dac8c9436da1e60db486c4e53a7724a72727c23d033d392e4198bbc9c8f1af494f86f125d1390e37886bf0cf538fe3209078823f18e408f86509c7700ec559847f1c731a644104c21883a3082028c4a126ea01422d0c03500be12f424d85a10a1e11ea711c03508f121de07d88769b0b3c4471d4d51800a36146a882471a813616002824904a6388a6bec0051afa387c6c282a11d01017602e8269284d38de002824b04ae3502589cb13095e12c47694e17820e38626ccc9a9135a0bec4d54d7d800a36646be8e389b330a6c14c8d989b13001420083ef05764fdc6c44d7d853a35f26a4c23304923522709c0051c86387c11b8d4c9c2304440c841d187f20fac1ae40b584960a640e840b1815a02d2054c0b101512dfe1df83c316fd08be12a822e9c1b1a5c0fc4df1801e4d7a6f6c831109633226f4c0dd08a24aaa6f2c451255937661e392d49ba311249484dcb820e064a6e3c4171db9371632385a29b8337048a2915504a63dd26e0cdc11f4a09248e04dc1aa9a091c7cc4d4b888a1d02127d307049e091c12582332335093e6a58235049d36de07082f49b670a8414c91d69b1310046c44da59b4a1de43b0924c9b4b49143b392609b3f0004a6f95329b3b0924119824b1f0d3656895913b047a3daa6a5d187047246fa2efc5250222177c47548a39a9654aa3f5c41d114516e62dc87ea9b1b03bc04b4d89800a0af20cac417053a06526c0c00508020fbc15e4d7782d241b26acc6131ab135c620695609adb551ca224d699dba04447734d678226557a6acc6512536525a6aac4412a85323e08781749843367c22f4bf18e3e51425e1c42d0e42206a5bdc42d24b12a760f1830722752a6ea2292e70a81264e2de896180e605ea4afd52b02724a0a4abc62912931c84a37492d8e422dca465c42f0341228e1e391608feb10743fa4873862e0ec43e393b08ffb452489b823d1ef11fd618f83c706c11fae08895488fd3188c9ea47e78c36550a3dec6250cad1d6e320859a8e0f1e8c85d46c9a39a44f415090028d531124988469b8d0a4bfa348c6230cdf190432b45fd8d5617f232fd1410542477232ec2992049181e35795628bfb015c16793c5033d17d6141841f0579157e21281ef1b8e4a1a28dc31f084a50a2282c889123214fa238d01d00020a648e943fd870a4ed216cc6670cde1cc2164c52b0cba1c1a12ac113021e2a72117cb8102222a6a110c29d191d03363438299019a4e7a0c6d29f28a2188c0e740cb8c46527a043c041000a04f40c6400581960014769956b010e45a41178e9706aa3b8c3f987dd044108be3f587fd04433b9435b8ed68197032c00282211dad032e065808722d20fbc1fe84c5275655e2110c0cb000a3a5c3fa869d1012201cabb40cb800a021c8b483551dc60884ab580cb0d8a4c52110d56b01961aec11040cb800a55ac043895501963b5c35a84c52582501c37540cb819600140438ee522d20d543ed8ee28443001476b40cb810e45a41aa956b0d7a1adc36180050cbe39d475b8ee31c9e3b5c76f868117e10016238869d010e00141108691045e032c610956b0d3e197c75f8dd90d6a1aec0128e711d8e37c472540cb845e021c34e82210d2245a41aa80052ad61a7c4aa82910cbe202c40481d901963b2c6ec8681004a39c412b877d10e61ef47258949265a232c763830f178605741638db31bfe0e2ca3640cb83b21a746e08221125a55ac35f855f010e45a411781d90d3a37043658e110bfa17d4405860708064c2c1108355000a032c34f89550522197c0248b7b00ea4dcc4a587e70da612e43408db71142) (q (ReplayFast.packedGroup 6 0x232c4af89e48cef49c430f898d021e19dc2d2954f0ac12636503952b107e21244498a0f141a221ca688933140519de938895f0adb20cc538444b831a0ea40bb8011002e00740ec89db089626cc33b8a2d0392263c20b856d079227fc092810f131a49c45148153027216cc832906302ea0a64a65887c931b263c5128ee512f31e8c47cc88912323c522b6c41713660ea400b801d142a0f3c0a881370ada28943eac5bf2ac115b650a81370cda076c0ec87d5020e15b432085c90a5a499c2ce8da1295228749e685c71c0915b650a8a290ada4d5c6c847d5942a19cc33c81df03b20d9493884290faa28a42b68a370f8e224c30e90f321ae221c14c95368cef193433b81ce91ef076c0ee8451202123be204840b13ad239e41f89a0919716cc4f247d1909620fc53c4677929a3ab21afca37104e28ea1aed0731fae0a848484275931a265c50241b5907e20cc543418d84ea05dc0c681b5143a1b8414bca31105e28ea0dac18d1e2201fc4198a46831b05dc0c68eb313b5063678880f100de076c0ee81df031a04c414b840b06ba070c0da82f10cee0e7c1e185c702f221fc47b86ff05fa0d7a37fc4591096358a33bc49d06be0bf433b84c18b1a175a1aec1311e22005c078806f03b6077400e81df02a60544281835d073e1634260836a8cef0f0c2e391bc89830f0c2e384c086bb0d7417e836b906627ea1aec43108160f0c2e388f908b10a5e0c681311e22005c24e80f100de076c0ee801d03be07642e3844b02a226cc28189f3052e0e7c1f38a3b2732225443f817902e60efc083835d13fd0a5e22081310f8244bc51d863f273222644c08dbb0a11063678880f101e6076c0ec818d07460dac50a83b7052e04dc4d9844b83860dce516883114750dae0ed83a303b20f0c14b836b06e620cc50d44218c62232a1b9c13706db20cc4e0436b83b60e8c0ee81c306da0dac17e835f08a20bc21b6c84b142d0d7e42589f6831b3c4424e80f10ce609d433686e303b607740ef835f0a060e7476f83e70862113c0c683c3109620fc4198a7d13f62a1c0e482fd1b5a26944978a54831b0f9c339866d093a1b8c51d86471062209c5168a370c46063432b87810b1214221afc6730cf21f4214bd0e721960a647f341778dfe19dc2108449088e112c21883e70ce6005c00e86790fa20d7c4f789c113f605dc0a881db06d60f344d589d282ef27040c0827f03b6077c0ec82fb13a60f34788807f06ba01bc4778a47020e04dc1db85c721b6432c87f8dfb02ee0dcc14b887f11cd0d7e33c8421088e19cc3e886ff0cee1124225843103b6005c00e835f079a05441b68d990c7e26a44e387c5026e439416682cf12f126a60ed81d90f8a04dc86b823321c90db61b687c5135126ae106813721b126a60ed919321e6083409b89ac86db26a43e2813721e50dae4d5836b06da439a1b5c37506d6461a4d5d1c706d643ca477c017003a05421afc35f039a20c44138a7886bf19dc0ec842107ce077c1ae88ef06bd1bfe37f842091df1ec4008801d2a951bfe22389ed143519de210845b0842112c4fc8449135a26ac37f89af088e26c450889a9003a005c4e0815113fa0bfc4de83af0ce619e433b81c70fa223bc3e2905493fb112c22389b1075e076c22d91870ce6439c8e28375298a471a4fcc9f913f928460ed81d905f608340f1912893fb108422489fb13de284437f89fd05f60bfc4e98a8314da116c33bc6770cf209d40788d8494db11244fd89ef05fe2a0c508844714360ebc09b801d002e112c0a8845b038e23bc81a49fd888e286c1d78137003a005c225815108b6439a4fcc421088e27e44f6c1cd13d927e600e8447002e112c0a886790ce61f443e28137076e116c87f49ed9062285a477c01d0022049433681db0cf2076400d82cd2106467c4c487b72a82030489582991ff91bfe37f84210f32032c1f388ef103a18a441889bf94221e8c53248ef8f3228243d194bd14b51bfe2108449088e112c2188ec71dfe1bfc8b889ed150e283c4df8a1913f2200c18b8181278e237441881411e1223bc53649ed8f3e27b2477c3f707ea14b4320837c8dff19e422386730fa223bc5408e870dfe27f2743c82f150d23be225844708923bfc21883f707ea3a1c4778ef7107a3c2277bc98512da190c771c54727f93a1e33c86730fa223bc743870513fb014c3cf8a110f8a27f2743c79f1405260e2e793d491df2a1c50789bf143227e44018411030218fc18b87c504fe23bc4c1913f104910860e684211bdf20f44138a7c884310840e68807148b2a1c4188a7893db209c50849d193a2209c4e944218022077400b81df003610842118ee3080a002c04b86fd103e0302210c4211bde077400b81df08ba3a1a210cdef1e1e291420e89ed0cda19e43db8ec7083a275c210883d13ce3bdc4c483bf213d29166f78a451e1f077400b81df1d0f06942024a45883a37bc52280f30cda19e40ec87b71c7a3a1c787829b0fe23fba787c6fd03b21fc48004e8783b20a8414e87f1227538f671e82a1053a452271ecff90536402a6f7cdef08ba3c4478d841d1e1d37be522866d03b6077433c81df03b2101422f818503061ccc0e68f1707960f343db8def101e3c245078a19137e18e43f7955f021e26826f7c01d0306004409281d91d0e37bc71e829b13113c5e78b89d09dff3bfc50787a314c1) (ReplayFast.packedGroup 6 0x1bee00886fa8e6700448c6470f802221e2384c0111a7919ee0089422822f004408b467380224c62337c0110ea519b60088bea878300444f2438980222fa2068c01101a1038e00880e286e70044a15429780222daa102c01129290776008949083b7004438741d98022523a08cc011023106d6008941e82fb00449c0417780224bd2040c01125d1007e008867a803b004400f401b8562081200bc04112d5004600b80110cdd005e0088297002206d4403801d046219cc33681db03b2232c22d86e5049d00460da87b700221fa43844011871206d43db8177100e007411881db0022077400b81d900360f0412783a907aa0f4c0408429183e05f44be843106e61734399883311de27ba399c1b50f6e05dc1c481db003a07641e0824f04620f5448e83730752169403789db0392263c20b8d6914c90f0600e82310ce619b44e24389836a1edc00e8389078206d43db83891d6600440da88070f6e05dc00e823107aa10a40ee801703b60764399801b12fa10c448e83a907121d64183837303921f444c448ef8816007418389c1114629c21c4c1db03b200743998177036a201c11886730cda00440ee80170036276c1e288ef07aa0f4c48e842912fa307c5128389089a0e1c4d985bf13e60bec75e89cd06e61ba42e68965145204e487943c1878223ba4e6c01d03b6076473b49c981de0bc2384c17706e506d60da81cd1399091e11d82471ecd112e31293d483bf05840b58f56803b27240e68709003a107ca5286fd0016112c0ed81dd03be07644e680f3125a116c13949cd9bde29124e4c709003a06d43db866f052d254e37094a690e3043c844470993a23afc4e481770f6e07344e789d3106a2732225c1dd03b250e40bb4239a26a08e48da82371f9108e612882391f11028e38480a310e2254a1b9c44b06e52a1e20692891dc10d7e4c1847e836b06d41af4a838c3e2e82532ca2510662992540c451125923be0ed81d91b2a23bc78f41f383e62dca53ec61f27a929e6316882094db1e24378878a94c30e541c8840494bf0c94a3a4a5b80d6283252ac50f127d292e29792c4948f10bca694a3b8d1a1a2c40c496b86aa25aa51bc2b5055e0e4a0abc00f001a055a518c03326ed28b61c5837f020928860c3941f07fd210e510884310922eea421ca211086392a510cb9510762e5a50ec44d05060bc41118807085a2874a0f818728a528762168807089a0a0c1ff92d91cbd286e84c815d1f4128666d99004942f18eca9f42b1800a0ac24cec43d1339285630c8e1086cf11341b34a11800a5062507c00516112836002917c9307187c4c14a098092393a503c09516d928162e48e3e9407107c75349ff888e376243bc03710ed0176265805c836318fc0d849bf87e626fa4fece7115a127ee38b8c2e93f3001470d49f7800a35024f6c0051c690d460028e1e83370d440cd81288607105c18149e7882253b2197c417065d2796323925e8df72fa437d49d7876e36424e3c0051c89046e191811a869f00141a749bf8802363a4dec50f207206240c3849908ea007a4d8c84710622ef24d7c3270f2d26b629685cb1cc1269609782be932f191c9c747b7885a1eda4b3c0bb1b6924b640394ea91ef1aa407782ba91df076c0ec82339b2a08cc1248f7e91973c340bb47b78e4252923dac42d12591bfe2478e528cf3151c994466f90662124541456d9f0208e47d7436d881a186c0c943358a4a2a6a12ec07304b9007600e81c902ee0dcc19a8177003a0724425837286d718e497b42758b8a33a20c6c2fd08b1007613a8177003a0d7c33686790f6a265c3db401d8dfe19bc1b6866f031a23dc1e488ef12ce1bfc1d488cb086e007400b8153134a11341b582fd08b223cc936952b0ad9269633981db0cf2077c3e783a691ef19bc37f8275031a0ea40bb88f7079d267609b8e8492cf19bc37f8275031a0ea40bb81cf12ce0f2447bc7b1106627044d2840d143619dc53247d1881a24bc22c88f5110e3b8452f8dad149519be37f8275031a05dc4ed81cf0c461f442d285b30cde28a23e8c1cf131e105c4d983a903b607740ec899d079e1f444f98503089a03c413b8967287a543a3e8c98f13fe043c3118417100e1e6422087d111ee259c4b2499d87520f243d88a15144a04dcab049678cda19e447387ba92cb28a43e18a3a91ef076c0ec87ff0d9609dc0378d6902f6289443d89a124da1d0451447d18882105c00b896312ca49b444387411dba24cc0c78a29144a288404a80970a1d1bfe0bb81c306e6070c225c84b066b20cc53e4275831a0ea42258275135a06ec37f88ef002200740ec81c311ee279c504899d024a27dc087817f086a0bf413f90731b9e424c22c833512cd1bfe13a89ad0376112c0c683a90792070c47b89e7133a27dc20582fd0dfe23d44438ee114b624743e849ad9096112a4d5c62d29a126a617e892e84eb112c13a836c934319042e4865691cf1724778427584ea0724225894d0fa109d6225818d075209d41e488e7132f20fc419891d150d239e008801d03be07640938365080e10a4473883f1432298433bc1370fa909d60bb81cf0cee112c13a801d00220494759844b0022076400d883f1066212454189bf150e424c840862310320a6438f80c11fc126362d9895e8cef112c00e8011024a05dc0e7818d075249c44658677131320cc4d248cb9312)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef430c817f09ca1194231880311d62454571446189ca12cc539813908c113962598a65096a071425989b90c76270a230c3bd0c3205fc25a846508c215d44db89231002245c5448a210a7912d61de84b313a228ac1ef8a1f0b4e119425a899102fe1864088853f122a28f42328463100618ec47544b5877a12cc4e88a2b037e26d42258a3c877b27440e68a3d077a12cc4e883df08ca118425a8a1f1456264431d81bf136a111409c85b114b21d0225ac3bd1332111427283bd096a12cc1ef8139035a225494c8a2503962652272c3bd0966291225ac4b30c7618fc4cd81bd13710ef60bf89d109ca144c0e68a27096a288c30e8a39077a070c4da43bd8c76119423087c313a20f7c50f85af0ae624844b1929912fe187c2228825105e1ce448e8a33140236b438f83eb10321e0ca1a87990d9605dc3ff86d7077a272a289c4b313a2073451544e582fe186c0e684b5896627441ef8a1f145616bc401846508c2118c31d87c3124912ce0e689d1096628e44138a3c896712cc25a89d10b92289c1ef8a1f0b4a11940e489910c32044429f891f111e371c4ee93a10c1228cc2898a228967274425a85c9144e16944768a3909ca27441ef8a1f08ca118430c81110a7e246c48f8909111e12cc6e386cd13ba4e8451948ed93a2119430b879d0a7a247c44788cd09cb07244c844b5839a274451e81cd13a2261451184b513a20f7c2e38a1e896b200c4e883df143e119423184b50a2628cc0e481c31322261c4da861b0c7e23ac442893313ba4e844138a38896b274440183df143e119423084630392070c4c88987136a186c31f88e911da224c483890d179612d427280c300de025407a4ad189aa007a4c3c17f030226440e08986936f119423089b694df1e8c1ba4a6b8a1e21e406d8d8c932b266c2d8899494b34bbc2ba4a49807649da520c5ab148128c62de85b114b127465188a7d1066299c53589a713a20f7c2de8a4894d718949ea8a3194d620cc53985a51462070c4e149a9886a26a2535c5c91066299c53581c9134d29ae2d289d094c718fc4754a5388f211dc0069514949b4bec29f4a318c7a2894977952a8b3710341dc9289149d0f7e1ef81c30b36270a514c6230cad28763d18a9a93a31194282c61902221414770459b9066166a4dbc9d1124615d22cdc1cd0b35244e48684e88bdb4b9c76e459b947a26dc51c83df136a166c515863b143a17b40bf86170b52244a2cdc3df136a173424786450cae17c44a181b30b3526de4db8a3d07be26d432288030c4611942318657143a17340df8a2b132218ec0bf861925f6119430c85bf15c526de31183df019607143cc89c307be119423093d5130616942e681cb136e26e44c386190a7a1f0c31d85731347248448a4999838a072c4c345ed837e26421efc3df0c4628c2225c63f088a1d042d58b0887bf294c2258a2907be260c23285ed133229644cd8617134526664008a4d133218745684a4d8c7a060423284630b563a0453545ed900218940e586570c66299c5398a3d0c2e04e421b85ec8897294c51483df1002060423284630c7e293409c898314b2185c4758885119a112c4cd4a4d8c7e111451483df100229342f64a5394520f7c40086410cae17c4306848f2a4604c452984450c7e17b2529c8e714ce28a432086570c4a18341ef89a708ca268e0888b6d119917b60c0846508c617b444d81ac87bf28a423283df14de190432b88e70c1a18843128a6314a6268c08881cd14720db45b6c88912322dae2df853e87bf28a49ea863d0c1a187c53185ab144a0f7c4914b09912a4a645124ad183021194231863d0b6623a4535c9231449293630693d494634f54514c5cf0b9a16945188917145218f45128927113654ac5268a6b157e2b42571c1110a7d2b4651e80cb0f323c540e589a6957f18f45128a71924e226c6a54a6b8b9a173c51889171452169431e8a25124e226c09c939914cd29362e685cf1462245c51485a50c7a2894493889b2a560f7c5268a63144e18740e58998949b060423284631d02186451c81cb13450f7e31e8a25124e226c0c089d107be1d02514c5a508ca29645148a6f0f3a185c29e4a299452185430c8a4d133610bc0e58a2b1b5a21245354a318b9e17342d289231462176c5128a590c32266c0e58a2b106629ca518c5cf0b9a28c4532c63f0c7a29ca522c1cb133528c649185a5030211942318a2514b2244c5378a29122a23ac4018a7294531694232853d0a7e1e64088894d1335244e232846310021e748308912944b119423081390ae928863cc80ca943b260c5134543883a4cc21bac5430bba1512064c375019128665fc884b17f220f44188ce693e70abc1a749ef8f56007a071c0e3037127969cb87b11afd276e18f940d06ca0f24968410185060fa419282bd02024a2a4e9ca4f1c2a3aa24e8c46308ca23a24e7c06512b920863118820939b53f472a49c5a8f628624e0c6b7071e53124dec03509921a3c4a3850f08f90b1622683cb058926ce11e82492271055e0ab9370931f263c67b884119f9263e41a882919e9262605d8da292fb190c8b5496b92d6043c0898ae292d72afc0888c5e84c3098451849658d261bcc00f48ef849607aa008c0111439232e0088a2090f300444de47d18022390a3dbc0111c8d02a600880a88163004405840838022020a3a9c0112969) (ReplayFast.packedGroup 6 0x1d345334e2f8c8e123c6d493b90f6e168a2dacae10b6a387e4998be685f30be44188b3e9c371d3433d4a67830618c46e788070a1214fc24b8a669c231ebc3d4838907810be63268a1910960be46fdc831185916e630885b89853211c61442f99c22037c0dd88511bda18446fb82f9123a29641e78dfb1d2a22144188e1582fe321c5f38c5d087609fc20b902a85f337b46fb85c510622f9c669809f05f138460dd80df0b6b2c243908bc316f61e1c62487990c521d343a481d90b6937ee4998a4f1791151657a8ac902261512542ca4f150916e604f85b89bef20c45704def8222314a2ceca470b39378e08b8420807b082401e8039084133e63238cf9236d37669a687d082030a0c080432b86564bc26e8c64710a63744a914227844e191c55693910716168a6e8c8532361373e405935292574b0449582bc81931ac40644b8997123532114c229270a50da6e6c83d195936ee4238831107a34ca6dac72329911236355848d271a28226d9c831107a2efa6d0c7890f0e1424345848f092e1ba22e0c7cb0f9a17026cccf9321d605748464d91908e2d926c7c6dd003d013637886b50099360697b8c249aff20f46864d73899a37dc13b4d6d882635a2622c831188935ae22386649ac7123c2d14d41907a211c68d4d3da53e206c31482ac9777211c41e8bba8203088c08094b9080934ae0b68f4882030c9c11281009a470d3c15d4cf9900e33e22e0c3830b8133e631490d498ff0fe4082933698d31334347930498bf14cc1be4a698a6629a224ac49500d93126247894294bf051c52f4a698f9626ba120c2772aca4ad211dca690482094c11d4c2f8c9a263c67c882b19f51d5e26680352a5d0166031805904f11c063ab870102de05b47a14bf98cce38ba5f5cf9502ce3d5a3b2d1d917d248fc3b2924697d31d7c3b892409743061c95d422790a651b49c2822728ee37325c4ce371ac108ee11d8f8296e742b47db815d221d2dbe16086970575150633285408b83039c00f45b58b8220c45708cd318ba32f454d85e30b692db66698c5d0762321a426c64d1431211641e8c2a8b6b184c2da8d6c90830c5c08794ee8b87170c08f48399082213441c88451a652106420882b106a338a420cce51082339a5b5c84b161320c44238ce4957f0e2424b916a8d871b0c35b84cc8df7191c2968599092e54a437d4a8982223402542cedd18d92a061418a8094ff00d49eb4a7b89ee160a539c187257929be266868f08fd29a67cf9197047a46ea533c1770ae9299603092b094c74ee42d14a5987860edc52c4a5d829e051c00e4a59877e312252bd35b18b61e746294729876e2e2238bc5f116dd19663708d6a8a831ca438b801e8697196427a42c38f3a1502143c0050695038e22880e2817b0a1c16140af815e02f2528c7212515291e9bf85a2948b0a0c15d4a41862e08341bb4a3d86e6360251cc83d108e2d8a519c831107a2d9a518c83118e128be1fe8665052e0bca515c29705e9289e4188d02944b1d343c44a23908e20c46944a218b8a4b8250fc83315f1284e3d787a903ba282e1c48a018daa1e224fdc833180d27c64198d2893bb005424d49d1905e336a4e5c4d902ed270e4188cda937727ec00f49b99172102421a827f29364f1a05ec0bd003926de57c94451a2526d6081926e8f271e4c9bc49a78e4e1c5400f499f99b61f1463f499b90b224a24ccc8331a551c463a887870e221e22332c80925b10ef61de866490b70ef442d484f877a213a494c3bd125121661de885890ab0ef442a49958a8e4b124c8d3ed12d91c4637e800b0d16107c5018283267e374438882670d7635cc00f880907f9261e087811118d1258e21e813702225512492c79928cd244e6909236920f20c469548ed9a5620c44138d2282030dcc08045b78c6225222d7d51b1265144e6f192f689cb2f0c3908e830f520e2437d86d50f0512d606f885088c71a6423b43bd877a20c42728913120e144c25a954114ae118c9db946f0c5216dc53388ed14261ea41c444e5896a0ef428989132a8220c452b878708c713941de861308c61bf439085ae8b6f16dc1de491b884619ea2dbc5b71062299a483c907096b0ef441884b4920f144c48987191c9a241a489c913107a0ef2489c3bd10622a22483c719276d23ae31481771031144e28983bc8b5f27c404f893308cb244c44543bd877a1194517883314fd11961de8a7f038226ec2328a690b662afa232c4e5077a119452e85af0c3a186c53d8a51100e29aa2d7c4e5077a29fc2328a5d0b5e22145278a0b104e247453d446589ca044430c84650b5e24545b545af877a29fc2d788ea91db13942328a1c87630c5c1d882d691d707044dd46cd891e134c716462f8c5e060c26986471d1a11ac30580d501b614d400e45af83021194231880314c514fe0c190d52912136c08c44e58a7e20c429f84e5077a071c2d7453d8a7a4e5c9fb8cee8b6304c42d145af906628ba29fc3bd0a7e29fa2bac4210c624b34523453f909613940e38a3c8a7b18c429687b10242172c2b044e5877a13944cf4513909620c451e44e59062269a25ac847150912ce21786311c76108401f851908fe1a54523446180be4f6a225c20d06f50f7e0898a6e877b12cc1de84b503960f7c23089991336112c4d343df877a14ec25983df14622902230c4b5038a139423089c289cb)) (q (ReplayFast.packedGroup 6 0x4fe31c813f25ee211c4498d1d1c7e30421dec3bd038e13464238b02877b110431c8423077a24743f585c507ca04dc08f85151ca634721f2c847195d0ef622086390546293c442926d035e06b40618131077a17146ac43bd9bf62fa2151c84718f104ce17c806d038220c409985c505022c5c67c81c11266027c442888b1112217c46088bd121a21fc46a891905462c9448e87eb16aa2cbc08883b702ea0ef42dc85e50bc6139c58586fd1c350ef609881c10fd62cbc21d891d16aa105c0bf827f084614445a58a131bf6123c46180c315c61ce42f5831d87ca0b8a151c4170846043c18e8b550c524a7c40e86fd0f3251fc1ac82a2863b1e8c1d8946705472cbc3d08b0e850307042db895717861c843cc8e8515322d5459288f9149d04ce220863905f201b4211883102660a0415187eb0b8a0ef444b889524da231443f8937063a194409b8511038e2ad457483b71426312424781790186230c03787390e921d34215935903b20bec40d8aa3009a35ca151c281088218e415183bd1126225446f831d026e170c0e38137088218e40c08ab515922ba42e283b704fe10446b38513062e290457a87e110ae1b842e58ee8877b4bdc18ec1c715a50a8e31c84230f42071ca818aa3156a2b240f182fb0b8a09fc208831d112649b445c8937054a0a8c2708650863b110431c81af035a030c0988dfb000214445744281888216dc14087eb15a604dc2e184e515d10a065e187990b6e255c57a85c50e42252431c842315920ab46b38ad30f42376444989170a8904ce220863905f201b421188311d0e04cc48e87eb0b8a04fc97b8137076e224c72d8887022224cc600413f831618e45eb8c8f193e22142dc926d0a2206bc0d68e2f192504ce31c8423026604fc5e985af189904fe2208639149e221493681af035a4bdc06181310b8a35642888dfb192504ce21187a102662f4c5c3827f082e0bec2e282a90dfa358a099c423088e117c1d484410c72201c2b1810f149e104c442888924da21fc46a81af035a030c06280c7026617140bd806f01ea358c37e9177001635ac20281dd062a1a7c16b943b0682074c013879b10b60ef418e880509a20a0409f4d63884651bc9db86291ac53a1e17c806d084620c44ab894917861c842e28d631d0b3a0c740c7a91cef0e243c34e53876e397a6b1c5ef0be2110431c8e53295e358c97b81371126221ca4b83b71ce331b472fc1111cb5358e31c8c9f189a04441df8d591cb614440988d631925394e1568799088218e43d08e5318da376444989171e2937662208dd89ca718e4527888524da37663c581af1bb24dba036c06d1aff20c46bf42a99266027c1544e4f88321c144008933013e22144458e4911ca22f47fd4a4195922904551406d80da36ea726c07b04ed01b603682f90df70704519406d85f220c403686fb038e374631c8e450b5e391a37dc4410c721fac0e38e4b1c8e24cc2e288851ab249b428881af035a51e40618131091e36a429e87cb07121b6c32cc6950f1501b617c883100da39346098659038e18e47238e450b8a4bdc09b889510fe20f41db93b31a3d196629684410c72391497b8137112a170c43f88df28f2172c23685c5076e05e403786fb1ba21f0432c837b041a36ca726c06d1c96171472681c71c8d393631c810f2abe391641e8cb080db110431c87eb038e391c7258e45149e043c2e28129110a22246ac8a5f24da21fc28881af035a51e40618131091e14f40368c13907a304a036c447083e117c1d4817b00de0e340364e4b907a31ea723c83d160939162208639149e221493681ad026226b42e294790a223562721c4171ad138fe4438dc68b8714442e1444b876a112a509d29f1426207271bc1e320e538d63098aea9c371e649db4e01838e2baa6ecc0c31891353e38e8d4e99f3071c54c422b81e20f020ffc6c1045501b607a806d0369048e3d9812303fd323e569893317ad2fa6288851519f52d1e1df8c8e95c71844571410b8d66042a1f2c37107c90f7e2de83de891b012c24649e58852279200dc697003528de0028a3696134e246ec48418eee2fa21acc41310810a1e1ac828694cf16fc1ef48ef8d0623ba2a1c4470a85292e4048a4a8f9310fc3e4483990724baa1c8c3912a1529462168a5094c70a0c2814a5b827a296a15bc265056d183e2d6860e8f9304ec3e44a438946290a2dac0d50b690be642582f88b6b03bc6f142f985f221322d8c4451c0114fe21786310306373c70d8631100e299c29f80ef084114f63238a6285f337b417c851129422d1c418894d030618c458494510e3214f467c86010e1a123c32385b5291a30b459f85c5088238d406181af112a21fc2d885cb02ee4a7407886c28b6331741df8cd30f76044c3c785b102e938d6a28870d085e36a43a6867b096514f629e84b2968f16d45a34e01891e191c936888d035e06b406181311b524ee439c8e010b4538be0618e15826237ee6248e2e8b6b37b417c85112942037c42881bb161219240c2848f189236a49dc8b7b29321d345b68831079e30b45708c870b8a2f9c1db8933110a16d470a85cb1d352db621481d9103916d65b68ae085f3212c6fd884b109a0be44188cc90c22110431c8b090b8a047c3288131126e24e493688871216245c0d780c30b6a18c4217894d28a21e6437e870d1c5e32f473c8cd302ee) (q (ReplayFast.packedGroup 6 0x183e3268a190c22183c7238dd11c96293c08784471aaa2224402887f0b8652041d483eb08bd183e41584450612550c4f244e5907a241a086c06d021a1c441408b7b0c5217145e187990e4251440e0883115c2334c29281111536183c62e851109ca32f2388c1c113850a0632681c114310436086872128a201b432688f9039e2dec314806d0c9a174c2e2861110620a043908b7b0c522f0c03686370c2204e44db815522362b8c388926d126e1944270878b1fd21a34059847e936f04e45bd86290e4251442168a2f088e1fac22f83a9136e2bd455d8ac90882044c72d49b7827226dc1eb84412ac230e24dbc1392a8639c247cc9c30e4251445bd86290b8a2f0c3cc86370c222b8c4188af916b6344c61e844113c6144467984e518e223e44db49e3823e356409b8c710fd63292086c06d021916e6328811f0b7210f45694711a5ee4a4c3a0410d907a043418485b78c9a071c50c410d946620f448381390b5a193450c86370c2216dc28887111466241c09c85ad0c9a286431b8805088235543a0889510fe237c94c89e50fd605543e9883119621f1c1db89d70af643cc0bc837b021a278a4f2c8311c9516de08f8d590882111421e85b71961048618f812119de364c1e489e4878f10740aa8df1063e0f1c3d09344930f261c561811315d910263d194f6843b102c2048bd2822f02dc1e481ef250e0744142811700ee0874a08497b9532293c592497987f20fac1b0485b89c23cc22e1c5ad299916e649c8887149e25e459245b798f6216c623411981b601e407a40eb81a60364077811880db01b40758dec80db01b407588310b7101b60e381c101d620c471a8aeb0b8a2d4431c806d107a326468683b7087a04dc2db8a891cb501b603680eb16a218e42e2883d0fd63434633842315c616dc527810f0f422fec6808889174a1e8c46a9466827f540c6c040eb9ace2dac0368d6701d6193c288813f08a203747f9884d0c9206ec428875112f6512ca408bc70b8638a428484d907d637645b6858b0cf62964094896b213103ae6b380eb16d5359e0e0813e81d704fc324806d08a203744288ff30382379c3a8944b01d6359c2f984d90f12370c284821b16da099c2c58a590b8a47da717c3b708220c5c08994b69c3f01fc07a4dc39b861d446b3828b0f121e1c70dc6dd0e6938564188b169c030f347534dd98e9e4d0a6d4c84b17313646418884b17cd17ae41885ea823304642104c139062304a6c0c1e3000135ce48e891b186b089410d83d0827f04fc5b58d73027e34e4425806d0c7218442e286510a221d4461a94a094031d3c5004d73827e2dac09f8d39109624dc936863925ee35cc4188c869ae7230c0364d6781c24d8a080c0050201276e6698e7919791cce4038183085e113418f840505124c6c318822504461ccc0ec8de3022e1c644ed4a2b889a0bd4a498223023115d6210857514be1e9c3d68a2b0151358e05b8a509457088c5154d399062212c59f4d379c3e2b8267cc0e129092dfe1e28b7e827f071c09f4c3581c236a25e3c0e126c904fe036813f178e2fa64188d90978f28cc2118b7d9d4e170e0708751186a530c17a413f907a01b409f85c3148320c426845c38c220c244188d3715a604dc21e85c316f90c264188b04827f20f40368a411b76108c4188bc70b8a211c1848cf9123a0f9421e813e86131124211845f075218e430887eb18f2284c0878d5911122fa443f817501c23852153c309054d2f1e03688310892108c22f83a90c7217144238bc719f224741f28d1d026e10f472f4cf990620ef630883e5087a0ef2647c8471959290631c8611106233e457185c51a6e323c3288511148224cc442926d25ee324c070875125b64d8a647c937127249b444392f7191d34de21187a1186b038461a4a4194822fca67cc6390b8a1c446098dd10fd631ec6ac8511148251e261ac7511b412b8e2118ea708920a0c5e187b50e422b8c9fa826d0f1530460728d370dfa1c9c0058d391aa606d406c8e9c978f03840084b7d94822ba2571c7211a6d290607087511b5128be00880ef14a1284e527893317a525e649b893924da221c97b8a4f189924361f59480918703843a8948b1b41216e1e393168b470a0c52283ff16de001451742078876083410342f992661444aa3406d80da168c30882f88b4720c461a42f980da0be42a2c84718890be603682f90382071c40284231062171455d8b1d0c72216c2888c310a8a2f1c4998417110a2224936887f11aa4bdc61284470f421fac22f8b7d183a0ea40f1810f02ea0d0c09887a3135a30e22a2c48f12922f0c39089570be217bc61c878b0f0e1a3437084e507122df460e878f078a104c2a285a290b718e43288d59126e307493687eb1b01201641e8831188d01b617c81c700da1844309879b90622baa2f5c847182104ce2478441035e06b406181310a1231243db853c80db04cc418806d0b73211c685406d906204cc17c8e01106201b409985c505f207045a88639088216dc54485b90fd632642f2c137076e396a2dccd0118ce25e452745b7884624744ab862918ce2fec40e810f149e1e64aaf8889193223543d09467174916be3f58c988a8b04c4ab043bd8c720ef428a8c79195e043caaf43bd8c72047c6ac8137189904ce09982f910620ef40e08d90877b04cc0368831077a0be2273d47d0551) (ReplayFast.packedGroup 6 0x2ce404081a10a7e33520d0c1810886104413f842f0c62200c6a585e71126041c45c93c728a2068419986fd28bd020631f844318ae333408985bf0bce396c66a8131085e18c4323894d28a21d0c15681dd01021e442ce432f90660876505832f075233846218c0d18ee087421a82fd021a23d44438a1316c206ec57f817f021e24bc4dc8ee11a12025468c871f08ce24d467b835d0b8e155c32f4a1399c2043447a891711e649b40d1952b039e349429f8a671a310cbe67083c31886303413f8ce105fa10d410e8c771416284c5b0810d0376399c73588f515fe0cbc4dc8d09012a1c7c49a90009427310c317c4410346073c01e86310302282c4038ce1181a31dc10e82fd021a09fc735913b11e649b4472952b06663494844853f0c5e12ca505cb29142634bc6048daf19ba282c5098b291b5e1fac66e4a0b994e071c0e08afb16ba375c44988871b8e282a594ca131b5e05c466e4b0997060c5c5c64aed875e2c2254dcc43195608345dc4a13942607047f545158a2a21ea08ac7a3022a5114544d29528cd284e8c09183105e2a245768a9b195604dc1db81c715fe105c3ea891d1a31144e97b85132abe224c3ee8a129617308ca518c1696130efc6254aed95121fac54d4aeb9b8e24cc67f4ac3974624cc54f47e38fc6452a54dc171151336bc7624a4d826e289e1db87d4942b16cc5104a1391a60d6222cc4330816116414a88f49417247468a429582fe043c18b829493c7134c4f14a0189ea11d426b801c93cf18fca6349e394e6191c81f87bf161212644f149b9910e54dc0c785e113710a5646988870326063c19e83410bc20a8414a89e693c702c49d4498d87862632317c6470172060c269862f0695276e20282e7074d0a4e0bf840b021e0a4a4e5c5ab2ac126de2f781b892870f3c01e827a8fa350941d3403d885e18c4a2a803c875720cc63b437592320dd2149c61b013e54dc44488d510be0eac18b833d052624ba0a0c1411e02250a2cfc59f0e2e1f4494f497b807e020a4b4c285286124ee26c893a9287333448e8c5692732f8404f8ada926f14942d48a1c924b343ca228c6e8587149416148f9a7ee155440c487384fe393a430c61f0ac120ae31f85b08f371ea40ee47579a424b8c3c547198852207494f87af0f520a5c0ee87890d760bd2388c09f1dfa24ca197c61b013e0cbc4974651863e0d922a5c8071396152a31bc34d27e90ca6141821905da0ca40da41f3885a1c9c0f9461191be112a307c5ad027215ca2efc3bb0ae516be1d785738ae6293a268c4d1149d14562ee88608a2304ec09c8b2889bf4f4c6e3418d802237b40e3818c877b0ef4442418d831a00440e08dec831b06340088ded1afe1e6c28884df123a20c4680899d0b5d14464188b5089bf04e42d6883118ce525c268c10f077e4a020c6c06d0022289a086c40b086a0632008c84b002204345b5413f827e285426f8a4c877b2484a2140118382004209fc885027e2222151c8310545047e41e8b008023043400881c716d50046036810d1b76144431b80111446047c28a883116ca339458184230779047e308811f0ca224e444384d1126617aa08fc61117d204e4222811e802304345f4806d021a36ec288801116d601b46dd8515144610b4288883116060ef609c85df07ca0ef44ce891d1a39177e22387eb08be0a8c1d485b9a92e15ce08792808a2316b451140118c6e288c5f486110272194408f89370882111421e926d0356030c1f280110a89102636b8788867f09fc17d82a4827f24640bf85de821b04fc0dd806d0c6e04fc41881c71a7204346c8806d13861714307813f28a21c344a6864d067e317448e81d90ba610242888cbd0daa12443ab4409827225343cc94510dfa1844328811f127211044858917185a28044ed433f8c220efc19f8cd3022610246fe85c2867f25343cc94510e1a18440bb833f0a2215cc65e433f877e104409c8651023e0cfc49b844103c649b46168da90356030c6ec433f8ca2047c49c83dd067d15cea28870d0e3223e44a6413f827e01b4086860f10621c4431a85ad03822b8469b864b110a2224490887f1232037c2dc8c5d08522474669852502222c2c3cc87d9103a15cc24089428b73043c1df89d702ea321c0988968827f19340e7806d021a183c41588310c1e193409f891d0fd6174c1e387d30b722a6457a899d15a516e62d686110b7224cc442888924da21fc48c887316aa2cbc08889d690e704e45fa911d193e1f6475745b99c2a30044ce8bd6827f183c21185ad0c6e193409f85110b722ad454c8ac915d221cc56987a11546540c0f189070ba604a457a811320f5241e21189068b7304fc28884230b5a18445098885111249b443f88d5123216e420b8925164a318c09c87410862110422f8c1d07522804a409561051619ec63649258846043c1df840913ae170c5aa8b2f0c521e8440e8925161d16e670a8bd3021e0efc2e1413f884616b430886511272221c4bd8a13027216e455a8ac90f4204fc55149078c5251bc40e87190e1a23e63d38a0b02ed20ae30889c3084620c46038af916b6105c499809f110a222c444926d117a23541b58ca50f422ecc1e287eb18e2078c087943b06860f843cc82ab0dfa4eda307c2810c1d0c26184882b1c8d183e60984e50b6e28cc3268a190c1e23e43f58dd091f320ac6a593d10611)))) (q (q (ReplayFast.packedGroup 6 0x113c57f8d091a3224cc1e187d5110e04c447a810d188603744db8718824307940a08c270242320459c8ce10f8a330c01e8a0b272604dc6eb8893112a221c43f88df10ba2474499837b199a2b6c2df82ad129a05e45c98799048a1ffa0a5ce29055505060f2812119022ce46618ce10f8a00f45058dd70606225456d88df253225340a0814b19a90c0e20b827f0c7e10f401e842912662214936888d17962094061873905aa38a4273412183ca2ce40e78a0b007a33840908ccd04ba33540a5894c84bb11143e18d3a82971ebc3d4814a83cb00f412e939303ca20cc205891d16c232ac57f86771a31079612e883303c90ab64a687af0f520a5ca28840903b90aae070871883cb00f4505891d129a1ebc3d48b61195634644ce81e484bb073c12e8833141600f46218733054b1d446db425d84ba073a14acd0915fe0f0c497425d807a25343d787a9106600f45058b6107860434479926d2a560796692814b871252242da83c0818f18a440c87870f5a1e9c14b40c584fe1044154871117961c0c0f280c7018a266a075ccab07623462040c64714e602c201ec03d038203ac58a808117aa2f44a518c0c81d703ac505803d2a82108c0e08081038e052c314881d0f3209745628b2318ca4fbc63b425d84ba08741ac88d111b249b442f8dd712662d3a12ecaff05564a541ac414b838e55040e0814b04ba2b145918c6b0527105c526425d843a2bac442888924da23546eb83590f462d4a10ed4a31529052e63b83af04b9051651085d31cb22d5c88e40eb941600f40408c4b2a82325c21181c7159e043c499888911aa03ac314946f103a1c343cc817728ce2e3436b8a2481d72b3c49988891232312c5338c9a807b3c7415280eb007a2b6c087817f0102320418b83af067a10441e7814501ba11446708803087e1f140a58ff302623aa446e82ad0529052e6408ce10f8a10fc4018317075e1f4c66a91c70f920ab446e414595b6043c0bf8c81062e0ebc2088a0b184e09fc21d94ab03c2338440188e5110a065c0c78cc3012a0a6438f900081d70cf401e808114160f3c1818833077203ac19f80dd29661164087817f08a210cc314835d1fe604c40a2814b074a0a4c38f821c874b0c5c1f185e129c6274c3ec835886bb0c5c3e993f11a4a3ac44eb82ad10f90cfe1dc94b308b20bf496f4303877204a4a6b8dd5067e10cc18b908929660c0c4198d18867f535c0948411159e326c3d185bf288a0b5c08a8d6921322224584806f0bb223543708bc106850cf601e81ce855b1044469946310ad0a4e57f82931a110aae57f89331a1103ae4198caa807b3c74040803d01d60a949c983cf03760aac1568c8129463382156ca9d16d10aae2218b3881d703ac152d4d918ed03ae505808127260f3c0dd80eb054a2534a2887ad0f4e1c3400f86d729f10a9612e88331902528c59c425d9a322d8465581130b7e04dc717946102e903ae0409393079e06ec0758c571896305c591810d11e649b46eb862e81d7282c04083cf01d62534a2887ad0f4e1c3400f86d7128651cc1d2878881d7282c01e808127260f3c4a69451055a458c370878119d217648de9151240a0a64807819901de4264829811305aa30da040ca0b01020704aa081c701d609745e88b1517ee2abc606861b088a550c4618c0284bb07040e3954104ba2b145918c6518ee24cc222888524da1d044618c6e84bb108c223845f04ba18a4a37881d0d261c343d38d73052e36da12ec25d03c61044211844708be0ea40e3954129ae0a94575888b111222f446a833d06860f843cc93b70dfa0aac04f811519fd0a96a6b841107522bbc3d1834311b223c4533425d8846111c22f83a90f42071c0e08b0d153e2ee408784450bce230c5d740eb94160204211844708be0ea40e095410f42540c0e380eb17a22f145b88b1517ee2abc30d810f149e35544428889180621fc606863f0b622fbc2e3896081d7108c3d081c72a8203ac5c18c17158a319413f82fb082e24cc15488890dfa24649db946f0f3218a478a8c6a81d7108c223845f0752071caa0841101d6078c1ae862928de207437e879904ba043c1a188d711b222f442f8933067e30ca12ec62928de1c3448d86fd156e09fc17d82a51176241c51288b115ca1b2c12e435d825212d417d8ab7022a30da075c423088e117c1d487a1038e55040e08b79161a2a7c5618441021e221444485e724da24645d78bb90c7e2f2c2d880c3173e36841ef87490e9a246c5d34081875603ac56d8be118ae0d745c981e30776282c0408ce1089a0f5408a81cf199a03744288cd50c761f0c2d981a1026206e42178cc30e3e368c233935d11f510be56d8be1022a3334314810f03c60eec20889331272186c4458889287622f446a83e10556454ca3340eb87562f8462b835d1726078c1dd8a0b010200f41ea851501d62fc425940eb81d610bc2ba8a2b0e961d3c33d451599c210bc3188cd50f86455c4a6943d0f6e1e221d5c3ab1e3112d6a6b8e3687570eac1ae83d51d9212d45b48307153a52cc4ad8870896b0d7401e8ec907aa2da454e83aa88872c3454e8b2286bb020467c8a0a843b02c4500419795b624e430d81968103544404081cf089e087441984b518ae2b6c66a863b0f8616cc0d0833382620cbe06f8c8a8343043c0ba85150ae502060dd821d14160cbc5f08c57184e) (q (ReplayFast.packedGroup 6 0x24cc442926d111a23949cc8bcb062a0c6c18c813107421f04412873f0e7a0b54062412783b603aa090c63f088a1f6441241178822186c38883e12875043621b88a281d74b5c2398ad081cb005450c40e3801e00340ad40dd9f72360c2528faa81af0574858403d80fa01e400e4015807a182400a403981f64cba00ac03d085a201c01c80eb030a00541418de501ba11445408d531c1a0bc407280b3036a1b0410c8067134e038c31b85ef29fd005607581c1002903463aa81df20ca05947a14015822e00f407581bb007210b44038ec91d0624747f5872117862dec1a685f10bde049c00a83d30452035c090810d07e60b040558205020a06d406880f30f0e1e2c24a9338821b0614496810d050a0812090c7d30ba628540908ca12676481a086c10501a206e206bc12f25f20af415f83f3021900560938c1f050a005406b4127816607ea06bc285089e17bc2f8867318fe035c0dc4015889e04bc15f80b30ce60052090c7d327e2174c50a9206802b0c7c1ab8127286600541ce4117807a00e40f780eb030a10b47418feb0e422f0c3978db90fae1ea4073801f0dae03ccab28788821b03bc0dc40eb807200f42168807021a03ac141931708923042075c03d0072043408b80eb1d4600e4075810d007a045c48e8e83038e04843908e811785048673d8e7f1d3204dca7981211bae20bc3e288950c2230fa090caff1a322a6c08885bf0faa05d41ec8e8f10f5045e21681ef079a117c6cd8ec107e61ea494389a701e6398ca08410d839e00f43188b7b1fd503ae01c87eb01d5005600a8a3e81d7073c01c803d1fd61c8405b8421022e26944a64039807203ac01e8ae302e103ae01e8039038e04340908957038203ac60b8c4b18ee2b146358b231e160edc2df8111026e18fc72d40eb807a2f0c4ab94af038e070457680eb028604cc785803d12ae07040e380eb0282200c4a4860d0e4210b40a283170295051620985ef0be2326c3ea8131148e1c5a099c03d038e255c0e0813301d703ac57f414396162c6a099c21d159d043601e8039038e10b422381210e42255c5e18d3d0f42117c9fa83a907f204343c5936f0d1a1eec3c781430266305a0a1c03d085a1c844ab8bc30f42111c22f93f507f20ea44a485f70be207040e38ef9028a2b145918c6b0c7e16fc12e81111cb631bc0988142828b00f45e189570e4210b469e87a1088e117c3c5868d0f761e3c9b793f507f20ea40e38133826600f44ab81c729ae111c216845f07521e844a4860d0bee17c45e181c10e42050c94e81310b4a15cc0ba8a95105621ea0a1c2270f160e9c34685c08267535c3cc81290ba64eb450a908f217a1f0c57b8baf124a343c20988891ad223541248342821b00f401c812112ae2f0c3cc89490c1a10b40e081c718ee310c57f8b61021a3464209810f149e16fc50e8145110a178c9368132824305c401c410d988635546924039807a04347f58d63039e29443da8039145e0a0c21681851bca03742288a810e960bc4195832903e64cb2086c1430242309c6618149021a2b6c30d8c571902043456d803d0e420c5c21d83af085a3384401814b821e104c0bf943b03260784442940b057905260908ed8828b2bfc68c8cf7150a16f41ba8888828700f47f58721085a051409081431671048641981208287113c06f832f0292050c0da82bf058203d401993368243310c21a8feb021a04820a2cfeb021a3fda090c03d0e42342463b8c4315fe043c30d836d0b3622241808b7b0f1624645dc86290dc234641ef8cf6821b36c401eca0b007a10a46d6803d021a048448e81c117fa2c543f581c717aa2abc0888137087a16fc1db8e5b0c7e3032090cf1d021b048401e810d0fd6070448e8145082e052c67f8c9b16a6186c04f90071bad052e505803d021a16fc0a28417123a07043f58121028210a4575888510be49b40a583b71bae1f545be8121087e2304401810d0382071c1988b1b04fe23941b88a0b021a070458d827f0262048421f803d123a1fac0a08803038e0cc40cb80c301b60c7416e873905f61e2458686e10dae0f342ec92b5116d065e505803d085237ec3ab414b828a00f4086891d15d6222448c8885111a49b40e087eb02422cac64b8bcb02961f6478a414b8186282c01e87eb03822cac222863f104a1ce40cb814b1845065e39c841704fe0b542ac82a8828b00f4505810d123a070409081c7152a2bbc2df87eb159e1f1409b83b72732225446f837b04160a94222863f273222644c088250e72225446f837b04162adc6cb82cf079a471c87388b725b613020a0ce5902aa2d5c2e987d3223a16cc0a24121807a04340e387eb038224745b08d1919560a4c57f410d807a04840868cc3123a33342df8141272607940dd8adb082e0444ab080df026206ec56d8417032e222448c803d123a33342148dfb196e16ec3cc881d258e206a0f2cce119021f1466685bf0c2a200c3e98cd50ba618ec09d85251de6510c491929911d225fc26793410e72037c325850a828300f448e8ccd0b7e282c6708429100e06ec2278c1f15b6105c0888197110a24840f2814119a9079631d87c30a4a0ccc2bb410d906604320a0c85101ba0a3c37c870d0f0d043601e891d081604840869393037610e468c8cab15fe0a5417e8c4301ba11443ea813102763fcc692410d807a24742058a0b0376) (ReplayFast.packedGroup 6 0x20403681c72a8204bc1ae81c10612304c6d98a330c26078ca4b810f287618e4000888511120f74327926d10fe06bc0bd80c300e6056a178c4fb0c15020600880a705e1001e07880068023212c326832f1432029c4e180110c5a201ca5884d302ea0202008c0a700da00420f9c06d028303844cb401180223302053c64d028207cc053832f148236ec22486130846117c0e083a900f22fa430782a2814f211c0f981411482029c15183a70c2631146aa81c117d10e9e0f98b6a85f30fa4a9a41f383e6077c17c81f3028216b4184861300f22794527810f075a221444482e124da21fc0e08a33027206ac2e185df01860ea46d98ea707d6140a1d2c3a707490be60f980a7031a55044f2814103e60634aa085ad05f204e441e83bf077a16e455c43bd877e07cc0a0818d2a8211042f3810f06110be60f9818d2a821bea11fd0c9218e08fc86941f380f2212c42681410c6a16b46fb81f3031a0be423394a083e707cc0a08df7109a0ef42d683350f3226ac0c643c7877237ba17cc62916f6364417c8ded0e3e20643d387ad1ced0be630982f887831f0c3e38c86877b20c466942a58ea20a9407095268773043c0898ad6875b04ec2d74141838e2dac0a085b687571f0c3e38ad2874f36d409743a58e460eb40a5420f804e083a161c61705850dd631488f8855b10ec15643718c323aba1aec12f12a90cbe5b58fea845310dc197417581b608a2055c63913cd029e19681748023137400840a5815625a2001c0a7000602921a6c9c500010cfe19f88bf053a3fd219fd1730cba4772199c24b04923ee2197c445088230b218ecfdd0676408218cd117247a159c90d40e381c6004c44880c0860700ec6d142a98dfa002c1be421b8f3a2b5a0a1c54706f904ce9369398823f50bc3608e2c815b15541974079828601e41968175031a10941418449262e02ec1ff8d2280f3063405680790e1616da068c4c901e902b6099864d039e01e4196817504321fac5e34079831a1714099832d02ea193403c80ad147220e420e84490432117c3f58bbb07520ccc09b836b112a21fc0bc8073185d02b62148079123a207c18e832d02ea10a440f80e100fb13cc07a407988ce0cb40ba807d0852207c316881d0e262db403c87a90606086c03f831904f101f6099832d02ea193451c88391a82107422481c70fd6047a03cc0d100fa0cb40ba80ad00f2369c0798955007a03c403781330c9a10a4316881d1bc6073c224845f0fd60ea41ab833f0ba60f1c0038be9144617ac09c82a905323fa219fc13328ea2fa4098817910f649b41b5939907c903461968175015a193406881c7017220e46f180d901e90346099832d02ea19340e7841d08921fac0688a391a82047e08f843d0667211c6e640d1865a05d43268133039e112420e845f100e207c316881d0dfa0d241ab83550016101419985d3078e2acc07a80d105ca44c44d84333865a0ccc0ba433d82aa0c82144c0d91b1902b614480d309ae02b4049420f809208dc69f820e8667038474643319eb2095c87d432f92aa155c1b1432b89464872194c5f127750c7601a93ec83eb07d46f5431ba21e15c4908431986aa09da181c6d90dbe007a091d39d024627ba180c1f527360742155c15f1e850a3e10d86d904f1086620e8e0083f7036c06a8475003907666bb8f5e82eb050c3f581d903f6050c15581390b5a158c326815502ea06343e982e10432119c2eb941684332674140417583f607642b181550432050c15584410e82225443f8893110e04e40c085ad083a1934403891d0ba6381470381df031a1f4c0ba881f0c12447413f8713038e290430984172a6e215c04a83150fca43e40bc845b00de0a3c20242ab94660634aa08be8855319342e285d321d90a3e14780f483b30aac0ec82a905e3077c27242a994460766155806d05e2071c10c81d92a821fac18482e10552184c1b58893110e0c0404a80bb2a6e304a180c6270c8e4c94a0986fd001629ac0a494c105c71d4c3c442a98fd601b4aa081c70c720c242e282810552052c6098dc7110a49b497b82e190623912154c1c72a820c2408884410c72107474686cd01861ce40d78893112e221c4628dc71dba304c1ed872312ce0aa46da82e305c21e2c22f80f11b6608f426283531e950a0641e830083b307ec0ec891d1b75076603684d30c8e10743268dbb100e18b4140946f103a29cc06d80d50e4a1c4c3d481d9003a125c716846b0f6e07e42ec859f13fe4d8208fc83d023e323c0888639026e4aa472d43019062347a178c2ab03f62fa4036954103f628ca155c2ab00220bc4155884b19810bc603682ab85562daa156c27f05f6515a155c70b10990aa61f983e724950a5605d82be850b035428342818c8e201c31689e28453191ca38421d8766395210cc21d043220f44238c1b03be306210ec2191096305210cc21d0432151210ec21d031a1c2c4258844843b212c6144219831a550440242058ce251020fdc133054604cc42589e503be07ce4188c5c83cb1e7456041dfaa8206320ddc3bd1db906e60fb90c4823f211c08f41978f86267a0a1c143109904ce1408429038204cc0c64175885218246d685ea82b73a34a3c414ba59e259a0a4ca4b08e60e220a2c4531071050e5b584291b5a06320a0cbf1031904ce6d68b6a825f45a44b340c58c7e200c220827f0822))) (q (ReplayFast.packedGroup 6 0x177e34786588bbb21043b2876b0efa496a2e2c82708a1170e1f48e268b834b3c14a44e789924c32140c4e705023162273c1cd09cd004600894d68b77004454d4015802200522dcc01129c9014600880508b6f004436745b58022541a0b8c01102e116c600894f28b5f004477c45ad80222aaa2d4c0111941169e0088a768b3f00445e2459d802231022cdc0111a5915d60088d068acf004457e451f8022147a2acc0111a1d15160088c8c8a830044654453f802232aa29ec01116a514a60088d168a4f004468c451d8022349228bc011168914560088b5c8a17004466f4507802232da274c01118d5139e0088c7289cb004463a44e3802231da26bc011181513060088be0896b00445c144b380222eda252c011155d12560088afe89070044572445980222b12228c0111771110e0088ba6887f004428e443b8022145a21cc011184d10ce0088d04885f004457d442380222d7a1fcc01119e90fce0088b6087cb004469743e3802234221edc0111a610ef60088c428697004460642a3802233da140c83318f107de0fb824b04a235320fbcd61049239f20d8c14b099905ce41f88331609052e2e79264827f20fc4248b00814f0a8c140409d8dfa1c7400580a6805f0a040088cdf19ce070c59e8445002205cc5cb8cdf005e027466c85c919a20fcc65d83e515be18640888ce70b4a18fc2f28c85027e06c44428a4f1b8e316c5f2831f0792052c4fa8cc70f3216ea0d8c01119be04fc017809d19b2172466883e515be339c936888d1796030c78a879914ae048418f83c90e7227d45bb903f0f121e1c26c8e1a827f004466f802f013a33642e48cd107ca2b7c30c811119ce245448f926d111e2f2c0c880c3012a03d403d813e82e7004466f802f013a33642e48cd107e632ec1f28adf0c32044467385a500e60f1421c8eef10f621f420994bf24da221c62d81c303222cf404a863f2732108c098842e827f004466f802f013a33642e483f3132210ca04ec01119be0f6c0d88ce7198e027401785a503ed02766a58011027e338c1f98cbb0272158c66f82a51856121424184450c7a00bc2d28a351126225444c888712164a644c087c30aee20942f485dd0a4e14a439c873d03922b7c49987870f121bf4365887f09c613a4251809d013205cc0bc884f10b20f143f8889d125227a434441b18022337c09f8ce30c7a158c1f9834b0902190c152916b0f7e08a46738739018604e40d8889913021f0c412434b805e16940fb8ce685c30efc0d041f794e20f8a09fc82f19cd01a63d9831f079207dc0dc8363080e372a017c13f00d20ef466c83f319a20b84017413f802229f466f406980220ef466c8cdf038604e459e402f802214ec1f28adf19be190c1de8cd903862cf408883f9005e4e940348ddf09a604fc663402f80220ef466f81c307e614ec1f28adf02220fe459e864319b200bc7028e0720da382409f8cc70c42134c1a5860b01fe02c2017c01102222cf466f864319b24d3c0a98de11bba377c081813f005e331a034d3a501b641b4034850687f3443c1fc90ac88730f144c944338022337c1de85c907e611e2217c073078a1b440bd887b110249b448481af096e030c240853c8847353c2d284231b72500c3c5442399ce18fc22285e5190a1f2c3e68372877b00441de8cd111ce337a1dec01119be19041f98cbb0b7a0ef432b4421a5ca00fc4c84093812600f209fc1110c3216ac292863d030204fa1fcd3a5269d0fce67383f3105e338a14bc297137e0bda1f9c01119be190c1f985f3289630ac30f8cd10be20f9456f865503862cf4220811107f233646248e611c624a7406181310e721f040d48ce70813226431f917887f3004466f861f19a218341b7c63d027216ac69d836f0fbe396a1f9c01119be070c59e93d5130617346688cd904ba339a1f2c0110392337a1f1c139142d0ef60088cdf0c42187c932862515be331c24e84790cc64b8c6908035057e2f9404f90231e6212bc1de43df8d1622ba1edc1c316790ef6331901c875f2024405801e875b0f9c82543a79ef20a6c14e8fee86d74b0452a92ce81cb0044072435d817625b2197c011106633da184c30917561e7c5c043098f3a1e8c5c241df907e077a170ccbb0b4e334215ec2bd104e20cc5cb42bd977e20fc5cc42a3907e20ec4138ce485030a04417883319c50a0667388491a6507ce321860a83bf20cc63d418d904e2cfa0adc5a9058504be0bb90708203134c9fc40a7850611343328297050611343329291044a04041b982bc8103044c0878af480f30a0c20f929707fe1502036c6bb0745004603c806d054601b400880811b76063421181c70c5a1e84520881d02b6104ca4b810f0f320c5c1d7940480db004403c812f0022077c008832f014e01e432684e500da071c1849497021e221493681f3106220f42e28c47038228cc31c836b08820b840d787a109a6191c06183ed07de49ac28382810e6e04a49bf870683e7029c0f984e4865f02040088079025f2794aa0806d014e28c2040c08113620eec19740818022077c0088081038e0cb405384e51b660c2403683bb292e043c097835d1112304c43f81e3000241d4327812908ce05ec039947881030ea404089b1065f00446dd8423031a071c304862d148217ac40e8413292e043c0f187991b55056e1f288351cc902061d4832d0022) (q (ReplayFast.packedGroup 6 0x16740e383db0ace18fc6eb8893112a226444388df13021f1441287390f0e1e241db80150a820de41bd83d905b60b3c76e904f21ce471c294904901e205542ca859724d2046c6c2424b8f324f2a112c4e529460f6a111c01501a6166a101c74f07f1080699193fc81bb0374253832b0e063eb20a7c7692241049e33b8511192900ce0e68032822b1e8c57940e78f3e1e8c68d40d9875e35ea03cc41f01cd00ce0e385b500f200cc06c8127022a1d2a093c2831406092c0a741158f3e209c087845110620d2a06cc0330fd61cca069c83b104e0f9204ec3bf078a12d203cc7a107d60d9a019c015006612cc0e084231b7a0f6a019c015038e159c3f584e501b208c408783bb024e080403c84d71e260c344ad82030066400c08a85b908e6166c153857480f30364224841f05061aa494880ef01a61af494b8b6f00f202744574201800a088c1c694b90066135c20f8283072500ce118829128ba0c344ad935d040200cc7ec829d2111049e3f5801509ca0eec0e38567021e0704211823101b2049c1cd8225071a0a2426b883903c6166c8659075027204a447687cb058a03cc4028fef03b6027c2ba42c58f5e3dac2e5807307f10a2606c838d0446107c14182bb11960e4c0798d511cd9049e00a812709ae107c14188f6824f0054093859b049f20bc1ed41278fd6005427281e3077604541278d95227603c407983a70f020bd208ac7eb002a13940f183bb038e159c08781c10846104c06c81150a520a2417a87390d7a0f6c3078445031e24cc2f380950aea23b43e581268513005422e80d907061fac27283bb038e159c08781c108461124078828902e2101417487870f121a2c35b89bf07b61f2c22285e711d905c64fc8351047a27da06cc1cd0fd605c40e682c5002a10bc1e584b30fd613941d484490382071c22e84230ace043c20983db088a179c47680d9029e135c1fe838b186a0dfc17282f70e720b9c307818f126602542ba80970bea19940ed460f910a222444688d50242519a2fac0971afa276a17bc01509ca0bdc1458787002a12cc26b81150a521e2434586e90b47119c39a42e588920a2417782e526361e1c3c486650d16007a1fec0150966139408a8529021e0f6c1fe80c31796224c44a888711a621fc49994670aea119c1fc87ef0c1d0ff6222863f0fa204c472d93990fde224c4699466829f1174224828307fa27242d140d9829e03622dbd1df0eba4782226c623002910be3f582c50e6610bc30e841b07960ea408794471112223c46a89770b6d0ff6112844d0506107c4658665147a0ff22dbc8270f3e1144a338343102a0d2c0f086fd0be916d63f581708a2b209c1f9442f839a10ba102c20526dd10be0e3874a81b30b143f5946501b21f42162c7eb039a005441a82c509ca0a0441484e2858b20d40e680150382202c3f5842f245e0b14226883d0b3616d428a85b70c3a511ca1d8885062a49b41d0813127320f9241ec10f058a20ec41cc4b309ae0eec53a442f906a07340e3842f092a071c0e680151052159a41ac44d121a117a418ca89288d207e39984e490370e9c800480b8fd61d440e6817083e7188426981f28497113497e4033a3824824125825722aa00cc7d24805877603cc1d395508fa311343e84803a5c6516a3ffc807014d1f5e3569368878f20bc57043b9878e0ee455e459f8502043c2cf47c988ee348471c47c78c3e43523ddc7b71976209c65e47b7907e20cc67e466184ee09ec1c686608f6b1b5c6c747af8f5e1ed486581651ed51ed60b3816f1ea51ebe868915102c63dc23c8c791220647bc0b18fac8f231e4487a81651f391e460b3816f1eb51df60e1872e8eab0a8c3e285448e9f209c151474b904e12523a1d4490f151cfe38d8abf03b51cf6413834a8e67209c27144e9822213a2397c1c101c91ca641682a28a370f2428d47258eb20f02390cc1504fa2c7a38cc82f167d1c5e1e18a868e2b2c0441f8adc8e234d2c388920d0ede482a388d34b0e221d8c90447118eba4d2a383d0f71f3e05948fb4245848a469411b915c848b0944122912c8e07129c2508fc28df700048d595091f05129e06e832b0956127c7d7432b895e12b419540dd81ba360c25884a724251b7e1e187288ca3109432846d186ca0c7c1e944998932124c2ea46cf8272336a366c13915b1052e0a592c08d13160c5da46778a2204dc5a6465f86760a0232ec82919a519663148d108c9f2ab4a5684cc8c9b1a64410462fa59e4e8c317463990762cea31bc849107e2d8a05ec42d0e2a02f2097c12f003d18be9f6847924ee29e230bc61715b910ce3178cc5039a10ca31ac3bf0bcd18c64d194428c5f20cc68546298c2e18a4316c8331a3918a60a28627822226320a2c145038618964198b648c2f185c0a2c0150289185e0e4861590662c0a2cfc28102262bc20d0c1a10bb615ca095c52d0a6a04aa260c7eb050110e63118e56860b171c81742ff85fe1304182859e878300540e0883885ff0bfc1858438832f065c1e08cda8c2721244178cbc8c23103472e460f877625822fbc10702b506b631f84451ca206b2252c4a5155220cc55a44a5839a1292220c4411a7517ae2f5906f21fa05a47b145eb8bd642740ae8fa48bd7058c0af8f4e83b317ac0ec816f02da3cf22f5cf5921f205ac83345e9827204ec59645e5954a376a2f0c6e104f1) (ReplayFast.packedGroup 6 0x4e466b438388aa558432c435f878a0d7a0b3c15f02ce058c7a5437f8cb2333a1bcc3bf05010db65d886291729064e21986170c360db40c983679676335c1eb85e686bf0f0c5ca408181022b221a5c62d199d069e00a8609085a0d2c0d3872706bd064630d846503210d667db81671eb9069e21680150c120d2c410952f0f62069c03f80f322d20afa0d3c0150c8610b4304834b104254bc0d385cf0f6203741ac80db1b1a03bc2a582bf0db245a20d3c7a70d32124400f854b0926069a1acc0dd0a1240e435a854a86974f5c326847a836f51440db432f84c20d8a0a7c32f0ef6053a197d0f10ec243ba127c695261d034e3ac801501a6093a195c1e30b390c5e2d98b46861b183430e861b129215d2184c10f02222f3a147c07f051d0c0e39b822f0612427a0edc71b0606076a182cf9d21ea057484a4303875e53ea17bc6c905ee3fc414d901685ef0a6414e915e85eb3db414c8f2c85e7317c0ed42e9949e043c773427584ea176439b81290b72004485d42e5878a1b7a039c07302ad037626680dd02ad0b0e1be93d68547177c23e42038af6178c2bc41a9822216ac76e888912320b0a0abc157040606a465e41b7a54204a20d4c2030f76080c0ab82e5166218fc15181a9036e32d409c87c304ba16cc1708cb3123a313a0dbc20302ae141c1728b310c820ba42e48cb30c460a8c0d481b716f62f646e38885111249b448c8bcb01860bcc5338c4e85e7384421c41b782ae080c0db42e982ae080c514850685cb055c10181c30a0d0b5e0878634856f07bc6cd4203839a005410142a3838e055c0e48506836f20bc65c4157909206dc0ab8833065e0a8c6188ced086a0b5a151c2b7065e188c41989a105450b5e0e4871703510ade0db832f056e070c0e4927f11ce0f0c41f8b49021a33c215bc2b7107e33aa15bc3c3065e07240d48a87086a0ada0dbc1b70f6d0ade0ab832f086e070c58c41b782ae20cc19781b727422fcc17e8c30836f20cc67d41579066114c16b8833065e0a8c15b81b70816239c67681c903522934461815685af184c67d42b790660ba419741b790662fcc22987bb106606dc19742a399e60adc0d482d7197a0a8c17282e983862d2a172c83f131a189c67e810f19da247463142d7839a0a8a15bc1c9054506de9d081b6851311dc23e83030ba1082e2f8954e802300442748458837b161c00a41b7909233ea0d4c4830352073456a41a990662ba20c5d2cf2a71055e0c5815718f9062e0e6854482af20cc649411f836e055c5cd94db023e0e2c03392b5036e055c5cd818b01ba36fc2c781a90e5e4d849588151027a00640de820b08f611e434c85612a0218ac07089d92a2e030417381cf08ba24aa105d3fd13b106f65898ed71dd612b46b041a982ae0e2c03381c326c24ac44c2847b2ace11e20c5c38b041604c40d481c30262082c1c5815700ce047c9f4818b0352165c6df9361256204f40de8289079a32f415b8ced0c22072457442b78c3e373c72092710d32007a144cc9307520f3c63181cb062e2ba416b88e719d906f60d483a9037a0a241e781cb1c162c8454883b111ce2d02144c3a9079a382c4198b30837b2c9c9cc8893110e06f41e682e8837b0f3c0e58acb056e195a0d4c3a90e5e1d54179418b871606a40c581c10511062e0ab81a90c9250741c58067023e06a40ab8649037a4fa4105813107521f04172837b11ba221c32b860d0c46187c527818b079a1eea0c5c18b12d639cc63042e5871606a40de813107520b94311861f1922322420d87d485cb055c3248656856f188c30f82e4835306f41c5806702ae082c09883a9056e1f042ca82f303522c9c64993991126221c32b88e70c460b9664488cd192106a61d4837b11ba238c443889905ca10f40d480c30a410b9632b86230c3e2d244668b40837b0e2c0338157041604c41d481bd056e1f042ca82f30f7a2a4457482e515950bce28b82a30a8a0b9631f8d6f25ed06f60ab8649071606f414481bf15d20b9456a42898546141c41b828903450b960df86570c4620b457341bd837a0b9208fc1570d8e1b1408f42e5838a120a15bc1310752054408185990c66190428b854525ee225446f875506f506de1c5806704ca4b248678157279e34d20abc38b27b2055c1c5885317360e2c98f82230e4a05520abcb9b02ae06dc26682b705ca00544c742e9906631f215bcb9b036e13340ab838b056e0b965cd81b7099a055c1c581550c8a071432b86230f750ade3a781a2836f2e6c1c5806704ca383c6fa82b702aa4b240c381031bd2070c3928015044637943c2840110de06dc1be415797360e2c24e80dd04ca055a14bcdd9052d0b1629f82a7904e20bc0d1428b8e3a07f43d98d4481cf039c14041e3904e0ef208bc59d09ae159c2ba84b305f6078c08b42898e52141a0d1c01503450a0e027893d0fad068e0d1850b10660f6a0d1c1a3002a07042114225a9c20d620d1c22301ca00542a08225002a15040d183db087a18fc6eb889913021f1441287390f11068e00a8283034612cc0e3845b0ace0f6c00a8541076a04dc21e863f1bae1f1444a889910fe237c4c0830508960dec1bc882507f2167410583d90e721b6c94882f3149a1e1c14585a30a510a0e00a8541034612cc20e81371d4e16741ed8dd7112a237c3e2844a8347107400a8541026e10f40d183cd0432))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc2f0404f809e1f5a096c78107bd04962268b6c81c716443c940e18d1e139a06fc4390029034e01f847b08fa15349628557130a021c1d7874d05c645aa062c17f018903061d787088173015c5e68214816f065c38340afa37647043b791be815316f40ab408b821e10f409b808b0bb6144a045c3bf044a15cc3ee89d2810f034c111407d852224d440d407985361a14166830f1192231c4a7893d05910066020869d000a01ac363813d010e0dac2d0825f097201e403e885301ea02bc05c847f00320abc51b80b7056a06d4530832502ce0e849a8916f039e190c26c9354803302e40578005008204f403c869d0d8e168407a807d10a624d400c81c70a860a34060401980fa24d434e8041017202bc03c8005027a0dac043825f14b611fc09e86c70b4203d4429806b003214b442880df003a02a40458151039e4cf430540df828e0c8200cc47f027a1b1c2d080f50972136400c819926aa190c32581ce803301ac07a81670e0229b406f8153003203040e482ff0445037e0e183c081730014020813d06d601e434e86c70b4203d403e8853097201ac52d80b9017602c427984f1126a03845ce854301be17e4081887505d5037e27e93fc815f0014020813d06d601e434e86c70b4203d403e88530972021c0358a5b003e02bc06f80b109e214dc30584fd09e6038206fc25f00821a7423f80df126a39044b98f6f072e04940b340df8d3a010423f852f000a0abc51b82b5135e298428c8166815f1b1c34e801f000a010409e836b00f2168407a807d10a612e40358a5b0c0217cc2fd84ed0116007427b80af0f0a020c32b8222815f1a74020847f0a9e02bc7b78320815f0c9c34e804108fe26bc7208519041250b41ca82b080fb01e40028041027a0dac25c808704be1a7436385a100d6085c057807d01be0b9c176812c81bf1a740208005027a0dac03c80af00fa11fc043821704be1b1c2d0806b0efa03d42a782b9091e037c19e80a881bf04f436385a101ea1df423f8217097201ac07180c10642022406f903d02a3190c0e7407d827a1b1c2d0807c825b03d4092804102a2059a092c0410d3a001414381990412049415a8ba0815f001434e8041027a01e436385a101ea0674002869d0082296c09e836b010e097c09682ed05ce12e436385a100d6059c1438209056a2e840578124833b001434e804114b604f41b58087042e04b427e819d03e24ff42c789b483e30014020813d0d3a01e436385a101e90676002869d0082296c09e836b010e01e410b812d05da0b9c36385a100d60546002877d01ea4acc0a8840500320ad40ce412d89721e14041845d04450386041843481bf00740588151011611fc9aa816680f3038403c40838bba1d9422485b680f301e40f88ab3000a1a740208a5b027a021c1b5825f24ca020c096885309721b1c03584ff0e8e035406f801d0a6e116400f89350dea150c38782eb8cae073a0f8c0050d3a010452d813d010e0dac12f807924ca020c09681a781de4ea2096c4b90d8e168431084ef0a021e1411187110bba069a041c85300f249940028041027a0dac25c808704be1a7436385a114b60bac041812d0206140421681f309de1e1411185dd0e0104b6020806b01aa0072046c58f0b260df2041c0410d3a001407d8083011a2984143812d041101e60028041027a01e40ec8005008204f41b584b9010e097c34e86c70b42059c0028041027a01e4216813d00d600744ef808f0a5a4f7203cc0e1010e097c002869d008204f436385a106d612e42ae861f0ab618ac2f8807902cf059c0f8407990a6010409e86c70d3a06cc1c882eb1ede073c3cb87f5003e01e4104445da67a4f52175c2eb072a214a22cc5370a0226ea224c7650ec61dbc8f244358f0a262c11141d98a9a1d1a0b3c16703b110b6081874687f31ad43118a3b0ca6173c3718781103223ac2a4949887631dfc1bc43a780023e7c12491ba8707015c5e6435980f601dc00e433180c24cda15dc77f0ece470a0f8c1d9143605840b28f44834f2fac0b7816321d9065e1ac816f2aa9053e5b9814f02c205ac7ae4193838600520a7d0ad20d605947a440bd889a069c15d814f00f6005432181f10cae16941988609085a1f242e684c504f6064c00a842d034e02cc0a781f1148a4e8405e8643089a195c304807b06621f2407a84c51c9a3a2c13d8661038617340e688491b4a065c1e483f907610cc600a8643089a0aec2aa8656857710b40e8c44d1039053e0a783a9002a069c05981cd085a010401f82bb03a22dfa0a7c1a7006a10b4226881d002a190c32b8609029e15543e4414f829e069c22680150c86195c2d281c3039a07249d089830b9a37c421a84010c2e0e9c873838306622e5221ac0150c8611342628656829f069c05980f5002a190c22686570b4a10b440e86090386003404b800f039a201c1ea891d0f521f2426285cd1be2064c29c860b09f6053c217c849105e1b3c59f440188021dec3bc91ba880347e43bf91be87fb14dc00e43b5876a185a1fcc82f078d0f965838b9904ba2e421ecc7e900290f1e59f8cdb18ba332411487e6876b21241e343b1802a07340e4884915b22a3c570825d15ad064e1d48609002a4e8421981c3039a072430b861b074e15cc14087b1069604449408192874f00549d08393074e04e44f843a7802a4e8431243939676) (ReplayFast.packedGroup 6 0x1e2415986a31ad60dca15bc09d149e2214936872f002a0ba44138423084a10b412f428d802a207a113c72f002a130a102c015096500463ac8015078209d400881290e6e158c24790b514be42a415b803d121e3d44980804b051902ce07283a5038e0f7c186841f0f420274223845f002a00cc39783f307b6138c228841b288e043c16b8889111e147446a8977068620540f086fd014a1e1c15f878b016603cc52e820504ea1cdc36d8a690711081600a852d135a089c10287fc89d3177c89344e792ba00348bf44e5a5ba1d0a216c5cb0a5a10b226bd0eb0ef243ba266cccf105e334a265cf9723aa08948ed44c38a2a108a07ec1dd0b0d02fe07e80bf0f1501b6374940300d912de31e9442887b10f435044b3904e12ca25ac1c707bd12c614e8f2485c7015c17144af8b9a4f521e0c5b90ba628541e0423f9b3a08fa024c23d00920b4450444ad804e092403a44ab981e20fc5f140d781ae110a150c2a11e51129e2538d1a86bb0d745ed44a98dba1a2c34684a2894f20fc66744a3810e161c250c087039a029a24fc07f2781127641f8d26892b20ec01744939066344a243c19d090d12460228074891706749719250890f42e40ae9118890b1b441ea43dda15e1fb485a435f9e9a07c47a340a997c62e546678add06be105c054431790662a62170c83316cd0b5e09c863d0b660b5c08783bf062e0b841ee887d0fb253c2086c3c3021911962328fc48907440c88782151ebd119610a921e88b3246422c837088bb212438c44598f32037a107c687041d045608a8ac686c70f241b14449a4023ea410a91f48817103420584a486130c242524443a46e4854a9d9112886b408c92884e1246909667db885b1f89056621a8655039a188430f844d0bde17c497184770d3a388ca3580dd07920af412c81592641096612f8258887700bc4138cd288734bb489986e907ce09a496a44358fd6113450c442da53a0e3c73044258b3a09f447643df802a1254413856687a31cdc00881290b72427a1e0c737002204a485d417182e2352470943bd8f1e53a21ddc5cd13090c6e39e84d6860704a4181431986320c6c2b4856522010eb62ef951c87430a9c228439789c61e7c1ed436b8f36037a1a8c8e7041619041be8d2081f701448a087e306a23da4028914102de44ec0b5907301f6450c3f9839681f70d447b48051228205bc89d8165219203ec4e0914881f701443f79140811338cc15a403781f600dc43b801d0112503c1b593fe86a30d4402884c917150e5e453914886a301448a08351227a073c00043838d660e0a1c8c64124d50d46000805122820d4470e81990986450a095c20b0eb501461c8914300021de41cb80010722450c095903b00a20ef2095c397077a0e448a183bb02563af411880cf075a35d48f58f69072e00040258395872a0aba095c3a1025644a41dd8f69075a00041cb83912286008c25c913d0d4a012c4ea8075228e218c06782ef08564c04330838b056a54648a5412b87763da400083970722450c353804902563fb4011807510ce4dcc25c8911129644f414382c913aa13843408941228e45148a4914b02fb1bc40be412b872e04ac1dec4b9227904ae1dd83911ed201248a186a7072e04ac2e78ab3228a19fc164934912890eee2638396875b44ec1c887f922850e860778fec82570e5c2638f69025644ec0b18169219241cc2ab8039038e0392095c397098e3da425c913d00960e448a186a50742158c2e582b5120a4f0c43583ad07760ef413b82ef085619841c583c921920574839803f025637121decf6900960e5c1c880cf22523af422192b706d20f4400a84b30f3a45241ab9073004a01d21ddc0012076014407a876f156645121d6c397098e3da425c913d00960e448a186a50ac60ad448089110002453415b43a18722450c2e985550fda45221cbc39122860e5c7b4819d00010e5e1c89143000207c489e937d10d245243ed914a87230e447b4839701c21724003439787223da426585d706a238744de4391872200021cac90112220ada1c8c391227a131410a4391a77a43241c88e1d06a2130a1c8cf6902ba4eac839437b927e09ca1b5c387281d0d764198bfa85b73f2c921821524510b3616d835d05aa0b34871435da0620b3c81b42dba1b243c416d9032867b099413380dc864f3cc48218f2083fb1e747124117896613941dd811683df057c79141c18fd6070420f87591d4e117c0e68ec1038e0eb40d181ef03fa0254077878b0f0e1ad437483250b8a13143ac81a3078a1d2c3ac81a303c61cac442926d04fa0e241938e410dfe156405589630b510c9e46d87c10fa6372441581310b760dec29f4325854e0fca054c0a900e635a2190c5cd0d210c3e29e81cd061e2cd210bc3c9042e04f2187c83316a90bfe391835c85db155406e42eb8836106425242e78a3a0fcc13e83bc821b102c08642e39c660aba108c211115a240c157417d8d7a05f2142c64305090b0621282c080eb127403a42c9893a1b4a15bc49d0a3d0ad624e848a855f12744ac428d893a121a143c49d0875055e25b815684bf171c0ab407180e2055a112c4ad02ad088e2548156842b128c0ab41f18942055a0e7c49f02ad070e2428156836b12c40ab419d895e055a0ccc4ab02ad05fe0bf8872832f10a431740b98d6602e20a8c3cd056d051e323873e827b)) (q (ReplayFast.packedGroup 6 0x2f406887ff03fe05e408c8321064a0bb42a3881d10320fb434a8314864b04640bc806509f2363424d855102362062191c84907710c861ba80f4836f11340db431b8a62175218ac5850e610c3616780cc85ff0cec3d242fb9d7a26cc6ce8f7a85cf0f4c2af83ce85bf0cfc15f835c85bb03c412642d78d6a083216ac001215a0cdc8fb42cd837a029a162c1af0416166215cc63916790ade34992a484f306bc0ff81c90ead03f613c801904f5004607e801085674a8c00842ad895e0042153c351002104ae0958010851b0c84008428b87220042142c28500210a261dd801084ff0bfc008427587f2004212dc8610021093628680108417082c00842478512004211bd327002108d63e3801083e707cc008414b829600420d8c1b1002108ce2108010844f2644008420d92fa0042103ce2b00210816541801083ff239c00841e3930600420e6ca050021032e06580108397262c00841c98ba200420e3c985002107164b680108383254400841bfa74200420dcd33d002106be320801083471724008418f8b9e00420c0c5cd002105fe321801082f3187c00841758c8a00420a8c1bf0021050e0e280108283195c00841238caa0042090c6210021046e16c80bd17f104663298010822f1ffc06240e58d72021a068c1cd002103160a193ec817f07c41118fc08167072400840aba7aa0042052c1cb0021021e37584a90dc500460088086813b1a1c8ba408b813a03ec0458f86813b08cc1298246811708d41268f7c80670fa417c81ff073d00568c482151ef9004607284b50eb200440d180330ea2078c00a82c50e5e0c94072808b026e107420d80ab013a0ea41e683a1041a029419187ab1c821f0422588dd11c2238c44388b31132220c3958e73012a041c1b281e1016610f40378552816705e43fb825a814b1d341b983890f161b6c14580731c2d0276008875903460394045841b0156005405280330e9a1d24162872f064a04dc20e81c108be0dcc1f887ab0236048c6cd815106c2007415c83a1020e04641e280731c3100563ac801103460394045841d0e5e0c941628033002a1cf420c809d07420f340e3845f07be0fc41fa83f7015606e41c480b3018a2a9c38281170f1502ce28783890fa63902055c2c50e5e0c9409b82a7144e149a04ec7590022068c39e80e501161074162803304620f1404e8ea703c64e1410682fb230d027605987590022068c39e80e5058a1cbc19280330e72071c1ef861d017e1bf4382878b018a027404a9537110a49b446092f7040e02ac0a081e2817f1d6400881a301ca071c1ef861d08320b143978325026e00cc0058e49102a027c4b78975018a49b442f939925ee3b7431981490a4d027605f80b304621d6400881a30e7a0394045841d00661e0404e834901a1027671e809d23cd034635a80e5038e0f7c22d873d058a1cbc192813726de53140688e4902421c140aa80c51b460ca425d84c50b31034639e8d7d140e101437c80d082433f8c7f2829b1c9102fe1188954816708c43ac801103461cf4072808b083a00cc407800b016600141a2812108b6101437c80bf01e904863738d790f1502ce07284b50f320044072808b078a0b1439783250eb2068c09b841d01660c541b28107024102ce00882310eb2068c20c872f064a16c40c082c500661ce44008bc703c6081c13f8488813b08c43ac801103460bec059408b8022022a019c7590022068c39787870f121bf40728325058a02741d08033022f04dc0e383df0836187408b81071ce6223c4bb8815076e04863f78e88822f187420d841d079a117c1f88c2106c209bc3cc8e49102a02544b780f524da030c21e409d80221d640d18231013a02ce5e381e2813b004407281c707be027422d87590346022c20e83c504620b143978325026e16c43c48787058e3f4c05980c3059a36840aa40b3841a187420d81370dfa002c00a843d1126225c44a888712e2231446f8e73102a0ab41bb81070f320c6c18a89c706c9027600880e50eb2068c045841d078a08c4162872f064a04dc3c386fd0f12117c75381c707e2078c7e983df041a106c30e90db233a461c16a843d209a224c532897129ba0d82045c2c50e5e0c940728033851a071c04583de8023027407280b3038e0f7c14680330e5e511c442926d0022209c17340118166005407280330656004418d81c707be1cbc2d7828d02fe0314a23888f12ee222446a8885021e18742088647044e045c1cb83bf28ce0d0c20a84510dfa0a6c1e587871cd205241e841178c8e49b400a8bcb1056045a062c82707c502ce0728447038e0f7c1468011002a0c6c208872f00660cac2d784230b4e0f6c16b88ed018a02cc2ba40c58c8e0f7c3978015084618fc062888524da20ac0d7811784ea030c43c903f08060522062c17509a6191c00a810f149e063ca22860d012a14a404b84f51496051a059c0c50796045a008c011013b00543f58a18802300540728033083e071c1ef87a1074a0c341468a4f110a49b40088397013a1ce43cf872f002a108c5e584250186368204eca4f110a223439780150f3e0484211401181ca0a34397801500660cac2d780b3083e1e8404e81c707be104c1d2810f061a293c44488d506820f841a18205110a2304223845f002a00cc19580a500220adc0378073049208dc16e82df01861ce407a8e6f0f0e) (q (ReplayFast.packedGroup 6 0x3d3c6b2800901ae3cd4068877d016600a408492c122fe4b8c7ba82bf0aaa068c14c8fd11be20d74252868706763d8c02a80988213002402780531aca3ec47dd81cf08ca035c09193a881af00ec8bf8ee3287d02660e98109013e026442c88a503d9014e02780531f623eec0f88fc880a7014c0ce8215244d014e91f82232429013e004805301ae013c0e384d302fe04844ca85830365013e029804f01af3bec3478752809f05fc06b80530012013c0cc823525c648fc112848b0246160a0ccc00914a6139c0bc923f0c1608942a39250809f4b0406b805309f213dc0cc893f14a6139c91f8239044a49442aa904322f6417492d91b524ba42fc0279275062106662f980d700a6125c055953b0346410c97190bf02ba447a06bc0531f921a3c06b847708f605e4006895d035e068c0a040d78d1e359400481c503e600ec23e8547038d014e06b80531f8a06647dd4053836a068c2c480530402118c3ed8fd0840306d42be8d65001207ca0dacd650d960024100893f1f12359400492c12086294c7ba82391e9e05e42aa854702fe1d1c7e8860b1e760c4427b889d05063f3a06bc19d00e608cc06b893f04424b048218a5302f215542a390b102ba06740da848100123b6c8d680012492110c3a383110d7e416c44e9247127a23f2110c0090441035e0ce81b5090200240d1857d01ae3b6c0f940d7a08611dc33380d6846706740da923684433b6c100c1b30a8e07ca0d9c1c503e600ec23e866b0cce277429c418d86be3d22075c4c70319028e38f891d08521f22038c25f244a07649d590ab2436028c7da807100e605740b4910d08922e6c8d3921b014604647678ecd23a2080482c81b3046645fca1f80c5034615542a393fb00a605544d7901b044203ac35a923084673b3c7668df1034616040f992e28403030c100803b01e908060618ecf1d9a45fca1f854727f603d2051c119275642ac3478ecf1d9a4df401a894723a248cc07884dd040203143bf90592036014c042829d0052203c05141d983b2097c119922503e248f2119c0bf26fa076411981f10fda493a119c0bf03b24df43f69232817f076405f8fb5033a486a0ecd22b03b23f3410a924483b307647828f0304be495c01a8a7f023203120ecc25f24ae491402991e30eee048c079878b205213849d484328393088c0f88f4880cb0ca456640038392000c0788065039611841034065800605fc01a806508f1063601a818c8393000c01a81ff031b388c07982268007000c07a8349015503560c6802e81a70344064c08d19b602d6413802e811b20fc4cc400384be000a032c1790281000e00180dd00871a3c0e3833f08ed000e0018f951aba356c7db80ef0a0201947e3876b008624fc4e78f8501aa0b3c05a92c1259e4b2c026c53103e5010e0d780ef00063e547db85011f8e1dac13c81c91aba356c21982a704b1000e021808d01de000c03280970efa0674064804d0006023428081af03fe072440140c980ca025c13c80650a0254844e78df102a6199c3c28eeb02fe11f423d853106f9023600180650efa010c0ce808d019254844e78df102a6199c775847d037214c419240c981de019404b858f09f20324347875303e608d497140c989f203bc03280970a02132c9298eeb0ed61d1c0f98235258e10d4219408d808603bc0018065012e01340ff8233090e071c971404d80ca273c24d84870cce05fc069404380e601c4077800300ca025c2808ed323a6407491c80432352088491b8695009a053c01f847d03720762026d2371da603bc03280970efa0134153817900ca1df4192853102a5013691b8ed312264fb40468df080873b4c49f84f9046a08cc0a790ad023e05a48fb400381ba0a2c10a804300060d148d4400381de0a2c10a804d08e2000406e91d3048e010c80e802300961a3c059877d0d661bb491e80c900c2073485682c51be205548bf836909ba084c454886d257e000c08781e6839b00e40e6934e8193120c0a780c927c61a1c91d404d81de4b040e2828b042a03748e98247008645648d48041009603bc8e9804d24721da4783944d0522115c984826d23ed091e7688249047a00048d480631421010e145821501de037402580430d1e0cfc12340438eb2407401191d304f21e0491c807304c611c478391a905aa099c6ba8b9b247a0c6402142d58002474c8fb84570626232495f944f03ce48ec9f182d484c71e0491c875923a64b0402087232612098c13691a906ea47da145c0dd01de48448e5901505be119414580730f0248843ac835105220a648ad895504c609b48d191ef00e20dd622b944c86a31d6475c868f06c2468c03186bb1422456c374826723de115c18988c9257e513c4f4922327c6428a145d21101de40548e580dd00e60a2c8ad829906a10d863b58f0686a30cac04392210d761dac78391a28517484416f84651d763ae406e877d25824b3c275828b0dd609b48f7879102d201849a790a2809b276402642df81de405490884e10dfa03440e292c105bd0d260bc81210cc50d1635d8086868320cc41f8d1e867f05e4055433797ba20dc600432b8d6a021a05acf311ee202d47e142b98c6e0ae2194c13b026e2a4a190c5df08f5020e0ff85a50166034424d93db12ba072c08d80830866185c30d80a7123a0c84140837900de0ba2192c0651b1a1d1a18ac1790156) (ReplayFast.packedGroup 6 0x1ac9bd86c703d2006455684d3024212e4028858303c901460fb8b8900a2095c4f641e983d2071a00cc019019f081c067820c852b42cc0ae911485174efc3bf877b1f710a0e26b877f0ef6444213cc1bd05660ef20f2c93f040e0bbc1064115822a1e7c0f242758c360ba2131cdad0e3e0fb43c382750f1503fe07f932e84c353d40f941938a6614bc2ea41778a6a0c6a0b3c1af17123af493592ce820b175400140c78d6a0cfc02984a9075e04640c78179128e45fc1d68547001a025c17880f4812700bc413826080e7077c087817280671ad422680bd2606098c0c981bd253e0fa41f383eb07da09e41418073018e05dc13a86f70086082c9d686e10066055428c809280e70a0c05e9303089a098c35a81fb00e602aa049c167020a024a141c44d055a07fc9714279817a4c0c2268263253e0fb435a81fb03820f54370800304ea4b8a131c0bd26061ad404383d9056600a2130c3c715c108de22e8b3a81b7036c11b409381e603c4049425f9566063c9fb425981a209463c582b3014d091e0c080291be20ac4a89424586fa11fa11cc4450812352a11ac1e319a508ce33a817722ca0fa433d41b3848a06ca117d43f033b0b6c0ce822303e23efa0cecfb3033a4862112c83f05c108860f592c3059108063e986bd0f9e1e541ce41fb86d60aca0f6c52f0f1e096a0d9c56d1ed9051e09081b306fa4fb40a3800f001a1a220e9c215048905861998f9304a2475202ac05502c104de2f48ca3026e2d620e7d3030379066626c801e82c306647ad405580aa44140ce9100821304243bc877302c10426057810883933e7c6958fb6836f046c37241b58f161e2453685df0d820ebc1be873483333d840f88f5c831b06340cc90a5042a42ba0ccc18d03920674850414789d63482080c101038a20240a387fe824f201c15e411780a6175203ec7ed1f71019618f893f28d2395202ac21504464442029c18f0232015406880650aaa155c23a805300fa1bac0f486b50f0e501c08b407d80fa015402984750aae155403280d10232063c3c594d5022f27ac4aa80c507de121203ec0d100aa01f4029406581a2015408c80bb00ca15542ab895527ce014c0a484850ffe0fb4771406580aa03bc08c87be809b07ec0c3804c80ab063c03284e900a902b609c80c880ab01940688119031e05e42aa85470aae4b0402a83ad0bbe0f541e9848501ea247432883ed07de182c27d92730f0d026602f81b480fb0f54036c91d014d019625080d1123a0f5402ac0b301a2063c96085570aaa16948c78b7f00aa1bac200861708660a0430d810f23fe0ba40ce909a80ab03440c785570aaa463c5bf877d03460c840068df1006a3a9402a84e70331014e08c85570aaa0344029806516fe02b44bc80bb0e460b02029c053031e1ffc23a8547022e4ff40368b7f00c9014e2ab8555031e0fec1f6800b0e8a1bf48b48b7f00a638846e9865f1d5501962aa80d10166046403281cf0802185c04c807d0fda3aaa03ec18f00ca073c068811908021ffc23a85470aaa045c9fe81bd00da45a403e8295095501b62ab855500d9026623a85570a8e15540c7909b1d423a7c08b93fd021e0a04036c0ad12f20b02032c473031e1ba49f382d680ab155c2aa81a3031e4b043be80b3075a177c19080211be200d418281f1042a3e8c7ac8f451f4e3dac795806d036e01542b886870676019404c8126839f04640a4c78b0f121bf40058148836f1a3c9f394030891017602e82610d7610e20dac0a103334f6c3c4416d841a4b8a0b0c77f23bd04268eb877b247d02be3ba80ae81af017c53d93da815f1db48ea40538eb21bac029407380521752029c3d516fe02bc3b8877723f100a60148181031e169402980d10efa02cc03982810b3e185c1bf83790c32104c2b98a4f1ad2011c1c98889110e235447a814528b21e8c1a18249004d01ce3ba818f016604a4068877306464232013c0270d36227c2564053898a1e2a014c18f005202cc0944029898e0604068877d0052014c039402981a200a405340738052131c0c780b3299213941ea8b7f1b820c0a029cdf10bd653241ea402980a602f40e0844d0302063c2d280b3036e4a7c0de94c907d61e6401483cf126a01cc84883b91092167a039c0b300e60ee42cf830b061101ce05990b120fe1dfc140837f0c2e0cd46028cd705320bf47ef8c3b01de140a014c053299206f40c781b70efa02f426381810bd637c4a41827b097e00a484e90b107624242029c0bd03821134263818f07aa2dfc05981b72a1a42746e0822e809f49248f3922d24ba16b482f40298012131402780291f8a3e647dd80090efe05840b68f631f4a2e6c7c486b300ae0e52027c029001213140b5815d02d2012c01280092406446c8ee877d173646cc359823d00ea218c49e9301256e0ad41b4936c80533ec4014816b243d00a6262800980a60024971943f00760712004c1790052013c029800900864eac2aa85470346035c76190a7037a1df408c80d10c1605a48f8807302ba441c6f88155282a45fc83884d5014e1ed415e40d780a6010c0d185470aaa4eac0bc80290012085476d924923ae1df408c80d701ea407c08480012752052a084d0b104920574a27911302d222744ef815523f624f41b48a2d256e46b2014c04f1f623eec0e7846502323e6402780531f623eec0e784652756)))) (q (q (ReplayFast.packedGroup 6 0x321c1df8c5d063e0f145cc83a919b6024403288b5185a249c44d877d04fa2cfa032c091124e226c4918971122e221c1e183b7190e0efc62e831f078a2e643fd87f10fca1fe41d480690ce219d409280a719ce03143d58e410cda27d41cc839b15c200745f3813d0c3a20540ca80650042473a062c3c319b60f145cc83bf18ba0edc64383a919a604140ad86e1027a01fc10b81691ede3f32034c77d167e336c03480a70566037c40b891d0d26334c1b88ae103061494098831f25e609f477680c3185a10c40bf8a630cde036495782d880d31df459f8cdb063e01a4669852506e22b8421380c503f64bcc13e80c31bb230b2062ccd319ce17dc08e406999b6247467380b315c209f43a081ab0c3a30b421880c300d20a5a048c3c319b60edc64383bf18ba0f145cc87fb0fe21f943fc83a9018a029c6728807089a0acc06f88170f52247466980db030a05d460f80cd270e02444b28673043e0c0206dc45d085e12da066c44f043a08b2062ccdb019a036c09c80c481b7336c5cc820300421b8489291230f1e4eb41d9869f05c64382066ccdb0262080c01081e319a6510c31e80c58efa2cfa05cc63106e102160bc860b0d2a0df43798a7f0109013e06281190baa05e43ff85470016182c02780090d2a0aa43798085862a1cb2027c0c500160464059811704621ffc2ea85570aaa151c01a80f101e60b0c02781090c2e1fb482e9027217e477c9138085021e0a0408580b9236903162ea85550dfa0b3205cc265065d024e11b845d0c4901f658f813918a901ce3668a8e801b4b0413b827b0f12177c190932d0ea20034120838d20e1008600181a7002a0464039807d13ee024c0f88d5700420002049c9f71abe00847b9407d80e6120400a81a7020a000c176819d00a6078413d827700fa07c4049838d0fb23f32049c0030f121e2c215825f01e901f62408015034e0414176819d00fa01ce2408015034e04140018557031a014c08c821504463b5c76a802104f609dc0ae80550efa411a010c00325820104062878a802b0414001805309521b5c1d781a70462046424085470aaa155c06d82a90efa4f5c9608df10172008407d8d99042a07947ab8f9b1e86099c09d8311002a49d495b40218172070c08280030232151c02984a90dae0ebc06d82a9034e097c9eb80210efa37c496087810aae1554118875900e63a94000826701260a5404d819f1e0e17f44548299257e0c7432d81ea8137437c0ae908481271d647de8fbf1f060c34797407381720414001805301b605e408c854709521b5c1d786fd0016182c37987b50f1a0aa40d3825f054a133c9eb8021001a1df46f892c1016603443c085570aaa14ec2d2821501364114133836302be01cc40681bf0126115c7958fa71e8a0a6417f4093812631443908abd27a22f22049c09302722a3c59983bf04e9024e7ac83391ec901ce049845700e63d1204dc2310a761d64139809b06d20f3c173891d0e69026e10a81c3019a4adc45488ab257e244421f809b064e3c941888f3881374afc0ea81351e7e3ddc7a980f91142026c42a41358532513c4508fd4819b3c9c6a38d431f163d547a08f8d1ece04d42b7856b06760c440668299113a0b4c16587a503ae204c408893081730414001805301b605e408c854709521b5c1d786fd0016182c37987b50552069c12f93d700421df46f892c101a21e042ab82310b4a120406981bf04661f4c1b481e9071a02e40f78015041a08540fb8f66841b00040fbc29903a5005600a918a83df0e0c95b40b9817240248028a431e5102e605c8215052a12347ff40b99e4e3cdc16780b883d33a9410a81d303ca057c14c832703de3caa0afcf3f1ed6057c7a941e59f1e0aac7ab41d393f62f7a06dc10501b6031c3c340db820a000c02984a90dae0ebc08c848103a63b8c27680db00a1074e9928104836700241a6821503660a6c15041b3896203ea0d3c0f10006046424087bf09d105c6419845301aa0f0c5ad840d02ce05c40c7830f1dba24dc4448459164905c60df8b1702ce04141318b5113520a9458e416781a20f6406ac22501a9058618b8a8e821b2be40868a98828f0ff41be41019f823edc2b28faa81ff0dfc30b8d712ac204441b340ed82c20002067c41b19c502c608b8002803b0bac207802e8033132407080530005003e26981210462071c029800f0312061c13586fd275200ec00e849901b5003e11881c700a60064269800f041a02c42ea80cf1686093c96786fb0366074c0f88f731b3a059a067c00f0183081c09081a68163003c0e382310162030406884c504a20f52060c1c7001e02c411880c122d225544e386090e46116c05340c18032071c118800f041a2d0c263817103e611ac234817f24d20484156820709a613746cf8ebd03661dfc143890f2602033c3a68389018214dc17d89df0c0e08fa067c0191d7a36746cf877f0a4608c40e380530b4a134c3be80d101660a1406d861706fe03fc00e81110a0a040c1c9906281630834103823100a600640588b43049e090a058c01902424ea407684c50485003e0e3823100a60064269812101a202c400780cf01e603bc0b8948709720412067c4b9044d02c6118805309320064269817f024202c49d4824f097205c40a38689020100660bf81210462033c035805100320502028c1870162025a00cc231019e) (q (ReplayFast.packedGroup 6 0xcac0b680d1000615542a38119010e1ffc02d82cc80bf06cc17b405b8552046a01ac09b1f0500ce0ff80030232048c3c386fd00164b8c275871f03b61b5c0624019819a2ef441980a8800f027c00e8007089a28ec00c80b10dd219c435a822a8033020c04f807b054600741348271000e02f4041809903fe00cc13181cf0069001e00e80830eb2027c04c85a5002201bc02d87870d6a03cc09180a3003208c403b827104de12a41348097075e035c070894703fe137406981a7000e01648ca91b900f247c200cc0190039016e041801d0f0200d40788da10132048c07880f3010600743c080350dfa002c34586cb013e1694008806f04de1b5c1d7850909024ef42c181cb09b649cc1ac85c328ea041c0bd88811212055a01ac01d0106027c04c8011022e02840d380f1046209c413491f320a246548dc80f30d5a4e2c806401d81324df4041878b0f12027c04c801d006a017c9ed81ff049d00d602d80830f16027c04c824f14fe098c01a405b8106027c04c809300b6069c765401d813e026400e809301961df4a0a87d903b1032e04c809f0126020c008805b034e3a4200ec0830f16026400e8053049d0076041878b013e007438f8a7e803b007404180cb006b020c3c586fd0016034404f81ff034e00d46ff80ad815a028a065c78b049e026200ec0830f161bf40058789013e026400e8807089a035a00ec09910d2020c04f878900ee02cc9ed857d03fe1afc3c580d10b4a004403780cb1b0e0dcc00e80d91ad2035206cc173043600ba06ac0d1068210ea065ca57022a077c6b6834081070264041823100a6036a041c09f01060cac07293ea8107034406580770106034406a80990b4a004403780b3019e02f406c834a81b703ac04c40cf8b4a1c5425380cf1ad1036606c840b1ad2185206ccadd1c862f8a067c40d019d0356068809f0196036406a4083813e02640ff808281b301dc03d8011263a0cac15d91bb0ed247f206ac099014e02f403b809f0022100406a81050107020c02740d581321df422e85a5002201bc0ff80b301aa0f24417884915c2321c5f3829319a50356417884918ba2b845f38cd3082235a2065c0cb01a2033641788491731032e04c8053016616940378ba901a22a840088843172a02f42058d68818b003c15e40b982e20582052c6830441028e068877d01a9027e2638099800612f416e407f8d661abc8d7407180fe084a02dc09300b6069403880348127016c2c581050132020e07880828123037434780410372000c136866922d225541aa8561131229ba03fc13b056901c60ff80ea806b000c01a81050a8e034408c804f05861e2a034c55508c501960c9838880b3362c0d540338062000c131891d037e04640bc87a70a9251cc3da80330e1a24ea018c07f0dc200c409e849f29921a5c3c481f90dfa002c002814b08d613cc6da8e1f0df2046402c9431028d017626f93988087027c0c8403181fa0372008c01101a20172008c065008600441e183b7006220bc64140658022010c05387f10fca0ea403283c300620de466b863b123a037c66787a900d20974049406999ae0544066809115b90196021882f00c9010e00887f10fca0f141db83bf008602942608143105e01a403887eb159101c6417807116ea2e1c587891d0c7a04e405c8bac80e320ec41794cf0fd631ea034c7eb18e1010e0218caf0502328c4fe88270c7632b40a1891d0bd202e464e4043905e20ec6528c4d171e32c410c8143123a30945978441193d00862f6837080231fe43f88011008600840e080cb02fa50f43c44021889a0ea403483c3077e008403880ab031e028c3c791e90f11028e4a680df02520ee48604021889a02ac01087d3037e175448e8c51179215544a681bd03a22af4aa9809f04be4062034c71f13561e3c8f4943d0f0500463fc87e50ff6010c06887f100d20044018406985ca296438581fb0dae01a2048c1310171010e06883c3016a00c2008c3bf07860ea4008870b13562fc46d68b7f18aa2af41f483e707d60be431d839f0262087c05c8c530f5a04bc3a49434802301a403880430baa045c36b82330aaa0042038c6e10daa07ec5bf4069a4ae498c2aa85d5098e3f340b48519218501760188827105e0edc1e1805d14b23214641844d051a028c159405d806220bc1df83a900ba0244140405d8062209c1df83c3075207fc02e8c5318b60a3403480710e3e3482038c44d28a24a7c55e840705f23b74098814d110a04cc58f406983fe1f2c3e681dd04f101760188827078601a43e6805c80d30c7c0ff83c5075201a406282bc80d300c441383c30ff61f943fc80db0dae01760fd802e80630efc1db83c3078a1fec3f887f90752321c62e8b9900ca0244034803103fe0174038818101b24952038c1ff035e05640a0858901b201c40ce40d9856e1e2a038c1f5054501760ff81af0dc239d40ac81410b12163402e826f04d2273202ed41b045d00c61d487f90fca0f0c1db8c87077e31741e28b9900ca1fec048806903fe06bc18f87f101b2036c37084a902b20ebc0a080f900624eac97192cf2976062c038851b17ce0fb417981b2806301741378439074600c405992f881f30c7c1d493bd05f2062a06dd2571e063c14091818103b229ec3c440d98dae233c93140c5851a065a048c0a700d32474226831f055a065a032c3c3076e) (ReplayFast.packedGroup 6 0x445a011c77d000605549b081ff051229ba005c003098a002a00cc04b0032000a00ac9f31af1002e00e83a9000a008c3be806f0006063c0c085a50166034408c80ff050602bc0848df100161a5455980f5014e277c40380148047000c0c08005001a1d643c585df0efa008c6f8804123324442011c06f0006063c55980f5018604643be86fd001603440c085a5003a001493d847f0192028c007863d03560af444a92990046380c88882450a461f842bb4023800606040aa838107160e1c1e4824712a50076002806f003a08c411d8023229e019c3be80b3039a009474991bb074e095c0208a0f23f1009612981692119008e875825321ed0076008800500de000c87b80d1003a02cc011818f08de03748fb86e102d6425c03687b8804743dc059877d01a2000c012802723ee1314200803101fd007600290f70006008c01a802723ee131400e91f8806b000c00290f701a2063c23791f702d6425c05987b9123a0af2011d1bb00de00340018023031e119c23680dd18d206dc55891fd23f6465c377875f0bf9008e00290f701a2000c011802723ee1314200402782d6425c0598038804b000c0c080b323ee00e40b590968047000c1b68ba9030216fc8fb401d800601bc006875913c200044aa827f036100160378003026200140b180b71d4a3a4c74b91bb0302063c05980d102320074262803f23f21004a7a825706da177c122878a803b04c40378005016e007400184c5029609ea00ec003026201bc00280b7031e3a940b180b31d2e3a4c2358260800b0014098806f00061cec6cc8181031e02cc0cd812906ae0744009401985a24ada009c0d101590016009824900020104001801d031e004c1248001047a095c118813102ba02cc06883d3003201bc2f28035215e28341ad930900c600141c289f2803b004c1248001026201bc0134013826201bc009953d0046009400e802781ba19a40a7401d8006063c05980191fba2acc262802906aa0f7200cc3530251004e001800d009601d44319301004e01bc0b28019002648f406e91a9071a099c06883d28027000c006804b00ea218c00c815d2602009c43292bf031e02cc00e801302510076842801d216d009e2b886af05690076001818127910066980893d0d6601c2009c003065a0d5c1a9800111de07ac34384c52485003600191c9000e3eac00680ef20ae011400c90a1002644040b1816523da48440c780f7065a0d5c1a99219000254f4124809d0959004e00c90a1000e3eac00680ef20ae01140598eb723923ad40018877274e063c23380dd242205bc8f6811f006e0d4c8d08013000254f46cf8049017a009c90b812d2429006600680ef20ae1df40038fab2392000c0b5816902ba009490891ed22020604a0a81550716486c8d086b1047a14ac9958490801b001c07a800d002247b4001818f1f56404c01180b32392131490982570032011c0ae80752142219409492bf065a0d4c4778000803347240068003098a484c3bd80110232063c0c085a501a202cc3be8eb71d6a440407f89df1be2177c3c5801582060912006c0b30efa001c7d5921102de05940b591ed2202428403092b1071e0732004c35501bd001600380f480070024002800300d203443ff801505990026004801d000a000c03480090eae29b40068052802b0014004801900061bf4690800b0a8e0212002c019000a00540048003016603440038043009e068c967804d055204240e2803b27fa292411783fb07da0a7c0de836501cd013600181a3259e00240038011032619e40bb857f00aa4cbc05f818d02ba0a2c067859f017a0acc3f0825f1e663e5c7b9829917fe044425240438006001400480190f12177c3c580650551001600480190c06201c20180051b12003c06880a7024e001c0da8276803304640014015800600642a382a90aaa00542514019802a002400185d5259e15f415485c101660344075800f003209dc035803380a207ca00ac009000600542ea857d05521e2a00ac1490013016c01980d10d1e000c02986d7075e08c40d180150aaa151c08c81792756002437e878104be0aa400580070efa02cc273917f2582182c6f884cf09b201e4133804d0e6a037c1e7836900b2010c09c81d300be057417a8f9080bf3f6c83b82992115010e05c8b1f151e2c44599810f008501667ad910b221241a486e90cd21d20cec167820e809b004400380f50186169414880bd0146032409c80592212440486e836121d1002602d80330d1e000c02986d7075e151c08c81790012013402f80f507fe0afc30592c109f6501a02fc0bb2a3901364a3826f12cd002602d803301a2013400181a3002a014c0038787001201dc077850100be09b4008900d053a46e203cc00700220c1203bc05b0066000c3c38007001215540de80d1009a000c019805300b6068c06381190d1e1b5c1d7800701ea151c9fe83f507f603442aa87bf071203a449f87970402028c064826d027237e414d8df2809b00cc02d800303461e1c06384750d1e01dc1048739023215540de800700a61b5c1d7804d0f7e0e241bd8003016612940d185a507520f3c83887c101a6028c09c823903422f4a03bc05b0066000c3c380c70aaa0464003868f00a61b5c1d785472756013407a93fd07f60fb41b2826d0e8900cea5d92e3038a000c068805b0baa1e04019405b868e))) (q (ReplayFast.packedGroup 6 0x20cc00280bd001a54ac313889318023bd4680400d802a000c002828d017a0004419840d0022003c21b800901a2340c24981d3149a49f44d48ca5176633e461e4005800220cc003800f1a3e189c002808c800f20fc000c0050006078c00380d1002600bc0008cdb001e00246608017017a2f7c499888524da2f2c06180f5089a00342148e3a801b005c00480d1002600bc0008ccb017a336c0078cc117be24cc442926d0efa4e64444891914ce01f2000c011002e003c00480d1027216cc00680011992334c30d891d09a23172000c5b3001e04e400a87590006352c3e181ad112a08e494c8a1709021aac02583950001004e41380170836000c40680130022034406489cb0469005e00780b3000600540688ae1088a1df40088827005e0a3456c80731a9609742d987c30bce225456b82391046041c42e818f0e72148c12d824b0f11005606880b3076a005c0688005003627440bf80150022005c00780d10272007400c89cb088a334a00cc01d0012003c09c801b02fe005400b80d117da224c4438edd197e24cc5ee80bd003200ba00ec01b02fe005400b800f01a2106c20b802f017a003419b401b800a05fc00a8011002e003c068877d199e04441c98cd70c7a272c2d583d71cb5001600380030302123c002812a8033034432e40179092003c21b80090866186c4198019002e0a04aa18d288033000c156844d0941005e0088833081a003c0688d290272272c0368d1c802b0814001400f802a005c007877d0006059c0c08170802b0054068877d0571005600b8015028a005c007877d00060a340b84017801e1df4005830f01a2000c0b38b3f0302209c59b802f126e02f458f8b1101be105c3cc8020802b1df4068845c801f02cc068877d02c10026068877d002a003c004800b1669002600a801701a21df40078b37003200240fe802e801f005c00c801501a2000c0078cdb001a119c669400f802a034405a800980060a24004400d8c7a04e42d981110c320dbc1eb80212ac21f7c0dd400981a21df4007800d017a006400a801b003a0f940048b3516222cfc20b863b0f8606ea004c0090e3e003400a80d1099a00243898019002a034400181110c3224dc12e899d06de31746438229024a0f24147401d801a02f400c801501a21df459b8bdf1996017466d401b80121c7c00a80d10efa10bc1c94019802a0344059877d151e003456b801715b2097457040178512000a00ac0170166002438f801502e5005e00a88490166034430b401590920054004871f001a000c14480d1028a0dfc770888524da54ac4f840158242000c1568011081a034406480131396119c1a0400d88ce000a005c1e30005002600481c7000606040c780290566002c0068849081a03440a2837f1dba2214936952b0939003600581c7000600a4159818f03020024068802f0836003466781a919ad00360e3800300520acc06884948017000c0688009038e00a415980b30c2e125400481c70166000c01482b3027d00263c5800309760302002c0dd0d1e1df40048df10009002616280dd0d1e1df4004800b089a05e40dc926526c203441c7839b011609cc15e400b801209340058591035e018406e868f00061b0c1d7877d1b1a182c047897b001a29bc9b087cb0331003634780030d8607b46e7801e8017018406e868f00061df46f88153269e06e45378103287a1582004c20701ba1a3c00186c3075e119c0718061006500160dc80aa80030024003800500023cbc077824c800300240038019000a005400680010cd2053c00380190012002c011400d8056001c04a80f5001200147c9801901a202cc3be800d03c20a6400d82c7003a005c11881e100063e0c13986b300ae0b8c157836911fe0f3c95f832d03cd00761638005000e0344004800d0006193c7c18d9f0d660b8c1b483d30029006e00380f5001200140068003003a00943278f831b3e006a012c009000e0064059877d000a0034001823100363e0c00bc33d00c6411405b80170391007600389d880371acc02b82108033000c004809f01b9005e1cd81cc802b001c00b400b801a0014004811f1f06015c359800306d20e3c0058101011100260068005002a001c7ae801100323e7c001818f030216943be80b301a2006c0048f4906ae037c00940098efa02cc068801b001200740888a1f15b100762498cca80133e7c1e481390ae20c3c7e08111071a2a2c5478d9f107e002454b401b9f2604a47a48987077204e422a830f022635a454640199eba3e7c00181810efa03441e980030fa610bc7e081370fc21b847dc40158006001400a809f002f00447cf401580061314002800d002a0004001818f03021df40598155282a37c4003838b00fe4be47dc8f4901da0a2c13b802d04aa029200ac0030302001400a877d02aa37c41c38381048e0f2400d8258802b000c0c48187007a355a005c387023e1a3c1188d9f22d20104334801712aa002c3028103002a0d3c19880f48017096c007847e800b0074002806f001a002c06e820b0d1e1df40128369004e047c1c3838f070240b46f881b9028200c4a9e8d9f003100c62ff80dd04da006c0484019803246a433e91ae804f0da403790eb221e053c33480012a7a092433e8019222e0e3486f402580de002c06e801d000a003401190eb221e04ac0a78669000254f4124867d0fa6) (q (ReplayFast.packedGroup 1 0x140038011001e000421b8003002a02cc3be8833160a2bd405e828d0b7e129457c895f021a0c1c17e8d3b01022a8c55d821707550016000800f0012) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38283 : (runProg 6 (evenMask 217) (s38283,get4 s38283 0) p38283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h88 h98 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 (R u29 Z3115 29) 45),(R Z6971 u88 88),(R u1 Z3 1)⟩,⟨Z930,Z4427,(R Z7710 u104 104),Z930⟩,⟨(R u93 Z1497 93),(R Z5493 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),(R Z6262 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3436,Z7212,(R Z191 u76 76)⟩,⟨(R u29 Z1057 29),Z4714,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R u49 Z2524 49),(R Z6476 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3645,(R Z7362 u104 104),(R u65 Z446 65)⟩,⟨Z1206,Z5188,Z1206,Z1206⟩,⟨(R u103 Z2022 103),(R Z5801 u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2750,Z6662,Z2750,Z2750⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3885,Z7555,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1389,Z5345,Z1389,Z1389⟩,⟨Z2219,Z6052,Z2219,Z2219⟩,⟨Z2867,Z6809,Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z35,Z3209,(R Z7013 u104 104),Z35⟩,⟨Z972,Z4518,Z7778,Z972⟩,⟨(R u93 Z1529 93),Z5526,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z6358,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3491,(R Z7257 u104 104),(R Z269 u8 8)⟩,⟨Z1114,Z5084,Z1114,Z1114⟩,⟨Z1824,Z5693,Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6512,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z504,Z3716,Z7384,Z504⟩,⟨(R u93 Z1286 93),Z5237,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2056 u8 8),Z5853,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2775,Z6714,Z2775,Z2775⟩⟩,⟨⟨Z722,Z4182,(R Z7597 u104 104),Z722⟩,⟨Z1409,Z5378,Z1409,Z1409⟩,⟨Z2240,Z6092,Z2240,Z2240⟩,⟨(R u60 Z2961 60),Z6832,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R u64 Z3278 64),(R Z7087 u104 104),(R u98 (R u65 Z71 65) 98)⟩,⟨Z997,Z4567,(R Z7804 u104 104),Z997⟩,⟨(R u29 Z1567 29),Z5579,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),(R Z6402 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z298,Z3536,Z7280,Z298⟩,⟨(R Z1145 u88 88),Z5120,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1853,Z5719,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6582,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z531,Z3774,(R Z7505 u88 88),Z531⟩,⟨Z1330,Z5270,Z1330,Z1330⟩,⟨Z2159,Z5976,Z2159,Z2159⟩,⟨(R Z2808 u39 39),Z6751,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4250 u127 127),(R Z7638 u88 88),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u12 Z1430 12),Z5418,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u60 Z2259 60),Z6156,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2999,(R Z6861 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3341,Z7165,(R u65 Z125 65)⟩,⟨Z1018,Z4666,Z7838,Z1018⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5615,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2498 49),Z6440,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3577,Z7326,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1172,(R Z5147 u127 127),Z1172,Z1172⟩,⟨Z1940,(R Z5746 u127 127),Z1940,Z1940⟩,⟨Z2673,(R Z6618 u104 104),Z2673,Z2673⟩⟩,⟨⟨(R u12 Z569 12),Z3854,Z7536,(R u12 Z569 12)⟩,⟨Z1356,(R Z5306 u127 127),Z1356,Z1356⟩,⟨Z2185,Z6008,Z2185,Z2185⟩,⟨(R u64 Z2845 64),Z6773,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z883,Z4331,(R Z7674 u88 88),Z883⟩,⟨(R u29 Z1477 29),Z5459,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2300 45),Z6208,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6914,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u109 (R u93 Z3150 93) 109),(R Z6978 u88 88),(R u1 Z8 1)⟩,⟨Z934,Z4450,Z7718,Z934⟩,⟨(R u29 Z1501 29),Z5499,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z6268,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3454,(R Z7227 u88 88),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),(R Z4731 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),Z5665,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2548 u34 34),(R Z6484 u88 88),(R Z2548 u34 34),(R Z2548 u34 34)⟩⟩,⟨⟨(R u12 Z460 12),Z3656,Z7366,(R u12 Z460 12)⟩,⟨Z1214,Z5198,Z1214,Z1214⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5810 u127 127),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2758,Z6676,Z2758,Z2758⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4130,(R Z7569 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1393,Z5352,Z1393,Z1393⟩,⟨Z2223,Z6060,Z2223,Z2223⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6813,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3266 64),Z7025,(R u1 Z40 1)⟩,⟨Z984,Z4530,Z7784,Z984⟩,⟨(R u93 Z1533 93),Z5538,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),(R Z6370 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3500,Z7262,(R u72 Z275 72)⟩,⟨Z1119,Z5091,Z1119,Z1119⟩,⟨Z1828,Z5700,Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6520,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z508 u76 76),Z3733,(R Z7489 u88 88),(R Z508 u76 76)⟩,⟨(R u93 Z1299 93),Z5249,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2096 45),(R Z5859 u127 127),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2779,(R Z6719 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R Z745 u16 16),Z4190,(R Z7605 u104 104),(R Z745 u16 16)⟩,⟨Z1413,Z5399,Z1413,Z1413⟩,⟨(R u60 Z2245 60),Z6114,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2979,Z6837,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 (R u60 Z3282 60) 64),Z7092,(R u1 Z91 1)⟩,⟨Z1001,(R Z4587 u127 127),(R Z7809 u104 104),Z1001⟩,⟨(R u93 Z1581 93),Z5587,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z6414,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3546,(R Z7308 u88 88),(R Z321 u8 8)⟩,⟨Z1151,(R Z5126 u127 127),Z1151,Z1151⟩,⟨(R u98 Z1860 98),(R Z5724 u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2626,Z6590,Z2626,Z2626⟩⟩,⟨⟨Z555,Z3795,(R Z7509 u88 88),Z555⟩,⟨Z1337,Z5275,Z1337,Z1337⟩,⟨Z2165,Z5980,Z2165,Z2165⟩,⟨(R u103 Z2816 103),(R Z6756 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4270,(R (R Z7652 u88 88) u104 104),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1441,Z5432,Z1441,Z1441⟩,⟨Z2269,Z6182,Z2269,Z2269⟩,⟨Z3018,Z6869,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3357,Z7179,(R u65 Z129 65)⟩,⟨Z1025,Z4675,Z1025,Z1025⟩,⟨(R u98 Z1750 98),Z5632,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2507 113),(R Z6450 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3593,(R Z7334 u88 88),(R u103 Z345 103)⟩,⟨Z1190,(R Z5156 u127 127),Z1190,Z1190⟩,⟨(R Z1949 u34 34),Z5769,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R Z2678 u124 124),Z6631,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u12 Z579 12),Z3861,(R Z7541 u104 104),(R u12 Z579 12)⟩,⟨Z1360,Z5313,Z1360,Z1360⟩,⟨Z2199,Z6016,Z2199,Z2199⟩,⟨(R u64 Z2849 64),(R Z6794 u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z906,Z4354,(R Z7680 u88 88),Z906⟩,⟨(R u93 Z1485 93),Z5464,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z6216,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3061 60),Z6925,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3170 64),Z6987,(R u65 Z22 65)⟩,⟨Z959,(R Z4466 u127 127),(R Z7769 u104 104),Z959⟩,⟨(R u29 Z1505 29),(R Z5505 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z6278,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3460,(R Z7233 u88 88),(R u65 Z239 65)⟩,⟨Z1095,Z5063,Z1095,Z1095⟩,⟨(R u103 Z1797 103),Z5670,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2552 113),Z6500,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3691,(R Z7371 u104 104),(R u12 Z472 12)⟩,⟨(R Z1226 u8 8),Z5211,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2041,Z5839,Z2041,Z2041⟩,⟨Z2764,Z6682,Z2764,Z2764⟩⟩,⟨⟨(R Z693 u16 16),Z4147,(R Z7575 u88 88),(R Z693 u16 16)⟩,⟨Z1400,Z5366,Z1400,Z1400⟩,⟨Z2231,Z6074,Z2231,Z2231⟩,⟨(R u113 Z2927 113),(R Z6820 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 (R u60 Z3270 60) 64),Z7055,(R u65 Z63 65)⟩,⟨Z989,Z4538,Z7792,Z989⟩,⟨Z1553,(R Z5550 u127 127),Z1553,Z1553⟩,⟨(R u109 Z2365 109),Z6378,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u72 Z284 72),Z3510,(R Z7267 u104 104),(R u72 Z284 72)⟩,⟨Z1128,Z5098,Z1128,Z1128⟩,⟨Z1838,(R Z5707 u127 127),Z1838,Z1838⟩,⟨(R u49 Z2590 49),Z6527,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z512,Z3739,Z7494,Z512⟩,⟨Z1310,Z5258,Z1310,Z1310⟩,⟨(R u109 Z2116 109),(R Z5868 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2783,Z6724,Z2783,Z2783⟩⟩,⟨⟨Z750,Z4206,Z7612,Z750⟩,⟨(R u60 Z1417 60),Z5404,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u12 Z2251 12),Z6134,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2991,Z6851,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3318,Z7119,(R u1 Z101 1)⟩,⟨Z1005,Z4603,Z7818,Z1005⟩,⟨(R u93 Z1593 93),Z5599,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2457 u16 16),Z6422,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u72 Z328 72),Z3563,Z7313,(R u72 Z328 72)⟩,⟨Z1156,Z5134,Z1156,Z1156⟩,⟨(R u45 Z1879 45),Z5736,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u60 Z2648 60),(R Z6602 u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z559 u76 76),Z3813,Z7515,(R Z559 u76 76)⟩,⟨Z1345,(R Z5284 u127 127),Z1345,Z1345⟩,⟨Z2174,Z5988,Z2174,Z2174⟩,⟨(R u103 Z2823 103),Z6761,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z830,Z4306,(R Z7658 u88 88),Z830⟩,⟨(R (R Z1463 u76 76) u124 124),Z5438,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R Z2290 u76 76),(R Z6188 u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6875,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3380,Z7202,(R u12 Z150 12)⟩,⟨Z1035,(R Z4690 u127 127),Z1035,Z1035⟩,⟨(R u98 Z1754 98),(R Z5642 u127 127),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2512 113),(R Z6460 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3613,(R Z7339 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1195 u88 88),Z5174,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u98 Z1968 98),Z5777,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2708 113),Z6644,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3874,Z7546,(R (R u12 Z586 12) u16 16)⟩,⟨Z1374,Z5322,Z1374,Z1374⟩,⟨Z2209,Z6024,Z2209,Z2209⟩,⟨Z2853,Z6799,Z2853,Z2853⟩⟩,⟨⟨Z921,(R Z4367 u127 127),Z7700,Z921⟩,⟨(R u93 Z1489 93),Z5469,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6228,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6950,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3205 u128 128),Z7006,(R u65 Z28 65)⟩,⟨Z968,Z4506,(R Z7773 u104 104),Z968⟩,⟨(R u29 Z1509 29),Z5517,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2336 45),Z6350,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z256,Z3465,Z7241,Z256⟩,⟨Z1107,(R Z5072 u127 127),Z1107,Z1107⟩,⟨(R u103 Z1809 103),(R Z5679 u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6506,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z492,Z3710,Z7377,Z492⟩,⟨(R u29 Z1260 29),Z5225,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5846 u127 127),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2771,Z6694,Z2771,Z2771⟩⟩,⟨⟨(R u80 Z708 80),Z4163,Z7581,(R u80 Z708 80)⟩,⟨Z1405,(R Z5372 u127 127),Z1405,Z1405⟩,⟨Z2236,Z6084,Z2236,Z2236⟩,⟨Z2946,(R Z6824 u88 88),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 Z3274 64),Z7082,(R u65 Z67 65)⟩,⟨Z993,Z4547,(R Z7799 u104 104),Z993⟩,⟨(R u29 Z1557 29),(R Z5571 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z6384,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u72 Z288 72),Z3528,Z7272,(R u72 Z288 72)⟩,⟨Z1140,Z5113,Z1140,Z1140⟩,⟨(R u98 Z1846 98),Z5713,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2604 113),Z6574,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z519 12),Z3759,Z7499,(R u12 Z519 12)⟩,⟨Z1322,Z5263,Z1322,Z1322⟩,⟨(R Z2133 u97 97),Z5954,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2787,Z6728,Z2787,Z2787⟩⟩,⟨⟨Z776,Z4231,(R Z7634 u88 88),Z776⟩,⟨(R u12 Z1425 12),(R Z5411 u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2255 12),Z6142,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2995 u124 124),(R Z6857 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3325,Z7143,(R u65 Z115 65)⟩,⟨Z1009,Z4651,Z7825,Z1009⟩,⟨(R Z1627 u16 16),Z5604,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2490 49),Z6430,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3569,(R Z7320 u88 88),(R u72 Z332 72)⟩,⟨Z1165,Z5142,Z1165,Z1165⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5741,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2664,(R Z6610 u104 104),Z2664,Z2664⟩⟩,⟨⟨(R Z563 u76 76),Z3823,(R Z7531 u104 104),(R Z563 u76 76)⟩,⟨Z1350,Z5299,Z1350,Z1350⟩,⟨Z2178,(R Z6000 u104 104),Z2178,Z2178⟩,⟨Z2840,Z6768,Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4319,(R (R Z7663 u88 88) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1469 29),Z5454,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6200,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6906,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3388,(R Z7207 u104 104),(R u72 Z174 72)⟩,⟨(R Z1040 u88 88),Z4702,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5649 u127 127),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2519 113),(R Z6468 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3618,Z7346,(R u1 Z408 1)⟩,⟨(R Z1199 u88 88),(R Z5182 u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2016 103),Z5784,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2720 113),Z6654,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3880,Z7550,(R (R u12 Z590 12) u16 16)⟩,⟨Z1383,Z5335,Z1383,Z1383⟩,⟨Z2213,Z6038,Z2213,Z2213⟩,⟨(R u64 Z2857 64),Z6803,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z925,Z4414,(R Z7706 u104 104),Z925⟩,⟨(R u93 Z1493 93),Z5477,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),(R Z6246 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6956,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 (R u29 Z3121 29) 45),(R Z6973 u88 88),(R u1 Z4 1)⟩,⟨Z931,Z4434,Z7713,Z931⟩,⟨(R u93 Z1498 93),Z5494,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),(R Z6264 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z194,Z3437,Z7216,Z194⟩,⟨(R u93 Z1070 93),(R Z4718 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1773,Z5659,Z1773,Z1773⟩,⟨(R u49 Z2526 49),(R Z6478 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3649,Z7363,(R u65 Z447 65)⟩,⟨Z1208,(R Z5189 u127 127),Z1208,Z1208⟩,⟨(R u103 Z2023 103),(R Z5806 u127 127),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2753,Z6666,Z2753,Z2753⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3886,Z7559,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1390,Z5347,Z1390,Z1390⟩,⟨Z2220,(R Z6054 u88 88),Z2220,Z2220⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6810 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3216 64),Z7016,(R u1 Z36 1)⟩,⟨Z979,Z4519,Z7779,Z979⟩,⟨(R u93 Z1530 93),Z5527,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z6360,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3493,Z7258,(R Z270 u8 8)⟩,⟨Z1116,(R Z5087 u127 127),Z1116,Z1116⟩,⟨Z1825,Z5694,Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z6514,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z505,Z3718,Z7385,Z505⟩,⟨(R u93 Z1287 93),Z5242,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z5855,Z2083,Z2083⟩,⟨Z2776,Z6715,Z2776,Z2776⟩⟩,⟨⟨Z724,Z4183,Z7598,Z724⟩,⟨Z1410,Z5385,Z1410,Z1410⟩,⟨Z2241,Z6094,Z2241,Z2241⟩,⟨(R u60 Z2962 60),Z6833,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3279 64),Z7088,Z88⟩,⟨Z998,Z4574,(R Z7805 u104 104),Z998⟩,⟨(R u29 Z1568 29),(R Z5580 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6404 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z300,Z3538,Z7281,Z300⟩,⟨Z1146,Z5121,Z1146,Z1146⟩,⟨Z1854,Z5720,Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z6584,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z550,Z3778,(R Z7506 u88 88),Z550⟩,⟨Z1333,Z5271,Z1333,Z1333⟩,⟨(R Z2160 u34 34),Z5977,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R Z2810 u39 39),(R Z6752 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4251 u127 127),(R Z7639 u88 88),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5422,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u12 Z2260 12),Z6162,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 Z3005 60),Z6863,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,Z7174,(R u65 Z126 65)⟩,⟨Z1019,Z4667,Z7840,Z1019⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5616 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2501 49),Z6442,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z340,Z3578,Z7328,Z340⟩,⟨Z1174,Z5150,Z1174,Z1174⟩,⟨(R Z1945 u34 34),Z5748,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2675 u124 124),(R Z6620 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u12 Z573 12),Z3858,Z7537,(R u12 Z573 12)⟩,⟨Z1357,Z5308,Z1357,Z1357⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨Z2846,Z6774,Z2846,Z2846⟩⟩,⟨⟨Z894,Z4334,(R Z7676 u88 88),Z894⟩,⟨(R u29 Z1481 29),Z5460,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2302 45),Z6210,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6918,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3151 93) 109),(R Z6979 u88 88),(R u1 Z18 1)⟩,⟨Z936,Z4451,Z7719,Z936⟩,⟨(R u29 Z1502 29),Z5501,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),Z6270,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3455,(R Z7229 u88 88),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),Z5057,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z5666,Z1789,Z1789⟩,⟨(R u113 Z2549 113),(R Z6486 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z465,Z3672,Z7367,Z465⟩,⟨Z1216,Z5199,Z1216,Z1216⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5813 u127 127),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2760,Z6678,Z2760,Z2760⟩⟩,⟨⟨Z671,Z4134,(R (R Z7570 u88 88) u104 104),Z671⟩,⟨Z1394,Z5353,Z1394,Z1394⟩,⟨Z2224,Z6066,Z2224,Z2224⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6814,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3267 64),Z7029,(R u1 Z41 1)⟩,⟨Z985,Z4531,Z7785,Z985⟩,⟨(R u93 Z1534 93),Z5540,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),(R Z6372 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u72 Z276 72),Z3501,Z7263,(R u72 Z276 72)⟩,⟨Z1120,Z5092,Z1120,Z1120⟩,⟨Z1835,(R Z5701 u127 127),Z1835,Z1835⟩,⟨(R u49 Z2587 49),Z6522,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z509 u76 76),Z3735,Z7490,(R Z509 u76 76)⟩,⟨Z1304,Z5253,Z1304,Z1304⟩,⟨Z2107,(R Z5862 u127 127),Z2107,Z2107⟩,⟨Z2780,Z6720,Z2780,Z2780⟩⟩,⟨⟨(R Z746 u16 16),Z4194,(R Z7606 u104 104),(R Z746 u16 16)⟩,⟨Z1414,Z5401,Z1414,Z1414⟩,⟨(R u12 Z2246 12),Z6116,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2982,(R Z6848 u104 104),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 (R u60 Z3283 60) 64),Z7093,(R u1 Z92 1)⟩,⟨Z1002,Z4594,(R Z7810 u104 104),Z1002⟩,⟨(R u93 Z1582 93),Z5593,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6416,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3547,Z7309,(R (R Z322 u8 8) u39 39)⟩,⟨Z1152,Z5128,Z1152,Z1152⟩,⟨Z1864,Z5732,Z1864,Z1864⟩,⟨Z2628,Z6592,Z2628,Z2628⟩⟩,⟨⟨Z556,Z3799,(R Z7510 u88 88),Z556⟩,⟨Z1341,(R Z5276 u127 127),Z1341,Z1341⟩,⟨(R u98 Z2170 98),(R Z5982 u88 88),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2817,Z6757,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z819 80),Z4271,(R Z7653 u88 88),(R u80 Z819 80)⟩,⟨Z1444,Z5433,Z1444,Z1444⟩,⟨Z2270,Z6184,Z2270,Z2270⟩,⟨Z3041,Z6871,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3359,(R Z7180 u104 104),(R u65 Z130 65)⟩,⟨Z1029,Z4679,Z1029,Z1029⟩,⟨(R u98 Z1751 98),Z5633,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2508 113),(R Z6451 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3594,(R (R Z7335 u88 88) u104 104),(R u103 Z346 103)⟩,⟨Z1191,(R Z5164 u127 127),Z1191,Z1191⟩,⟨(R u98 Z1956 98),Z5772,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2679 u124 124),Z6632,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u12 Z580 12),Z3866,(R Z7542 u104 104),(R u12 Z580 12)⟩,⟨Z1368,Z5317,Z1368,Z1368⟩,⟨Z2204,Z6018,Z2204,Z2204⟩,⟨Z2850,Z6795,Z2850,Z2850⟩⟩,⟨⟨Z907,Z4355,(R Z7683 u88 88),Z907⟩,⟨(R u93 Z1486 93),Z5466,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2307 45),Z6218,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u60 Z3062 60),Z6946,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3171 64),(R Z7001 u104 104),(R u65 Z24 65)⟩,⟨Z960,(R Z4467 u127 127),(R Z7770 u104 104),Z960⟩,⟨(R u29 Z1506 29),(R Z5508 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),Z6280,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z244,Z3462,(R Z7235 u88 88),Z244⟩,⟨Z1096,Z5067,Z1096,Z1096⟩,⟨(R u103 Z1798 103),(R Z5671 u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2553 113),(R Z6502 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3706,(R Z7372 u104 104),(R u12 Z475 12)⟩,⟨(R Z1227 u8 8),Z5213,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2042,(R Z5842 u127 127),Z2042,Z2042⟩,⟨Z2768,Z6683,Z2768,Z2768⟩⟩,⟨⟨(R Z694 u16 16),Z4149,(R Z7576 u88 88),(R Z694 u16 16)⟩,⟨Z1401,Z5368,Z1401,Z1401⟩,⟨Z2233,Z6078,Z2233,Z2233⟩,⟨(R u113 Z2933 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 (R u60 Z3271 60) 64),(R Z7056 u88 88),(R u65 Z64 65)⟩,⟨Z990,Z4539,Z7794,Z990⟩,⟨(R u29 Z1554 29),Z5554,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6379,Z2382,Z2382⟩⟩,⟨⟨(R u72 Z285 72),Z3512,(R Z7268 u104 104),(R u72 Z285 72)⟩,⟨Z1131,Z5100,Z1131,Z1131⟩,⟨(R Z1839 u34 34),Z5710,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u49 Z2591 49),Z6528,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z513 12),Z3741,Z7495,(R u12 Z513 12)⟩,⟨Z1315,Z5259,Z1315,Z1315⟩,⟨(R u109 Z2121 109),(R Z5871 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2784,Z6725,Z2784,Z2784⟩⟩,⟨⟨(R u80 Z755 80),Z4210,Z7613,(R u80 Z755 80)⟩,⟨(R u60 Z1420 60),(R Z5407 u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6136,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2992,Z6853,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3319,Z7121,(R u1 Z102 1)⟩,⟨Z1006,Z4615,Z7819,Z1006⟩,⟨Z1606,Z5601,Z1606,Z1606⟩,⟨(R u80 Z2468 80),Z6424,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u72 Z329 72),Z3564,Z7314,(R u72 Z329 72)⟩,⟨Z1157,(R Z5137 u127 127),Z1157,Z1157⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5737 u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2651,(R Z6604 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R Z560 u76 76),Z3817,Z7516,(R Z560 u76 76)⟩,⟨Z1347,Z5293,Z1347,Z1347⟩,⟨Z2175,Z5994,Z2175,Z2175⟩,⟨(R u103 Z2829 103),Z6765,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4310 u127 127),(R (R Z7660 u88 88) u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5442 u127 127),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6190,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6876,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3382,(R Z7203 u88 88),(R u12 Z161 12)⟩,⟨(R Z1036 u88 88),(R Z4691 u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u98 Z1755 98),Z5643,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2514 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3614,(R Z7341 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1196 u88 88),Z5176,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u98 Z1969 98),(R Z5778 u127 127),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2713 113),Z6645,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3875,Z7547,(R (R u12 Z587 12) u16 16)⟩,⟨Z1375,Z5323,Z1375,Z1375⟩,⟨Z2210,Z6030,Z2210,Z2210⟩,⟨(R u64 Z2854 64),Z6800,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z922,Z4378,Z7701,Z922⟩,⟨(R u93 Z1490 93),(R Z5472 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6238,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3066 60),(R Z6951 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3206 u128 128),Z7007,(R u65 Z29 65)⟩,⟨Z969,(R Z4510 u127 127),(R Z7774 u104 104),Z969⟩,⟨(R u29 Z1510 29),Z5519,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z6352,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z257,Z3467,Z7242,Z257⟩,⟨Z1108,Z5075,Z1108,Z1108⟩,⟨(R Z1815 u97 97),Z5688,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2557 113),Z6507,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z495,Z3712,Z7378,Z495⟩,⟨(R u29 Z1261 29),Z5230,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5848,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2772,Z6696,Z2772,Z2772⟩⟩,⟨⟨(R u80 Z709 80),Z4167,Z7582,(R u80 Z709 80)⟩,⟨Z1406,Z5375,Z1406,Z1406⟩,⟨Z2237,Z6086,Z2237,Z2237⟩,⟨(R u60 Z2950 60),(R Z6826 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u64 (R u60 Z3275 60) 64),(R Z7083 u88 88),(R u98 (R u65 Z68 65) 98)⟩,⟨Z994,(R Z4550 u127 127),(R Z7800 u104 104),Z994⟩,⟨(R u29 Z1564 29),Z5573,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z6386,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u72 Z289 72),Z3530,Z7275,(R u72 Z289 72)⟩,⟨(R Z1142 u88 88),(R Z5114 u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u98 Z1847 98),Z5715,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2605 113),Z6576,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3763,(R Z7501 u88 88),(R u12 Z522 12)⟩,⟨Z1327,Z5264,Z1327,Z1327⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨Z2796,Z6743,Z2796,Z2796⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4235,(R (R Z7635 u88 88) u104 104),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u12 Z1427 12),Z5413,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u60 Z2256 60),Z6146,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z2996 u124 124),(R Z6858 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3327,(R Z7147 u104 104),(R u65 Z116 65)⟩,⟨Z1013,Z4654,Z7833,Z1013⟩,⟨(R u80 Z1638 80),Z5606,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2491 49),Z6432,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3572,Z7321,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1167,Z5143,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5742 u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2666,(R Z6612 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z564,Z3825,Z7532,Z564⟩,⟨Z1353,(R Z5302 u127 127),Z1353,Z1353⟩,⟨(R u98 Z2179 98),Z6002,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2841,Z6770,Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4326,(R Z7667 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1470 29),Z5455,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),(R Z6202 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3054 60),Z6908,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3432,Z7208,(R u72 Z179 72)⟩,⟨(R Z1041 u88 88),Z4703,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5652 u127 127),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6470 u88 88),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3620,Z7347,(R u65 Z434 65)⟩,⟨Z1202,Z5183,Z1202,Z1202⟩,⟨(R u103 Z2019 103),(R Z5785 u127 127),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2731,Z6656,Z2731,Z2731⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3881,Z7552,(R (R u12 Z591 12) u16 16)⟩,⟨Z1384,Z5336,Z1384,Z1384⟩,⟨Z2214,Z6046,Z2214,Z2214⟩,⟨(R u64 Z2858 64),Z6804,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z926,(R Z4418 u127 127),(R Z7707 u104 104),Z926⟩,⟨(R u93 Z1494 93),(R Z5480 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z6251,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6957,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u45 (R u29 Z3125 29) 45),(R (R Z6974 u88 88) u104 104),(R u1 Z6 1)⟩,⟨Z932,Z4442,Z7714,Z932⟩,⟨(R u93 Z1499 93),Z5495,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z6266,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3451,(R Z7219 u104 104),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),(R Z4719 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1774,Z5661,Z1774,Z1774⟩,⟨(R u49 Z2529 49),(R Z6480 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z455,Z3651,Z7364,Z455⟩,⟨Z1210,(R Z5192 u127 127),Z1210,Z1210⟩,⟨(R (R u103 Z2024 103) u104 104),Z5807,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2754,Z6668,Z2754,Z2754⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3923,Z7562,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1391,Z5350,Z1391,Z1391⟩,⟨Z2221,(R Z6056 u88 88),Z2221,Z2221⟩,⟨(R (R Z2889 u88 88) u104 104),Z6811,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3237,Z7017,(R u1 Z37 1)⟩,⟨Z980,Z4526,Z7780,Z980⟩,⟨(R u93 Z1531 93),(R Z5531 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6366,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z271 u8 8),Z3495,Z7259,(R Z271 u8 8)⟩,⟨Z1117,Z5088,Z1117,Z1117⟩,⟨Z1826,(R Z5697 u127 127),Z1826,Z1826⟩,⟨(R u49 Z2578 49),Z6516,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3719,Z7386,(R Z506 u76 76)⟩,⟨(R u93 Z1292 93),(R Z5246 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R Z5856 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2777,Z6717,Z2777,Z2777⟩⟩,⟨⟨Z741,(R Z4186 u127 127),Z7599,Z741⟩,⟨Z1411,(R Z5389 u127 127),Z1411,Z1411⟩,⟨Z2242,Z6096,Z2242,Z2242⟩,⟨Z2971,Z6834,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 Z3280 64),Z7089,(R u1 Z89 1)⟩,⟨Z999,Z4582,(R Z7806 u104 104),Z999⟩,⟨(R u29 Z1569 29),(R Z5583 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),Z6406,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z314,Z3540,Z7285,Z314⟩,⟨(R Z1147 u88 88),Z5122,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u98 Z1858 98),Z5721,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2616 113),Z6586,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z551,Z3793,(R Z7507 u88 88),Z551⟩,⟨Z1335,Z5272,Z1335,Z1335⟩,⟨(R Z2162 u34 34),Z5978,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z2811 u39 39),Z6753,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u80 Z813 80),Z4254,(R Z7640 u88 88),(R u80 Z813 80)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5426,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6164,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3006 60),Z6864,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,(R Z7176 u88 88),(R u65 Z127 65)⟩,⟨Z1023,(R Z4670 u127 127),Z7844,Z1023⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5620,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6444,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z343,Z3589,Z7330,Z343⟩,⟨Z1186,Z5152,Z1186,Z1186⟩,⟨(R Z1946 u34 34),(R Z5749 u127 127),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2676 u124 124),(R Z6624 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u12 Z574 12),Z3859,(R Z7539 u104 104),(R u12 Z574 12)⟩,⟨Z1358,(R Z5309 u127 127),Z1358,Z1358⟩,⟨Z2197,Z6012,Z2197,Z2197⟩,⟨Z2847,Z6776,Z2847,Z2847⟩⟩,⟨⟨Z900,Z4346,(R Z7678 u88 88),Z900⟩,⟨(R u29 Z1483 29),Z5462,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),Z6212,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z6920 u88 88),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3158,Z6983,(R u65 Z19 65)⟩,⟨Z941,Z4454,Z7723,Z941⟩,⟨(R u29 Z1503 29),(R Z5502 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z6272,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z232 65),Z3456,(R (R Z7230 u88 88) u104 104),(R u65 Z232 65)⟩,⟨(R u93 Z1088 93),Z5060,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1791 u39 39),Z5667,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2550 113),(R Z6488 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u12 Z470 12),Z3675,Z7368,(R u12 Z470 12)⟩,⟨Z1219,Z5203,Z1219,Z1219⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5816 u127 127),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2762,Z6680,Z2762,Z2762⟩⟩,⟨⟨Z688,Z4138,(R Z7571 u88 88),Z688⟩,⟨Z1395,Z5358,Z1395,Z1395⟩,⟨Z2225,Z6068,Z2225,Z2225⟩,⟨Z2893,Z6815,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3268 64),Z7039,(R u1 Z43 1)⟩,⟨Z986,Z4534,Z7788,Z986⟩,⟨(R u93 Z1535 93),(R Z5541 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z6374,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u72 Z277 72),Z3505,(R Z7265 u104 104),(R u72 Z277 72)⟩,⟨Z1121,Z5093,Z1121,Z1121⟩,⟨Z1836,Z5703,Z1836,Z1836⟩,⟨(R u49 Z2588 49),Z6524,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z510,Z3737,Z7492,Z510⟩,⟨Z1307,Z5254,Z1307,Z1307⟩,⟨(R u109 Z2110 109),Z5864,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2781,Z6722,Z2781,Z2781⟩⟩,⟨⟨(R Z747 u16 16),Z4198,(R Z7607 u104 104),(R Z747 u16 16)⟩,⟨Z1415,(R Z5402 u127 127),Z1415,Z1415⟩,⟨(R u12 Z2249 12),Z6118,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2989,Z6849,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 Z3284 64),Z7096,(R u1 Z99 1)⟩,⟨Z1003,Z4599,(R Z7813 u104 104),Z1003⟩,⟨(R u93 Z1590 93),(R Z5597 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,(R Z6418 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3550,Z7311,(R (R Z323 u8 8) u39 39)⟩,⟨Z1154,Z5132,Z1154,Z1154⟩,⟨(R Z1869 u104 104),Z5733,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u60 Z2645 60),Z6594,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z557,Z3800,Z7513,Z557⟩,⟨Z1342,Z5279,Z1342,Z1342⟩,⟨(R u98 Z2171 98),(R Z5984 u88 88),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u103 Z2819 103),Z6758,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4294,(R Z7655 u88 88),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1450,Z5434,Z1450,Z1450⟩,⟨Z2273,(R Z6186 u88 88),Z2273,Z2273⟩,⟨Z3045,Z6872,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z139,Z3373,Z7181,Z139⟩,⟨Z1030,Z4686,Z1030,Z1030⟩,⟨(R u98 Z1752 98),(R Z5637 u127 127),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2510 113),(R Z6452 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3595,(R Z7336 u88 88),(R u72 Z380 72)⟩,⟨Z1192,Z5172,Z1192,Z1192⟩,⟨(R u98 Z1957 98),(R Z5773 u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2680 u124 124),Z6634,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u12 Z581 12),Z3868,(R Z7543 u104 104),(R u12 Z581 12)⟩,⟨Z1369,Z5318,Z1369,Z1369⟩,⟨Z2206,Z6020,Z2206,Z2206⟩,⟨(R u64 Z2851 64),Z6797,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z908,Z4362,(R Z7697 u104 104),Z908⟩,⟨(R u93 Z1487 93),Z5467,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),Z6220,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6947 u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3183,Z7002,(R u65 Z25 65)⟩,⟨Z962,Z4470,(R Z7771 u104 104),Z962⟩,⟨(R u29 Z1507 29),Z5510,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),Z6286,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z247,Z3463,Z7239,Z247⟩,⟨Z1101,Z5068,Z1101,Z1101⟩,⟨Z1800,Z5674,Z1800,Z1800⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6503 u104 104),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z478,Z3707,(R Z7373 u104 104),Z478⟩,⟨Z1254,Z5217,Z1254,Z1254⟩,⟨Z2044,Z5843,Z2044,Z2044⟩,⟨Z2769,Z6684,Z2769,Z2769⟩⟩,⟨⟨(R Z695 u16 16),Z4151,Z7579,(R Z695 u16 16)⟩,⟨Z1403,Z5369,Z1403,Z1403⟩,⟨Z2234,Z6080,Z2234,Z2234⟩,⟨(R u113 Z2934 113),(R Z6822 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u64 Z3272 64),Z7057,(R u98 (R u65 Z65 65) 98)⟩,⟨Z991,Z4545,(R Z7797 u104 104),Z991⟩,⟨(R u29 Z1555 29),(R Z5558 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6380,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u72 Z286 72),Z3514,(R Z7269 u104 104),(R u72 Z286 72)⟩,⟨Z1138,(R Z5101 u127 127),Z1138,Z1138⟩,⟨(R Z1840 u34 34),Z5711,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2602 113),(R Z6570 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z516 12),Z3756,Z7496,(R u12 Z516 12)⟩,⟨Z1316,Z5261,Z1316,Z1316⟩,⟨(R u109 Z2122 109),(R Z5907 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2785,Z6726,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z756 80),Z4211,Z7618,(R u80 Z756 80)⟩,⟨(R u12 Z1421 12),Z5408,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2253,(R Z6138 u104 104),Z2253,Z2253⟩,⟨(R Z2993 u124 124),Z6854,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3320,Z7126,(R u1 Z103 1)⟩,⟨Z1007,(R Z4618 u127 127),Z7820,Z1007⟩,⟨(R u64 Z1621 64),Z5602,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u80 Z2474 80),Z6426,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3566,Z7316,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1158,Z5138,Z1158,Z1158⟩,⟨(R u109 Z1905 109),Z5738,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2660,(R Z6606 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R Z561 u76 76),Z3818,Z7517,(R Z561 u76 76)⟩,⟨Z1348,(R Z5297 u127 127),Z1348,Z1348⟩,⟨(R u98 Z2176 98),Z5996,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u103 Z2832 103),Z6766,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4314,(R (R Z7661 u88 88) u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5449,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6191,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),Z6878,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3384,Z7204,(R Z164 u8 8)⟩,⟨(R Z1037 u88 88),Z4694,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u98 Z1756 98),Z5645,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2515 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3615,Z7344,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R Z1197 u88 88),(R Z5177 u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1974 u104 104),Z5781,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2714 113),Z6646,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3878,Z7548,(R (R u12 Z588 12) u16 16)⟩,⟨Z1380,Z5328,Z1380,Z1380⟩,⟨Z2211,Z6034,Z2211,Z2211⟩,⟨(R u64 Z2855 64),Z6801,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z923,Z4382,Z7703,Z923⟩,⟨(R u93 Z1491 93),Z5474,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z6242,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3067 60),Z6952,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3207 u128 128),(R Z7009 u104 104),(R u65 Z31 65)⟩,⟨Z970,Z4514,Z7776,Z970⟩,⟨(R u93 Z1527 93),(R Z5520 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),(R Z6354 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z265,Z3488,Z7243,Z265⟩,⟨Z1111,Z5081,Z1111,Z1111⟩,⟨Z1818,Z5689,Z1818,Z1818⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6508,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z502,Z3713,Z7381,Z502⟩,⟨Z1278,(R Z5234 u127 127),Z1278,Z1278⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5849 u127 127),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2773,Z6702,Z2773,Z2773⟩⟩,⟨⟨(R u80 Z711 80),Z4170,Z7584,(R u80 Z711 80)⟩,⟨Z1407,Z5376,Z1407,Z1407⟩,⟨Z2238,Z6088,Z2238,Z2238⟩,⟨(R u60 Z2958 60),Z6830,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 (R u60 Z3276 60) 64),Z7084,(R u65 Z69 65)⟩,⟨Z995,(R Z4551 u127 127),(R Z7801 u104 104),Z995⟩,⟨(R u29 Z1565 29),(R Z5576 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z6390,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z290,Z3531,Z7276,Z290⟩,⟨(R Z1143 u88 88),Z5116,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u98 Z1848 98),(R Z5716 u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2612 113),Z6578,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z524,Z3765,(R Z7503 u88 88),Z524⟩,⟨Z1328,Z5266,Z1328,Z1328⟩,⟨(R Z2157 u34 34),Z5962,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2802,Z6748,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z806 80),Z4238,(R Z7636 u88 88),(R u80 Z806 80)⟩,⟨(R u60 Z1428 60),(R Z5414 u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u12 Z2257 12),Z6150,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2997,(R Z6859 u104 104),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3333,Z7158,(R u65 Z117 65)⟩,⟨Z1015,Z4655,Z7834,Z1015⟩,⟨(R u80 Z1644 80),(R Z5607 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2495 49),Z6434,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3574,Z7323,(R u72 Z334 72)⟩,⟨Z1169,Z5144,Z1169,Z1169⟩,⟨Z1924,Z5743,Z1924,Z1924⟩,⟨Z2667,(R Z6614 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u12 Z567 12),Z3830,Z7533,(R u12 Z567 12)⟩,⟨Z1354,Z5303,Z1354,Z1354⟩,⟨(R u98 Z2180 98),Z6004,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2843,(R Z6771 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4327,(R Z7668 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1473 29),Z5457,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z6206,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3055 60),(R Z6909 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3433,Z7209,(R u72 Z180 72)⟩,⟨Z1042,(R Z4706 u127 127),Z1042,Z1042⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5653,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2522,(R Z6472 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3642,Z7348,(R u65 Z440 65)⟩,⟨Z1203,Z5185,Z1203,Z1203⟩,⟨(R u103 Z2020 103),(R Z5788 u127 127),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2734,Z6658,Z2734,Z2734⟩⟩,⟨⟨Z618,Z3882,Z7553,Z618⟩,⟨Z1385,(R Z5339 u127 127),Z1385,Z1385⟩,⟨Z2217,Z6048,Z2217,Z2217⟩,⟨Z2859,(R Z6806 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z927,Z4422,(R Z7708 u104 104),Z927⟩,⟨(R u93 Z1495 93),Z5489,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z6258,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3072 60),Z6960,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u109 (R u93 Z3141 93) 109),(R Z6975 u88 88),(R u1 Z7 1)⟩,⟨Z933,Z4446,Z7716,Z933⟩,⟨Z1500,(R Z5498 u127 127),Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z6267,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3452,Z7224,(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R Z4730 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1787 u39 39),(R Z5662 u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2531 49),(R Z6482 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z459,Z3653,Z7365,Z459⟩,⟨Z1212,Z5197,Z1212,Z1212⟩,⟨(R (R u103 Z2025 103) u104 104),Z5809,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2757,Z6674,Z2757,Z2757⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4123,(R Z7567 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1392,(R Z5351 u127 127),Z1392,Z1392⟩,⟨Z2222,Z6058,Z2222,Z2222⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6812,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 (R u60 Z3265 60) 64),Z7022,(R u1 Z38 1)⟩,⟨Z983,Z4527,Z7782,Z983⟩,⟨(R u93 Z1532 93),Z5537,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6368,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z273 u8 8),Z3498,Z7260,(R Z273 u8 8)⟩,⟨Z1118,Z5089,Z1118,Z1118⟩,⟨Z1827,Z5698,Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z6518,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3724,Z7390,(R Z507 u76 76)⟩,⟨(R u93 Z1293 93),Z5248,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2095 45),Z5858,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2778,Z6718,Z2778,Z2778⟩⟩,⟨⟨Z742,(R Z4187 u127 127),Z7603,Z742⟩,⟨Z1412,Z5398,Z1412,Z1412⟩,⟨Z2244,Z6106,Z2244,Z2244⟩,⟨Z2978,Z6836,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 (R u60 Z3281 60) 64),Z7091,(R u1 Z90 1)⟩,⟨Z1000,(R Z4586 u127 127),(R Z7808 u104 104),Z1000⟩,⟨(R u93 Z1580 93),(R Z5586 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6408,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z317,Z3545,Z7307,Z317⟩,⟨Z1148,Z5125,Z1148,Z1148⟩,⟨(R u98 Z1859 98),Z5723,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2617 113),Z6588,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z554,Z3794,(R Z7508 u88 88),Z554⟩,⟨Z1336,Z5273,Z1336,Z1336⟩,⟨(R u98 Z2164 98),Z5979,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z2812 u39 39),Z6755,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4258,(R Z7641 u88 88),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1440,(R Z5430 u127 127),Z1440,Z1440⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6178,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3009 60),Z6865,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3353,Z7177,(R u65 Z128 65)⟩,⟨Z1024,(R Z4671 u127 127),Z7846,Z1024⟩,⟨(R u98 Z1749 98),(R Z5624 u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2506 113),(R Z6449 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3591,(R Z7332 u88 88),(R u103 Z344 103)⟩,⟨Z1187,Z5155,Z1187,Z1187⟩,⟨Z1948,(R Z5752 u127 127),Z1948,Z1948⟩,⟨Z2677,Z6630,Z2677,Z2677⟩⟩,⟨⟨(R u12 Z575 12),Z3860,(R Z7540 u104 104),(R u12 Z575 12)⟩,⟨Z1359,(R Z5312 u127 127),Z1359,Z1359⟩,⟨Z2198,Z6014,Z2198,Z2198⟩,⟨(R u64 Z2848 64),Z6793,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z904,Z4350,(R Z7679 u88 88),Z904⟩,⟨(R u93 Z1484 93),(R Z5463 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2304 45),Z6214,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3060 60),Z6921,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3169 64),Z6985,(R u65 Z21 65)⟩,⟨Z957,Z4462,Z7725,Z957⟩,⟨(R u29 Z1504 29),Z5504,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),Z6274,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3458,(R Z7231 u88 88),(R u65 Z233 65)⟩,⟨Z1091,Z5062,Z1091,Z1091⟩,⟨(R u103 Z1796 103),Z5668,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6498,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3689,(R Z7370 u104 104),(R u12 Z471 12)⟩,⟨(R Z1224 u8 8),(R Z5207 u127 127),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u103 Z2029 103),Z5838,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2763,Z6681,Z2763,Z2763⟩⟩,⟨⟨(R Z692 u16 16),Z4146,(R Z7572 u88 88),(R Z692 u16 16)⟩,⟨Z1396,(R Z5362 u127 127),Z1396,Z1396⟩,⟨Z2230,(R Z6070 u104 104),Z2230,Z2230⟩,⟨(R u113 Z2921 113),(R Z6818 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 (R u60 Z3269 60) 64),Z7054,(R u65 Z62 65)⟩,⟨Z988,Z4535,Z7789,Z988⟩,⟨(R u93 Z1536 93),Z5545,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z6377,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z281,Z3506,(R Z7266 u104 104),Z281⟩,⟨Z1127,Z5097,Z1127,Z1127⟩,⟨Z1837,(R Z5704 u127 127),Z1837,Z1837⟩,⟨(R u49 Z2589 49),Z6526,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z511 u76 76),Z3738,(R Z7493 u104 104),(R Z511 u76 76)⟩,⟨Z1309,(R Z5257 u127 127),Z1309,Z1309⟩,⟨(R u109 Z2115 109),(R Z5865 u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2782,(R Z6723 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R Z748 u16 16),Z4202,(R Z7610 u104 104),(R Z748 u16 16)⟩,⟨(R u12 Z1416 12),Z5403,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u60 Z2250 60),(R Z6122 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2990,Z6850,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3317,(R Z7107 u88 88),(R u1 Z100 1)⟩,⟨Z1004,Z4602,(R Z7815 u104 104),Z1004⟩,⟨(R u93 Z1591 93),Z5598,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u64 Z2452 64),(R Z6420 u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3553,(R Z7312 u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨Z1155,Z5133,Z1155,Z1155⟩,⟨Z1871,Z5734,Z1871,Z1871⟩,⟨(R u60 Z2646 60),Z6596,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z558,Z3811,(R Z7514 u104 104),Z558⟩,⟨Z1344,Z5280,Z1344,Z1344⟩,⟨(R u98 Z2173 98),Z5986,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z2820,Z6759,Z2820,Z2820⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4298,(R Z7657 u88 88),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5436,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2279,(R Z6187 u88 88),Z2279,Z2279⟩,⟨(R (R Z3046 u124 124) u127 127),Z6874,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3375,Z7183,Z141⟩,⟨Z1031,Z4687,Z1031,Z1031⟩,⟨(R u98 Z1753 98),Z5638,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 Z2511 113),(R Z6458 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3596,(R Z7337 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1193,Z5173,Z1193,Z1193⟩,⟨(R u98 Z1967 98),Z5775,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u49 Z2682 49),Z6638,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z585 12),Z3873,(R Z7544 u104 104),(R u12 Z585 12)⟩,⟨Z1370,Z5321,Z1370,Z1370⟩,⟨Z2207,Z6022,Z2207,Z2207⟩,⟨Z2852,(R Z6798 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z920,(R Z4366 u127 127),Z7698,Z920⟩,⟨(R u93 Z1488 93),Z5468,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),Z6222,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6948,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3202,Z7004,(R u65 Z26 65)⟩,⟨Z967,Z4494,(R Z7772 u104 104),Z967⟩,⟨(R u29 Z1508 29),Z5516,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2335 45),Z6288,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z255,Z3464,(R Z7240 u104 104),Z255⟩,⟨Z1106,Z5071,Z1106,Z1106⟩,⟨(R u103 Z1808 103),Z5675,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2555 113),(R Z6504 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z491,Z3708,(R Z7375 u104 104),Z491⟩,⟨(R u29 Z1255 29),(R Z5221 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2051 u39 39),Z5845,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2770,Z6692,Z2770,Z2770⟩⟩,⟨⟨Z696,Z4162,(R Z7580 u104 104),Z696⟩,⟨Z1404,Z5371,Z1404,Z1404⟩,⟨Z2235,Z6082,Z2235,Z2235⟩,⟨Z2942,(R Z6823 u88 88),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 Z3273 64),Z7064,(R u65 Z66 65)⟩,⟨Z992,Z4546,(R Z7798 u104 104),Z992⟩,⟨(R u29 Z1556 29),Z5567,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),Z6382,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u72 Z287 72),Z3527,(R Z7270 u104 104),(R u72 Z287 72)⟩,⟨Z1139,Z5110,Z1139,Z1139⟩,⟨(R Z1842 u34 34),Z5712,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R u113 Z2603 113),(R Z6572 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3758,Z7498,(R u12 Z518 12)⟩,⟨Z1321,Z5262,Z1321,Z1321⟩,⟨(R u109 Z2128 109),Z5935,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2786,Z6727,Z2786,Z2786⟩⟩,⟨⟨(R u80 Z757 80),Z4227,Z7625,(R u80 Z757 80)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5410,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u60 Z2254 60),(R Z6140 u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2994 u124 124),(R Z6856 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3321,(R Z7137 u104 104),(R u1 Z104 1)⟩,⟨Z1008,(R Z4619 u127 127),Z7821,Z1008⟩,⟨(R u64 Z1624 64),Z5603,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6428,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z331 72),Z3568,Z7318,(R u72 Z331 72)⟩,⟨Z1160,Z5141,Z1160,Z1160⟩,⟨(R u109 Z1906 109),Z5739,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2661,(R Z6608 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R Z562 u76 76),Z3821,Z7520,(R Z562 u76 76)⟩,⟨Z1349,Z5298,Z1349,Z1349⟩,⟨(R u98 Z2177 98),(R Z5998 u104 104),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z2835 u127 127),(R Z6767 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4318,(R (R Z7662 u88 88) u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1468 29),(R Z5453 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6198,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6905 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3385,Z7206,(R u72 Z173 72)⟩,⟨(R Z1038 u88 88),Z4701,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5646 u127 127),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2517 113),(R Z6466 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z406,Z3616,(R Z7345 u104 104),Z406⟩,⟨(R Z1198 u88 88),Z5178,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2015 103),(R Z5782 u127 127),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2719 113),Z6648,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z589 12),Z3879,Z7549,(R u12 Z589 12)⟩,⟨Z1381,Z5330,Z1381,Z1381⟩,⟨Z2212,Z6036,Z2212,Z2212⟩,⟨Z2856,Z6802,Z2856,Z2856⟩⟩,⟨⟨Z924,Z4402,(R Z7705 u104 104),Z924⟩,⟨(R u93 Z1492 93),Z5476,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z6244,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6953,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z3208 u128 128),(R Z7011 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨Z971,Z4515,Z7777,Z971⟩,⟨(R u93 Z1528 93),Z5522,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),(R Z6356 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z267,Z3489,Z7245,Z267⟩,⟨Z1112,Z5083,Z1112,Z1112⟩,⟨Z1823,(R Z5692 u127 127),Z1823,Z1823⟩,⟨Z2575,Z6510,Z2575,Z2575⟩⟩,⟨⟨Z503,Z3715,Z7383,Z503⟩,⟨(R u93 Z1281 93),Z5236,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5852 u127 127),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2774,Z6704,Z2774,Z2774⟩⟩,⟨⟨Z715,Z4171,Z7585,Z715⟩,⟨Z1408,Z5377,Z1408,Z1408⟩,⟨Z2239,Z6090,Z2239,Z2239⟩,⟨(R u60 Z2959 60),(R Z6831 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u64 (R u60 Z3277 60) 64),Z7086,(R u98 (R u65 Z70 65) 98)⟩,⟨Z996,Z4565,(R Z7803 u104 104),Z996⟩,⟨(R u29 Z1566 29),Z5577,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z6394,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z293,Z3533,Z7278,Z293⟩,⟨(R Z1144 u88 88),Z5117,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1852,Z5718,Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z6580,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z528,Z3773,(R (R Z7504 u88 88) u104 104),Z528⟩,⟨Z1329,(R Z5267 u127 127),Z1329,Z1329⟩,⟨(R Z2158 u34 34),Z5974,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2805,Z6750,Z2805,Z2805⟩⟩,⟨⟨(R u80 Z807 80),Z4246,(R Z7637 u88 88),(R u80 Z807 80)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5417 u127 127),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6154,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z2998 u124 124),(R Z6860 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3337,Z7164,(R u65 Z118 65)⟩,⟨Z1017,Z4658,Z7835,Z1017⟩,⟨(R (R Z1654 u88 88) u128 128),Z5610,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2497 49),Z6436,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3575,(R Z7324 u104 104),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1170,Z5146,Z1170,Z1170⟩,⟨Z1928,Z5745,Z1928,Z1928⟩,⟨Z2670,(R Z6616 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u12 Z568 12),Z3847,Z7534,(R u12 Z568 12)⟩,⟨Z1355,Z5305,Z1355,Z1355⟩,⟨(R u98 Z2182 98),Z6006,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2844,Z6772,Z2844,Z2844⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4330,(R Z7673 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1476 29),Z5458,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2299 45),Z6207,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3056 60),Z6912,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3434,Z7210,(R u72 Z186 72)⟩,⟨(R u29 Z1044 29),(R Z4707 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5657,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2523 49),(R Z6474 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3644,Z7351,(R u65 Z441 65)⟩,⟨Z1205,(R Z5186 u127 127),Z1205,Z1205⟩,⟨(R u103 Z2021 103),Z5797,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2749,Z6660,Z2749,Z2749⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3883,Z7554,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1388,Z5341,Z1388,Z1388⟩,⟨Z2218,Z6050,Z2218,Z2218⟩,⟨(R u64 Z2860 64),Z6807,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z929,Z4426,(R Z7709 u104 104),Z929⟩,⟨(R u93 Z1496 93),Z5490,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z6260,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3076 60),(R Z6963 u104 104),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38283 ok38283)
