import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s31909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 8707908145663846449220) (lf 57349)) (node (lf 855771350710796430) (lf 131951865233436) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114341567) (lf 936833944040112140) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 891787501600555016) (lf 1990887) (lf 1990887))) (node (node (lf 7379382255801213173892) (lf 3260781) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292645) (lf 9371810775139363586092) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 11812167728) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722712141) (lf 108861583835156) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 44533509398537) (lf 9371756716550672252944) (lf 44533509398537) (lf 44533509398537)) (node (lf 12148170899) (lf 116560447045686) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229187940496) (lf 1098975076504469552) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1085498367919587504) (lf 114360350015526) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 47832447049751) (lf 109961363914776) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639449) (lf 1835104) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608356753915930) (lf 6493893499862860808200) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 828752499980042276) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 1044949471350030416) (lf 4630585349)) (node (lf 125355869642884) (lf 9371756724247253647390) (lf 125355869642884) (lf 125355869642884)) (node (lf 106115624304816) (lf 828747553117241358) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638241445) (lf 107761535320076) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888517) (lf 3219847) (lf 24740957888517) (lf 24740957888517)) (node (lf 7449485355) (lf 9371909854331165917228) (lf 7449485355) (lf 7449485355)) (node (lf 59928551710733) (lf 16375832692) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080994218401956012) (lf 8560181044298291658772) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 936828446616682632) (lf 9371864802941729341456) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322573477) (lf 7822338327135587500096) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879316) (lf 1130534360702631992) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1675403390463279156) (lf 114361557975096) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 7896026205551489900690) (lf 7526983236581629083676) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1007677) (lf 1130481580922486792) (lf 1007677) (lf 1007677)) (node (lf 1810525) (lf 90169080578056) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 7305739412282139934768) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3457353) (lf 1105927) (lf 1105927)) (node (lf 3288653833) (lf 8855355976573503766558) (lf 3288653833) (lf 3288653833)) (node (lf 1630279) (lf 738675560972320788) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 6124994650483552600078) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049477) (lf 9371630615761105649680) (lf 95118293049477) (lf 95118293049477)) (node (lf 532529) (lf 9371846808334429126708) (lf 532529) (lf 532529)) (node (lf 130305886822541) (lf 1071946881670430756) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 6493992586751244533782) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190542357) (lf 85772107743256) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 139650862661696) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038151) (lf 138001863671876) (lf 14967038151) (lf 14967038151)) (node (lf 13798700558169410289718) (lf 130855172161606) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10268893321) (lf 7527082315773431414812) (lf 10268893321) (lf 10268893321)) (node (lf 2056371) (lf 891797947497889800) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 8560027915313891016712) (lf 6510338079) (lf 6510338079)) (node (lf 3490065) (lf 8707908134668730171440) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 10920940896786848186376) (lf 7527082324569524437036) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 57729259986953) (lf 828747553654112278) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161865) (lf 9002749776382260445198) (lf 7584161865) (lf 7584161865))) (node (node (lf 711647915559436422) (lf 86871082516496) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751766673) (lf 139650057355316) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192721) (lf 1071947981182058534) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084153425) (lf 8560226081394077073430) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 117108525670533) (lf 7084360455804573614104) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 116561923440716) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843413) (lf 1130537662458789992) (lf 1843413) (lf 1843413)) (node (lf 2023657) (lf 135255903092846) (lf 2023657) (lf 2023657))) (node (node (lf 10478164998020038606860) (lf 112160655638556) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058205) (lf 698139315498287116) (lf 12685058205) (lf 12685058205)) (node (lf 12987084341976450695248) (lf 7231952413996934955016) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3408159) (lf 8781587028970692018232) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1161938600137375748) (lf 3408183) (lf 8560226107782356140102) (lf 1161938600137375748)) (node (lf 8191210140077751713934) (lf 6715389548831227346974) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 1130533258238197772) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 9002947931467330224136) (lf 7315726437) (lf 7315726437))) (node (node (lf 900803498022609028) (lf 3482023) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318390243469) (lf 7822338316140471222316) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077641) (lf 13154607172) (lf 15638077641) (lf 15638077641)) (node (lf 110016382146554406048989228) (lf 130851816718356) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10035389090457605734408) (lf 100065222246416) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1089971177462849682) (lf 139650191573046) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1728595) (lf 96767426166832) (lf 1728595) (lf 1728595)) (node (lf 1085497268139327664) (lf 11141120038) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 87421443301511) (lf 116558433779736) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639157) (lf 117661971955796) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 6493920521460625080328) (lf 2056413) (lf 2056413)) (node (lf 1148555359906676926) (lf 8707908128071660404772) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8781713156148537688168) (lf 2483200005)) (node (lf 450599) (lf 100066161770526) (lf 450599) (lf 450599)) (node (lf 46734412161093) (lf 1130512367651176462) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 129751768203276) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017453136398098436) (lf 3408255) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7449436175) (lf 7084369478396991160372) (lf 7449436175) (lf 7449436175)) (node (lf 59928551661581) (lf 1048699) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523751535) (lf 96767089967126) (lf 8523751535) (lf 8523751535))) (node (node (lf 936845489248239752) (lf 131951059927056) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134702591025317) (lf 123158187999296) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832803989) (lf 891820488761327684) (lf 14832803989) (lf 14832803989)) (node (lf 16443662549) (lf 135252279214136) (lf 16443662549) (lf 16443662549))) (node (node (lf 13745439023113) (lf 9371657643955939688476) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558540946620442) (lf 10402988040) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 107761266884616) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 8560172052492199690288) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 4764803079) (lf 4764803079)) (node (lf 7046750217) (lf 131951999451166) (lf 7046750217) (lf 7046750217)) (node (lf 12027736550504451858438) (lf 882790749048438804) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16577798375) (lf 96766553096206) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 6715317483540607893520) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583834161) (lf 117659824472116) (lf 7583834161) (lf 7583834161)) (node (lf 8707854109071898132620) (lf 1130500274633703462) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 70926084202601) (lf 6494001593950499291158) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 86321931657363) (lf 6715326495137909162008) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 9371864833728054919240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1130533262130511942) (lf 135804116164759) (lf 135804116164759)) (node (lf 17114783975) (lf 129756331606096) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393365) (lf 100066027552796) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150015983770) (lf 1044920334828765192) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 6789149491433807593480) (lf 15101321431) (lf 15101321431)) (node (lf 3375385) (lf 8781713125362212110384) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 9371756731943835041836) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 1130512368188047382) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 747675612059320334) (lf 15638257865) (lf 15638257865))) (node (node (lf 86871083442310) (lf 7084324422609508073488) (lf 86871083442310) (lf 86871083442310)) (node (lf 105564995944592) (lf 7822284278442500816950) (lf 105564995944592) (lf 105564995944592)) (node (lf 101553901350691461164236816) (lf 137999850405926) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 111225898279995991998988336) (lf 107763145932836) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7822122132367603810436) (lf 98966247473176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076626847213796245654) (lf 139651667968076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745049) (lf 1130537662727225452) (lf 1745049) (lf 1745049)) (node (lf 16443580601) (lf 16509829238) (lf 16443580601) (lf 16443580601))) (node (node (lf 121508719730837) (lf 112160655638556) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362592311) (lf 16845471756) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 8707691939896383438856) (lf 15101305041) (lf 15101305041)) (node (lf 3522847) (lf 1044936277210497080) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 936857582734803014) (lf 1138823)) (node (lf 55528894341157) (lf 8855211861385427648542) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806492703664705601592) (lf 1130538755796418572) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852630117) (lf 9076842994153359736840) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 117659287601196) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 13959913552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873069) (lf 7231952420594004721684) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 97316511015049) (lf 105562780467216) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 891813891691561016) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 114361021104176) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488019) (lf 116558433779736) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703129) (lf 9372026971011221946454) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 8559955857719852957704) (lf 2056415) (lf 2056415)) (node (lf 70927023611969) (lf 8560081975002093977638) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 11074084997) (lf 11074084997)) (node (lf 15436406918) (lf 105563719991326) (lf 15436406918) (lf 15436406918)) (node (lf 11953940565911115702276) (lf 1130531059349127182) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1892455) (lf 747674512547692556) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 3539327) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328842870677880846) (lf 7822284277342989189172) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 130305886871693) (lf 792723704772952100) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735783) (lf 114359276273686) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161191059) (lf 9371900831738748370960) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 8855392024062220468288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 1044942876092203076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547829) (lf 127556503011396) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261021641035644936) (lf 94568469331996) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1548443) (lf 747682759421771784) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 129751499767816) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 7674737344151785357360) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 3825508361) (lf 8855401012569777553438) (lf 3825508361) (lf 3825508361)) (node (lf 1035945575462789254) (lf 1130531059751780372) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040911047) (lf 127552879132686) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980775231620) (lf 85771570872336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583703085) (lf 139650057355316) (lf 7583703085) (lf 7583703085)) (node (lf 53331750395977) (lf 1130511269750145062) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084202545) (lf 8560081966206000955414) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 117108525670547) (lf 9371657641756916432920) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 1638472) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150857) (lf 138001997889606) (lf 14430150857) (lf 14430150857)) (node (lf 16577650871) (lf 129757942218856) (lf 16577650871) (lf 16577650871))) (node (node (lf 253979) (lf 105563585773596) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 1130534357481406472) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 747672313524437000) (lf 14967038111) (lf 14967038111)) (node (lf 3490073) (lf 7674728341350577111096) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4899151881) (lf 3309923) (lf 4899151881) (lf 4899151881)) (node (lf 59926672416805) (lf 100067101294636) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 1130537656955863062) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 7305586274501646270484) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854093) (lf 8855211853688846254096) (lf 26939175854093) (lf 26939175854093)) (node (lf 131954281685136) (lf 7527172402059630149686) (lf 131954281685136) (lf 131954281685136)) (node (lf 132506252353741) (lf 891809493645049904) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 129753378816036) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7822230220957885309060) (lf 100065759117336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558581) (lf 139651667968076) (lf 35737953558581) (lf 35737953558581)) (node (lf 1646745) (lf 138005084897396) (lf 1646745) (lf 1646745)) (node (lf 1040507) (lf 8707610890496253411364) (lf 1040507) (lf 1040507))) (node (node (lf 990895282651873420) (lf 1277980) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516151) (lf 792718755963994124) (lf 516151) (lf 516151)) (node (lf 942181) (lf 8560172030501967134728) (lf 942181) (lf 942181)) (node (lf 3424553) (lf 8707755023276515573828) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1089541) (lf 3522875) (lf 1071965571556163654) (lf 1089541)) (node (lf 125905692565637) (lf 7084360459103108497438) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557171377) (lf 738675560569667598) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778560549) (lf 81373255860236) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957888523) (lf 3252619) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707655931444491223180) (lf 139649520484396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128656552321162) (lf 15838961772) (lf 128656552321162) (lf 128656552321162)) (node (lf 132507057627309) (lf 7674728321559367811092) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697043081) (lf 109960827043856) (lf 114908697043081) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 109964048269376) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 1044936279022436408) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 135251742343216) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782210711) (lf 6346391615862070296604) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495992472) (lf 139654083887216) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 7305586267904576503816) (lf 1728667) (lf 1728667)) (node (lf 3195139) (lf 828753599491670054) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 13221601413) (lf 13221601413)) (node (lf 3825524773) (lf 7896107270340352737310) (lf 3825524773) (lf 3825524773)) (node (lf 954875284611965060) (lf 1130537656418992142) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047274535) (lf 81373390077966) (lf 7047274535) (lf 7047274535))) (node (node (lf 112709673787525) (lf 83572547584016) (lf 112709673787525) (lf 112709673787525)) (node (lf 401453) (lf 7527172400960118521908) (lf 401453) (lf 401453)) (node (lf 121510062301325) (lf 1130512369127571492) (lf 121510062301325) (lf 121510062301325)) (node (lf 139654084813034) (lf 134150485868566) (lf 139654084813034) (lf 139654084813034))) (node (node (lf 1220629) (lf 6346382606463792283672) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 9371909865326282195008) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 1130534361507938372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975260759) (lf 13154385988) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 84122774184073) (lf 9371720694350722990108) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564827) (lf 828747552714588168) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 9127854088) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 8560226095687728234544) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (node (lf 7046897713) (lf 9372026940224896368670) (lf 7046897713) (lf 7046897713)) (node (lf 57729259987013) (lf 16845553686) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 6789140487533087719438) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080497675) (lf 6715326490739862650896) (lf 2080497675) (lf 2080497675)) (node (lf 4362477585) (lf 117659824472116) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395921) (lf 1130517866820010022) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695729) (lf 7674728322658879438870) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108525703317) (lf 94568200896536) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669463) (lf 123158724870216) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101255833) (lf 1130537660848177232) (lf 15101255833) (lf 15101255833)) (node (lf 140204310323383) (lf 130857722298476) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1269899) (lf 109961632350236) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 1130538755527983112) (lf 12953559221) (lf 12953559221)) (node (lf 70925010313297) (lf 7674638242969750470664) (lf 70925010313297) (lf 70925010313297)) (node (lf 3473693) (lf 7674737348549831868472) (lf 3473693) (lf 3473693)))) (node (node (node (lf 84122371432581) (lf 3228009) (lf 84122371432581) (lf 84122371432581)) (node (lf 90673421238059478307651620) (lf 105564659515436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512009) (lf 11141341222) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 91269397528596) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398543) (lf 7084360451406527102992) (lf 44533509398543) (lf 44533509398543)) (node (lf 3557187603) (lf 9371846809433940754486) (lf 3557187603) (lf 3557187603)) (node (lf 123709085524113) (lf 1130531061630828592) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057856689) (lf 11006902308) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 30238650343447) (lf 8855301930079440338968) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 139652204838996) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 7674476113383164837896) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 8560081973902582349860) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399830) (lf 116558702215196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1040447) (lf 882790748511567884) (lf 1040447) (lf 1040447)) (node (lf 1892581) (lf 7674737322161552801800) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 8707800059272789360708) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3277107) (lf 1044942874280263748) (lf 155653)) (node (lf 999886538786652302) (lf 9372026939125384740892) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292319) (lf 1044920335097200652) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 8560226073697495678984) (lf 1990891) (lf 1990891))) (node (node (lf 900799099506311300) (lf 3309933) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 7527172396562072010796) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012101) (lf 16845766704) (lf 15638012101) (lf 15638012101)) (node (lf 62129722466349) (lf 114359142055956) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035244958226898321416) (lf 7084369458605781860368) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16308936883) (lf 117659958689846) (lf 16308936883) (lf 16308936883)) (node (lf 1080978823225868432) (lf 1130537658700693552) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8892402629997261095088) (lf 127554489745446) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 87421443301523) (lf 9371846792941266337816) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543129) (lf 1966192) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 8559928836122088685576) (lf 1827037) (lf 1827037)) (node (lf 1148555360443678942) (lf 7305793448880598712356) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 8781713142954398154832) (lf 1409392645)) (node (lf 125356406513796) (lf 7084369466302363254814) (lf 125356406513796) (lf 125356406513796)) (node (lf 106115624272048) (lf 1130504671069667342) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443613413) (lf 108861046964236) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288653839) (lf 131952938975276) (lf 3288653839) (lf 3288653839)) (node (lf 59928820162629) (lf 16510050422) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 8560226080294565445652) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7674638247921714299016) (lf 116557896908816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103916265447589) (lf 9371864829330008408128) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916741) (lf 1107986673805738040) (lf 14295916741) (lf 14295916741)) (node (lf 1675403390463148084) (lf 127555697705016) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 7896026202252887867526) (lf 86871887822876) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 1130484879457419272) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 91268592222216) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 8560118009296671146032) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3178833) (lf 1006706695) (lf 1006706695)) (node (lf 7046832167) (lf 112160789856286) (lf 7046832167) (lf 7046832167)) (node (lf 56630687899719) (lf 1130494775867523092) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798631) (lf 675618018021261326) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093893) (lf 5829873768000938803216) (lf 112710479093893) (lf 112710479093893)) (node (lf 401425) (lf 112162266251316) (lf 401425) (lf 401425)) (node (lf 8707854109071898132676) (lf 1107975678689460260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 70926084202605) (lf 6789140491931134230550) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 46732801155093) (lf 85772107743256) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 112163608428616) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038103) (lf 1130517868967493702) (lf 14967038103) (lf 14967038103)) (node (lf 17114783987) (lf 135253218738246) (lf 17114783987) (lf 17114783987))) (node (node (lf 12416393367) (lf 7896017197248293535772) (lf 12416393367) (lf 12416393367)) (node (lf 1400987) (lf 1130512367248523272) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 8707601867903835865096) (lf 8523604055) (lf 8523604055)) (node (lf 3522833) (lf 8781695110963702595632) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 98967589650476) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 1130504671606538262) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040712) (lf 738668412804562958) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 711647915559436422) (lf 86871082516496) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 132504104607917) (lf 7379562420672666271798) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716473473078755400) (lf 1130534359494672422) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 70926084153393) (lf 91270471270436) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 117110136348821) (lf 7379508360984463310872) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 117661435084876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101239449) (lf 1130538761970434152) (lf 15101239449) (lf 15101239449)) (node (lf 16577798329) (lf 15972958318) (lf 16577798329) (lf 16577798329))) (node (node (lf 85837127663780156267462668) (lf 7822338307344378200092) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 1130484879725854732) (lf 12684992669) (lf 12684992669)) (node (lf 1585337444088922192) (lf 7305739390291907379208) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3440927) (lf 936849886153408568) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 8707800060372300988486) (lf 1106053)) (node (lf 1351717) (lf 7084324430306089467934) (lf 1351717) (lf 1351717)) (node (lf 70922862534705) (lf 1071941932861472780) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852597349) (lf 9076734907762302648328) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3178869) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 7896125292435443646508) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399305) (lf 16845930564) (lf 14027399305) (lf 14027399305)) (node (lf 13429734148749316948012) (lf 135249863294996) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 79724190736521) (lf 105562780467216) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 8855392018564662329398) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 138000521494576) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 101166881374256) (lf 1990771) (lf 1990771))) (node (node (lf 100615985504407) (lf 131951596797976) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719513) (lf 131955623329876) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 7231790284410349322248) (lf 1810587) (lf 1810587)) (node (lf 9408965512754617893054) (lf 1044925282094219300) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 1062977063999078504) (lf 4630683653)) (node (lf 127005875298439) (lf 8855256897381701435422) (lf 127005875298439) (lf 127005875298439)) (node (lf 11953868503918762827780) (lf 936833944174329870) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16443547813) (lf 130851279847436) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720907) (lf 3441023) (lf 86321394720907) (lf 86321394720907)) (node (lf 7449403407) (lf 100067638165556) (lf 7449403407) (lf 7449403407)) (node (lf 114912724082885) (lf 2056320) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735147) (lf 101165136543766) (lf 8523735147) (lf 8523735147))) (node (node (lf 1543675923) (lf 1179664) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 131954281152576) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416773) (lf 1130512371275055172) (lf 16443416773) (lf 16443416773)) (node (lf 16443662517) (lf 12349079608) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759301653) (lf 6641602571436743295004) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 16845438984) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 108860778528776) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 8707746005082144538672) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 1543626759) (lf 1543626759)) (node (lf 3825606693) (lf 1294366) (lf 3825606693) (lf 3825606693)) (node (lf 126458200129735) (lf 1130511268542185492) (lf 126458200129735) (lf 126458200129735)) (node (lf 15638257863) (lf 107761669537806) (lf 15638257863) (lf 15638257863))) (node (node (lf 7526974222789667537028) (lf 7084252365015470014480) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703057) (lf 123157382692916) (lf 7583703057) (lf 7583703057)) (node (lf 8707854107422429315212) (lf 828753601303609382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 6789149499130388987926) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516071190675) (lf 7526983234382605828120) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104703966975552176150) (lf 116561655005256) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 1130534361642156102) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 130855843250256) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393353) (lf 7822239228152575868956) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 1130531058946473992) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 7674593206973476683784) (lf 17114603743) (lf 17114603743)) (node (lf 3408153) (lf 1062946277673500720) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1677860873) (lf 3539297) (lf 1677860873) (lf 1677860873)) (node (lf 128654404575370) (lf 7084369473998944649260) (lf 128654404575370) (lf 128654404575370)) (node (lf 12101532526851584983048) (lf 1044920335768289302) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16175145189) (lf 8560081961807954444302) (lf 16175145189) (lf 16175145189))) (node (node (lf 86871016292486) (lf 7527046280379342618640) (lf 86871016292486) (lf 86871016292486)) (node (lf 131954281685164) (lf 8855301946572114755638) (lf 131954281685164) (lf 131954281685164)) (node (lf 123709085556937) (lf 828759098861748272) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107241) (lf 108862657576996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822230220957885309074) (lf 7084369463003828371480) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651826838) (lf 116561923440716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843401) (lf 138004548026476) (lf 1843401) (lf 1843401)) (node (lf 2007225) (lf 6494001601647080685604) (lf 2007225) (lf 2007225))) (node (node (lf 846763051944411276) (lf 116558702215196) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 532543) (lf 738675560435449868) (lf 532543) (lf 532543)) (node (lf 123709958095056) (lf 828737106817253384) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309861) (lf 8781713129760258621496) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 8707908146763358076998) (lf 1204359)) (node (lf 10773348927599370608644) (lf 94568603549726) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11806492703664705601584) (lf 137998105575436) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7315693637) (lf 1044909888931430408) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3309941) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 123156845821996) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 16846028880) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 7305739396888977145876) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697059465) (lf 109960827043856) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 9371909859828724056118) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 1130512370469748792) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 127555160834096) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532435) (lf 117657945423896) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526453) (lf 139652339056726) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 82472499068936) (lf 1826971) (lf 1826971)) (node (lf 70926084087873) (lf 7674674288259443916838) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 126456052375686) (lf 8855301933377975222302) (lf 126456052375686) (lf 126456052375686)) (node (lf 125907840344261) (lf 1130533258372415502) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 828739305840508940) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093899) (lf 5756068777307456864272) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142328850567661961230) (lf 8265006135112823734324) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 121510062301381) (lf 828752501791981604) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144046262788374758) (lf 127553416003606) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013723795) (lf 131951059927056) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 116561118134336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1130531062973005892) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 129755526299716) (lf 16443416757) (lf 16443416757))) (node (node (lf 1261038683667218452) (lf 7895981168451274506268) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 2056381) (lf 1130494775062216712) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 130851011411976) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 8560181059691454447664) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 9597689991) (lf 9597689991)) (node (lf 7046897701) (lf 117658348077086) (lf 7046897701) (lf 7046897701)) (node (lf 126458200121478) (lf 1130533258775068692) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040911015) (lf 130851414065166) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980976582788) (lf 9371648630159615164432) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 35737416605713) (lf 7896161325630509187124) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418185) (lf 891803996086911014) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 7305739397988488773654) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283283) (lf 6715389545532692463640) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 139651399532616) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761493) (lf 1044949473161969744) (lf 1761493) (lf 1761493)) (node (lf 140204310421719) (lf 130857453863016) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1286299) (lf 7822284264148849655836) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 1098963530357309448) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 6789194527430081380360) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 8560172056890246201400) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760533807327459983364) (lf 3342691) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926672416781) (lf 9371765739143089799212) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027399367) (lf 82471963025430) (lf 14027399367) (lf 14027399367)) (node (lf 7449976939) (lf 7674521155976508391444) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 94567664025616) (lf 44531361898509) (lf 44531361898509)) (node (lf 1080969475564863632) (lf 109963377180726) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709085556881) (lf 1130512369932877872) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 130852890460196) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 117661971955796) (lf 3825655861) (lf 3825655861)) (node (lf 1008923978503880856) (lf 138005219115126) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2089211) (lf 8781397866791225835556) (lf 2089211) (lf 2089211))) (node (node (lf 8117414155484147122316) (lf 139648446742556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 1130500272888872972) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 8707745983091911983112) (lf 942183) (lf 942183)) (node (lf 3375405) (lf 9076689904751377694788) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 872488965) (lf 3350935) (lf 8707908152260916215888) (lf 872488965)) (node (lf 125906229436549) (lf 98966650126366) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305118384) (lf 747682759824424974) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906709733) (lf 82472767504396) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957921293) (lf 3277175) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486540) (lf 116559775957036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 16846258284) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152652) (lf 8560172037099036901396) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114910844559501) (lf 9371846788543219826704) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716973740197) (lf 109964048269376) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1130531062167699512) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 11812208688) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145159) (lf 6641539521041959993372) (lf 118209782145159) (lf 118209782145159)) (node (lf 516157) (lf 698134917183275016) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 7674521149379438624776) (lf 2056395) (lf 2056395)) (node (lf 3219847) (lf 7674728331454972461094) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 11074183301) (lf 11074183301)) (node (lf 2617548809) (lf 109961766567966) (lf 2617548809) (lf 2617548809)) (node (lf 1026932878649892996) (lf 137998239793166) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986864231) (lf 6051198666989325418510) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293082253) (lf 7822104113566684741648) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477613) (lf 109963242962996) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323533) (lf 1044925283906158628) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654084813030) (lf 135249997512726) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 46730922074131) (lf 6715317487938654404632) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002857885867424645268) (lf 123158187999296) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134471) (lf 1130537660042870852) (lf 14430134471) (lf 14430134471)) (node (lf 69826975031351) (lf 114362497499206) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094462613) (lf 6715425576528734748700) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056383) (lf 1130504670667014152) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 6125057697579801018376) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 8707800048277673082928) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 10134610055) (lf 10134610055)) (node (lf 7046832137) (lf 139648580960286) (lf 7046832137) (lf 7046832137)) (node (lf 40136939708425) (lf 738675561106538518) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 7231862345302922264590) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080497671) (lf 7084261372214724771856) (lf 2080497671) (lf 2080497671)) (node (lf 7583834161) (lf 9371909858729212428340) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192777) (lf 1044926383417786406) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084186193) (lf 8560172038198548529174) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 99516071190661) (lf 8855211858086892765208) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 131954818023496) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761481) (lf 1130533264412213352) (lf 1761481) (lf 1761481)) (node (lf 140204310192311) (lf 135255768875116) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478020865789331144716) (lf 7822320292945868685340) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 85221279006728) (lf 12953559213) (lf 12953559213)) (node (lf 12987084341976450695248) (lf 8560081958509419560968) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490077) (lf 8560181064089500958776) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110510650499205) (lf 3309929) (lf 110510650499205) (lf 110510650499205)) (node (lf 90673421184014633310388236) (lf 7822284272944942678060) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595147913) (lf 16845684774) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 96766955749396) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175837705) (lf 98965710602256) (lf 26939175837705) (lf 26939175837705)) (node (lf 7717953587) (lf 7896125297933001785398) (lf 7717953587) (lf 7717953587)) (node (lf 132505178546321) (lf 1130533260654116912) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057660081) (lf 96768163708966) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 47830836387863) (lf 105563317338136) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 131955757547606) (lf 3825655833) (lf 3825655833)) (node (lf 1007709) (lf 8559919828922833928200) (lf 1007709) (lf 1007709)) (node (lf 70927023792239) (lf 8560118002699601379364) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 10551960982613777399822) (lf 8855401011470265925660) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 1130511268005314572) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 8560181037701221892104) (lf 1925349) (lf 1925349)) (node (lf 3506477) (lf 8781587035567761784900) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 1062957272789778500) (lf 90119)) (node (lf 999903581552459926) (lf 139648446742556) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325175) (lf 1130531059214909452) (lf 17114325175) (lf 17114325175)) (node (lf 133056612319460) (lf 8707800026287440527368) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 900803497552822404) (lf 3285391) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739125925) (lf 109962706092076) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490495625) (lf 12349300792) (lf 13490495625) (lf 13490495625)) (node (lf 59930162339885) (lf 127553281785876) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10035389090457605750796) (lf 100065222246416) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12282388627) (lf 131953610063926) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898653840) (lf 1107982275759226928) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085498367919390896) (lf 130853024677926) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 100615582834835) (lf 112160387203096) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 139654083887216) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 5534689829625983565832) (lf 1810643) (lf 1810643)) (node (lf 1148555360443678910) (lf 8560172045895129923620) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 1062963869859545168) (lf 2483134469)) (node (lf 1026919682631049348) (lf 7379517371482252951582) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 106115490054320) (lf 882790748645785614) (lf 106115490054320) (lf 106115490054320)) (node (lf 15906676933) (lf 114358605185036) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485351) (lf 9372026947921477763116) (lf 7449485351) (lf 7449485351)) (node (lf 44535388872717) (lf 16846340214) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994217999302828) (lf 90170020102166) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 936845489248256140) (lf 117657408552976) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103916265447573) (lf 116561118134336) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916693) (lf 101165472677944) (lf 14295916693) (lf 14295916693)) (node (lf 13724904574675183108148) (lf 129754720993336) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7896026205551489900678) (lf 8855148809891132719132) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 698140414741495816) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 96766150443016) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 7305793455477668479024) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3211601) (lf 1543577607) (lf 1543577607)) (node (lf 3825524745) (lf 116558836432926) (lf 3825524745) (lf 3825524745)) (node (lf 47833655336967) (lf 792718756500865044) (lf 47833655336967) (lf 47833655336967)) (node (lf 6912794663) (lf 90169483231246) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 6346382602065745772560) (lf 112711552835717) (lf 112711552835717)) (node (lf 925745) (lf 7822338320538517733428) (lf 925745) (lf 925745)) (node (lf 8117504253868195217548) (lf 90170356400164) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946257) (lf 8560027923010472411158) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46732801187861) (lf 6346391613663047041048) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 7822338331533634011208) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16577650887) (lf 1044943975603830854) (lf 16577650887) (lf 16577650887)) (node (lf 16577880279) (lf 13288603718) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094446217) (lf 98966515908636) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056363) (lf 936833943771676680) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 738665114269679624) (lf 6376054815) (lf 6376054815)) (node (lf 3227925) (lf 9076843016143592292400) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 368683) (lf 7822230229749414133804) (lf 368683) (lf 368683)) (node (lf 44535120437257) (lf 882790749182656534) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145191) (lf 6494001589552452780046) (lf 16175145191) (lf 16175145191))) (node (node (lf 79174434898054) (lf 9371657637358869921808) (lf 79174434898054) (lf 79174434898054)) (node (lf 132503030833297) (lf 7527136373262611120182) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396644407632368042000) (lf 1130537658029604902) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129454063665) (lf 96768029491236) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283269) (lf 98966247473176) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 131955086458956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745097) (lf 138004279591016) (lf 1745097) (lf 1745097)) (node (lf 2023609) (lf 135256305746036) (lf 2023609) (lf 2023609))) (node (node (lf 103914386137229) (lf 7896125283639350624284) (lf 103914386137229) (lf 103914386137229)) (node (lf 864795044384964764) (lf 698140415009931276) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1585337444088905808) (lf 7674674271766769500168) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3473695) (lf 8707908139066776682552) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3473719) (lf 8781587036667273412678) (lf 1138821)) (node (lf 3557138469) (lf 7527046288075924013086) (lf 3557138469) (lf 3557138469)) (node (lf 11806208975238779568176) (lf 1130534357749841932) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 936823497874341896) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3195253) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 112161729380396) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035209) (lf 13288824902) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429734148748914294828) (lf 9933160468) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 97316511015053) (lf 7822284257551779889168) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339638579237) (lf 116560447045686) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 882806692436803640) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 107763951239216) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171548823) (lf 1245208) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526455) (lf 139652204838996) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 7305577260705321746440) (lf 1827027) (lf 1827027)) (node (lf 70927023743073) (lf 1062939680603734052) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 1071984263253835880) (lf 9463472261)) (node (lf 12215181446) (lf 100066161770526) (lf 12215181446) (lf 12215181446)) (node (lf 11953940561512800755716) (lf 1130517865209397262) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15369543845) (lf 135249326424076) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 3473791) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142112670088564097038) (lf 100067638165556) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 114912724082829) (lf 747687700647411739) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 107762206408726) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 139647641436176) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 1572928) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295802005) (lf 936856485035114564) (lf 14295802005) (lf 14295802005)) (node (lf 134706483601589) (lf 108864805060676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31337759301641) (lf 6715389547731715719196) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 738675560167014408) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 114358336749576) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 8781532981377116962864) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3473749) (lf 4764852231) (lf 4764852231)) (node (lf 3288637449) (lf 139648580960286) (lf 3288637449) (lf 3288637449)) (node (lf 117661167575174) (lf 1130512368053829652) (lf 117661167575174) (lf 117661167575174)) (node (lf 15638257831) (lf 108861181181966) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046280383705464964) (lf 85771570872336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 131953475846196) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898083468) (lf 1130504672680280102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856913457) (lf 747680010105831446) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235091) (lf 86871619387416) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407757334) (lf 117661166649416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 1130537660177088582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 135253889826896) (lf 17114783927) (lf 17114783927))) (node (node (lf 828746454143238280) (lf 100066027552796) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 1130533257969762312) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 8560036922513145774088) (lf 15101321375) (lf 15101321375)) (node (lf 3424537) (lf 1071953476928258096) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 1130533258909286422) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145161) (lf 8707908115977032499214) (lf 16175145161) (lf 16175145161))) (node (node (lf 1187857) (lf 94567664025616) (lf 1187857) (lf 1187857)) (node (lf 131953275011216) (lf 105565330604086) (lf 131953275011216) (lf 131953275011216)) (node (lf 132505178579145) (lf 1130504673351368752) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107217) (lf 114360215797796) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7822230218758660702340) (lf 7379517368183718068248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 117661435084876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101141145) (lf 1130537662861443182) (lf 15101141145) (lf 15101141145)) (node (lf 1908921) (lf 6789149506826970382372) (lf 1908921) (lf 1908921))) (node (node (lf 990878240020267148) (lf 117658213859356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 747682759690207244) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 7305793433487435923464) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 7674737355146901635140) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3473723) (lf 9076843028238220197958) (lf 1204363)) (node (lf 99517413499013) (lf 9371720695450234617886) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806492703664705568816) (lf 10403037198) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7852564549) (lf 78074720927756) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3162487) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 131952938975276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 15570526312) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 7674674278363839266836) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 114910844559503) (lf 7822320286348798918672) (lf 114910844559503) (lf 114910844559503)) (node (lf 64325255864341) (lf 131953610063926) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 936849887965347896) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 129754184122416) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488007) (lf 131951596797976) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622745) (lf 131956428636256) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 6789077433839769534472) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 8560118003799113007142) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 10000375941) (lf 10000375941)) (node (lf 126456052375686) (lf 105563719991326) (lf 126456052375686) (lf 126456052375686)) (node (lf 125908377247941) (lf 1071941932995690510) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986815079) (lf 8781713105571002810380) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321394720901) (lf 6346364587667236257808) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567661928462) (lf 105565196386356) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 130306155323589) (lf 882795697320525860) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144046262788374758) (lf 129752439291926) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14161207443) (lf 139647641436176) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 9371900858127027437632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1130533261996294212) (lf 65426780905495) (lf 65426780905495)) (node (lf 1103514964915290292) (lf 130855037943876) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1261038683667218440) (lf 8855211860285916020764) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564851) (lf 792718755695558664) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 134149546344456) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 8781541988576371720240) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 10134560903) (lf 10134560903)) (node (lf 7046733833) (lf 9371909846634584522782) (lf 7046733833) (lf 7046733833)) (node (lf 1646665) (lf 137998642446356) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 135249460641806) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 6346391609265000529936) (lf 1171471) (lf 1171471)) (node (lf 62126769446957) (lf 116560312827956) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388905489) (lf 1130512369261789222) (lf 44535388905489) (lf 44535388905489)) (node (lf 70926084186217) (lf 7674674279463350894614) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 86321931657349) (lf 7084324427007554584600) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 8855401035659521736776) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150809) (lf 1130531063778312272) (lf 14430150809) (lf 14430150809)) (node (lf 140204310421687) (lf 135255500439656) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1302683) (lf 105563585773596) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 1130537656016338952) (lf 4094074909) (lf 4094074909)) (node (lf 1144037465621446814) (lf 7231916385199915925512) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3391773) (lf 9076680890955053170744) (lf 3391773) (lf 3391773)))) (node (node (node (lf 84122371432583) (lf 3178857) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403915789) (lf 7379562415175108132908) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 137998776664086) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 8559964871516177481748) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854089) (lf 9371720687753653223440) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 7896107283534492270646) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 1130517867491098672) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 134151425392676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 17044108140563) (lf 105563317338136) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772813337) (lf 131955623329876) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 76974940848136) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 747687706687225892) (lf 2056435) (lf 2056435))) (node (node (lf 1302559) (lf 7896161312436369653788) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 828747552983023628) (lf 8523341879) (lf 8523341879)) (node (lf 942187) (lf 9076680864566774104072) (lf 942187) (lf 942187)) (node (lf 3391789) (lf 891820486949388356) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1409359877) (lf 3375425) (lf 8781695128555888640080) (lf 1409359877)) (node (lf 98967590576260) (lf 8855247890182446678046) (lf 98967590576260) (lf 98967590576260)) (node (lf 869299194305118384) (lf 1130494775464869902) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443580645) (lf 90169349013516) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 9371900847131911159852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 15973179502) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080994218402152620) (lf 9076680871163843870740) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114910844559497) (lf 112159850332176) (lf 114910844559497) (lf 114910844559497)) (node (lf 101716973740181) (lf 9371846814931498893376) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879364) (lf 1130533261190987832) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007157) (lf 107764488110136) (lf 2007157) (lf 2007157))) (node (node (lf 6715326495144419672198) (lf 6715326497336932417564) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499763) (lf 1130480481410842632) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 8559964864919107715080) (lf 1663131) (lf 1663131)) (node (lf 3260675) (lf 8707908129171172032550) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 13221666949) (lf 13221666949)) (node (lf 7046750245) (lf 112160789856286) (lf 7046750245) (lf 7046750245)) (node (lf 1026937276696404100) (lf 10403086356) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449927751) (lf 82472901722126) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479126669) (lf 8855121781696298680336) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288702993) (lf 7822320306140008218676) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629957) (lf 1062939682415673380) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017663206) (lf 10067378198) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46731190509587) (lf 7084252369413516525592) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 131954281152576) (lf 1499191) (lf 1499191)) (node (lf 16577650899) (lf 1130538759554515012) (lf 16577650899) (lf 16577650899)) (node (lf 13798732086116386390102) (lf 127556637229126) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10268893333) (lf 7084360458003596869660) (lf 10268893333) (lf 10268893333)) (node (lf 1466539) (lf 882790748243132424) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 6493992579054663139336) (lf 6510338135) (lf 6510338135)) (node (lf 3440913) (lf 8781587024572645507120) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 7046897673) (lf 6715425585324827770924) (lf 7046897673) (lf 7046897673)) (node (lf 57729796874311) (lf 747682760361295894) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 7305649321597894688782) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 7379409277394614468624) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583703057) (lf 131953475846196) (lf 7583703057) (lf 7583703057)) (node (lf 53331750363153) (lf 1130531060959739942) (lf 53331750363153) (lf 53331750363153)) (node (lf 70926084186161) (lf 7674737329858134196246) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117110136316053) (lf 94568200896536) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418967) (lf 9372026963314640552008) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761433) (lf 1071984265065775208) (lf 1761433) (lf 1761433)) (node (lf 9372058511608756486326) (lf 15838740588) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478164980977407000588) (lf 109961632350236) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 137997837139976) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348688) (lf 8781442887394336833544) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522845) (lf 8560226100085774745656) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110511187435657) (lf 3195245) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307651596) (lf 7896071249239915102252) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399365) (lf 11811553307) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023324234301610) (lf 101165002326036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361882121) (lf 7822230214356251344912) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920813158069854226) (lf 8855355989767643299894) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 132506252353681) (lf 1071953478740197424) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 101166210285606) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 47832447000599) (lf 109961363914776) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543157) (lf 1753174) (lf 4362543157) (lf 4362543157)) (node (lf 761883) (lf 78074452492296) (lf 761883) (lf 761883)) (node (lf 115457138711704186634616894) (lf 8781478931584518651940) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572064459407374) (lf 117658213859356) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 891797947766325260) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 8707754990291166740488) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 9076734940747651481668) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155659) (lf 3359031) (lf 1071964472044535876) (lf 155659)) (node (lf 999903581552459918) (lf 6641602572536254922782) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325151) (lf 1062934733606715404) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 8781587002582412951560) (lf 1876069) (lf 1876069))) (node (node (lf 900803498022609030) (lf 3375473) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915728511141) (lf 112161729380396) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 16845832248) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429734148749317144652) (lf 129752305074196) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10035389090457605750792) (lf 7822239221555506102288) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16308953267) (lf 1490998) (lf 16308953267) (lf 16308953267)) (node (lf 1080987069898621072) (lf 1130538758212337712) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085498367650955440) (lf 135251071254566) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 118207768879251) (lf 112160387203096) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974297) (lf 2080894) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 81372987424776) (lf 1810635) (lf 1810635)) (node (lf 1148555360443547838) (lf 8560181053094384680996) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 1071971069114302544) (lf 4630618117)) (node (lf 1368103) (lf 7527091324072197799966) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1130511268139532302) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 127552744914956) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485327) (lf 139649520484396) (lf 7449485327) (lf 7449485327)) (node (lf 59928820162573) (lf 1269888) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 91269531746326) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256136) (lf 123154966773776) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101716973625493) (lf 117660629778496) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 138001058365496) (lf 117112149942421) (lf 117112149942421)) (node (lf 1675403389523623988) (lf 130854232637496) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 1253401) (lf 86871887822876) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 1130485978969063432) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 101164197019656) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 7674728336952530599984) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 2617319431) (lf 2617319431)) (node (lf 7046897703) (lf 117658348077086) (lf 7046897703) (lf 7046897703)) (node (lf 1468229558448218118) (lf 828747553519894548) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040927463) (lf 91268994875406) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552966797) (lf 6641530507245635469328) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477585) (lf 112162266251316) (lf 4362477585) (lf 4362477585)) (node (lf 8707800064226900869260) (lf 792724804284579878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946225) (lf 8707601875600417259542) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 83418980840614172431630340) (lf 6641539518842936737816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 8855355999663247949896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430036119) (lf 1130531063107223622) (lf 14430036119) (lf 14430036119)) (node (lf 16577880247) (lf 127557308317776) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268876937) (lf 9371756723147742019612) (lf 10268876937) (lf 10268876937)) (node (lf 2056347) (lf 1130517864806744072) (lf 2056347) (lf 2056347)) (node (lf 8523603999) (lf 6494001586253917896712) (lf 8523603999) (lf 8523603999)) (node (lf 3277077) (lf 1044931879163985968) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 98967589650476) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 1130511268676403222) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 8560036925811680657422) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 86871083442314) (lf 6641602564839673528336) (lf 86871083442314) (lf 86871083442314)) (node (lf 132504104607889) (lf 105565330604086) (lf 132504104607889) (lf 132504104607889)) (node (lf 12396716465226405969936) (lf 1130538757541249062) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 70926083956785) (lf 101166076067876) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 6641530511650192507012) (lf 7896017195049270280216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 1671244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295834777) (lf 1130534364192292972) (lf 14295834777) (lf 14295834777)) (node (lf 2007273) (lf 16375611508) (lf 2007273) (lf 2007273))) (node (node (lf 121506572181645) (lf 8855355975473992138780) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 10403020812) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 8560117987306438590472) (lf 15101321425) (lf 15101321425)) (node (lf 3490079) (lf 8781695115361749106744) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 9076734941847163109446) (lf 1204357)) (node (lf 29140078338053) (lf 7895981169550786134046) (lf 29140078338053) (lf 29140078338053)) (node (lf 96718788228421268288241712) (lf 1130537656284774412) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047258149) (lf 8707908112678497615880) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3228021) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 116559775957036) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012041) (lf 16845946950) (lf 15638012041) (lf 15638012041)) (node (lf 132507057873101) (lf 6493992585651732906004) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114908697059469) (lf 8855301925681393827856) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579221) (lf 8855401025763917086774) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309199059) (lf 1130511270958104632) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 108863462883376) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834823) (lf 139648178307096) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639129) (lf 131955757547606) (lf 12416639129) (lf 12416639129)) (node (lf 1827019) (lf 7674512142180183867400) (lf 1827019) (lf 1827019)) (node (lf 70927023743041) (lf 6789194543922755797030) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 1071986462277091436) (lf 10000343173)) (node (lf 15436529831) (lf 9371765731446508404766) (lf 15436529831) (lf 15436529831)) (node (lf 11953940565910847266820) (lf 1044920335231418382) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9003074085041038983332) (lf 9396289548) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112709673787531) (lf 3506559) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567661961254) (lf 105565196386356) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 112713566560397) (lf 747687708499165220) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735787) (lf 108861718052886) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 116557896908816) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 139650862661696) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1130517868833275972) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 114362363281476) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759285257) (lf 7527046286976412385308) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548459) (lf 747672307484549128) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 127552476479496) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 882802292578353200) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 4764917767) (lf 4764917767)) (node (lf 7046832165) (lf 116558836432926) (lf 7046832165) (lf 7046832165)) (node (lf 126457260597382) (lf 1044920335634071572) (lf 126457260597382) (lf 126457260597382)) (node (lf 16577847527) (lf 114358739402766) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980976582794) (lf 7822122127965194256400) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288702993) (lf 1474612) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 882796796832153638) (lf 1712209) (lf 1712209)) (node (lf 70926084202577) (lf 6789194535126662774806) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 99516339626131) (lf 86871619387416) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 131954818023496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101255893) (lf 1130538759688732742) (lf 15101255893) (lf 15101255893)) (node (lf 16577781943) (lf 13959692368) (lf 16577781943) (lf 16577781943))) (node (node (lf 237595) (lf 9371765730346996776988) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 1071941932593037320) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 8707610875103090622472) (lf 17114587351) (lf 17114587351)) (node (lf 3473689) (lf 7305793459875714990136) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4899086345) (lf 3195235) (lf 4899086345) (lf 4899086345)) (node (lf 26941055082509) (lf 7822239236948668891180) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 1130534358420930582) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461640) (lf 82473304375316) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9346855575561) (lf 7822194185559232315408) (lf 9346855575561) (lf 9346855575561)) (node (lf 1080969475564863632) (lf 9371810780636921724982) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 114912724066449) (lf 1130511270421233712) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107185) (lf 127554355527716) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230220957683957892) (lf 7527091320773662916632) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 131955086458956) (lf 1515577) (lf 1515577)) (node (lf 1843353) (lf 138004682244206) (lf 1843353) (lf 1843353)) (node (lf 135256306679992) (lf 8560036937906308562980) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 990895282651873428) (lf 131951865233436) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523358271) (lf 1130494775330652172) (lf 8523358271) (lf 8523358271)) (node (lf 876645) (lf 7674728314962298044424) (lf 876645) (lf 876645)) (node (lf 3408169) (lf 8560181070686570725444) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 80273610948740) (lf 3506491) (lf 1044943973791891526) (lf 80273610948740)) (node (lf 125906229502117) (lf 6715425577628246376478) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664571351088) (lf 16845488142) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7852564517) (lf 6051171644292049518604) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3211639) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 1409068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 16846225512) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 7305793440084505690132) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97316510998665) (lf 8855337954478412857360) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987297813) (lf 139650191573046) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771796639890) (lf 1130517868027969592) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577880243) (lf 130853695766576) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171532423) (lf 139648178307096) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526425) (lf 139653010145376) (lf 12953526425) (lf 12953526425)) (node (lf 2056403) (lf 7231799291609604079624) (lf 2056403) (lf 2056403)) (node (lf 3187075) (lf 8707691956389057855526) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 11074117765) (lf 11074117765)) (node (lf 3288653861) (lf 109961766567966) (lf 3288653861) (lf 3288653861)) (node (lf 1026937276964864197) (lf 1130534357884059662) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7047274567) (lf 1062926486464200716) (lf 7047274567) (lf 7047274567))) (node (node (lf 95117487743109) (lf 6641512492847125954576) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 9371810779537410097204) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 891802896575283236) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436268774) (lf 130851950936086) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7748434236364146507923) (lf 5829873772398985314328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 117660629778496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617996332616565440534) (lf 1071964473856475204) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023543) (lf 135253084520516) (lf 2023543) (lf 2023543))) (node (node (lf 1261038683667202056) (lf 94568469331996) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564843) (lf 1130500272620437512) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 135249057988616) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 891809491833110576) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3539287) (lf 11208302727) (lf 11208302727)) (node (lf 3825606665) (lf 131951999451166) (lf 3825606665) (lf 3825606665)) (node (lf 44535120453701) (lf 10403102742) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 9530507278) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080514063) (lf 6641539514444890226704) (lf 2080514063) (lf 2080514063)) (node (lf 62125695672337) (lf 9371900851529957670964) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 936839992360697894) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 7305793441184017317910) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516339658901) (lf 7527046284777389129752) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 117661166649416) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843415) (lf 1130534362313244752) (lf 1843415) (lf 1843415)) (node (lf 140204310323415) (lf 15570305128) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1269907) (lf 7527172387765978988572) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 1107970729612066824) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 7305703361494888349704) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 882806690624864312) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110511187370119) (lf 3211625) (lf 110511187370119) (lf 110511187370119)) (node (lf 90671650296583557193433100) (lf 7527136367765052981292) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638012103) (lf 11007123492) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 90169885884436) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 6715425569931664982032) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691421747) (lf 109963377180726) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353737) (lf 1044931880975925296) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 135250937036836) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 17044108140551) (lf 7822284261949826400280) (lf 17044108140551) (lf 17044108140551)) (node (lf 4362543159) (lf 1736788) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 6124949611188743929864) (lf 761939) (lf 761939)) (node (lf 2056427) (lf 6789194542823244169252) (lf 2056427) (lf 2056427))) (node (node (lf 10551960965571011592206) (lf 8855392004271011168284) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516127) (lf 1130504670935449612) (lf 516127) (lf 516127)) (node (lf 1594336947366314084) (lf 882780302345797640) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3440941) (lf 8560226106682844512324) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 2483101701) (lf 3408193) (lf 9076843033735778336848) (lf 2483101701)) (node (lf 125356406571173) (lf 98966650126366) (lf 125356406571173) (lf 125356406571173)) (node (lf 106115624304824) (lf 1130500273023090702) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 96766418878476) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488437388) (lf 117659287601196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 16846274670) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855504637150434525356) (lf 7674737328758622568468) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 792713258540826760) (lf 112159850332176) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 99517816152213) (lf 112163071557696) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544200348022960848916) (lf 1071957876786708536) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1675403390463279188) (lf 108863999754296) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 7895918115861830975622) (lf 7084261378811794538524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499755) (lf 698136016694919176) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 9076473698983914684424) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293443) (lf 1044926381605847078) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 13221798021) (lf 13221798021)) (node (lf 3825606695) (lf 7896125284738862252062) (lf 3825606695) (lf 3825606695)) (node (lf 1026937276964839556) (lf 16845537300) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7449927719) (lf 6051207674188580175886) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552868493) (lf 83572547584016) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703085) (lf 109963242962996) (lf 7583703085) (lf 7583703085)) (node (lf 121509793800333) (lf 1062939680268189732) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 6125057705276382412822) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 7379400274593406222360) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 9372026958916594040896) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134423) (lf 107762542444612) (lf 14430134423) (lf 14430134423)) (node (lf 13798732086116386390070) (lf 129755660517446) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 101715094462601) (lf 7379508363183486566428) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466523) (lf 1130511267736879112) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 6789140484234552836104) (lf 8523620447) (lf 8523620447)) (node (lf 3457297) (lf 936845488106897456) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 10920724719606016802824) (lf 7084360466799689891884) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 44535120453641) (lf 792718756635082774) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258185) (lf 8560027918612425900046) (lf 7047258185) (lf 7047258185))) (node (node (lf 87420906365063) (lf 7526983229984559317008) (lf 87420906365063) (lf 87420906365063)) (node (lf 62126769446929) (lf 9372026952319524274228) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843385361) (lf 1130533259983028262) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722499121) (lf 8560181045397803286550) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 99516339626117) (lf 6715425574329711493144) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 139651399532616) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101239497) (lf 1130534363923857512) (lf 15101239497) (lf 15101239497)) (node (lf 2023669) (lf 134156391448686) (lf 2023669) (lf 2023669))) (node (node (lf 10478164998020038606868) (lf 9371846795140289593372) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058221) (lf 698136016963354636) (lf 12685058221) (lf 12685058221)) (node (lf 1585337444088922204) (lf 792708309798223880) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3359007) (lf 8707800052675719594040) (lf 3359007) (lf 3359007)))) (node (node (node (lf 684626317392527492) (lf 3244397) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421238059478307602444) (lf 105564659515436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035269) (lf 11812429872) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 107762072190996) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398541) (lf 98965710602256) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282405043) (lf 112162400469046) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653896) (lf 1130534360165761072) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367919587536) (lf 107763280150566) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 47830836371475) (lf 7822320290746845429784) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542169) (lf 139652339056726) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 6124958618387998687240) (lf 680011) (lf 680011)) (node (lf 115457138711704186097745982) (lf 9076626836764408348708) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 105014031999119) (lf 9371909845535072895004) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 1130512367516958732) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 9076689871766028861448) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 936856483223175236) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p31909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x457e01984852211457604980e4a2b7015c042515980fe003407251578f3220da1abc35722ab195c11746a58b721a92880c655220121264518848a2a71f542065151a17a167c09ac1350a2d0d8631b8446846b01841b08234a29f0d54835514d811e167a893c657224d44ce0e291328a4b14942cf454b80c6152c228514b80b2113a84fc5bf213d4526379866e90fb228443e51478066187c86685690109451630a851b0e49450e1398613095213028a0c1c72265448630f9120a27f172c2f551218a5a4482408c8a710220ea289ec40108411a7e30d86750dd61a7a89dc6030d6d44e60e3802f010144de325847b089d44d63a88368a26700bc04251318b6e07b2897c5fb0d6d12fe01c84be864b0c9418e83c8898319cc34444bf898210ea257c4bf095e167a896c63d088d44ae35991298e861812437c8a110de17da419c71f0f431e844194895913e2252893c35704654496010842ea11319d435b41bb83764222868c7c10fc120b6868882ca24300f489051238c9a4252890c4830879447e0e58086a23b101c88dc5d30409446600586290a5610f288bc52d02d1445614682830791444e8368836a22320f488886628a87163c261453f8a8614fc2cf511190ba21ea887c471219541f6032907ca21b18a429590cca217190429a8448a213070402a808486d7195402c845086d30da41da836aa20f003c005819ca20b002c0cf510380be113a19dc74b0e9a068219bc33b075a0cda835c06520d544062a2844a8e7b17dc39e886f1142225a87fcab521fb0f341e78a66a1f716242c184050f0d0696016807f002203320d0c1a500260682849c74d212543e687c90fb1dde094479150fb84aa097477350f99b5e369c1298da0a1ef3d9c77c83171d1943d601b821ca1e70fb42e090aa92d70e041b9837d12d543c609681668d4b0054059904e8d431a942fd86a08ff322243fc50ef84ca0aca112c62d0449081e1d883ab0b9a081a7f0c12d033d3f7e7ee8fe10d823f7a41ac875113e20d422350ed825a05b2875c163066943a604680e4a1cf023406647178e2e0c227decfbb1f7a1b047dc505783aa415c2cf42358cae08d240cc8b1075220a440c50e5869222ae455880b913a202a871c297053e099c06541f183a607c2287c50f0e35438643b888d9142223286fc267002d437632284469123221444850db807a05a286cc6530c09435e09a853f0a2d435632990d380ae08c2868c8a10f61433e86388428f5f20d444f87ae9097227442550cd890a432e019843ca19318143ba87150b3d431e44f8834a18b43148638f03046e3bba863c24f04863b8a862cee51e2608f477d50c38b16167426250c180aa020285ec775217942fe3068463085942f6388859ea17742ec07f80f11c9d42ee70a80f91c4942e6096816881a7174c2038788819f033c00680d2a16f136408246bb88061aea855d0ab0bbd42d63b985cf0eb61e1a859c1d107e605e40fc50b18cda13b438450af88021dcc3a18786a15b1784855c4132153219c4348824840b075410250a78b962e525cbc5a30bb52e563b984010f112cee29c87a70fc505c659d8b950f1e2e5a0b5c16b001e05c2212c031084718ac1948222811310941d58422810f022400580868f3700f421c479980121e6c3cc50a58cf21262851c08f095a033283ac06320e942863b987430f0e163438d509f8bc21dfc84ed04310bd426e43187cd913a1f3283ac54b20e9426630f8436a12f1884337509586aa08ca849c4050f0942463268230a11f16d4264508d85fe0d92845c03d02d9422609681a28f171dcc3c55087807e005a25ec625097a10da3d0c7a1112530d661b8c350b3d4216316803f087541e642e88328fdb151c239844c8fd3192c22747a58f4a1fb2389c017012b076404a4321864218ac38987348f571fa42f087ab10d51f7e83c87dea107217c2f050818cea1aca83fc773046a194c32b878aa0fb196422750378b6640da83dc3e303dd41e6453885ea0ef05840a8801683df16dc0f750758caa114a833c1d320cd41ce1ee8420a0e320bc3dcc8990f7141960e990648f8f051c41888850f8d21fe44c887ea0df16c4262506d914220b2835c659046541a643f8899105d213e453884e90ab1f0443047f591461fd2428c86910a91e9e3d38850a0cf16e4832c3dd03e140e62dc90388f0b1dcc3c25063905a228443b506183aa076407148878cea1a72374c8870dd122962fc85fb0d65221e45288a7110d417e1c8903ea0bb0e741a4505b818607c282cc23d1ded1eb63d68807069121b61f4886c8fab207c3e0c8a30fa91ea63d487c0a0af04d410250558a1614e2829c0c5042a0a72828c3e102ae105a827c1f103da0f840b6486d85ee0d2235dc1d50316081235cc629087903a635c85ff0d75039e073801101d1103e458840f104f1eac41347978f2e21b42fb4801911220023fec8a70ff941360968016a09707541035049903a411e45387dea08b22bc3f3c8690fcd410e45388a4a0830eb41b2503f87b2106a81ec3df052d40ee20988a5114e207281cc1d3018e40de1f181f0a06b0fac819c3d1039e0aec209809b104a07843d487da8f77073c04d81e1020a1f5445187ba83df074c0ac81ee882f074c0f74415882e0e6c20a45e5839e169c1e881de8bc707442e083ed03f115d62f285750bc540c61bc83e90829) (ReplayFast.packedGroup 6 0x14b43cd452f807a14ba8bfc03922fd479e31091e5864e088a8f1c6190859462630c918888ff1bf423f866e8cfb125433e51e185fe0d9a8efc0650461477608d86fd05e5476e8ec82310bf2088c110831b05020f241a9822ca3b30a1c191821ca3af0a041e451d58c7a012400d80fd0f5e111a8e9c04321ba1ebe3d78072a36b072c8da51d18f6a029a860c1c12181473e22b8050a39b123c0189108a39718ac11151a3a346020a8e4c5f9089d471e05f84c6830f061c09b51c580ae42428e1c621044147060dc807ea37f18b411151bd8dfa19ba8ddc62d044146e61448220837f01540df807ea36f00c410e51b588f202128d9c05700fd44de02c9136a36300cc2438082a35f055c8d6c3e10b72105a838c4a512fa41c405344cd90120d22263c4c70b0e1332722c12d053e3f8241ac40306cd14a631b88348a4b14a429246458c8a39128d5c38b0835210e01384a5108546a63fc83a89087139c422884320da431c8c351a78cae08c28d2c3070a1d444e43b86629dd744442234713a2264372322ceeb009a3bb4322871300ae115424784851dde3ba431b860d088e431c43a889b0cc61b2c77951a38ae201fa7c1c5ff0d353bae7c18eeaa0c7418c33151a187fe10828ccd19b12f9464625190bea31f42fc8cd84e6a2f3014486784e48c8b191424787129f0b10141e446459f061c4c77684851dc611543228eeb00a2431c43a8eef1dd218347c28662a28f1f042f25081875e07c27c3c6090dae198a7c2c6e11df13e0e23c87129deb101c72cc5d3209538fe2d884c295eb433c2734a3982a604da4bec02722f11c4e3898f831cb225f47524a378c2a10ba4beca3712f928965128a3902f22bd2512c17d02f6289251bcb4d02fa05ec5798e3f146d39861d5836c9cb3451c3b68e589cbf00cc30f843a9cb33b9c8a391950e263e0c7528eed234244348908ef5066e39dc0d59080913b163c2f546458c7219147c347138396071c44e87131cb21d9c8cc4e59839600b472f8e17022e3b9c72c8eee9cbf072c7738eef048e3b8a72ec3dd082d396e1ff82009cb309647724e3f8806080271dc301026d2276776889d2345385e02b8082913b1c4c016918e8f4722747bd8f6d04863dda389cf831dda46440e381cb234646543898e171cb638fc71d8e591cba1e8c72f87671cc20cdc18a851b0ad22af240bc5b903d91e8e02788168e2738747768f832322071c8d18f85232a3ba4752808b004e12940258b4d122601e403a8713146e05fc77587950f4620ac41f9186968b146c5a251a3a32a468677584571dd1467e8898448a33b16542624817804e45e431b8816a33720544175191a322071c0e5910d23330cdc55d91991dcd1c4e101858d0e25466673b83151de9465e2e682028a5f14bc35c519580b211328c9c05911114646019918fa28e187c2b4843c8e27080410183b5076e163c09b8712a31b174c10451479dda463402c9146a31b3bb42269146a317125c04a4cb9996e32e42cf5189894a10b28c3c42d0bda111a8c2c6eb0cdd3e0e02a8f83221200bc019800f0382067c0d18403209616342c185cd0ae61d9c2984f83a30a0154884800f0346067c2018eed006600b47c18eed2096160c2c784c516863ba42528e1ca30b3bb48848033005a3e0c03c89131f0b39140798e1c9f0701542268f851f0e118c7c1517b8ca21142820d041083945e625290be9f0b117422b8f84a2eb189421d51479dde117477551438156005a840c31512c9416e201904f8b9a412a453c6472101228e2d983e103e122862d981ec913f172c2d885ea913b22747bc823f1edd227612382591ed5226e32982309133196422848898c961142442c061045921ce0e9904e8f770f5c3dd48718906451a436c05d22f521a6016917890cf014c8ba485d8c8e452242dc6c72285077e0e781de83f707440fd48598b72416a0f0c1cf03c1078e0e781e283b7073c0ed41dd839e0772414c37110d907f60e881fc83f307440fc41f783a207da3c0c7710f011df63b8877c8eff1dc43bf480f9052203a3eec8290fb91f0e41487c2903721a443347d190d21f423d1c81b0f451ece40d87b28f3f21743cf483d90ba20f2420c88910811efe44487be900b227440247f1913a1fc2401c8a310051e76451879c8b03229c2c04807914e201a17ec88505f9211e442889a902b226442347b791421eda3cac89f0f2917de43985f6902721c42fb458190b21602401c85b0b010ea640a83a88f3b204c1d442fd90060bf2004c79d00111e563ca80088f3f1e7c00447a38f4600228c1c6030d3944c60e99130a25b194422550dd809a44b2287c7750a1d014602890dc8fdb018c3f6509580c2425284bc64d212d40de0e99036826f075c09b471b8eea1c6a3c1c7730f051e1e3b987868f131dcc3c441eb83a607aa0f6c1d303d907ce0e981f28cfb1ddc33e420383aa080a104c1d5041108060ea82008a9719542a5512380c2448a8c0c05d212142d620290b481a71dcc069517f896e10ea8bec183002d45ee0888082a2f3045c03f429f81ba005a14cc299075e0a7a8bbc479089d45d6088807ea2e71b0433151718222447a8b7c015019145b602c916b8ca2113a8b4c4790a8a0daa8b3c6750d35205e8898446897f189425f47db8fb60ea44348816a2cb015c8935163838e00bc8ad5161892e13221a8c3510791)) (q (ReplayFast.packedGroup 6 0x325423b87e8a6371db45dc53198c360efc2cc86750c0a1da43b1871aa62f31fc12082570eda332a66bccd7199e32bc252826f150544ae980912b19294c5612b8d1899c333846355313803600845fc512ba25631fc9789312921f23c447482bf121d23c615d82c911e14c4e8488c1aa623093412b8cb2a61f0ec41df921925ce00ec19a530b87120cd2895ca890cea1bb4895930b2611007e00f801b17d54c3694a86b2a617186c34e5309a6023252895d30122563252983d0c70a661122895d12b15121bb433a859307721e1c982c6470d6544ae54486750dda0ec41e182950c4e191c8955303978211645de4d2da606119c2348d2ca6072f142318bbca60331fc12d8ba8a5ff040407d8c008893012422452fd83ae074c01d8168a5f719d486c47af8f5e442a8a7c1d703aa151c0cf40478092011c0228cf1198e453c62f51e584ba095467591e519614be6312847d25ef12d421d50bb8ef62d22603c5ff0d452a265448c7e91d703fc25288ea9513301c64c4a61811603c405349af991a116464a4957a5f200cc018802f25ee074c4d792eb23fe42ec4ab813f028229843998a88a17701e485d88eaa5f300cc018802f0ece4bde0e989af0762162c1df8599067214c4530814515114bd61268cbaa5e712a4233842c9107220c83c842ca5cb4b9401f803317594b965de8031196933861aa9106986b075c0ea81a7035e06a46598c5b06aa0672603cc35180e338497252e98b824b02620c03d18814b965d692ed04b608c43268cba99c3301c61a92ed049a093c118864d1791301e6038be6997b07640ea92e8980f162c2ce92e70066132c1d883c3053630d4603803319c232f465a4ce18066093c11b8a87095234c48488cce986b162c2ce81d903ae421c26592e700620ec41e1829b186a2e6c1208bed0462193412d8c02986b09cc61a8cbd89522a1a61acbbd0482333c118864d04b634c2603cc3525ca301a61ac26f04e632f260dcc1b054e0a8c6704c1b8b3a164c2c5859918360a9461a52f183b2075407552ef87da1042976d2ed046e09345d852ed995e09045d652eba5d6093c1218caea5d732ec11b8cdaa5d3044c07052e783ae076400b52e584e22faa0fbc17b03ed4b8e32c91dea5c30ca410f52df8146078296ec68f0d2a181296dc80b10414b663bb86790b3d4b5e2db8093011a167c1d981f0a5ab169c91d41978326065c00b48038b7e1dc40e785a710050b3e167806b02114b4e20185d103320812968c5bd0b7e2ce2967c5a7257d4b36201818b04014b2e2e8818d04054b262e8818d04094b1e201819504014b162d392bf10aa177a961c5a7257e21542f047c38f8621aa960c1fb04ff1f7c2ef427b84fe0e7c13d52bf87ae026c0f04ff79fee380c22d9008a57b115c2328de29ee314f42cf4dc38a1614822bfcdc31f1209247b8449d8afe127428f52bb8e96173c3c3415982b244c2950c3e125414ae62d99050a56f02f40f652b588024aba959c40108354ac61cb928aa55f0f641c8841ea55b017411652ab857e099434180a304f94aa61328229055d4a9e2a5889906c94a961fd85c70efd4a8e200841ea543055c0f546e989ae1ba294fc62704414a76098929b8e2a145a926c2bf249922ae45587808fe720443f98278a5330e4c20f52978c4e087a94ac74d0f0d4a4e11482aca5230f7491f528f89e2227a946c13903d54a2e1ee841ea51302f4833528784ca0afc13e4813900a1fda2e4c5c90bd51e7e3cf8812a50b1d543ac92838d2e1a44302528187de1df28d5c3fd235549fe4288538a27b0b8c89e525d87c602ec0f5814902aa488c2c38075002e437c92e8111012949ee05b927aa4fb1aa43bf527b815a005a93cc2ff066949de2c784c8892f125c2649275898a49ce312843ca4e3202c3f1526f8ca608ba936c5b3082d49ae4378836a4c70f8c9315269a0861dfa933c511026d499611d8f90a4c716cc911525d817607ac92e829aa4c310041ed925f872e107a92ec29502aa496e3138222a4b308a41a35257817607aa92ac2e32495494e09c8416a4a313f45c1524f82ba0cd2926c6a90dd1492e1cb8088a49320044065247864e00ec11152458d3202fc14d46e98dd21dfa921c3fd071a106a920c801055d20663b8873b05ee206291fc3fd071a107a91ec655089548ee09f81dea473441c884523786720ef414b523582c6105a919c3930111206640c8780a46316cc72e522f8e761df2916c3d30b52028c915c14503c548a645291f8a44f1934117485190a222ba912c4990b3d488e05d81f08f971f043e5503f87fa0e1481f52218076087290fc38d011148760b9921b8e6e0d9a90cc621043d41962d99064a42f2a545b280a313dd485610f821d0bf2002c11852138b6607c2908c0630899483e1fe838b083d42de04f80d7057a07ec85b920d8f7e1f92905c1b91fc148263109193806208820f3c47b232505be01a816f03a6079c2cf504d80b64132097c12f0611481e33d83c887530acc40083a8a40b172c3c3520380be45aa51bc51b146d4806316847d22fd47fe02e889aa277180489d51fd8de219ba8fdc037044147e6323866ea3d718b48f551e78076479a8fbc5d120950cbe01d862b065e088a8fac039087147ce316803f087d19ee33d826aa3e3167c8f7c1310a2d47b6096832702d947ae01f843c8a83150429d859ea3d3) (ReplayFast.packedGroup 6 0x1bec63f8c15054e3272054c0a9192113960e98c1517ce03cc5de40a9815230545f380f3125502a65f08a8915861be435f80a9182a32741558c78815303b402b92e315722f9c60a8c8d015213946444be182422f82411c7f910452f8657c892a97bf330412a8d5c977b233447680a312392be657c8bbd01de03cc5e24bbd973603dc6004ba581ae292a57ccb9f17be03f46154ac380f608cc561805700c201941ab812315f20b044854af98b2616642a68c5f19e2341429a892495872a2460d8c7e95131bac377807b2612015c543cc7f192a090c63c4a8383ae074c88b49af87720efc1cc876506d9255e4ab8cc704b6336a4abc241049233da475c22915f120b630d864723091e665e0845d26064be45e2469f8ca24222240c49f0b010e6e30d866e846701ec63f8be701e203ec60a805317510266312803309024bda03dc09925ce00c403d882d18fd02a64d78c8880f7325403d809918fe2a2430d86f7091a19bc323864d197a306a03dca8900f602a4329869f0736354c3cc8232873702640eb81d907361a7c63f824f1dd91a7e63f869f0132075c0ec8017006220b61278c768d3f2a2403d859d0b16026455c84c50152194c119879918fe1a7c1e181d70762076469884a5002e00c401782951976313c13789568f33194c33a859307721e6234fc07b0152194c54486750b260ee4119869f18061e66375930c8d3f31fc04c81d703b20e6c1278bea8153324404c81d703b20e6c63f80990f3202a455c83c307620a542ce858b098a2a1c34f84a515051a7e698824f196902a6054882d15721a7c4758463180609bc65d48eb95721a7c4758a8397d6093c60148eb81fe09bc2528cbb198246644eb482d980209bc776469f8d3e2fe23ccd09100f511ee252882c8857075c0ec8017006231dc1258c8480f731fc03d842b01322ae423d845525d616742c9858b0b321fa4475447b98fe1e641e1807b076210ac14a80990b3a164c2c58599098a4bac541847b11d723ac6694a83a5d616742c9858b0b321fa466b88eb846e32e23ccc42b0f3231fa03dc42b18fe01ec3cccbed046e2faa03dc3c325e216741d8842b052a324404c8c7f0b162b0c55c84c50f3212949738ba504de2a0c03d88ea974b32bc1518c189573075c0ec8ab89587075c0ec84570f322ae601980168f3330941518cce8d3f09bc65a44e5809a210a215c1d903ae02641cdc031002d02a601892e6813344ac0548bc518fe4c0498e809904ae1db468a40a9885602a400fc1d703b2007c8439312815310ac98e839b17fa117c63f912b25fe02a424d8a892602026430d84e50c7a302c33a85ed8dd61a6a272c049088e09041268257107e2fb45f58bf50f66479c891807317c206a45f2439b885602a424d8c7f260244ac98e8099151212941cd8d2908be139434f8241049a095c66785ed1969139663f930122564c7404c80a9094a0e6c272842b1a52117c54483c307620a543cc86eb0482095c66785ed9a1a479c89185ec8f330ec41e1829503ae074c0ec89ef169e005c01d821518922b342b8813f1315139663f86e71a7d0e6e2158c7f225602a424d9301263a026454483c303ae0ec40e981d9210e0a5434f839b242e1b4c1268cc0873707640eb90870b3a164c2c585990736126c34f83b90b261e240ec81d7210e074c22f84e504de028c6608cc513e61dec9769311224e330a272c66d150910ae0548c7f22560f0c0eb83b103b207545cd80ff094a2ef48438295175a09bc47680eb024502a65448c7f260244ac98e80990b3a075c2c581d9015210ac5d69087098a1e64272482d88ae009c2738843108a00143db80a68f331bac5b286e717b513960ec81d5179e0a9c0758b9e885731fc0548b9b263a2f04980912b01320f0c1d885930b32082c137829504964bb45dc9123224e2e942a68bd70a6a2a42054cc7f263a16740eb85930b1616640ec80a908be119469490870737093465c40a998fe44ac980931d013202a412b876d17e902a663f824d0f32006c63f912b25fe4c0498e80990b3a0f0c0eb83b10b26162c2cc81d901520a5465c804904ae4bb4988882d2246449c41f8c5b0a9a330c3d9853500e62a2c61a80171882430a054cc7f22564c0498e80990152095c3b68d1081531674895858b03b2075c84384c50f32006c63f92ff009210ac41b8839107e1edc40a87b314c202a403981d903ae075427384e50dce169c5438a3d0b82005c2ef821525822184561839b0f8248ea215d12b0f3231fc97f9301263a026412b876d085517b669b8c4918ca06a48ea442b809207640eb9087003634341208ccb15721ec44228073085620bc3dc8a61184247fc4eb8d1e8857069c0ec81d7210e34340ea842d085617b428c844925fa14cc623819f0352318255cd06d230d275e36984e6905b16742c9858b0b3232e46598049105a448c8938c5b2216330a416c051195d1e6615c8c7e813316740eb81d30b1607640ea8c031792354c6a2801b25fe117c024931f105a09bc65d9087098a124469889d70132005c01d8c4f027a1ec4039824104ae069c0d48cdb19c2346209ed06d0f3204f4215482d98062f246a98d4525fe4c7c024845f003616740eb81d30b1607641268cbb210e13142488d3113ae2a0c00b803b042a313c55c813f028a01cc416842aa63f075c0ec84a51a62421c97a531da602))) (q (q (ReplayFast.packedGroup 6 0xa4c03d895700ba011c12d8c2f04660a9c6ae4047833a31ac4ab8619052601ec03080468c33186467b82551961186612d92f4846719d40ce83bf0b32255c3298619212a011c12d824d1976189c149807b00164364111832906ae1c6a023c19d0c322a2462f8cf119ee011c12a86371962111c3138293107e01ec1198bf10f66002c00d807323ca06a462246198c32097412d8cea8c334c5467b419d8ec206722cec389072a06820cec59d033a2ea432693168b3b1674149807b0016470c30d82230eda186c1d883bf0b321d9c38d83350c0a1a441cd85650ae24bf2149c037052516760ce859d176a2eb40ce824b263516760ce859d0c3232c43b693108c3309441268ceb06ae19c46848cfd2246317c326861b077e16646828bfd0ed218ec3bd8cf11a021c6c29a870d0c2e1862338c64d2631186639e86710c0916769768cc7196208ec5da4593807630922c5c03f1849007e00f8c9889cb2244392420b8dde32ba054c0a90c32316a054cbb9135e2f2200fc19d07620efc05484e50c4e3094145803b043e0cd43b3820b1586007a105ca8717922ec41238bb8803f167400f858b09ca309401f8037098a0064005803b0516082c054819d1136164c37c87991a2a09746a947998f3230bc12e8c208f332be42ce858b098a074c02187991a32300c6988c4f0116129423281af13c201cc09e87b08f332be42ce858b098a074c12e8bf502422ef237ccaf900322f149728b9b179e12945e486cb1a5a463a2c9c28b0df21a82272c0a9033a0ec42c983b9077e13943cc8bad177226bc5e486f90ec21d9c657878b17ae0ccc5e98bdb179e1dec1898ad08f33007c0ce80a909ca164c1dc8af518b6345437c8761195e348c3c58d250f32347a57ac01f033a02a427285930772094430c8eed0df21d84657878b1986331466087998ef61b3c5c244e598c22eb45d88239177102a600f819d015213943b68c2a89cb16742c581d903aa30941458037001600fc26284e4815302a40058c250f321be462447998eda1e6414780a90016309400f819d18ba2f9a3ccc0a900163094076801f033a31e424d876d17ce019402e8caf0f322f7c60c8c9115ea3bb412a8d5295eb117c86e8839102a139c3658c948f332f145cf8bc9179e2f043cc90dd0d962bd263cc0a90016309400f819d03a607640688c5d0eda2f9a62ec05d024102a600f81d703b231e4612828b006e421c62e86a105ce02a263cc76d189131960758120950700f45414c49833a30aa5f3cc4917ce2f2262ec59d0b1602e42624c2b98ba2ea200fcc6b1966007c2448c65189230ac2fc8230985732cc00f848918d631946248c2b09de1bec7c1823098cb30ac00f84ef0df60a2c350401f996631ac615811b18ca189c612828b0076007c3b68767261d007e10f830b03b2075c843801f1912325461e824904ba119c63c8c85224e4b846518ca10e1a28dc3d0c7a1228931966328c6a996731ac0058c251966319662e876d18c932ce635800b184a122462e4c19985e095460c4caf8ca64222648cd4504aa32da635c19d175130ae0ce8ba90df631ac3138c25051600ec10f82f307260ec41df83350ece321412e8c94950f2a1c6154c6b98ba1db42448c65885631866308251048a32ba630cccb047632ca62ecc7704aa325262dcd1904aa32ca30cc25d0c3131266248cdb047632ea624c24904aa32ba615cd190492332a5f3cbb1047a2eb2543c25d048a336a4d7c25304ba2eb230ccbc904a232ea215c6f90c9a0e6a149c627052608820cec19d135e1be4215864d091e0e6a215c61918f1067630c8c7900ae06742158c7e8c330674642823f047218624d7c19d190a325412982590c3331dc3f58c7e833b072c30c819d135e015c02a8c5d18be090c3b68c6a935f067403d802d25cd06763f5861903ae075462b8055033a0d5463047eb8062309230cca87001600640198031005a00bc03d89af0bf617fc624826d0d222f9c63b8c890c3230ac64884a518b6084c3f5907923c625f422a866f1929316e61e83170ed63282624ca87001600b403d89af0bfe00c40198c2b189216742c58c64989301ec37c8cb4935f2a1c005802d00f600cc2ce858b03b207544d78c2b098a312405482e709cb324407084e498931674019858b005a002c03d8c651857047461549af950e002c01889af18b608c40438c77091e312262dc9af150e00b4018800b18b602a465c4c5b810e123c62d838d045932e62fc8087150e00b4019869b0916430a4d7ca87001600b403d80330b3a162c08e82e105ca13144d785f90d3526be543802f0062002c0b983b1077e08c434d8623067226ba543ca8725cd32d61188c5a98cb13143504a8780ae2a1c630c76d18b731dc624cc79047a3252543c627184a08841498a86988f193c35b4c418cde30d62ff869c950f01ec02b876d150d30ae2458086984b0a2c94f4c1b8eda0cd260ac6212379302e22d844698030464016808297fb19340328477089d2fe6030835504592fb62e381fa97d7002c0754be5a33610b2561c1d903aa2f92054c1d903aa02a45618be580ba03aa561cac301521be45f2811117d52f960548ac30df22f945f5cba9192a092463c4be580a64182561cac301512f868248410958701ec02981d5158604a40734ac380f601740298ba90dee255a544ccf708c233c2054ca890152) (ReplayFast.packedGroup 6 0x368c11e8da0a68f101c88b467b80160392048c0910cf54d161e78412a6871f8c9a0c7cd036534b661783e103a616e48d788590d4a34b465a52458806491282ec73320b947ee99f91fb066147562e383fb208e410c8ea5295880a4a5299fc3310c560cd299ec6a11e29330617f8cc0a6771a9c383520ba4161dba99cc02f02d109f6897827ca66f026c99ac26504ed4cce1fc86a905654cc61ff904aa65f17440cc8208a65b44bc13b532b84a63e428dcd1b906cd4ca66e48dbb04a63732993c6b10f0919f6357867ca5d74bac6d38efd04923c8a290c8490a414c9632b876ea6431f5420852658a162be62e28af88f971f2c0db4f798b564c826decdbd1ef249946ed4dbd9b7a092412a8f6a90f321fc43c53238b560f44990c14103bd4c7e11e8efca63b01ac9874dbd9b7a08f46e3531b87fe107a35ac6530d694c661da841ea62f00441165315813a0772988c25704b609047ca4745a6221f8a395c5130e8a1cac6ae4d9f8e7605f46cf51d787f6171c8eb92a4a62711646fc53118f9a06d2987c2c30452371a986c20500b6412a985c3df02be03040f5530980fe4c0401781eaa6073bec72482ab1e2d4c06016807ea5ff4bf45dd825917954bf65db8ced04ba33e297dcced199209145db52f7805a0202911d2231ba14bd66938d6504ba2f728dcc65723710386029807f001a0382874c05321d1390e06b817b1c854bc62e283fb179e06048eb52eda5da09441228ee2a5db368c11c8da0a5d74bac12382451b5d4bae781825d1b450c7e18f83c8a5cb201c3e9515980a64562970cf991ba209447ba52df84a63b8a96bc2ff0e9a0d9294fc055034549f693791550f0949de00781a2a08b4114952525d900e1f22926c74d135d49163a8819906cd48ee0bc834899a716dc66952358b8e42ca917c00b0459488e6e2823d1c2548760be873b06950ab615683a70689485e1808332a41b47fc1b2468d877a0ce2345c75b0f1517be34685ef0d1519f6347867ca4171cdc3538780a3cb1a6414c487181a61abc4384e59880e174c72c51e3876e0a72665cccb1161475e82281f8a3ab2f4c90e81f8a37b207c20951bb8b0649da8dcc05d0461466e2d09050a3331ddc13483c8a31f0f7c10b8731066534462e38d10a2fb06248be518d80a6020a3acc0c70eb146263988336a30f060c933518587ee07ea8b9c21502b60cda663c0d707ee331a8a7c2291df944be3fc87d8a257035441f51298e1a1e8288bd04b011a3422885c3df0d2e085c14e50eb8ba61aea861c0911a1141a68348688a16f053c0af8016a13f101417f866d1a7e424c3a68d310d5e43641b250878b0607ca83fc7d5082541868248412a0bb0f848754e6ba09207ea72cd07f00ba3962733c5f9225d39963298e5f80c208c26c1c3bd075e0cca6c0c14b002d35fe102905703453576181871a8f431e8451b4d5386660cd401d82209a8b0ddc78547d18fa2209269fc3030e56428269bc301002d34c6398876e8eb316e40f947558eb21d52696c14f002d34a67a38eed047a3c02691c4171a4607c2692c0372385348e01a80cc9a3f07c420b803521cd346633687069a2b03f470f4d1181ae07ea65bccb70671343610b82989a130814825805b01c93416824840c86370f7c18d91d69a0300540d14cfd8a0a3d3a67bcda51df633c602b822c99d70bbc78d4ce1935e311c0694cdb86360f2266bc5d3080e1e2a669c16303e51d563aa860497b716dc5ed4ccf84d219f2665c8270821331e2e281fa998b207c3e088b699870f8c063829a9983100c1e44cbd806e46e2617c3e1185d32ee0c085c503f132e61c18414996f0ef414e474f8e8e1d3c302483585fe20d265ac3e1082d32ce04f82ce99630fdc85b4caf87f24932650cbb524b9210e22b884299231dc484f469f891a1a7a2bcc1d325ad12762bc849c8d4b00343524bd78e662f5a63cc3f924f931ae1ff8a8698c316f482a47998c661e62478c2c711e1302e0248c0a83ef17140fb4c5f87aa48ea62ec2e5248911fe30f847e804b00948c44c5b87ae2f9a5e9c5c717a52f3e1fa8bce8f6701643d94c4f80c6453a51bc02b146d312602a920a988b0f8c9114c2f8b6e48d2615c04f221530861ff904e90b3074c42c4c1987ba07ba601c03f23752ff62438e5e9133019444c4225807e08925fac3ff25912fc62d284d70bc12f9e2d692de97bf16b48a992de97b7105c0f8808d20ed2f5e17f816326152f4e1fd877c979f170c9174bc98e8e1d3c96e4bc58b9610143c34bc18b564afa45bc5ad116d2ef63c88bb98b7e177a5dac0bb25412ec605e8158975b05e42f14b9f8e9a0d9a5cdc5bd1677169c2ef4af9967607e257ac37708292b0e0fd920d020d2a262e2817b03f11eee82e840c85af0b5c3dd4a8785c210824f0c5df213a1df24d7c5d3080e1e1a4abc18b08060d8a463c5b903e122de04e81e091671d248944871880e174c06987870d6244a241fc40723190d3631192fa86970d341d1834a8f6711d460042918c4e0a4411047998c1245ca37cc05710e11a7e3268e1709ea19ba338c055025a06e40d1463b8c7619c412d82491cc919c673582411ccd18ee6bf8d810486360a30cc6ef0d3d11b625a869a846708cc45b8141118d08ce0a2814311650676306842c808f11b425a9084803f326400f819d18d6255c30c829300f601940ce8c6b0c32)) (q (ReplayFast.packedGroup 6 0x393a7d9cfa908b63eca317c7310c5d504e65b84388c5f085c31754118b7e42b2a07c3d1215950366ed8dd508b2375aa05c5f908a150261eb81dea7874f0c4575269a4d2217aa03c3b507560ccaa02c57521521052a01c015001e0332a00c4a91c494ffe0988168a7fb1244219860499b736f466d8cf9176e4bfe1248cc8a5fb0fbc6484cd3a5fe4bf251cc3e119a514462888a38a7f701c40da53f99b4a3c4c1248efa8a1f0c0c2874cc183aa33029fbd1eb0512131a97fd2ff04ae096c68d53f5a16e105a6e3cdc91b8d4fce1e881e0964316942d18b20a7e3189c35153efa3d6131a490c92109a2246a9a5d34b21cd061e28a818694eb29d42148a7aa34f4ab48d391e08c3b187431083329f233e4421c53ed8c3e10f29f5c5a316654c468249344996f00fc65b49e18b7e27827c8c3e102be00e40f54d159f2234526e4d31127d6090c12c8dc8a7d74c446e6823f1bcd4fa60b9827ea7cf0fdc13f53e5813a26629f1c0b9002d28e61808a38a327189c8c941878602061a603c5f9180d4f861f6841281eb1c8c07a80f91b591cb62d385a513d1143e396850ea63f4c7c77353df99ae101c2a58204a7bb169c2d189f89b0300d46c053db8f82316a91bc3df246d4f663128436a7af0ed41d58338a7ab00bc6c08084a7a70f441e789b69f0b3e149e98e2501de36b29e9c0f301ee35d29e8c059279f00c404153298fbe07e27c2ce4f1c2a03f46be47239c921c8c788427f8b8209fc0fc4f7b813e026c4d04cdb8646336a7b7c77305fe3e127b6cf6f1ef63db411e825526513dee7b7825d048e4ca27b6cdbf04923db27b7cf6f1ef608e412893289ef73e5411d8de69edf3dec7b782451b8132de1ef8039007a32da7c8cf911c4a03ec6d64f9181fe04046ba4d159e2234546d24dc7a79e3e3c7c8825d1b8d4f3e9e78ddb048e374a9e7c249048a3e8a9e6c6010a2d4f2e2d28a4291d30b0447453c987c2074c9e3cd3707914f1615382a31e094f0e40d85e0a7830b0c16088da918f02f446353bf89b22a329dec5c107da4eee2f087df03f54ee65f081faa76f0fdc97453b587d64d14509525987e249629d9c5a50b462daa9d8c585026d4b062e083ed25814ebe037930e9a03004468048e985860ae4474472f8b6e31120fec5c5030207f2394c7290e5d3dfe62d87d526893df67be877b1efd2f9e051868317cd2a1e2008a869d9308a476453ad87ee2a22543c3db150d4e9e15c93a6a75707540998208a7531fd413c52a985c241ca92dc29b0076496a168c2d10d524aa29d3c265055d4e8e601929721ea131a9bcc145100a4dca0ddc1bb273d4d3617b879c902743d491081ea8633204c18c46238c36188c3b7523b87e648ea915c61b110d481e2db81f0826704cc1e451a9802a0c1490343a984ca0ea27dfc6d71f7d453e00a835ca22b03040aa81ea86bb101c92692bb034504ce1ae813286b30fa49bc41bb935e0f7498d84070ba608141ac930d1dea034c0e9877302660f24048911503d64aec0dd467b801a19ea071c00d0016038a03fc03100fd04ce0998716867f0cfc1d44d1187aa16ac91548198b7205549d1440f881e2f3a3fdc733249d1fde1328818861b073c18691a903c51d661f1875884c3083416e806b070209823f8c3811bd51ea61fa934c874b0fe4688427b86e6453a130c3a504f61fdc3fd87f10f52098437082ce874b1b5436d8261074a0b3a9d2c20d1dc94e8e06181eca1931954864523b8fc6202c91d53a18fc21e7613283d30f394e7e1ee91a099871a64661523b85ee0dd491d539d891644e29cdc00d002a05b21a3c2f707d24dc496d8346a7330dc46824c47892a311a9bcc37126f14e5e3648f12a72b189c34d5393801e10e29c8c0150026039296cd2d9188d4e3e1ed923e86930dd41a4538d87aa04fc4028c5ea6af0fec9ab4ccb860e0d92455c3ef19950d3e1fa88ab069d4e2e2838f4e81970054065534d8b864d329c4c7d526e54e1e1bf932118bd46e61d382f5237143960be90e4a70b05ec0d9468b880a1a2a9c1c64b0c094d061d68366a65f0c44785528788064cba8d4c311061e46a413b430d87a60c325f3d287225e2f9a820c3fd0e9a4102895d3410fad20661f886a90b862062186c7d30fb220443fc830c85670e8c0b9912b056546e61b28227055d0c361d3830d04ed43961fa873b21ca2f3a4abd2cd031646e44ab53818c42088a9bfc30726fb1ca428743a58fe21ef215ac03104450ac615a83a505614dee3108298a66f083499b537990524dde96d840ca6eb1bcc069537387aa16ac0a281dea6e30fa42084cbb87e632ea9b7d15524de1e2a184c18306114db63e081dea37f00fc8df48058fae201418c536b80a603929b4c00f002601fa397c72f0c094d9e1b98f98a39700dc8e5531fa63e3c8a393d0d118b51c8e07b8da48be31c9c2f88722a6cb0f3c13c5277a6be49dc0665363801605a299fd0b9267d4d8619a803b06654d7e008800b01994d762e383fb03f1385e0168e1697db0fec5f647dd8fba215a9acc3e126b14d6e99f803106614d660ab91fb25414d5e208904924694d565ee86d5179937461238dd09883186c62053538c461a8a9a8c7cd0fc54c9633293249997332c3bf534fa4e20d1299fc331267e0882822d04524691a76313869ca69b1cec3c04195832a064400b534b806a00dc19b53499b5e) (ReplayFast.packedGroup 6 0x15c1d98c5d0545225e614925f19a90a8e3b980e919ea1dcc07482a31a2e3072151c77301d20a8c61b4099808e11541e283b3112e021c08c811d191e307c22c8c8b1806026414d4c23a402300a60fc08300a6015c44b8455010e047463d87770eea308c6188c1f0c4218143238c37854a30da611c7770eea325c31086050c8e0aac64f48978106014c02b8047112e30a466a91a71a8e308c92fc2a319e5469e041804720bf015c66a82470396344a44bc08300ae225c22c905f06de091c1d983c119a2071c690505f87660f040e581c71a1e34868868334912f225c64b8c23810601d41d983bb0dfa497c17848978106014c02b8897192e191c1ca8c2319eb33fc60f82ab1991308e67a8c1d047e308a67accf51a2f0a9c6714cf5855608fc6904c0199ba08fc68d48978776020c03a87770eea1814310821719f2417c47444e59a66115c6aa408388aa00c404283b30782139422a80310106225c00a808507660f048a081cb180249ec8fd821c980300c422a8085008e166c1e28083112e30040e591090776025408891c9234e33d46458457191d33d667a8d17047e3362600cc010226025244bc03108aa0f042cb8897002d47261e283b3043a088c313829a912f44248a08136808f225c6458455008e47240188059010a0ecc1e084e5a37e4434a474047912e4e0c22a84e51a6618b48df90850e463374a46858b0e4a356c023861128f23582a46d3830c5a512e39190c999ba090467c47258b3616242c5944b0991011e2729383112e34cca3986511abe16442c487770b360f1c31690c91ac61c8c66e863108aa47ac8df80471ab619cca3c87251ac151e619494788e4b14641858724a8f3091468d47258e1a197e39287971115139644b845508d2197c330825d0492108c83e8cd0884711043bb859b078e16442c4803f180618b48df9473210a47ac136872321920c2c328849b0a3251e46668ce719c6108c2608ce511021c34272548b8ce61b0434451c9912e4e0c22a8bcb177e46fc8f591c90c161ccc5ea51c9912e2efc3168723176651cc3288bd10b2216243bb859b078e43245ec9383179611548f5851928e618c48df830b0a562f54386872511161e5c3398bcd0486162c5db48978eee1dd4a45846723921c8c3028651112e017c02c8ba1291a2eca44bd48b08ce4724391845508c6524c5d987750eee18143288bd10b2216242cd83c721922f645e386310c1a1fb42268ba70a660d0ca4a824717761dac5ea870d0e82225c437867328ee2f32a4bc77b17b952565d98243176d524e39183c50b360f042cb803127a208848849141026e005c93d80950222044ca48ccf504863362a47d14103960cd28e4d48b08ce1154881c5f922064724032805917662e84a3a948d85562f420c3c3c50b360ecc9e887b3010a047404a829b002e061c10e548ba706325a9eac3c50b360f042cb81130232025400b93d5221204da9c1c6212705522637a86b2a90f00848c847238eee1dd4391468790fa1a1aa0ed1eb0a5a5072a42c6e50d9633fa8f6c03b23d9520e22c8a3688db1ddc35f86e50db22f1c2368bcca40300fc1e283b324013566304860b1ad235640238d4c9a07341c3868d02a8eb1ddc3b99474a403480497c829aa7071ddc3ba9382a90300dc144947f821a439aa3bc6fb28ed51f63068d40a5e7006c30492f2a8f712a4216547999b2334466a804719bd51de3bb828b0d39151e2a392109a87350c22e84631a55350e6a184591a5d51d632886bca8e71ddc3ba862d0c0934ee31b863919a92f96306860b1a7513a6251861317ca13a2a38c04d06c14f3e02b93cea8df17a42a052818f224a0248fc9330d06247aa36c3dd03d5000622b84a30c26111c000842ca8d70c543d0519d8b6a46742985469864e43d2a33d34904aa092477154658f222ef48549370a8c705048958f78a8c30f6c1718420a8bf1aa4648545d89ea1a64382545b87da1704856545988021e1a30bc5cd07fe0812109c17921660dd49a140298052185c109545789163002a2ac037051208842fc8e5ea3970ca48e5545387be466435b545184e22a52970c3bf07720d8a6e2d2e1048a08e46e2544f817a131aa26c0530101512e1448c02a8930a2469243a987e20ea2a23c7631e55220e25480271106216a976d2ed1dce3bf411d8da6a88b22442f8507fa0fe1792a21c5bf27864a029c4d3890819510611c8dca96b32d643c68b5ea87f0f74903543da6360224176c3db05d950ee1148f08a6c7004c9b1543987b2501c20f543790aa1772a1ac17907e609faa19cc5f21a22a22872c2f721c950c616a9344a49f0bfc1c3924ea85f192c225509da13a15d2a16c5a7119950ae1ea81dea8530fe44f04fb39f66119c2308fa4a5af0e2496b53158b5a4c5284fc389213d1a960e986a4a8470f44a1141fd87e607f270bc1171c2d461e1ee931a829b05348c34bd787c22f5a635c3db18d54b561ea92d49c8b016c7224bdf87ae2f7a953c063254d49a62df92690bbd509e1eb81e0a84b0eac1b3542387ae29fa228c5710aba1142a10c011001603420c3c14b030d507e2df85c10b7a2952a0ec52b06694ede06b93b6a83716fc2e088e4a8330fb45444fe180c23f828c2c0d72309505e008800b0191505699485e08e47196430240f98b821f4c3e0904710c207ec07c85e081eb1c8c07a8d7d0202)))) (q (q (q (ReplayFast.packedGroup 6 0x96c67d401996aa0064643825d048e09645d5852918f5181e37a86b48a53122c9e7811d1905006600c87651949070e36a8d72837b2f9431b91108133122c27280868033070c0de80190d7e190441980470ed6122c34e809917962f54306866310ee21d483690c7290630ac5d18ba7248e07248f685190e3d026600c81bd03861a743208833008e026492381c90c0e325c606887710ea41b48639125185614648f68c58813300640de81c30d3a1dac41980470a52358462886150e1a0262294c0490c82011c306852918191a76245876b0d7e190441980471a662efc5f2866310ea431c6158c6704922fe466841c3837a0064645876b0d7e1904419804710b61a740e188310c1a224428c91ed11d62f546068875218e2452606c6bf1817011c33149158c82302a475c60d0d7e190428d866310ea431c6058ba2912320c430688330d7e216c0e1869d0ed6190402385890b2e1c7c923853111222f545d19063146d22468928915260e20aa38fc0470bf2425438f88eb17a91c7e306870d0cc621dc446871e906320cc35f885b03861a743b58d61179618543868c0d10622244618871e922b25fc2b9806b09fa2452618c5190a3647b46284c0d8c2a011c51b912518a214648f6485b992e011c320860d0cc621d48638c2b18b111264418c04837b2d540de80190d7e190441980470c1a1124331887710ea41b48638c2b18c61a745dd8cd300420924a3b819d199a3474254945517ed112635f8641008e09743318875218e30ac5d5869d18b106f64198d331a1e09741238259177e3344677848b023a4f3a00ccb55003206f432080470eee305c69c860d0892359c149862728ee1a6c6068cff0936009c371885a88931834320804707761b54331887710ea41b48638c2b18de1a745e8844900424bcc12d8533085a303467f849b006e046c144850505e6140c06690f5019e15b494583851a0130b66198d35009a183477546b58eee1dcc35a4c178ee603a2359cbcd28ee2eda34ec0310916442200cc1bd10661ddc3b98d651ade350400c8d0b0d66194c60b40198d3a35ac3b988a50031304e0e5842e8033011c00c8cbd182612a40ce882b218e30ac63a8c2d186239946744c31848e09246938bdd023a06fa616c7770eea00c486c8bdd049233a200cc019004e08841448c128d3b183402387770526189ca3b869b0d3a304c685849b04da009c216882f0f72298461d91ff182f090c67441bd96aa06f436686c10d92342ca3b8d6a837b20cc0de85f916aa190439b80470ee6305c5f2876f0cc621dc836924716be35c46a0948318a9305e2208833037a17e45aa87370d4e196c32080470eee0cbc3b58c171a823154306802b0cc621dc43a906d218e10b4615849b18ea1a6c0308d6b0952304ca2b92f4982f1dcc5afc77b17312d564198c96967f102c59f41bd8eee1dd40de8604912f51dc64d41bd9066189c0de8c9b0d82325a217c11d010d06f6419862b0c4e181c32080470766162444b8d5b1a6a35a4331887710ea41b48639483185643746298c6d186600ec0de812d00b6005c0468c09004e10bc28c81f12171225e02388970ab62d6a44bc62b0c0e20cc023889716aa1dec6b24b558ee62e6244bc6730c821dcc3318875218e30ac86e87970e1a31c461c805b112e1ce45ae848b17aa08c4475c24919c9225e5aa844909162f5242dd063085920ce618883310b62d7c44b88ea9307246c035898291d7011c60b8761212e01a43b98c2d16ba246c16e806b25f633244c1838f11d530b635489170586341c3bd8c2c982f199460b4c2d99d209046854c178c422fa63bb87750c092d7e3108c01193d225e37e88970a05216e3108c0110b6327a43ecb530d522d3a42dc63d008e20cc0248447106e21f45af810f022a322c6418be90482216c63d8c9b0dee425a5afc62118022d7c37e9097193e305c1558c7a96bf18846008c36906718846169477106612346008b5f022630de64f8c17054e320a5afc833091a30b437b8b5f010d30c631087770eea19a43024c2d906618843bb8775091a4824272808716be306e332860496bf15bc28344e5878a0ecc27248338c421ddc3ba883317b2192430248338c42011c3b98bdd09122d7c600877b17a1026651b851b1065020e3bb86f70d35011e04c8047237e11548f591210545011e0418047191e2eac22d8c8a9803191c8fe48978986166c2c494772892132a261c59b0b12131414984c285470ecc1e087331835026664b80470106323c2308baa8107011c22a83c5076600c40418099270208748df82230c4e0a8c6a38d4320be021c272c119023a0a6a151c099237e00c49c0808300ae011c22a84e50546472408c80871916116467c81cb18010a8e0238099237e00c49c084e50106015c08e82a308b2325a151c4551a66334488f82471a1d0266041805300ae011c22a80990546225c60e84e50c4221746188457185a33641558d569863334461382ab1a713076392908489cb350c27248978132011c44b86210c5a350c6a34897808e0a8c3f5808300ae33540298c29013200c422a859b0b12088414484c9210a350c6a3885d0556352a151c08300a6011c02b88970106011c04c8c1d1a86015c02987770eea139431086050cca0a8a60fc76706693076041845507660f04601908523d63074043815d0396348260ec3c500a6) (ReplayFast.packedGroup 6 0x41b443b8663038b18e45d9809980ca226a020c083008e01045e58bbf0c6607145db8449173a02644be444981062efc25184cf0986011c65e94810bf22e845a1855b08a601941558bb2838b020c0208bbf09461b14353867f099e130c15b870316dd01066458041038a020a04cd06d0131071625186090d8a19cc02387990d0e21da0c3c79910f2522a04cc8771f0d010601880830d8a19cc33f80471a66184c251809919f2061c1108cbd04da0104602418780b217e48bb40998d4e020c26784c3008e0adc3818479168d020e00c80471926020c33f8099030e13946a38d331796184c0e287b3089220f2272c62127062f0c2469209180213944198d4a830f026464980830032011c3bb8775030e34ac6a386130c42181c8f3876b189a353451b882b0c0a18c432386491a96353c339870d0f2d181e00c86210eee1dd43028d130c9a091466a4187a706325c04cc1871926020c30380990db206f441e8bd10cd22eda2f9c0552381026632e80190132323c41e8bd10cd2334a04cc099107a2f443348bb7106217ca41ec47522da327a04cc0830c1200640238bc3013241b443b86630c6a34ec8b28d4e8c0f061c6498019107a352c12d824919e6181c66a483d830e324c64f86691062096c97f46698eee1dcc3289488830f324c32e8187107a210c6698c930106061c0de88430d8218cc41e866904ba321a334c0830c12011c8898bbf01061824023906d0e3e2e743348cbc908706f441e863301061b043048047108621dc8368c830ed620c442d8bbf17aa1c7c51b8b9d108a2e8a42dc76b20da020c304804704923344672871f146e2fbc6218845851251a2421c0830c12302a41ec019038a33cc08e848b106700c49e7918d19aa0aac61441c58d3a320a0c3cc93010619fc0de81c50062016423a93d1022613940c3940b044107160e2825b177d20c632c806508e6113a0e2cc93037a18cc04186c10c12011c44181c504b62e748e58bd520c6011c51b8ba3248e19a62399102838b0adc32e8cd2837b00646474099803234ac041867f008e10946a68a37189a071419380992441020e00c80470cd234ac6a4862728ee33cc0418d4710622f0c0188223061620cc6a586cd04b2344c21283271a9a06f4626483390622f0c8c9826d05262ffc01380831a8e51dc67980470dda11ec24d819d105e1ee45308c2923fe090c66a48318106351ca3b869f84b633ca041d47719e6189c3bb877501061a7c5e1824119aa193430247a1a60a352a34fccf30062123434f8c0119aa0a946a54669a70619a46ad862728ee1c8c67c8cdd04822f2c018805908ea4f449ea82228cd3225c334469d88ea04749e846698cd21c8c313907d08ea1a72334cc830be7090c63d45ed8eee4fc20dec60d146e1e8483685f322250106834871e803320c43bb877500820064310887a80ff1ddc2f64019907a19a425184a50032356c1498c0480330064020883d0cd212943bb877500fe0a4c31390d90d4501fe0208019107a19a4252807f0c6e128c60b86bf008e30b200cc041107a19a425184a5182e1afc00c84c3008e24546ad8c09197a52043158c33037a51c203fd1ff0d4620cc664825b04b22ecc03f8ccc906709241218247176e33b403fc0530216072c03f46a397e6090c5f746698032130c5b3404d809a03cc4214041993e006441e84c30cd201045f2847b1ab61b2c5b28019098620f422086690082011c5f2847b1ab61b2c5a784910b12129460480370d4617e442282891066045c10e9051019d211686988ea8d6b042c98046a3907a129400c84c308f630242c48597197a33ec12c8d1d248e472c29886b51ad218f628d8b7488f71ddc9ca40418032130c41e86690eee1dd435f8bfb0c4e1a8c941883d0526006426189150eee189c351826d08f6011c02084a517e6096412d824317ee2e745f79247084a00c432b86b5181e088c608830b2251010641e82930032130c48a87770c4e1a8c136847b0c1a11040238b43092218f4216906d008111ee6028cf901fe11ea31ec9150c4e0a4c015802717c6216c5f9924704b22fda020c0310c7a011c41b8845088e139c02080ed23452fee00c84c3107a1bfc334c7770eea18843028621008e1ddc32686650d362f944758cbd181212943348b4297cb128c3628b6491d7337c1528cfa907b006426180470eee1dd43b9883d1a6618844758d350d361bac69c8d410c0a19243338d3d16ab1dec5a948eb907a34cc00c8d2f0eee1dcc47586bf0d8a4c1469c48eb907a34cc31080191a5e130c02387770eea22442538bfb197a33bc5f486470c9a34e41528cd091232d945a186670c0921ee3238604907b006469784c3008e18dc4488c2728e220f443d88eb19de24547c38d34922b1ddc313828b0d4523ae023825904b61b946878bbf084a2f9433148918c6e00646978047112233bc12c825b04861b946878bbf19a2014c212912717ca34f43318875218e30ac5fc8c66912316444488d0f04ba091c5df8cd100a6044403f8cf10d76039a448c6370cba006422080470ee622445df8491009209241b08cd1107a017489391ff10f634f469c8b530d521deca3e8662912300c40e5886690b71ddc3ba82930c4e301430286670d3520ce1448117034920c600c8c928e3f009ca3d400190ee21d483690c700011ad625184a518a60a4c5f1469d979a)) (q (ReplayFast.packedGroup 6 0x1fe0208019180601fc90080830eda3552041c0410032300c03f9201292101fe00c82b70b161db464b808308fa421424d807f18260064a398631180609b402386b326aa182433188790bdd01fe00c91bf06521d943b68c97010611f42c5836f008251cc213807f0cb611046ac824919be338c67486c3084501fe00c876d192e162c03f80190eda325c04186f508fa011c07e8ce90daa2d6a07ec76d0492325a041c0190082336460e848504922f1a020c019237e300c01f83b30782133c0208083090a44342969085183a0cd40e58085010e014c05f81248107006431690cd0083010400c808301fa04040de9383291a162c6ad41bd803251cc6a48d470b161934679824119a9040607e8019010601040808d490b161a7a080c4cf003211bc00c91bf01fa18b4391865d098503f600c8083008218b45e68bc30b164e0c0de408388f603f4267877700321dd4316808321b251cc32b864d0ee61c1c080825b1abe358c6b286d316bd040626787070ee633e467f8d071a1652145af40fd899e1ddc00c87750c5a020c86c94730c9a01046018bcd176e2f2c1499485173a03fc22481291251020e00c94730c5a03f40418bb708da1b4c5e5864717a1020e07e81010dca1b4c0418019038a51ca080c0fd003251cc8df8101098633e2080c64719fe1b3c68540fd803251cc02382a3020203f42cd8cf91992014441c881509ca139a2cdc01928e60a8c080859b038b191c0e244498d321124842459b81fa012400c94730c62011c1208cdd19c6111c41c881513ae139624d8483210904065db8bb31796191c1528bd081fb010408080fd19f60a4c5f942a38cba00648df84c3292906f65db8bcb0e461392020c47b00820a8c0de8bcb176e13941518041037a2f2c36b80190cfe11ec26794730c5a1ddc3ba877321b2195c3818bd117b2525c5c241bd837a19fc23d82a3099e1c2460b41bd8cfe11ec15184cf037a1c0c00c8047090a2d3a09bcd81026d0a8e00c8c030cfe0f141d9847b05360104a3991bf0c8e19342cd848717fa47ac05f808702ba0a8a2cdcbb717a20a945d9447b8032133c39291f30aca3072237c46f1839020e67f824119c501062678019008211ec2cd801928e646fc02084830106194c261459b803251cc04186530082120c86444c380d20f141e383bb19a6096c66d408380320104267808308f71c94224c56523e506f636b86c51abd020e00c804108de120c034867f28e618c46018047078a0ecc14d808304b6090466e865719a6472c6a38d611abe358c02486110ce61c3493584468107006402084830cfe300c1e283b3053611bc03494730c6246fc02383c7077633cc67f8cf9009219cc304844719a6336c41b91cb0cae340c43740418032166c33f84cf210a300c2c484c9017e3074a3980470082020c3268703037a33fc3628b4e837b040436f8916810731ec1208c8280830064a3986530c8e010464b4019837a4b8c00c4041849231ea00cc041037a4e0c00c8083008e11246998cdd0042184c251842d1056091468d876b1ac251d46af863f1a66184ca3a8d5f0ce61e5c38687651ac5112600c844904923342224c08300820064023948720da21dc124825d199a3e1c31a876519cd01fe1248cde808301040de807f25c6337a03fc041037a4e0c6ad82490031010602081bd2706020c26784c30526189c48a872300fe12943518c0480ff06f431387230106133c2618915270617d469940418106133c261807f1a6a2454020407f837a4e0c00c8083099e130c03f8d5b0c4e2454a2541c58482337203fc0190042020c30690bf20da21dc0de80190106133c26180470082097412489151a3a337c3b2806511363d6c6b386350d96198a020c041037a4e0c00c8cf919f609243138723199101060de93830032020c26784c30eea096c1208d5b19ba11ec2f686592505006604184cf0986006402387770eea010431093831a56071403f8d490946224203fc019270634ac3108083099e130c02387770eea1dcc149847b00fe2ffc6a584a51aa2181432486672176353a0e2c01900824e0c0e28cf30106133c26186bf0dbe11ec6a441c5808200649c18bc3241209b469586210106133c26180470eee1dcc48a8cbd1a922ffc30984a30e3e20bc43f81c50d7e1b143d041c58eee1dd4260887b1a9501060de804108920712272c243176511262248c9b0106133c26187770eea189c48a87230c0a194427244498106133c26184491a6a189c48a87230beb33bc1218cd08893011c31980830d961834331887720da25f426784c319360a4c31389150e461a8a0e2c0410106133c26187770eea356c31389150e46181467c8cdd0ca20a946af40418082071464b8c8b00620eec1e0844920d6016423c9169010a44240e583668893020c2518031099e130c02387770eea112427286510c0a18ac2fa8ce500b216242cb84792282310c2988b448beb01641218247236a33b22a2c1cb01091396671824319fd112604184a30dae182463d86390106011c2249063217d1126015802700b211e48a093d1022e2f8a0e2c0410106011c3bb877517962f445df86090dae194425186050c562f542248b9d038a3e1c43b8875111a225434385f509ca2ecc1218bb7051243d4185872089cb19448358065067a114c29985450e822f620e2c1c51795112636b860912fa) (ReplayFast.packedGroup 6 0x1704421841301e639aa6b7c0d71cad35b61e8907e9ad70fbc6b548b787aa22da6b5c791282135a628b92249acf148c86b4bfb89c22fea2d6c3d10b5a077a6b2c7c110c22e6a6b1c3390ed60cc26b0c5cd040909d627e913e84e709d4714827184e638741388e1e9abf17048594d5b857610326acc3d126424c8a6abc2bb17bd1dfe3b289ae8543410c40882a10efd35562e091849aa31f6c9164d4f84523b2a6a6c2431b81352e15b840c9a930ecc20b4d478ad610f26a1d46726923c0c11d8eee9a831cec1a44d3d8b8a05ec6724d3b9a7634f474f84651d2d34f622d845f1d3134ee6c68d8b08ae363a69cc3d5270d34d6163938884eb09cc778826f1e2909ce13a82731dc90d2617b83489a6702c406080169a5f0df42064d2b9226349e26e84db1251348604f809d1371247e48f88f285bb0b740844d1d9a3a366c76a81af1ce5347668e8d8f035a3a5268ec1ab035237925f0cbe103f1346e2e087ae9a3317346574d1787d60aec7bf4d0b87da0b1c83091849a0f13742ba4d0382f609fa32bc5d30cad33fe06e904c99eb0f742d9921319ea105a67dd04b261a2f6a3abc5bd19951d4e3ab87530c0933e62d38bbc99eb185c66c8c2099e70dfc6724cef8f223032324c5cb28b10d4e1e8864906a533b60db87d1082133a62e7878299cf1734827904d040933961f68ce3a68607e266fc17b24c933761aa8cf0928f0c444a34cdb8c6e183422c866289c7117427190cf06c133660468035209933568258cd3875607c25e2c74d1789334602f844c999b3d3472a80f71b6d089626382251dd9332e2d185de99931dcc20390568a6f142c2de8536995f16c427985ea993706140c780ae9927170499485dc991f1e4c13f4c878ca6071411746778cee023c24c4c7b8b9e1d2c3c14c758f2a1ed2638c113231931be1c4908c98c749cc264843898ab00cc21c4c5386e24dc2621d18d0c892b1e5638a670d062b724b3c37926ad257e0178055025a068c2a7816c928f06ac4af89470302259a61dc117223d30e63ce881e986f2dfc3548b7a98670eac20b40f987da0f442d381e10f8203e48de485b86fe216a0eec14103b930c616f84e1215930b61de83af066102be05793e2985702d48a14b479d56369c0d48e7c8e1f003c882407f8e1e332a020c04100fe2d1a614c49b09a201fc5a74c27a7f2309c6d782411e05309e12d82431b45308e1be8c1d859a105260bc1390bc9304e16993449823138416f9404981f451c4304c0d879a0dfc2084c0ba58243cc15392689813136c9e18c78980b172c3c1435387a20d4a5ffc5890b2217aa3c4c4050f112f9606a8be497f71e34a2f4bef8f1a2fba5e8c3fd17a12fde1c2908c97e716fc63c4bef87f2517a5f3cf071ec20aac72a4be5a78a4c0a5f1c3ff28c12f7605d829497b313ec68c459b8b7e166a5eac3d71ef12f461c291e093070fec54447a3a44608ec12a8f9e8c0f181c77c424b8f46260c125824f046e3e524c1c98304724caa5e6cdc51e551e162008784978f1b447a74bb387ba46aa5d0c683195d2e7e22e84691bd92e7605f84c496bb100c1024b55849a08dc1278dcc968b1d8438449d79e2a102c79249839f1e08f47d1491785c648ca48ac79125f923ae1148ea6912f3414a0c460b8c164b52448c4a5094638a2446c1411c31220e1f5841290f73cbca008f4890f30f5c5f3487587ba106a437c07d09fd1ebe2d387ae90b7506482492ee908b0f44a3148438b4e0f44a2d483d872e50f241cc401256120ce2308dee90631d844d747cb9ef205043e548158f4250623efd0a908211f569ed88608f8f101c95d47b384763bb2109c14304251ebe2ee885525a91e863ef85dc8f3310141c6874d2682490a3cbc3f728651dde1ec840105ce1d023bac37b041a0bdc9c6474187261072392c097284d1c8e201818b23c114c60b385308e430fac206471f85ce48ca359d0d126e51a8e1628dbc8d3f16e405e81f28c7f0f6431f4687880e4b22334c5b9256d199e17f8405173d196e22d8dae8cb3369c78e845b1e3d195e2038d088c931f540ef463f85fe0e1419a436385fe0e141fe83628c6b0ffc94c46138cda1c22305c8550ae918261fc92688c0f36e411d8f088beb0f641c992a28bdb101496b459b89b217822c5c5bf250114a61ff91f689cf0b9c92544e588163c3a261cf1d08163c3225dc583082d11ee1ed913c851f12ec14780cc88df17041f9941488db467c0ce444988ce4c4a220c7d71096147a218c40705ce108e1ec842086a70fbc2084351894e3cca194c51b08610a8e4be846320c507161a983508387046498041bd80ae44ca0c3c51b146e0c543e34101808a1eba07ecfb32819020e309871e80ff135c5a14047a10a02fc601404189a2136c5b24019803246fc1d983c1008e010423e941c808f011c020c0411925011e041801928e601fc3bb87750c5a43648df83290c620c2c01f804725f211f48f5851901fa359c6b78d6d0c121b5433190e10be103f600c847d210a126c01f92f9010651cc03f86570c62300c136804701fa3d6c0e18609291621e433140fd808e00648df83290eee1dd4316807f21b251cc32b803f25f211f461182b70a5203f4842849b23d6020c601826d0ee604046b88d6b0c16061a080c6c90ef62d742b484f5130503f63b98bdd17b22d545e84083803251cc03f864d192d))) (q (q (ReplayFast.packedGroup 6 0x1cc7a180431e0e00ac7aa80ef1e6e04f477b824f04a63c6479490d51c2e3d8471681cb22e210bc07b413d80e63d0c0218f0700ae00ac7aa8031027a1be478c413da79e00c40158f5501de3cdc86a8e1710da04747b08e2d01ef39547a686cb0099029612786f900623bda039c2b5008700ac7aa80431dee00c41238f2900e63d0c02c854480e703bc79b80431dee00ac7aa82431e321fac7ad80731c5a020c41590c7048e3ca488f9171023a1302039c02b1eaa091c794824318763c62021c02b047a3d52015c0431e0e11fc3b6802a808b1c4c7b0402b808a36dc8e68ebb014a3a2c09580ef1e6e00ac0398f290356061c82f40a5808a36dc8e68ebb091e482403980431e0e479c0e38f2906d2021c1a0896d070608fc57182e11e3101ce22a80451b6e01cc77b8031014a3d0c02c864b08a20212052c043008a36dc0398ef70062188422a80ef1e6e115c7a68c0118e22f9a039c76d1e52010c11c8f06808b41842958043808647146db864d008a1db479482511dee122460a40459e3247143444043a38a36dc7a680f7008a3ca40de81471d1603bc79b91c51b6e3d3423280f7008a3ca41288ef702ba00ac8c094491caa38b4021808b094a01cc3d887b7027a029207bd181199901168e28db722463aec02280ef1e6e11940ae81471d1600ac03987b120da28dc07b415da38a36dc0a38e8b035e06a479491231d75051e0a384331e9a03bc79b8069004211942428ebb008a057477b91e721220cbc794805d1eca06b4666861500e61ec4836842d094612947ad82931c5912163268e5e8867122433b8db70c9a057477b91e7182a06f4794415d84a241820a3c6771b6d03de3b48f6481df03bc0ae80f7028e12146db41bd84ae3c620a3c0ef028e05768908f54828f051c07782550a5a47cc77b414781ee03bc21982551dee491c3e240f781de03dc79481471dee095411e8db7037a3c1a0a3c62d248d03de077803d04ba094c1238db71dee3c1c7d9862d23d6057411140ef81ee3d540a38f1901de3ca4308825d04a6091c6db8ef71e0e00cc8868fb30c5a47ac1108223050e493c678461181de3ca407b8f55090a415a04cc63701323d0a077c1471e3203dc7aa8e8b1946329431c8f07105a36dc42e801d1dee00fc31691d925c6386465e82211e8601740308e2d0502118472a8ebb190e03bc0d4861090bb18e4783882d1b6e03dc12a8f54905b00cc24281cb22b518e607b8f5520b2051c78c80f71eaa00fc31c882d049236da416c4550396021421780591e9a11747a14639807e051c78c8c251eb618b411080f71eaa09246db8485223e072c21782e51e9a1b5c5a740998c7218cc78380991ec11f1612e8f2889833d3418b8e54856b41f4783414781ee3d542608ef7007e051c15a8e5500a6121437cc2591101051e0a38db6898303dc1278f54856b051c6db82b500ae08c432984c0856b03dc7aa82431e0d051e07b825b1ea903de07b8f190c3e051c32384830f8a00cc5fe843d0936146437c8f07046e3bdc90482b50cde20b4136830b0e661afc7ad8f650bdf17c42f7887f111d1f1607b8f190d1336dc3b682571e51051e0a380f71caa3c64260c2a71ec103de0a3861f090603dc6db86f910ba2f9a23fcef70eda08e479440f79d16051c23f8f4d1caa007407b84c11e86117c34486470c9a2f9a344c4830c3e1db43378f290de641ac308d1d31ec11306325876d1e5209148ef8f0688ff1db479484c11b6e11fc326852b848a3c1a260c4830c3e43342b4842e828f3a2c295805b00a6017475d8db71e0e06a4095801d20d23bdc1208f1900164e0418591c304da30947ad8483223247ac8428f951eca3da428c849b1ec218443618147098221fc3e2452ba0fe3bdc01f848323d642142958f650d123c648488f070eda08fc79448818a8a3ca2344c49b0a3230947ca91c327023d6c7b0826d1ed20c2c30886730d861a24a228880a0ff41a48c08f06a0d308dc78c9069047636da835c1af22423a2a834c053022246c2830c76d1e51417e3b38f64a0af09746db4747a1aa3d843198f2904a63bdc3f58f5b0d82121423c848b1e6e3d0c7a680018002336a183c747060e0d9a826c00b0899334e04784ad214912ce10182010b06334a21dc43b087a12cc25585230b3d4106007800b03453ece018915a9f2b191c31091489f231e444bd4d659aca4b527c7d1bf098d3e1e1e890aa9eff1ac48494cc989ea513a1a3c3cd068d30a62e98cc890b70f3442d4041985201020eec5ab03b918d61ec8634865300ac194444988c61122775c2e528b93b561ba90e4996317046584da385ca368a667c78d17e51bae375922a8be700bc2f94bf787fa2fda33bc48f22c5199e1c48666862f1174a384029862e00a2258c4b10ced0ad631082b48d271a4c667447588ea45b2186c3d7061935fe9868d7e87470e8c8dc413d805604f273ec1d723510d1e1b883468fef0f4c3fb4e739a0249da735d3d9282538a61f093f49c3f0a2c9fb42d187e20b421acc3cd06b10c6e00c831a9c3300648ed4ded8ba64f7a6e6cc2f1f211fee1ca87fa8f0f0e3482047538b9e1d4c3c3471b860e1c6a6e2c3ed1825370620092ba99ff446c67f8ef48fbf1f7c2ef4da3817e47925eec3e317b936065f682a725492f965f293031ca60a947234d7387da4e6465d4d71a0b23c1a079c3d107da) (ReplayFast.packedGroup 6 0x336e1ea81e0999b17f48c14ca587c64452651c397230d291e2e08a4698e308bc30085f90e6a4c9261dd0d1259d2a2e12e8dd093cb0a0414383c89367279404f809d13652796545809b13c91ade35b8cd6984b068c739812d11412ff6133819497f70f8c4474be7a2de067a4b6c2e312d919561ed865490f742cc58140a5814a21ea569c13f02822b4a571c2e325652b0e8fa879b11412af61f0888e86930fc41a440c7818e479251bc4070ba64c3488e914f1a11276e1f79032937f0bdc92c497f85c6108a07fc5a713f903e626c85dc81e703e407980f101fe4ef24b6c6992161258e06b83f700d60b0c561493fa55a08b40308e5a8c4f48c483285b303a61dcc2e590a70c9244fc6698627253a167a447c5b32426105c01a808d88060c8c046904e91030f7c3358731042e1a5c14c92370c5e1c2401a84b721c521fe96e870890ef48ec859443187de0b2481d8c78864b3bd42e984070ee6075423d8b95230e06ec0488325086121b616483eb21591f563ea8bf08cab0b8c92142ad900e1ff41f482c104520ab2229c65508a5086e10d91888c7f1ccc31f486985c2492a229c45320ea017c41f48678ede19ac38d860490bb1ca43b7866b26fe181241bc29f20951f161ff85d10f8a14a2104c5d1032e0822416c73728b120ae05980c3002d1be62038cfe829b07bc0ac83ad075602d4055814c831b19a405e85b91032052437c4155831a4b2c0aa8149053d1fae2e8850d0b6e074c101904b19aa065c1dd914c84d70f8c92b418d831a4b24965826b076a0eac06f8417276230aa3e2ccd904091f0e20086368f6f445c83347b185c64e7a3d1c5150326053c71d47958d6231ea0c2c185031e30aa0a6c14d053e45f410044b3853e12ca37cc1f107560a7c1008cd503121be48be429f81be0a7a07bc769080616dc100904b0322163c61580f70e251da606f92c68e8f15fc77a4713a0ee44c237cc58f01ed15fe06f857e8d3b0f741ff8cfa8d130654338467580b2502c88746638f22104231cc635037518de17390728863101c2e98431222e51b21a5c2290695189e2f385b31cba41940e98773214e334c292461185c240fa306c4950c0916ae77a92031bd915fe06e90770cd1151682684388a570f441bf915318bd13be1bc8d5886b305f41ac44c18b660f8c81b8cd9082d11062d5814108824c8a25dc2ff2489013e2d8804e896b17342d985ea88ff1f04991445180d60e040db443381ae2922167c5750f860b3a217cfe91c2609147cf442da08e410c6c044258546215445b436198be4b941a441dba642076a1a8cf1d1e46116478f434180be222207bcc2b21020252052c0a501ed032e01a80cb02d10c8e2e6819504090c5e25a93d8856b0b1c85642a38b4a166a0b3c01702ce05b4058920685230f8c0f84285850a0a4449f814512fd0a4609f814313b50a164df896302822af211ec23d1da109ae0f581ed0756160c102423f879a35aa110c4ef0251071e2bf81c71f3a08ec70741c784aa08f46e741bd8eda350a0c3c3e1118d057685990492061051e1148ecc827b0994999412b879a35ca07bc8911c4103be106932c814b21ec448835081331e8c9118f7504923e2a041c3f917f501ce3af833280cb435c2cf404f8b9a13c42f5404d8f2224d2022d26f22aa1e0a021c7070cea1c22018c35f06b60f22015c12b00961e52000c0ef1e6e00ac7aa800108aa116423184671e863d346db80311e3241f434e8d70806300ac7aa80ef1e6e00042338db708b23d0c02c84550149009625d8204800300047ad8031004a36da018c0451e0e00ac7aa8ca3194a096c12e82551e323ca407b8ef6804b00047ad80451e0e010c0158f5501de3cdc02b80311dee093c1298f191e5211e424581cb1e863d344348e2d004a20ac863836119ba013c75d403180023d6c0228f0700563d546518ca50fd600c48c98f1905220a1412c8f29038a33c2022c02b1eaa092411e82431b6e3bdc3f58f18800300ac7aa80451e32096c12186d91b6e3c1c02190d51ec2000423c8f428003010c000848b1e9900060158f550c6603bc0008f36808b010c0778f3700563d5430680451e0e092411e82471b6e3bdc7948031084a072c23c848b10ce3d947a18f4d1caa1b5c2518317009a20dc716906d051243d419483271d15011602180ef1e6e00ac7aa860d00ca01140398ef704aa36dc02b90d5039621a42458f611c5a3d3436082a2808b010c03280ef1e6e00ac7aa860d1946011444d8f610c661b0470c80371c5a418c041406580563d54794874720ad01160158f5501de3cdc6518ca50022002c02e805700ca39546db8f4304ba3ca48ec809905120a047168c87008a020a04cd1d9044217e42fd822f04d60712021c0ef1e6e00ac7aa860d194632940218db70042096c12e824904aa3c647948f071dee01cc04c8f4d01ee3d6c09e866310ee41b40ce8083093638b401b828902364d7c70c413d994a328c0158f5504b63c6412e8f2904923c1c12a8ef701ee3d6c36a8f6881ef189c1458c25043e00340058323046217fc13581c5045902660158f5504aa3bdc1248f0704b63c6404c86cb0dae3d847ad889b0016309204cc0f71e8600ac7aa807301de3cdc010860d0546336c7168877013241b48c88f5a81ef00ac7aa824925c63c1a04cc02b1eaa09541498ef680e700ac04c8f548087)) (q (ReplayFast.packedGroup 6 0x175c1c680870866141c47b863d255a03d231ec0870c7a2bc2078c0f117e518f6043806b123510ce2ae855b01e6021c3b58393071a154c0638dc10bae18f4956850711ee10ca31ec16b1b0236dc6a1806b051646fc6d88da91b0e36bc6da86d50c7936ee60d85010d321c0435e85fb04d20a6c14b80c504452d662eb8b5916b52a2e5458de504763e4a545c251288108e698f8239048e4b7a11cceef04723c0a217c42f151637ac1248f989b033c247ab82491b7135ee0d68d869aef3d1c79082471e0135c62fc8f829a9b17f469ac6010cdd34167de8cc320361b348114cc38d8e1b6480e40c78ab6031a5aac06b16a9306e38380430d79059e06b894c818f03cc0b382e3011203cc0b382e324961ec46e080f305c6306c34c87591986031c923826923ce17e479b4c1b81ce021c07982e30bae140407a47a18b821e846aa4b559b7a2d546a68dba97e735ec1218d7695e32604037930f12e51a4e26c84dd263a2bc20b3d03901e6059c1c991871b82175c794850501ce10ca0b3d03901e637042eb8f290a0a10cc07393910ba22fd40b3443381d23d2c2948e4f0d2610ca48dcdd91b96090c70148dd97de2922349c0d70d25025600b8d3301291a4e3548a4c81e703cc495447f87aa2752079c0f3165911ce0a18d710bb9076e1f6847281e703cc0ed83438f222e1a0edc3430ee6173c85a87c725760ed41d583b707720f9c46e86992072154c23f872b03b61a4c3358ef7042e1cc48c7862f06720e549ff84ae88ff11fc5278a1f145a269c1e683711a69237663d86af25760f9c3e38795216a246c3958605250619ac317855b0aa6237248dca4b08ff2b3c48d8b0688e70b1c5f9434381e60d0c488879312650d0e079834308db306c3c9879117310d0e3a585d701e61f1c68280010a6635f41a1847f01ce126c239846d0a0d35f63c98b829a0b03cc6828f290bae141460d84738f8e11ca682c0f30f221e4c5c280f30f26175c2828f290f8e10cc6c04c1b96821e3459e4bf39a0a355248dc2c71aaa0f349cc48c19d763d5a349c79517e61812079c0f31659122e1a18e568913137458c447381ce0d0c727446d88aa122c239847d091235f47268e4b1ca20124320802108d911fe2708b2a8687035c518423f8d321a4c60d870083b70f7c82940f39e860d0c11f80f303b6156c2ae855308fe021c460891b00e236e27a1c0f31cd7156c735447fa85a2ef443088bf125e11fc4684e6b8bae34ac9c54913917201c448941db83b62332674d10721712fce134867c91bb10dc3148e6a83b71cac1e883df0e964aec6748795076a0edc1f386af0c0a085c398910b231e0ce404b836f0272076a079c8dd0b4e03cc52588dd07a20fac5f987c70b4e209440d8bbd170d2fce16c84128d1b1a348854b4f97e62812441c2c7110508fe2ad823e91fb1f1c5c348dd868627c2376d0eb139108fe4958553047d12e62d389d4847f2d3c1a188fd0aea21843e084b9047e2c944e89373155d08fe9ee823f0aea21843e08d2689730d0c2ae816b0bae32ac2e7874b2576329c46e87831d1a0eac1db85010dea1bb43788285052e0a6c7ab91eb095a12e479c85411d7711647a24d2795c22e349b98a04969f13745a8423f85b235ac11f83d1138923f62eb938a91ef349c2708b4e91bb05ac7a788dd1d19237e26c87aa868f08a41a348dd89ba0a12465d0210d82409245dc8cb26e623e22cdc59b0cb722ec22c865a91773cf42338daa8b373cb479884611b5108ce11988cf117604fc47e45159252135c48e43438aba0d0a289c37d06ee23da1a1c5531eca237475d859b0b9e0f8c3a590b50f2a31ec3579039068616142898515082e4a0c302866b0c5e156c3cd43439d7a00042a6855b20fa3c241a18904853307ac14d82990076437a46ecebb0b363d0c0b987c725760f9c81c85d704fe156c46e88df0a0213447a74f658bae40e42828ebb0ab634ac7a74f618b824eea3d9cf010f6636b27adcf9b1bde09147e84ebb8ab6175c81c8ebb0a023d3a7aad1ff06d93d3688e8173251a06ca331c8270cc512ee1c484ba8b37166c4954d83842e360c885436d85fe0db27a1c5a3125d3cde35e870099df0fbc6774a8b951610ba794c4e109b22d9278cc0e910fa409a783cde51b96091c701431f80320c7a77bc3b7042e442c178829490673fdc22488331fd92d2626e84d91691086610c82989da317e439a4ecd8b462dda75dc4dd09b22d0a629c58701292bd616c8af497730f34629459b970e154c2cd4b218b4a2d9a2cdcb210b3640e49d980d7258114561f185850a2a0a4420b80c102d92c862a9859b20722c845dc885f208e35522cdc55d14962e1c59690390aa64b4c2cd8ecd104a206c1518b608b3740e42df92d30b362614665886b104e3aea2cdd0390aa64ecc2cd886b104e4b4c766c98d1d770b1c8188b069d170dfc3ef4e558102430402982029c770edc98690de9c5b136458f4e2184520d1270cc22926cd0e7e1cf82ae972f13445cb4e1794b61e3452b4deda1be0f226e8c9350f1a24ca6dbc9970f1a26520b3c3ff261a0f8c0729117001a059ca36404d809a24423d5c5c10f5635526c0c0e71c9d35ce009800b02d91e1645986b10f0935c684d84509ab31efc65949b3819e26cc7174211841e08443cf4715828606ca09ac715026933fe0358381036900960c181490049) (q (ReplayFast.packedGroup 6 0xf740828637076e2f74409808907f216fc3bc8c1b1b962a5c2ee885f0ffa1d943b680010ef64314113c227274d2f761ee80bb17ba496ca36491989a2136448c442388462a1406289f10b7e177443087c10ba3316c54b44238aa636242e880f307fe0fe43bc877105ce4b4c6358423040a0224210817306de0f2c60d8dcb1ca2250c4b9895d12d224b44c84e518b7e39444f84c1b89f6306a728c7af28c62b526e5c4d116a13626079898d1b12292c32a83f9160e05e46e58c929b13292c1fc877103a22a5c4f8826518b60f5c3e99047102248d49ae82f5160e05cc1fe8751071a0d9a1a5c37b069532461fc8771269923b61ed82e1248504165b388ed020a2a1626c892a91db324454280f305ce23b4136810509a2133c6e08c1b16a52a163bc80f305ce23b4136810509a2133c60d8b5091db041426c8a85018a23b2542ca85192336240824a8581e637045c380f3020a133c2688dc1150a0b9c4c68b51152e292c5ec86550d4e41145834a8585ce31ac5428c1b8cda184c603cc071835041608280f30d3b37045c342a5935238ba082c5a507f2324415280f312560a8c06287ab07fe174408283dd0d3a4cc49cf867b28fe18d41028e31a1da07aa082c3ff019e041469080d505564a1c0638e309c9715d443087c11987316c46849a9813e4f923d5c5a50f56292a082c8650f7e21843e088cd1a42041415e8a9691bb16fc52642a58ab60a92294c5a5160e50d44c6442d87fa0e3492183ad23a90a9666188dd01e61694173842d24660b9c152939f14950a961738dc1054a25441ff85291e9e022406381130eda309a4a8c9a912a10a9617383f924d2182c1ff8f1b018e0a94784442d8aea217c07982e71b823c6c2168b8691bb03cc6e0875125a6392c46e80f30ea20e341fe85a527ce05cc726c367075a107a46ec5a511ba296a725c38d07fa1694173903f0c6e10741d6836702e64f9c3054e2d98b6269a686c6971a19182e4a78a1f0c16269a704c68312b9380e3418a129bdb1a0c5384cc38bae2e1627f8f4e935326a43058a20870b2fbc5828cc307fa0e145c24d41942a316c4d44d2b9282316c4ac48cd919a316c4764d21813a027c4d848d39a42234c05188f4874b2fbc1d28a4899872b3430589ee970b15d442f8b8513de292430591d505fe2b32607c1ab181d2d26716890a92432d244904095a1be0252608c79128850ab61bb82ac91e31e4c60844318f1e10c238bc71701da23c247bc6df1985145647b8d2a865b3ca428a431f865a0c7a3c2c5ff0f0904f615f813c8647100c1914be187ea35020b8c46d02e111fe1e6847e8ceb03145be447188e219d235ac0530d690ca630a832892bf0fb45f041b98372257a6a0c17d1a81323e1f68c8e902b171440a4dd18b4e1772605c3d1181503ce5b380f31b9713446ddc55b16a1362626b8b829b030f444f44d6b8b4e0f443ef4d5785ca1c226a8cb1f09a22c621b6ca35286a2bb2079c36d01e62cb43c88b8707d642d44c68a4b0aa64ecc583817919250e7e1f582c104520e7c206475b86fe0f346ad436d96422cb44c6836d0b7e1d6a1b6cb2d131a0db40798a4d0b821d6e2f0868b90d6209c65c436d96ce0db434585c10b4a1784435882719722632345c0f314950db685a8d508337074c202875b0b9e1a2c17f8f6f02be053ca2990df0ca6066c1b6499f933e317c50c4d51963e03cc6a889750b4a178442f904715ce42cc5184d518b8228c2629c3791aad2d5615d895a925b099449648fd98b6317c52f40f3965a03cc3c888fc81e703cc5b346638e5a1cbc9d940f3965a03cc3e385a5170e314c54b40f3965a198c07987c725a6190c2d2898d170e2b3c583837f079a5192331c7c716aa27c41f585a507a234e45c38acf0b7e12ec2f08b0710d60de43314b558b4a2d5265cc2c119712fce1f58bf298a70f3c15d8d6a97e70aec9a24b59999621549914b559282263c1e882c11ad52bc69918b7495630504558461389f6184a545c97106e225923d1c5b70ba21fac05a8cd48c8717443d18643016a02ac14f81970405190e2e887a3123612cc0cb829f0c8524b61eb81cf05ee354248dc3e102be07aa39ec9290d5224b238bc2bd14f11a4e3548b2a8c87412c1db8c5319a918ee9e9847f21fd08fea1181e0818b154c31d80c524aa03ca062c63b01e60b8c91980f30c7651841fe83ff047e031431ed41b11c623fc49788bf04262422063d2ad018d18ee06280f31b82374473546099da21dba063d287262e031a2a1c6a90c1110ce38b8dec847f37040794209845e49bc326870081fb1b6481240f58c364dea078c5830a85031e943922f041103162ad855d0aa603cc6e083db0a66175c062876d0ece1d8404482e3010e03a428388f70c7a031c326923f045d031e545806f1dda38346e58e0b1c12381c14591eb0c861c347ad877b0c2a3814339873c818b156c2ae8553018e03cc6e083db0bae03d4171865501120e4c6dd86010bf203149378707047e1402062c5f90c02021c2eb8af10d26140411f865116aa01ac8df8223086603f433d80c501e218ea349c0870e0e1c24328869927b21a4c419806b086705ac14282c31b1103d62ad855d01e637041ed85d701ea021c28388f708664b8c31e8833247e455411691190edd18f65ac8f18886723dc2eb8507010e10bc6db806b1e0d03d62ad855d01e6) (ReplayFast.packedGroup 6 0x234c660821504ce054c0b289d482a70bfc0a983890661059642487c103ba2cca0a9c16502a6065414f883e842b1dcc1ef8cc104ce101417f81d52332085c10a8755032a335c7aa883e8c2319cc3a086110052295492688e28e8319cc079861112490a9659385a50b7a177c43087c1054919ce01480f310961d0433988c3249a1694339899f1ed2236a4cfc74d21f63112461c36f005210142d288c30c720e047b488d691870b8443a484b80521694079874110962c9c46189519ed2493446d48c38b4a16f42ef88630f9a0f8c05d8f4d1185234e2d288cd9ed228d2461c74d0b4a16f42ef88630f9a43ec0f98139270a28c2425c5d711da19541c68505065a3f8a3a0c02901e649343a042a5956a4b544ea41dd839e142c7bc81dd02820a923a0c5a50ce61d0447687a58b7a177c43087c11ed2230c62f88d68e8316f42ef88610f823da44cf46fb934a317c50e4673924a23b4593463397e629ca307c5bd0fbd17de2d2849f16f90a4605d83e326160a440f587690b12053c86f8cc0870b0fac6064029870a00a40798b7f0b4a127e2de868b0bbd1276412881b177912065fe8834870b00a42d2868b17790276425849c80532cb41c28029013910b626c85a519660e862398a9c813b03cc04e8b7d126a4a442d285bd0bbe218c3e6810916110b3e1bd8e20821305f47b2409d81e624d426c809d11a6042416789b882132df45cd88610f82346a04ec93509b2169433a85bd0bba21943df89f3013a01ac161810885bb027416e42a58a3e0e842404029870a00a415243a58e7649fa014c0f316fa175c24f84d9074a10b467e84d90b4a16fc2ef88630f9a21943df83dd0c6a4e7c8c38f4f10261db41b7876b0dea1bec3b28ef91eae3d9c7b18f5d0002183c31986730e7217dc3d28cb300d600a40db442d8b4a03cc5be8a0f0b7e177c24f84d9074a21943df8f08874b0e9424f84d901e62df42d285bf0bbe217c8218bcf0f624a4421643a5893e1d0426c85a50b7e177c42f904707491d060798b7d0b4a16fc2ef885f20862f3c50786551451127e0798b7d0b4a16fc2ef885f20862f3c212d2911209106e42487c10b4a142c0a081dd1006127c28f42a5870a0a942df85a50bbe218420d84d91199106e1c2841b054a10944f885a50b7e177c42f9043179e21843e0809d1da24c5496181dd027229c431f8a9a884b392c47942a5854a109426b84d91265109620d85bf0b4a176c42f9043179e0a9421285a5085b2fbc58a4425854a10b42df85a50bb6217c8218425169e2802212c5bf0b4a176c43087c1013a4c5421281dd02721d0431f8bef17151d060418adc885b16945f78932854b0b8c1ed91a10549106e079841a854b1694079841b141e10b406782a4885b03cc20d85a50b7e177c42f9043179e283c9c78a2c8837249433a89b2870b2e1c5968385085a169407989512522169458283f5171e1cec4f04385885a0e144ff8a2f165e27cc2d285bd0bbe21843e0874118be1f5455383ff07b60b8420d839315a11d061ff8a0318be316c56f8aa507b20b843a04a2f93fe10b459685bd0b4a177c42f9043179e28bc56d8b04945f28bc56dc5a50b7a177c42f9043199d28be4f785a50b7a177c43087c118b623b454a49ff81e62dfc21680f30b4a2dec4a8c4d717dd0e1621680f3070a27fc5a08951034229545178aa182fa3af24a8c5a5283e177c43087c114aa29646a084d705c240fc4a84a558b4a3da24ffd41f0b4a2e4459c89ff14aa2fc43ea885f10c22a8482387c105c242cc62f8b13207e2b6a1c2c0f3085a16946818e6b01e6507c2d28a0f1ca2176c42f9043179e0e12735c0f316f92d361018671023d10b62168b4d1659340e5938a0f14612d36173923307ba41cc1db8bdd10263be40448f1b0eda093c7ab442d81e610b44e885a510f627b42de85df13e6217c8218bcf1399283e1fd8d02885b03cc21685a5141e2e4c5cd88610f822d0452ec63518d639aa507c0f3085a3aec2d28a0f1736217c43090430f822f3c62f8c5b15ce18d46358a5c941f16fc079842d164e16941738c6b1836283c2f084d11699283e43087c1141d3aee596887b85ce487a216d41f0b4a10b45c98f6914b510b62d2842d1736217c43090472086260c5e78a2d0f8228d41738655207e3aea216c42d10f5283e62d8a9e90f7294c2d285df10be411c43d442d8b4a177c42f88610f82316c59b82e70caa10b45074f6f8b7a2dfa7b4c3f71a05303e1e885a70b820fb42ef87df181e09fa5b7cb6f16e13d96035837b03692dbe3c68b6e9eb71f1c0b84f379e6e2a9a38ac3750e2923363e088cc91cf231462f88e69e8716fc5974f378f2229fa794caad08e62c3278cc3ef28613c266598a129c5f136447042a5854a38bc46180a311a93c1e2a98b769e0728d43c88a5a91fb23f44e84ef786862cb2109c5c104253bbe82390b3160d3b4662f8c5b14cd3aee62f8c5b140d39ae62f8c5b14d1394626b8a489b130fc411493a69643316c268943681e72c840794d598d06280268dcc5b154d1a7631b83b724662f7213ecc5b014609f2082c3dd273e288440982b9274903ce07981050d39301e2688d1a8fb7073c3ed92be820b04145b34bd189a2324a211cbd102d5041621181050f1a2e0a3bccc070e11108e21180c5152e263454285bf0bba21946ac892a8847108c07982e72466)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41613282f707a608340a382b927522022021c043020a106c18d8b2c81ef1da407b80dd17b61c4c83b83ad016a30ac0ca9266863703cc1ff918707ba18dc31a923f06de2df418d83fb0f3216f42d285dd10ca218c3df87cd074210b431e8143036605f458b463d99662402216cad7085a24c21d0ca69074223d21fdc5a5150a0fea317c20d090308a477143fb8b7a177442f8807109e0fec2408f2912110fee56a8be116190c6e1ee83ff0b6e50fc68f8e730401041620d8043020a2cb20fbc2b902fa3b02082c0f300522df4a0f810503ee1c7c3c3871f150a18ba113c37b1a9d07de1fe8bd70c6e1bec31784d911c623cc497817b07f6260c93287e50e6e1dec400822717ed04160798b7d283e0c6c38b81a1020a07dc26c89210aca18f2082c3dd05ce0224409810502f63aa4752876d049e3aca082c10514291c5e1fe86370df71e640fbc5a50bba217c43290470f7e07dc65993ad11c907de50a88f501ae07da18dcb7d283e0c6c31784d91232238c47f817b07f60e0467181430aca24ba317c5a50bba217c43290470f7e260c5098cb311c50c6e1ee82e724860224397836f0f920c6c09c8e5d0b6e18bc39d8765000118be556814316190c6e9c2860b0365010e20d804306362cb2240c73b02fa318218dc0f306362df42de863513e2169476887c110c21bea18dc0f30c6a21ec173808906de306c18d848116122a640be862f13be08a415c807119ed18be2d28a5d0fae1f340d9813f15a112062de85a51b96177442f8861100e1f0476889c517c2273218dc5a5153e27f4588877515b1010e20d8b2d01e62e1ca0f85a500862df431785dd09b2238c46888f30e4e260a021d41f05ce1204021903f0e2d010e2d2862f0bba134426782e70f161d5418d87e1130628ec336861300864d4a3c5c72f0fa63b444d389c5139a1cec43b47558b4a18bc2ee84d105ce0e3452583fb13061f843f387c1115e3b444ee866d24162f62317c85f10c2411c3e089831c5a284a240c2e7153e294c4fe8c5b07f61f4c823904326ba357c0b98b11071a490c1fe903f075a0d9c56c87370f021a9c5ec8c0716ad02763e987d7013a160220dc0f3083618bc596429187c602ec1728291123607ac622814f0b060a7c5a6431f87be0754201838905fe49e49b083332332463c18f874f090118be2d28c6b0f6219541ff8b7d12fe16f43c5862f11a21d544e7462f8c5e1e6626c89348c5f1694317478b8b4a1e2c26c88d111fe24241fa873b02fa0d823c5c5bd0bba18bc43189cd0e822342317c5bd0bba1ebc43188ff0e822ab220dc0f3283e106c5be8b2d0caa19cc31787878b4a296c58b893502f60fcc26c8c928c5f195417185a50c5e28b4471875589b2177443187418f9a0422317c5a502f60fec4c18c930fce133c26c8919115e2424336933b0f51106e07980290b4a2df43a089d51e062d044c1817b07f61f845e8841b0c5e2c6a3a0c0f3283e0b8c32a8717170d1cbe8238807130628b45f08a1e8e2f169438b885f0bba2a146e58a4b160e2f644c186a70fce22bc3d44717a08e260c52546fb950a177234ec10911c519ce171869c8c5f1594599461197e629c2282cbf3152d0cb6282832d1e9d182e0be8a2c8c0f16f42ef45f78e2e243a0a9c3e30176054a1b6c2c9136900a607985f700510a9643887310d2e19ac10b862f110248dc65b86f88133174c20390c31de900a601482a506da0262294c0d505610db60768a36854b026426c87aa84cf0424514409981322cb20b2c17d02f6236204cc1650132099c596892b00521f0c1ee84011706135c91f90731e9e49f4409811d0c0d099e04c85a501e6099c49285bd0bbe21843e08cc311cd099e04c85a501e6099c15280290ba6101c079911d261a0d24350924d28b20d747ae9041043a04b43af90f7158d0d26173877f0111099e04c80f304ce1694152cb370b7a177c43087c111f9099e04c80f304ce0a942de85a50bbe218418dc7c103b90b3e56989c3028627d2152ca4715222dec3ea89ec84cf21ec2948a4a84570b9c3c390931cca1e620eeced113e1054e88e8ef5208239140f5414787e20b3a04cc153028e05941ef80290b4a03cc0ee8b370b7a177c43187cd15da05f488e8d01208208ac72c837b036a06cc03481390132099c1408c2c84cf174c20381d50ee64c349e34099880e075418d89af288e0262115ce590b4a2cdc2de85df10c61f341158aed06f606d4034877f1062371a115c17d15cd077607981a10b4a2c9c55081dc82cb17d4014414782a600a42d280f3028e0a941f18b270b7a177c43187cd02ca240c47c817d286a1c5446d890d080e174c67d41658b4a05941b641dd9ed2288a0b2c0bb07c6447439790411c61051e0a9802901e607740b2822b0b4a18e420081a11ed2236493e817d028d08ae20092a883bb03cc014815302ca07742d285bd0bbe21843e0885f100e1e942e988ff25aa51644648737042b05f41a441dd81e600a40b2847b14aa31ac2d285bd0bbe21843e086fb09ae182a0b2ca871249054e33980290b4a03cc3088153164e254401484050ee60f7c17f81d30792099c0b283890cce17b41988e5f045642da0b2c0bb080a1dcc1ef82ff03a60f241339199042e1d541c491e1211a397c1158653216e421c3c541538c2219cc0798b27122200a42d285bd0bbe218442f83df0ee6) (ReplayFast.packedGroup 6 0x2bdc2b28b0c8c230b1c5be86750f8e1e044358827206218423c0cd07170e16fc6658b770aa22d42311c4f5017e1a647c78da28b8f188c44344cd87da225a17cd24d02e102460ea8773080e034c4d78ef501224472153c2f707e21e7426640db8b8e1dc41fb826507a6316c3e99047208620449ae8bed05ea0bec17c817306ce1cdc3c086ad0d560a9c06d48e189ea02f409248dba5ba183246bc74d21261dbc35786b10e51234e1ee8812918713d49d147a98f523ddc32e91b7242a371a45ad093252a22d48dd42259dda4a5c11248b5a11217e444341fd83024d3c0fe488185ee08a465d8181269d14a640688010a523bd23d1c57f0f451836263908f086a183243bc20d1de121961d68e608267045477a4091812204ca431c1111de9217637780d2848f2174431824704ba373a431cf9d048a383a42ecfe51bd209247cb406380c6067a425c00d00163192423c00d17d520fe9568cf102411d4e0868ef48b0b0edc1348752853b4f6414e4137a2fa16142c1820504060ed406f8137053d170e01591d0832b170c0ca479fa6b60732342c38f12ad083e3f0830f0f39036e13283d304fa1e2c5f68685041e036c06c879e90770f5c95547a99f4648647bb44b384ca2fcc4119364874f1ff46c441898806255a04ac0bb053e12cc0c48094869f171c1fc81810e761ea41a788ad074e4902207c3ef081d056e03a80168297052c0ad801685fb24dc0c0893a80130bf4004480990122d544bc480985920afc4aa47d59b822df23e4c06f13011eae1f582c10f551ec61bb89728f570ddc20647a787c232d40a787a5985607c23c5c0a3265a316a148c64305211e1e1f5837105ee30e416e42df85be1b449cb42df9e2e1b8c7a9412b857604aa16ac2d505be22d214ed1f305391d5649e8977028a2582397c6a9131d1c9e7eb8e33094a3f8a34dc22912a50e6e30d869b0bfe0e6a313c6490b96429c3b981d30b664194313913f19a63dc2385c74b18091a364cb89950f1e25ea329c66b0c0904269a8810886970de41609377069519069248d88885b0dd421645ed870210b62168c5e82a71dcc20385d302a644749868ef51a0241049e4809101a516b63e68cfe8a6f05f40bd8a268a5744743b48ef5032230ac48d829e87eb0e944e0814313c50e9609f814115890e7e3a68cd70bda194c17f81d5080a514a028c5bf07ea1cec028857713c1099e0028b1e81f343445ea4051979e05f41d24043800a2d9a014d25d1ec9001602180051afa00a200ec2bb0a55001602180f30bae099c00e800501a626bc3538051150a0fac07c8ef5152e0e7c06a82bb103a1ff48774051935e1cdc2d2924d00a22df42de85dd10d6209c2eb839e888f0de416e405182a62df42d285bd0bba21ac413885f100e0fac4958b07058e0de40be87ba800b292c079802900860074028800516fa175ca0c9047103a0e7e54b82dd06fe0de4567841b160d00165be8a4b09a2133c3c883ed283205ec3f287e3208e20043e687a7103a2a146e582e50cda2f6438486a70d624a0c385856516ee337c29b8641000a20ec423873f06f20e7a16ec3cf07d6356a028cb7d0b4a2054525401d80520d0c0214005888e014400280db003a102c15842678052010c079834304ce2df4926887105ba27c454b83eb18a62c1a16ec66b0d2e16b416e89f08b5b133c6ab8a8485bb16f42d285dd0f5e21843e085ad27e604e404b8acf0e62085c1ef868c84cf0d0c5be89f104ce13445a88a4b28321f843e093230aca2dda133c3d10b7a16942eb88150bba1ebc4358a1f07d6209c20d8a2d06f20b04206404380862cb20eec7d3109e3182021c727008600a40ee8639044d077639385a501e6099c39784d705ba2df42de85dd10c21f042d2863503b90b7626b89af0e6e16946358b7d0b7a177443288630f7e1f3492687550212273403582dc8eab16f42ee885f100e24240be834a8e5f010c5c147278086292c2d280f31706135c5be817b0f0d1bd684985ed1cca199a133c04304cd10b609f912a85330f6491f42678052089e5c1878d170d03e620385d3261a4474172815301760f8c0c892850531010e02180f9165a0d2451b413b87b62b8a07ccb2d008610b40798b7d027616f420085a50bae1cbc37a841b0726068493e822701f2218c3e68266844f089c46c46f58e5e10042d285d708360e4c0d0927d0f0e136411389048277010c21687550276175c0798b7d0b7a16943c586f50e4e217c43188070f9a099c46c88d70f330bdc0a3478b8eaa04ec2eb80f316fa169437a878709b223ec48282f7197649c40a3478787ee324a37ac3dd08021dcc3a69093071a195437a90fb0d5e1ac473e885d0e1e067c0b6935f03e51d560798b7d0e5f05ec0be81730bae28a437ac4010e9a424c94a838d243e1abc35886f30dea16341b4830710ba219c97190d521b215cc31484908e4f38bc2ee413b88f6033c0798b7d02761c4c0d08e1b0e2e26a4470471781ce38f406b892a8e2710043a69093247e0e3402486b10df70eb472f8364827705cc0be817b14520126200874d247e0e349a0401d836606d400e813b0092455c223442d808610b431ec7c3165910b6021842d0eee2cb2216c0f316fa169452583f713e250cc567441b8e9a424c84f83890d5e1ac442e857287f70b9c81f43a185724cd218dc797155d06560be873b20a9)) (q (ReplayFast.packedGroup 6 0x2fcc1fb89b118162a623ddc04d14951ec627a855b02951d8e2d389a68ebf04a40928053010905760ae87538e462e0a3a0c5c1132a0de40bc8bad19c6411c09c881d0eb20b7455147238f262cb237cc043132505765be8b83009a2cb40ae821a8dd3247c99e421b8aba03ca0cdc4d7147905762ae8a4b02ba3c1c2d18543170d05762a982c90dd217040ae821b13e105761ef85c105921d640cd898d02ba2c1a374cecd152e0f3c87946958b46293a09bc3d1026d1a2634482c905762842344ca33057e282a110c07d04410e4609c83908cc70f641ca8157256251b41da91fa830b0bfc1f08157254206143cf4433a7d2199a1c8c39107b207e40fd817301aa07343cf807500f20ef48c58d36883742d420d434b90aa4b3a057d11d1dea03748be80790306174c203930d031a13d4057812905ce0be20a8c2e70ba626bc04484f5172a1ac4857876310fd04be27a834a81ef03dc2bf815104024a7c090402583aa32941f180250d764c349a38e3b086607ac1e48cd7025e17f4438913a8c1f1aa4566458ba58a299a295c67b2899142634490e91cb5092e12591b71b8d01360268ace89df1d849be8572885f2f3490c842e85a32dd41688a8e8977333c5e78aea85230afc148449d8b4630bc599439f8b7239743e281f0809b01341cf445397aa2a9a204d2d3164d0e7e31a8b2c869702f433486f9005e00f4094885d19910be6311826b87ca024204ac26b188a32940a4858701290a462df86a90d061ba20a9c04312c901360268ace829702fc34c93ef1b4504de2df8430809b013409b814b02a63bd488e80dd22fa0e5414891730ebe26ba148d11d1dea03748be807921d63964204839510620bac6e3415382960a4417c80f30cc6054c02180f3130e250c4ca899309ae0f443c9849c85f30a440a5903913e20e7c1f583d105f2114c3c989af132a2c545c7873702fa0d2a229c3eb08a626544c982c90b7a1e02229c3d10b4e0fac25d82c908a512ee58a8b8f06f2183a17cc39f0aa626342eb84091eb60fac17c82c91ada05045bb42f9962a13bc5c5429182960a44079815305f2010c1b6c79313290be602187bb1281054e29581528523174c1f5840903aa175c0c393d305221e4c7ad82f901a626bc4ca8b15171e0a94500873706f205f42de874128c614245c585b525b10a460c3829109760fac1b689fd0b7a221c3a389f089770a4432189f086db0aec1b6429185220a94229c4530b7a2df2229c3eb0f010a9615d82c915450a462a984bb07d62c1c5bb84ef1319086e5bb8b591319052e10d85d3080e052c14880f307d649340a9804312ba250c16087b117be261a148c4f501a61ac435789af080e175c43887c71a7e19ac34a84530e121d4c431860d27fa15ca10dc29105ca0a920a5cef5223a4c3406e814b22fa21c41ca821a893b16f44364343879e0aec99a41ef999e2c145e789fa826f01342048343026e1e4423682e5112e23941ca81ef162e0b046a24137809a12745c3813713e20f441f5855d1162162c39b872291eb3d8c473c6a9170523960218996893b12745c3489787be09a634c82e509ea31741348eeb0d7a191c384449d809a12744f881870e9d21460218940893b0d0c026849d0e9f010c4c6449d8b7e0f4421883df017e2e0c34c82e509ea317426391bb02520edc8af820486870d0c026849d0e9e04de82892a1016a02ac09b474f952e2e1c15d83eb13e216fc3c0472396fa2f3c1ca8723160d1276026874f07c230bc463804312b2010c9d98997093a2fca3a7c74f13e11eee4ac8d1713091d3e54b898d0e9e2fcc412881b17360fac15d8d6d02822dfc2a98b788e9f2fcc412881b19f11d0e2d389c48e633a3428d8f388d6f239454b46578e762f3c4288c6086ef0b041bb840e8c0744740c18ef50d0e174c3b981d50b7215a432b80930b3e145c2fe86010c061d0c43886b68c231f1c5be45f78b4e1e444ed404d809a184456785f70cea0e54473892b0b7a0fac4f887930b4e0f4461845f78d7e10242fb87ba83df0f7c1ca81d508060bfc391918f23321d3a026cacf112e24cc44b861103de0e5447387310812013433a83eb126a23441e888f50b1622c6458882711fb0b0420948f58e6e1cec3918908912f18440f7889717061cc41a148978c2207bc1ca88e7112e19d2398c5d3072a21c439893471b05239e0ab92a1196a0304058858322fa080c9b581cc912f0b1c2de83eb067f1e044f841ef92562b3c16383eb0c2210242eb839503de225c17788e705f2034c72c8b1515461a9c1e782651dea320463e8f0b1df6035419f48e7858e3c6a44bc395058e0fac43880d30e621a9c77a80d5112e2a5c87787ff0f82239696789f0912f46bc9a592a0910f4f4c9ee90aa83df18445c383950aba2df4443889707c207bc82893b30b061aec4728a710e764efc60848e58f2216fc16383eb079e42aa44bc7910b7e0b1c1f593d30e5a220c856881d09b2410c5e7858b0e6e1c8c57f48878f220e548d793d3110620748218bcf0b161cdc3918a711106207c3e092cf235e27c23ddc79319d51e761e7895c8d170de45834611931a1a2c30847818b4e3e1a345c68b0f2249345c3468b959e12ec5be868b0eae2e6c5bb8c2f13e118464958611146e0d0a3a0c37902fa14e442b8827101e1eea308c2c70c221a2c3ab8d070f0240c43a088208f03) (ReplayFast.packedGroup 6 0x242b493dc8013028400482ff06160fdc07c85bd04fe177c0b9818110d6199c1fd40a18616014495a800985fe0c2c07c815d0a860cf42de85df10d6209c5f989d50b7a177c435882717e621843e08265284608fc0508b4107ee09fc0bf92e901b21dc400494288a870c2c07c82ff02ba0fdc2de827f0bbe060443583fb904e2fcc576415d82ba0f64185920f00a1057618583f701f201449db827f03020574273890882bb0c2c07c85bd0bbe21843e083f704fe060417f805107f6273462d815d16e2150c57e42ff8e7e1bd439f82ff0f8a29fa17fc2ff061601441ca80f907b21fec38b875715351c5e1fe82ff0e2e217a39fc30b01f20fdc39f47b1876a501c9b091c28e73466c9ee434397e6208c1a140098e7200223cecc3b198d1e4e1fb827f030224123c8ccbb160d1dde26e8af687f70fec4e6475da7d207321c3c38716f91cfe13f818114e10e1e2e085df10be411c65d8ae6830b0e1c0c247338b462a6a38fc041170900262e085df10be074413f92e91022012c0044717a3aa2a9a35bc9a91ef62832358c5c111b91a765868bcf17190fee48483fb258629c2347ccbb12e518fe69589868c6325bc49d8c5b12a518762d18990869713741a54607870610322f8c94b126e316c4a241098212357a2f7c9fd1976273228cc5bd148d127e185805086970d2c6e8445380860db221acbc9168910767c8898e88374db443043918b7e3dba181c767066d09f630e8d5283df06ac6bd41b38bfa17e43ae405180a226320b3c3d704f9058e0b388b880a306cc1ec923f036601440f7871f02c507be02680f9149605ec29981a10e2d058e2fa822680a303e40d9804d06063da42d1805107fa0e4431f8b7680a30fdc7b48a890fce22bc2d185a70a6617d420d81ef122e058c4e68051140907be2998c2f03de281220dcb8d25e22c32181c1b307b248fc0d9804d01f217d420d41638e660e4c1ec8a3902c6417419b83b50606107465e8d250bf21d743b7441b945a014452d43fb962a138448441b3836626320f0c04d129d06ce0f086bf01f214cc026804309360fec59683eb0f2206cc28c8c2f0e6610d413683df0d32106c0bd8a890fc21f04229859d03421bd493c8c171409114e75c85ef1d69106e0d985d7185e0fac2998f03134e106c1e882c107060684516840d02fa208475487cd05ca1a7221ac04d01f207841fd8b2d036630bc3c883eb08a62a24823881d086a3cdc1c182dc886b03e41f58a89208e20743f087c102f6010c9e987330a3214cc02685d7083606843588eb90b4e17949f985f1102a04e404b888b099e467444a84350a46127c34788b30002357438692dd0c621eac39f44538366175c7818a13083628b40be837905ba15944108a3b0f9a4fea0d9c79107d6010c29985d7036605ec54487e1208e1f0440e860708a61adc502932317191ade34c841b034215cc85882e50e2d114e229841b0d624c8c586844715351ac64db84471399181e1f581b30f22010c8d681391a7a0de42eb86070b461272303cb8d08362c320d9c0430bae3c0c527841b145a05f41bc81b3108a269a0d9d1ad207204e450981b30b2b1f4416e449fa11e12542ca91bb0e6622cc3c18d5d0d62183224eca890fc61f343f0884919be1cdc29985d7270a370c1b7871d0ede19b42b943fb87f60fac24e8a89208e207465c449d87f612746178763093d12761fd8695093d0fee5188f69093a12e20f0c0f9009a07841fd836d12ea181c4ca83eb0b7a0b243c089428c0f25d41b68c2f129e26544c885a3191e150c0b98181132e199c4b943fb80860fec2bb846d07ee2a24823881d165a1e4c3038a0107a21bd43d58b148c0f1e4c2bb83f708da1bd435b43fb8c0e0fec3bb8c0f13e11dde2de8a5707d60b243a0c781134d181e1fd84b911990fee81c804283c303e4026898d0c0e010c1fd857708da0fdc0bd8a890fc2411c3e0881d0e821e4c9e98aa314020b742d381e106f2205404b8b15099e22d23a0c57713aa12e4a118c931ef22ccc2b286899636136c59e43fb87f6169c3b184b9136e0a941fb931128310fee7b483fa8c0f181c3bb8741185e11b434447778eee0db61b6897a8eef202430383f712f61ddc61789908eef16f42d1879d21551d0630383f7008630bc34486f5165a1e4c35bc74116091a261fb8a89208e217c40e8f690eae4fac5f98a9a8c0f15dc1fd8c2f0d2915de52b879314690fee344860710d6209c9da8a34872304e41fb85bd0a663da40bd857719c62be41b7873723c23f84846426985723b2207cc0f916f9077e3f087c10d6d03e62ae80f882bb21843e0885f208e0f5ca1381df012e0e4207cc15d01e61eec3d8928910ba0fec3bb80f304d2154c4c689f116ee2c1c54b80f91abd114e5c684531409217642e8dc1044d21766e080f325122e0c5c3858513e11ec62a9892b1d9a1ec46dd485581ce35bc495483181ce35ba10dc21b14991cae33292dc8b0b169c2a140838b4e020a282ca570a86296a10dc6a9149105765be821b16fa05742828b2d0f222e1c39583df0cea317405f82e51a1a16123cac26505724a4a395c72b216a1d2c3ca8c7b0d4e1abc302866b1a620dbc54b82dd103a0e9c58347b189ba1e82282c15d0f62154c59687bb1d9a14123d8c5530f6219d2282c5c10bbe21ac413850484d30f7c13486748f8b17042ef886b104e))) (q (q (ReplayFast.packedGroup 6 0x1a745c443e993fa2734502805113f10ea61648075072e00241d48401083e0eb41f483658e9a424c0248365031e226a1f4d3dd0ae22ab456c8add157e060426d846e875300244e28add0b0a2b82180c74d21260124907818f075a226c1b242cd84523dd203acb2d152e01d400482c9159e16941e782cd041a0c04a2d439589a215d2168c5bf05a101d603a8b66870f1d5c5b04075965a2a5c09e82c900ea3714412881b070e15d426e856716a10e1e16480751b8a209440d83778eae2dda03ac07512550b461f787de80eb2cb416888c7075e0f2c3348149103202f45d885b9013a0b242e083ed070e1ccc1bb80d503f63d8482384cf103a104c15b8221025201d424b80ea870f231c1d783cb0cd2052440c80bd17620fb42e08ecd06ee03540fd9047103a2fca1bbd18b02b6005c2678075215a0adc08f415ba316056c09043538b4a237a1a1d047103a23f2186c2f72741055e0ab8a3a85a315a4168430986fa2b3a168c2d116590c16916912f10750b4616489f1060a0b440048a62860b27c41f685c1059a1e02180c2bb0686129c25942d1951e0f449b987c1103e0df497742c9813a292a13fc18b0611066e2d28afe82ff38644e6409d8ad20272057c5bd16122bcc6048b04813b2ddc057868716fa02740578639009a055487585bd02fe06165b385711b9505fe2d185db10d62a5c5838b2d104e05fa0aac18d0c0502be0578b76827b15745be40af813a2e1c057813d19462cb209ec5bf0b4600241f790fd12560b1c85540af815e2a3c04e813d015e06345bc83f916d60a445c584e7166502be09e809d02aa06340578b7f166e10245b640af813a02bc58385a3170e1ceca14413d813a055409e8a91015e29b402683cd06ee2a6209ec09d02aa2df4057804d160e0aec1e6840f170d02be35d876908060e3c2c18957075a0c143d2409d827a02742de8610813b04f4057809d21d63964a1d8a6e813b027409e80af009a06140cd92c5027a02bc8758e592876272a0cdc8ef119e24341e981cf21d6241c65482f7070d061609e87c7015e02745be8a8f030a27ac2d39034830b233c5f9882510362e6a057c0af0f8e04f2057c13d080e174c04e80af04fe2df42de875710be218442787c126e6066c0c2427f827a101c2e982c9040a2df40b9827f0ead0b264e880af96fa1d5c43087c1015e4dcc02640af96fa1d5c4358827015e2ee4376813c815f2df43ab886b104e02bc09e80091356304c1f490eb137502be09e84070ba6027400489250eae217c430884f0f8202bc45d819b840a05cc0cd40af813a24943ab886b104e21843e0804d26e602ba09ec30d17ea0b2409e82d116f20c04592430d859204f41a9804d05a20e545bc8a8f0ee2169c04d83f904ca0af41cb830d1e550e5602683d50b4e2cd453d92d10ee20fe413292cf0fb61f4c17a82f720862ba43be818b08060e3c90d4353859204f41688b79060317dc54742d1827a027449142c993d604f604e89f1059204f49b987c110c21d5c5be8bf5165904f609e800911f616fc004858a830b002447c92c514bd04f609e8bf5165d04f6004813d03090b264f885a3013a0b24168814506fa0d4a168c009060217dc53142c9801206141ca87c1103e308c54c4185a6e624045e08a68815f2fcc462409d813a0b4404e81850d0e2dcc1d48185013a2c940578a8f1a2e2d82057c5bd009a43ac00480af07d60fec164878087f70fac2de8b0b06e235aa1d4c9eb030b0274026868713e24dcc09ec7c110c21d5c5be409d96ee168c02689f126e60f543e0881f10c21d5c09e8185013a2fd41d4840907f50616217804c827b27c42d1813d009a4dcc3e08861103e168c24992d325964b2406a83e7097629fc0c28b4089774b4c0268bb9177a18ca249c04d26e61f044308757103e0f5459b842f87d60df4208440f86e2103a204ca9f07f2139c1488b8e87f72fd45b143a997ea2e4a1cac00915c1027604e8b2f0812013458f8a7907f21dc44968ae6813b0e540048aaf028a1dc428585bd039e0ea458f8a79013a48b21d4c5db10c22c7c53c87c124590e562de800916462a0455b922d0f8221845cb857116390e1e87589071dea035492580d3056e1a9c1d44301801223ea17fca0109c22342168d11d1dea03748be807921d639640048397085d04f627382ff16f22fd41c882d1259a03545ba8c79115a200409e8a8e85a32de45fa839105a22dd217fc04d17ea0c0435d858305fe2e1a19ec305053d0bfe1c882ff0a162df217fc2ff18f22e0a180cb87039e2e0c5be8a970fee2c1a168cc79115a20041688b0085ff051445488af0f822124401881b1a22147c24985db012e109c26784c484ff217c427819b905a31820c2c1cf009a06143ff879515cd06166488aec82ff0dc460e415d9e8612ec63c8b7a82af134451e40a18336295a028c1810cad002605080090616013402893cb235e1d8a050c1570142002418580f9009a16f42ef886b104e2fcc51a415780120c2c026805102ae139c2fa850482af0c2c0288663061603e42de80a10012013447192c5134d0286004830b009a284a004c30b00a200248cd815701420c2c028800901f216f429993b70bbe21ac4138bf3122206141c3415786160144004815707c20fdc1ca93b704fe05cc47992a10f3e02ac05a875d0602056a050c30b00a2198c004c30b00a2) (ReplayFast.packedGroup 6 0x7ec0fec8c7075a0eac1d783010cfa1ca485088da83f7056c24f814d025e1f0c4ba8ae7155e2c941098a3082b7053409784f50b7202f43e185bd103246bc62288c70cd20eb41d583af0292056c06a82d103fa292c1f681fb0fca200454b83e9160d0c063a4932683fb28c457381fd155d0b461c790930e9a48320a6c14d0e9d099e1338974829b15c42b48079029a16f49d985dd10be2184823884914962d9c5bb8b511976142c2148b070a3a0e3c84992950e9a3dfc38e82ad8d5e1634433414d8c7a16f4026924d223a26bc0a681730e6e4ecc2b880790bba217c4038829160d07360a281cd06022b3a07bc8c7075619a405e80f6839b0c2c0a2804109ea073415680bd0f8604bc3118b2d0b7a0dfc1e6885b14260fac3ef857b0afa1a543c3818b14590ab629981cd06160514020802b055a35944d381d102f6216c4ea822b0c4606844e685ef136e0fdc639830c855b07340208151028a07346b2830b0b7a01044ea847f06fe0fac3ef924d0af615f431189cd0f0e26da0e6c041039a4a245968145055a216c52542ad8082073494480bd028a13d42de8669118e04e41e582ad16820dfc1f587df19da168c0348b8d0afe0482156c1cd00824a240a284f5165a088602088c7079619a409c80bd06fe0b441f785a319da01a4090857f16ed07360a28d6513e1062e84992950e9a3dfc35791bb0e52469496e41858c4601020aec0bd09ea2384029812882af32ec318414580562632091c3cd086102be015897a812b028c4f9407d81be396c02a812680831d3c015c05110d2008e5968041015e126c1f6809507a217042d3831101da008c1888095008202bc24d80510056133c05f83ed07a217042b4814b028a01f409180d5068607ea0a5c571029502be0c280ae805717042d3802a80470adc6b68413103a207c82387c10bc607ec9f9808b0046170a0a2cb5109b62e0a057c0950582210a015d3bd1086178442f8861208e1f042f193f30bca022c0118a6100561ed203ccdcb16cd01065258b2d008201e402680af1dea44748758e590266218c06a81730ad215c404a83d500a20b9415b8e1f0f660fac6b68413028a20740ab84db1695055e1568b0a815f0254020804d056e0fac6b6814516ee010402882e50aaa159c05741378d262cba03cc0410ae2014417285d70e3d01060208a4b00a23bd488e90eb01ba037c0c1917d24f62cb403c8129099e013404a8569061e15d2020c041146201043588157012a0f445268431149101060288041017e055c110855d072202bc59780950b4e2c646048b2a815f0e4402680e9012a169c0c583eb015e3d8a020c157012a0104185804d14620f440ae404182ae0254020813707aa28c40aec6b10b4e086c5268431122a394452040418ae215742eb84ff00820e440e6833d012a169c841904302ba2cba19ec095009a0f542d38403259a15a42ed8b2510c205143e081e3012e04a403c833d0d090736026809503160fac0748f4b0b4e0e44057cc371ad60dc4057418ba5a60e440c5415780a2055c34c8da309ea471c309856923d5055e02881cd043202542ae85710a3228c40ab85a707d60b04a0741cd839a0c2c3dd41cd80a2188c0e683951659103e1fc83f115dd0e562b88a4b009a02542b4830f081e16fc5a9839516d1103e59d8094861f218443587c1104e4dcc5dc8b0c839b2cb42ae83911496062e04a838f0b4e4b340c585df10c21f042f28139039a01e419e818885430c3c1504137809a287450c813714410256028840f05ca27c465080bb188a04a408f85a1099e035404a83f71ec107f611481fc85430fe43b882a083fb0bdc1b981fc84330b944388ef5223a037c06e8697030645f493d821887f70b845da839710ea0edc1fd440f80a221a459689f100a202ec62285a120722ed404a8b83159e0f342eb8b6709ae4ef4a2d80d5056e103a04ac9f100a20254525440f823e21bc09242bb857612ca0fec3f303f910261ea9378853b47d414e43d787ae1e2a1fdc2e117b90fa61f88794829713d40a543a9803227921d0c62311850e7e1ee839e862717e43c2431184da0142180c1a7093d03e618580f8800b126c0024043834e010a164c5a308e5028623e843a813b26dc45b8a6680a315a40288a9680eb083456a405196ee01d4050809d00120b241ee92b107fa204c028813d072e168c28583010eae3cac77c886106260c4429043018b464edc50f4051907204f4471893500a22422164c13d014200242de875710c21f0416492c526e623fa164c5a3014202744d393b711a10a468db921925d509e665f87f282ff170420d85de8143157403a84e700ea05fc41c830100ea05fc05085c103a20a441e982c90b4a2e645c78b8b0ee201442858b0517660adc1068279172e15c45ad427984ca217c43085810fea09e425083a086030b24341807502fe0a4424d86a10012234c43b40a182fe0b2403a809d1072507c050429182fe01d441c8009013a0b2450f800907ee2b741488ae08143126c52d80a11742295a164c2c900ea4a245b342c980ea139c0bfc07500120e5c16483a902fe0ff418085c127ba0fa42ef88610f824dcc693858517150fa69ee8a05140215c42e08c0913b905fe03a839707d2100493e85c127ba05fc2ef885f10c2411c3e09373171232ec58643e98b824f741f485df10be218482187c126e6)) (q (ReplayFast.packedGroup 6 0x7f629981a10452055c753817d129d052e08984010ee607dc24f801d000a14cc63585d3135e034c72c911d19c21cdc0b990410cf208746bf85a103fa052c4b985ed1399052e2d083f1041e052c1b0899112ba16d443c8986841f04ac24041fd960a0fc45008361132907de0fb801d044d07de08981f7241e0eb40fdc38b08020d920fbc11308024abc5678113080249f4583839704f507864d381dd82ae27320c5c3ad2849052e0ee9372822700743a9407d8b4e1e5a00ec01d09ce127c00e807d0c46010c273898c80fb007427380050b7a01f427d84f50086261c4a1895d0296260206dc17b0c1501f6002801d05ce062c1c680db03c2169c03e83fd24860eb4089817b0bda2b3a0f0c12b031e1ea41c089c4831f0ae44db411380861d8c4d38a1f18be0e0409f85ed0fae05cc3e68367036e2f2403886131475036e00e84e70226062c1fe838d000a250c03e894f12d2036c1739243075a16f429983a11286253c4b480db039e265c3b883f912ba083415c87a9031e05cc38790f103f2083c747418f886a0d9a06dc1cf130e239406d895c831701f4089801d09ce0b9c00285330342090c1d08171031605ec0c789cd0b4e07f20c7c17b1abe0dec3f087e30f821f3440581b500e2063c1148147243a0e744e38ac11ef2159456b418f82f61e620c5c763145a063c0928a1e82e325cc4a7896902af0dcc11f407d8226007427382e710f601f40268089045a055c1d0821882af010c3bc897312b248640c54113822611ec00e411383f6169c00e887b0626139c00285bd045e05c426784f50086044c0ab85dc82270b9c0698ef50de2044c613417183f614cc00e887b0626100427382e7000a0d240d08243074205c40fb817b0b4e07840fec5ed155507862eb8d5f24e207820fbc22f0b4e07dc5048a17041a0ae41c0938d0f520bd40fe41f78b4e04940be8269140d05c629981a1062608bc2eb81710d1e1f8c405897103c30c4c0ad822f080214cc0f092b304960eb433684ee82b74b740ad41e186de08bc1f9818103fa1db417a81f7068a08dc11e4171928a25240b881e1041a2512121c043129a25c465d87e10f8218fa11fc3f7110108663b690c482af217c43090470f82055c2f841fb803a139c00281fb0c4621420fdc01d10f6001418984e705ce14cc117885102a20e840d08941031e05ec10c81fb07023b2c76782371d8508664dd8269135507ee0bd876d03ee07ec10687e3135a202c3cc41f79d823afc1218ec4831f26644cd899d031e07da0fec76b0eda428443f41fba75a063e1068998831708340b8c2b904523daa0adc7050e121abc329414d8eaa01e4558414b8b4e2c82097c44d2422017c100401d803a3bda03cc13f0286274a00ec079000a007424f812f07da056c27a86230c762634a0c87e1208e1f0440e814b0b4e50cc7bc823f14ce2b5404b82dd03160de4556414b938a1d6c4db412f893e12e44e8831b12e900760978079000a127c03f814d0b4e056c31183e50296253c50983eb0039056e03c874e829b250c4d382f9008504be0028079093e04bc31183e51462052e3118090825f01e4133412582fa10b203fc04d143d01e603c84f5000a2cb4092838f080a15a484992950e9a3dfc357858d0b06163c433812f031e326c26492dd046201fa097d1e1060e1cd496e862901e10496092812f0f22411c40e93d30f562c1a097c569029501e62b48078825726dc10689c480f304ac002872d029a0b942b8815b07da01e4649812f02e60e3c2029093252a1d347bf815d82a60ab20adc14d0ae20b9409580050e5a16f46a885dd10be411c65d8ae7071e101484992950e9a3dfc357858d10ce054c0b983f703f1054e1b4830706ce0d341d683bd06420a5a0a6c0050ae21cb42de80790bba21843e089f10ba22d9a097c07919260604583411f80be047a095c005024b292c0268219061609aa002c5bd0bae0494095849f000a4a240b8836d025e1d1c2bb872302f62cf456e814d06fe0f3409c84cd0eb20a92097c12b024a0014944836d0bae05c424f85bd0a6604bc2bb817b0e462e2c56e8143029b2cf46798adc825f44749268669208243b2002c12b024a00140218db6800b0494095845307ba127c20081bb2552234c350845302a600140218986800b14cc0028995129e2574704923f041a06844b981811d8d04ae092812b08da4a241ee92b1241e0fec1cb924b16de0ed41f383ff0d424d6415b8e1711a60744097878d15c22c5c55383d3041a0bdc132868304f104be0e88b99160a2b7455187710e7606041b982a6825720e43a98125824a04ac9448ef6825704ac0928043083a0b9c3398c1b024a010c095841d05ce4e7c1ee85330ce618dc1dd808903a6175c2b9876d0b6e50fc20b87790baa14942588cd30e0104ae2738ef7024b053409784f5017a056c24f862302ba07ec2b28125093e16f40fe83ed02562a240bd9047103a0b44556844714cd0b461bf8ce502860b7454d41fd893e253c5278a2d143e284c0be871506f216520fdc15b029a13d405e85330bae0b440a6815b025e13d405e81fd03f504ae4b98969025625720fdc49f149626345838b7704262b3a0aec14d02b604bc27a80bd060215940fd8125a1264a548dd86ef09ea02f4352812502ba03aa180c15b029a13d405e85330bae07ec168c18b0ae507ee0a684f5017a) (q (ReplayFast.packedGroup 6 0x68407c8b7d0802001493e80e7028e035c5838181045239020b3c5ad0fc5055e948807d82ae001433a8167271e01f20b3c0f902ce13844f88a4b0b4e1e820b3c07513de01d452485a700ea00142b885150f41007600e8a0082af03e40ab8a4b13e2035c27085a705ae2a5a0abc0751705055602a819e81f3001449540998b7a1eba03ac07501322f8c0b380751b822df404c924d01a61a9c4d78737064a0c2c07c815702aa056e01489c882ab24e40aa893a82af00149268e5910e219ac2e9840102ad03e603a8dc116fa026492680d30d4e26bc39b85a702b6060c96a81250fa61ff407c8a6c830725640aa897082cf01d404c8be3000a01d46e08b7d0132493406986a7135e1cdc19281670336060c462419b81324934002818f824a24120c1c1551191059e00288bf02b702649268e5910e219ac2e9807508020c2c0028157872e3424006821d04710556320815881f304fc13283d507020ae410685ed056603e209dc20d11a9026609d800500ea37045be809911c6052e0ab89048133026409dc71300e901263a6838d0802012437d923e813301d46e08b7d013204ec0d0814b00ea001423d80e7080249f406b8e471c7a05ec17e879d0d35052e03a813b1b82051c5be413b80ea0e5c52580751b822df404c813b02121e740f0410982ae29b204cc075107237041ee8099021214645be8147230a1f8c3e6814b02f633fa0a3c94f145200a617b817d0052051a084d093071a490c37988d6813301d46e0851916fa0f7441c923f0132176452583f70212052c0a1849c8297055c4b841098212262204cc0990f42168c30e810982122c3204cc94d0592291203ac075000a28dc04c40ff931a2c1c163835881332cb4002892b00ea0f344c68a4b06fe076a03fc44b247a180430440758aba001403a8569249a15c403f93eb121612243d08a3080ff001449583cd06fa01fa03ac0750296026407f84b916fa2b9c4d787370b7a055406986a7135e1cdc43885f90bfa1774267815b0452056415b852882ab059c42f40998132060c0a5c07502aa026407fcb7d15ce055c518409996fa02645254075829601d45be80ff165a060e4d7873708fe2c1c3d5881d02cf201c0acc373137d054e5428b6681ff03fc04c815715cd0266185800501322424289823e81ff11fc00293c1146a001407f8a4311c633144d3414b96fa15a41c792950b1a1d347bf90930d5e219c9d9924d080a16f4002815902961774435882702ce0f341f6815311d234ba0b3c7a11215054e1e6837d02a5052e926814a82a70fb42ee8c9310d605cc4138d4b02a5056600293c1029617744358827146203fe1e6837d0e4102661e6837d03b501d6002809900ea03fc0a5c30b000a2d24184815881ff052c114830b000a175c1b980ff0ad231c203ac00501320dbc03a8159800a2d241e6892b00ff076c5254075800a02645be807f00ea052e516814b03361e8203ac0050bae055c9e0807482970014484407f800a052c2eb83e30ae207243b6850103d601fc1448d288297001417488e90bae01d603a8f108133074c3b9830b10e2174c4d78407040a17f404c8d09222e3bd40c1827f001a024c0ac929b0792167c1f181e905d223a410e8ee51cf61dfc9974113a1ea48840f640ff80ea3e4a03fc3e3008a160c0e4841680eb15c4280400580ea0014113407580fe052c27380f3093e03fc3118a6700fe0b9c0a584e701e6127c1d080ff01120dbc94489c50b4e25a403a8167281101d60a5807f09ce03cc944849f074203fc0898969138a05042a980748227127c4b489c5031e05042a98ad481ff01fc273814b05ce03fc2d381130ea20ff41c69243075a0d9c0b985ed1319044e07f807f09ce127c0a580f307424a24173811307024b5409f81678fae1f3424f81671cee39ec12681b6831f39dc0b3c55302d5044e0a5807f09ce03cc24f862312e6257417b8373041a10242a9899081ff052c03f84e701e6127c1d092890c4604ac173818f1dc900160b3807f1b82001424f8ad9022603fc54f4113800a01fc6e08113251227f40b38993093e2b6496a87d3208e31ac4768a531abe2c4207fc00500fe3704089928913fa059c4c992d50fa61ff407f840107020ae43ba820d16224e341c690930e9a1a9c1d141f7953e083415c8f6b04522c0a0b3c07f080237040028397255e107c1d681fb24fa2c4413d8ad8822701fc6e080050df201fc2008dc1000a139c41c924b255e0adc17089fd16da2a7c1328167158e099410683d680ff01fc3a940f9900a50aa03fcef70226001407c81f700fe2b642e080f3216a188c557898d155a299c1bc820e83ef044c00280f9029603cc3e390b518f6188c353855303ee07f42e0898d06fe083c54d821314e1083e16e8eef103907f600280f901e6188c4a78a13145a0dfc16e83a7103907de51a897515ce084c592414b800a2df2089c0050279007658281251315001600e82270296044c0fb801d000a49349c7838d21264a543a685830b1e07f424f85bd138a25a450f85c70b4e010c0bd83f703f2324c3f084cf14c61f0439284c883fb052c0fb924d000a27c42d3898d0f2e292a0a5c1f7093e052c555814b0a6607dc02681a1093e044c4b4817d080249f4475407d80fa07840928157129d04962d381248297052c089840103ee001493e81fd00fb25cc4e6807d1459) (ReplayFast.packedGroup 6 0x3fc45f83eb1212303496d8214813341ec02840498092027c00280c500a20264509894f11c60b4c1bf84150aca209451d881b1a0d0266002805101310316024809f079a001481c867507d616f406293cb11c6290c26c82b4818b16f40028043079a342c2b488be8133263442d807480930c2c00280490b9e1d2c062807d00a216e463d92bb0756216420b8d7321da05b4098854d0ab645aa024c09f000a0124028800500ee2632024c09f00922df481c85bd27660f34002815307d61784856885f10d60adc8238827177210441b78099058e238a04ccb0703f210143a69093252a3dfc0b9815c80932df404f80050092014404c894f11c60dfc4788a568133001402885bd079a216c1f680990c3a42aa024d0390bae0122012c4070ba60c2c3b98005004a014204ec0e70139031e002903900a1027e00e8b2c813b122c485409b826205b204cc2d5117a0b4c4ad407d800a03cc062805080ef292c42d8b7c80930014196401d8092069c24f801d00ee013402192890e8637040028a1f1ed22b6203bc7d5000a01246b28043003a4a244f8401d8faa10040028049008601dc2e987b7009a00746b282ff249a51642ba89cd0e6e217c17b837507e205f43d64077800a01dc49584e10aea217c8238d55149501de00e8b82809326349308048805300140144049800a01444c64029a512010200ec47b00921f0c6e08b7d07ba100400e807703760014073809b008616e403e923f034249f401488ff1c86286a014c09d0342001402180e71c8600a404c8a08813b00140a5813b059a236204dc01d00ee259402487c300ee06ec00e816301ce0f742008005013649f43a78e690b7201f4731820d0d35026e9488049800a012404d81510081026e024801d146d01266e0807708020014024804105ce073411584f50c464e8c93e81f71591012600e8dc1062601dc0028b7d0092039c0d08e571d7a058c0bd817d142e35944ce4077800a11ec004401d800a11ec0284005800a0074525400581f2001424f807709ba15c45a8407781f2001424f85690e721e82002c005159d00760268005800a007411340758aa62df2002c01d1dee01d402180f90616001403b809b07ba2f8c409809d130e257426c809f041a4a447768e1d127e031c9af81c2813b026c6518076813701dc5f1807500ee010c07c809b130e250c45b912f024901de03a80430616001403b82e30cea1954925817080ef01d4021830b00ee02744ae8397256230641fe8c71028d027603a804301f202744c38cb1129d027603b83dd01f201d41858397256230641fe881318e202743178a2c813b00740e88d5519621f840778b7080ef01d407c809d057a01dc5be80f301f201d404e82bd00ee04f2077cc9115fd0276509830b1aaa1f843e0809d151901de39683d304ca01dc4d386b701de4afa03bc79d196227a203ac077207201d203bc0750b720f74185800500fa01dc8c3839f1cba419c42c80b30a124a4449f81bc818f08343178da100d625ca03bc30b00ea0f742dc807d00ee2df454b80f90aba2634002820d00d636842ad808680ef0c2c03a83dd0b7201f407c800500ee031c4ae81571425031e29980f9000a02644c6407786160f742dc807d072e306492588191cba419c91f8c71029220ac03b8109142501de2998076813308340358da1010e0384276864480fb43d491081f280ef4bb411c820d00ee1bf4621407580ea001404c8b7d02b619d407c801d17ea250c1ff830b000a04ac1c082c300d6060c06389cd0452097c0c4807d0fdd06265d791b71959060e5fa8199250e0e342ad91350a5648546df415b80ea001404c8b7d0cea03e45fa815a824b0f540c1895c813327c403a809b01f2056c171865512da1a64104812512e61ddc04c4125800a021c09293af1301059ea0b92f682b7056c3eb87cd0fb21fe40c4816712b906261ea8183857a4cda04dc0f906160e5c5f1931b01120eb41e582b7031224fc04d812b139a0dcc1488ee68137026c0a3c27b14e1026e9678265013603ba03ac0f9000a01d40a38b7d0cea001418581831286269c09585c100d60e044b184cf27463b9c6d0855b223d060e0ad87d30fae411c3e68d55129e059e09f845082b7169c95f92d512b9051e07c81471286269c0abc17b02ce331a0a3c0f90616169c0ab8797028e19540b84157929e04fc96a819b0fad051e2d3879d0f2e257203ac075027901f65028c91136d01d607c807527ba051c4d38cc7208e217c03e857113b9051e9ee81470b7a055c509834b0ae228ea0abc79d198e1acc54d407580ea269c0ab865503b9055e07c8075134e077c663407581f2169c03a814787b60b8ca30896d0d320edc14d809719b61f4c3e0904710c2355451d807d8b7a13742ee407581f22a5c2de879d0ace0d2c51d401d803a01d43a9401d80fa034c35389af249a18e42008005028e060c1ed867502ae007427085d30ee6063c04c815a831f1cdc185897305960fc41148159101a20040c782ae83371f34228418f84c60ac406a93aa830701f40a3924d0c72370403a80050bae2df42de8157003a13844c68043013227340be818327ba27e42ee909b0e29060e31c89b70616060c04b8260830704ac11285650a0d007603a807d0c7237045be8147249a00720abc00511a2063c45f414780fa01d4002883c80fb370403e883902ae))))) (q (q (q (ReplayFast.packedGroup 6 0x3464090884702a505b6419816d08ca115c6fd416d9be2117c7f74163a05e40b436b902682bb0a7c8cb415b8b5e00720abc5871139054e2d88caf2376163c93a4031806222120a8c44b247a1944602414b959a050c4fb41499f963efc7e341478cc22d42048c5571842037c30b86bf028e429c3248a8719c2193c11a85fb0ad618d410f866f0ade18d4048924d2082021435184191ed9051e35f80e9184203cc31a85611a3231ac0a489f116ce1aa435f86a1152e1a0c0a3414996f227cc5b48a99060a2b420a3c2bf01463f240868e34828b13cc44f413da42a4a5c90c91b7048d04ee9c0848525d904ae2fc8c34824b2d1c6c981af1cdd048e5538b990d062dc2084ce03148504064da8d5913cd03fe0bd817d145503ee61e8ba90352315a07cc3d304ca0ae4106831904ed03de7928db1035e3a1a079ccf5003903be78282491b65039e30f86250e11031e01e843e818b23dc68286d30dca40a200dc23b1e0a006c06384831eb23cd406286db1ec5036624390ca803703640739181018e3d6432680690eda3c9c1288ef32892425c60a87611c563e1435f8f4b0036031479a908523d646fc287860c818b119406240e79e2e039c7a980ef1b66095c3b68f2681df039c8e28f5281cf3c5c12d824f04b236cc7798f2703963eca063c0c708561db478b8f2704ae03668e28db2818f115423b848f1e8236cc06c80c71e2d03662478db309063cd422a876d0ece1d847938f5f000209443868ef328d6164c74440c7818e090478240c7849a095c7798f270526479c8918e2b1d123adc00d80fb035204041ab8000800b001427140c5800a13a2057c00522f1027e0028ab2813b3a6475184591d3d02662e6904f0af2339a041c38306f6240a03fc3d122a64c8a03ec5b3196901d62d88b9c80a312dc8fa404d8aae0072024c44b0c9601fa021c005159501068cb82050756347a015c005152500a62b7801c80470014493401d800a2e02004cb29000b010c015802300520074004804d008201d407681a7000a3b546b289c9071a15944ec806d010e1fc2021c0290056001400480ed0046010c2dc839f07ba39740f88859016614240358db8805700ac00e8009004600a40268005165a33bc412881b0aca0312015c01d000a008c2df8029009a3b3402485de801300ac00e80050b7e2cec00489f08057008c014804d001200aa020c5bf000a00ac66581a7061605ac002809f13d500ae01588608013008c0048029008600740268005073e4a244928ed508490026011801d005201340048b2d19de207c015c7c125aa27c2004c0090046010c0d3802900560104495402b8012008c021801d0052013401584f5009200a4011801d0b7e013400285df04424faa024c86b104e33bc596402b8b7e00140158ccb124500ae015886a80130024074801d000a23d2015c82719de242a011c98d003a0014024802b0046014492a8b83010627c2015c02300562cb4002801d0b7e0fe4163833e8057008c04c898d0052013400e80050056014433a942d0b7e234403e8b9a813325d4002802b121501f60e783cd07f2217c430886b0f82209ca15841305421042011c023131a328c01440238046031c4c6402380922634076807d16fa00740028029009a026404e886b104e008c596409d800a0a8c1c340778f4603da024c005028a24aa020c7a309ea03da014ca4b000a01dc015849f0052169c0248acf07aa04fc0bf402993e20fdc2e081d1000a01dc015849f008200a405e801d0ee2027405784f5039a2cb40248b7d159e14342a883cd070a0dfc4b3881d12be22ac9dc8b07208605cc0bb81750d5a1aac06c82a917a6204439b82fb01ce2a5c10882bb0cfe33248dd854d0a5a41f4432869e81cf00140c240af813a001400e85c100ee00ac24f80af01ce03bc079855101f20f342188b8281f300145668abb199e136c84e40f396f6048c56440ef800a00ac24f885b02f6183c8eb40af800a00a405780ef0aa21a4c344909d254903be0148b26815f02bc002802902f61a4c8eb409d800a0fdc2e080770056127c07780491d9a2b3c1e6809c81df00a459640e7800a1704015898b02462592057c005005202ba04cc005013103166838b50813f04fc746409d800a3a2a012c14d13a1008e1e68882803b2e1c004c025009a03bc04e80e7058e031404f80050012007424f802320720fac33a85bd0e8103be073801d000a031424f80231061039e0628005003a127c01188e3000a0314004801d093e008c04f9039285a02741f5867508661e4a04fc09d01ce03bc525800506a63554823881d013d03be37a80c481cf001400e80c5093e008c495409d803a0014062849f00460272062c025159d027e0028af515fd009604f80e7004a00142d383eb1a71027e01280e7000a359404f801d0f8e2c9a04fc02501ce4b543e99047000a3594012801d14622c9c6af90b515cd00964c680c5249a26bc04f8737004a00740028051004619d40778569000a0ddc002830e81df0d1c4e640e7804a27c2062c005028a01de00280e71cae01dc5d288e280ef001442a4049800a0512012c005004a010404f8049018a1d1c2a98076818b00140128041005603142e98407223a19a4986812d06b9031604f804906fe0f347668a4b0b8200141f687de809300140a280258092009404f87c7249a26bc5be8737000a) (ReplayFast.packedGroup 6 0x76e09f814114c9032682582051afe032466c8d488193340482080c8806300c495e8de108be3f3a038c07116a1039e073843c833b166c5a84047808e34940b6c49102da2d420ccc42916a100fe724803f1d51063e0c786dd0daa3c4a0c7cf1b0db23d5a0c4c88f0732369a0c1c44b0c0217fc008417f831e05fc74c84691d3505fe23384651d4500462268011002635a2092cb4703de0492057ce791c720aac744409d82d606841b5809d015d04de1bd8aa8813b04dc04e81ab06a102760bf809c813f0e0c1c0809e82ff05fc75084571d3505fe22e817e826f04dc7708ed908b23b720bfc4631d2d058e372902a818b011468280c50dc21b6c7e0402b841a00aa0a6d11d00b63bd2049c0930a49052e75781a91d0104de0cc846308ba3b5a077c17f0a6e2bea057c1a1050a289473740ad8d9e1b9c36d86e11e2e3c544538f12814f3df47c0408b995624a4488878f126901e60a680791379012e566813f029501160b188cb0d8a1b2c815403f8b66130469140319fa23f6422d8de4804f19943358be880433f7c0108feb0dae3f9a010cfdf00421b2c7f240218d8a3f7a003c72f1315000e00e80030d4e00840698003039e498c17282e1056e04dc1c183eb0ac2009c00389ee804f1aa45bc807f13e5008617281cf0006008410d82e1026e0fac1c1856b0aae21f461b807102f61d14544402180061a9c0e7802905c2172c3c4870b180a15ac0228151004217a40c287610eca02b2010d13f023a1d843b292ea800f0f44206881f0f822bc2001c031007e0b9401380030042001c7a987611809001e26782e51cce001c44f91671ea2128c5b286db1ead008679a8f310037399c003c56b23f1000e01880270ee609b404580a7003603b408b804b1c56000c00390708037327426780ed1b6603bc010801b04ba3bcc793828905020a1c0e2883e814f133c231856b014e0b94733889f22ce2d0c44884a3051236c412a8ef0814f0b94733803f022e07ac44f8b42811700c4013803f1e6a15ac3b9803f014e02bc0458da8815f0b9473384cf01da045c86a81eb1dfe2d0c8e38619015e3cb2053c46908ba36a48b68f2c804f00c43b9803f05ca009c79a8f2f1cce047427c8c011b523cc4045cc8904aa09741248ee91e3a078477f4027807e060c0c4856b05ca399c01391f91e8d009e013846708b236b48b68f3a804f0b94733826d01da077c71281db004e3c040f5819d105e1ee4053808b1c9e04441248dac83d7126c8b380a483bf045c1448dad033709547764189830613cc27c80310ee60b94733913b023a30040149263039e046c0c4819b03bd07861408287190d077e27c8b508337119c32d8ba9225a1944a3786790c0906266008daf1c4e066c0c4865a833730045a184a91ea20a2c1058d42831344b48b585470a9e4d8c0db41838062172c7a5811d023613cc27c8db31c56060c2338f530ec21e0a0c1cb4309523d641458ef304760954782842b1ea5006e00d82551ea501d627980748097044408b811d01da3d2c7158e530312009c252808b1d6e029c0258c7480630b94074803f1e6a32740c180311e4e077c7a5811d0335077e7938c9d04da06240cdcdb3048a3c14442806106b60d7c84883a921f106260768117022201547158e53004e129404580a70f6a1ee4863882f12fa3d4c89b909103c100c60c1803f05ca03a479a9263005209b407680311e96062408b811119ba38ac7298f05004e129404580a70f6a1ee4863882f12fa3d4c89b81de83130b94074802924c600fc0c180311e6a3d2c6d984650ad62d42018c36f01d2047408a84f900621fb40c4819b0ac2155c744859d0509066e0cd856102d5066e2ce83890a9e33a2018cc9f193a413c10383b700621db40778f52830700fc17280e91e6a073c1368eb703d63c9c0c1819b022a465a0f5c0ed035606b47448db3023a045c0888f4b1c56394c01384a50116029c3da87b9218e20bc4be8f530cee44dc0f0cf0503bf473c7a0419b85ca03a475b803f1e6a073c93180290306047427c8db30eda066c7a984670ac2155c0b583891449060e17280e9007e3cd47a58f630eda15ac7a984630dc22d6a05fc479232900fe2b58561007d02b66bb81831e463c7c22e8a24807f02b401f81170066054c21c403f815a00fc2b080bf087247d442540ad89f213cc842811d0ac210dc21c909903c100fe01485cd007e046c08a84f309f2413c1018207210a0edc0e68403053a45d42a79040807f02b42e685611a3200fc2b581df0eda10dc21c81e18bf2002c1188d42815b346401f856103d618940f080ad01ba073482741eb8ad610da0f0c03f0bf2187c0f08769064608c40198f6c83c3189401f85cd0052078405b81cd040a07a62ab904083c3158468c856b087100fe2e681d500320a2414082870c5a00fc8df81df0242037406f829f278e07fc2888d4683bf04448af820283bb2a2c4b5896083b747fc86a812083a315842b590cd109610f20e7c029131907361d591e283931c3c884416d82da20cc2248b9e83773ad40dd8db08387313c07d41bb83523a1a0dbceb303523a120cdceb703523a22063d1f30672189406341999dc23b7c22b8eda831f362c6c784631b2106262cd876d0cb106161c18b2c83073aac91c92ea82ff14dc0bc8a3e82ef0e0c1bd8ae482eb47ac6a141718f1e296a05fc4f3017e)) (q (ReplayFast.packedGroup 6 0x2cb209dc13b1b5904fe4fc813f04a72b540a089c483b7076c4d842519e723d3c1088f44849f47d462a8128849b0d8c2a58bf6845308a41268f3104223cf2126c22704323cb2125cf1f1e3a084c79142439fba3f441098fd8847b42f43b74231810e3452117cfaf1f6e08546ef42299e763cbc1098f46843f383410a9010843716c42f58157237641bc01e80d682c71b7c0b1420d8c3605b2104c087033907160358bab1b4a2ea4144828d050607146a141f589ee00720e8c56b003906ee78f8f210442369a0c0c76d1b2904de0ee896b026d05fe16c8b2c82b337d41088dfe828b3ff480782151c150416047810482773d1c11b8f2e8213042459241219b26047629a8daa822b045479882151e79045611282371e5904260cc8b1e820b12b424c40f98a9e007206fcbf91b7902e62ae8544814f002c21e40a5a32a3344093409d8d7e024600381f8808f00742d985cd0236045466a4021800e2c7a00dcf271b6606b475b400785ce0074001856b000e49442ab81570ac22a5400d8d19028a04ec04a81170172027471f86b9087a17e430f8021159a0e4ca1c402180420e3487c402181d22c14117820d045208247b9401b8006001c173801d24a2155c54a85610ade15ac4c6801b07ba484c9189291160a02ac56181f3012e043408b81390486008456682f706ea03e2010d2910b66189c91883dd072638a49458067076a50bc125832f1ed9006e00e800724a215bc17380030aae2a542b0856b00360444042933900420f641c9931926b500868db8acd041a191200dc01d000e49442b7898d0ac2155c2b582e70006006c8fa9421089a011c0b680a702fd006e00e800724a215bc00185610aae15ac090801b180610dc21c90990bf2002c42382310c2e41041c68f6c80370074173856b000e49442ab80030d4204840108cd10ade26342b0816d003618d406f817e80371a84084801a80432d942b081f5108e10e4052401b8036429c10d8f58800f024400e856b05ce000c01084f3028a32bc2ab815701d2158404a811701720274078843d0c3e01140828f4b0d521b0c00341058d9e1b8436d9028813b04ac6209273049902562d884f320de132431281d080432d9c04e809500421aa400e800305ce03a408d90650d422a5c4f88683047900860828021071a2c1a010c091003a155c00182e70ad604140ac80210ec22c1c2b0856f07fa4a4491f811d075a07241b340218006007408282e70d42027404a80e902b215842b7898d0aae1aa4048856b00420604948811d022246dc32282531ea506061c08aac82b30a64583413d8ece09f208ec98d0d4205ac08e838d0eda06840dd8ded028e27a407783a51ce9047635080f7158e01c41c08de50db637aa04ec01d214e2f142e5840126de17d42b08627009a192408280910ad60b9c001801b1cce087c21b813d023a15bc4c68765013904f635081c71bda2bfa04ac2e700061a8400e856b0246001c074813d2046046c8328e35153202545b4413d83d62da2003c105003a15ac0018b09000e2a6414c838d028e2b4409e820d1f11041600e8557020a0244525410596fa007400182b703020564114824f04a204143418b87028a2d9a082c01d000609442b7856116f226242fa8105159d09462b08a8e82b306042e2801d05ce000c12886a70a1603a432485f50e6e14e442988571002203c6c4815914c50946114801d214e0adc5c3824f8d520d3a126c44b02d9092e3b781b31aa5001e001800707b20e4c20f87670f61029e1c987672871001e00182e704961aa454a801d00364864566820d214e15bc3b68761000e0e04053424b803a006c8538b8684931e3c5c1421d97262cdc3c78b8e81af15842b59272819f033c173892a819f035c06741c18e1e505c5f340cf819e00740278a4a8277300c71f829320dd035e067801d009e15bc4c6855716fa05ec9d687e30f9a04ea067c01d01ae0b8c5b3824905ce033c0e0821d00de34846bc856b0469087617384f716ce0b8c12480cf1a4208742b7898c83830b9c30b8c2103824562070c1991489035e00e806f05c62d9c1248d2105ce033c2b7898d043a35d49b480e11c2a157c06b8a45267222344d1406f80d601bc2b6898c8493007407982e305ce41942b7940326be06944c6806b0aae2df40cf8d932522036a10ec1a7010e01b46ba413b834e0b8c173856b010e01b46c981b503421c3c1b78299043a04ec87c424780da364a122c0710f95090e971922719e205b211fd2ed244e43e211ec0a31c6908ee2358b50846f119c5a8406f80de2d4211ac4d516a108b626f8b50845711945a8422788c62d42112c46116a1088622f8b50843311745a8421588b62d42109c45916a1084622b8b50841f11145a8420b88862d420b0c46916a1006e379801a8133058404c420991ce2e1a045c773011507fe08d828e82a301340a841fd8f1e3c6203bcbb100ed07ee1f5840e826b152409a40d98c3e0362048c09100390056423801502d107e6175800305e107de2b085e90bce47c20f9c0f30aae4a440d0406d80da2d42084c10914ad031638180c5125107be02a929f20b6067a0f6cf4b178e3c42042c00f00260212018c03116a103ae10d817b186d005600a801301d501e602582db00f107ae2698b5082ff05ac0258b5102fe222469d41e196a2230479c41df8c4a433203cc1a700f1) (ReplayFast.packedGroup 6 0x223c5fd808d209e08141d681e5007203540b981030f7a1f340da836f022500ae1cc81071b4d008e079800902fe03b402a898d013e008c1cc8f0b00d6369c04381a5005a46cc14482390cda07e2011c98d01e6027c00480ed00aa008c015806b1b4d00ae35a92c72601008e201800901da01544c6802300d603cc0bf80b50056010a05ac76d038900ae87a802b1b41008e35a802d037e0802004c055001204dc00e4009801201544c680f3004616cc02980b5001a030401c80351a46010413f83ad017603742b584b50fda1db40ce40dd80460374089d2d30b6630cc079856b254e12d40ce91dd1b4a06bc73d40dd80463c2c08a8da6817707a401140b58046014c2d9800900aa2634079808d073201a49af804121ce309410387eb21da105a034c0f3010608fc1448f0a8013263406e80090362008a004c0dd00d2015407980bb016a43d4004808d0225037602a80dd026e00261608008826f02ec87a80b501e616cc04681b902270e6411f40dd931a03cc011805301ba0f8c5fd8189020f0e0c09b40dd81e623a202ac0dd003a40dc2d980530226041c02a81f51aea368413788f283eb26340d8c56b00e10156083801d1142484c1d5903701ba0104096805500a603cc0d8827f04be228490983ab025a015413e81f51e1909fe17986e883eb09f478881f5042a1fb4787427d9142484c1d5812d00aa045625a86fd03ea1fb408a41b1a06e03cc6d282f304be36b437e81f50fda0672083c01d114240dc06e80410b9a16cc66a80d502e604e44c680f302fe08340d887cf0f7e041c12fc4cf096908362b5806c81bb0074001898d0b9a16cc90988a119aa0eac06e8ce7005e04a427c820d00e23692106d263000622842d985cd19aa037490983ab19ce00bc09484fd0d42044c0018273114216cc2e68cd501ba484c1d58ce7005e04a427e9263058a2a520dcc6b5040e465c0dc8416832716cc1dd83b319ce105a064c20d04bd01062d985cd0081030e2d985cd018620ac256808d025a064c61980c884f737546eb82131bb502667d08dd3044a3e8a049d21307660eac2e685b319aa22840ea8ce7012621ca02ad08b0a4e0262029c05300aa17cc98088a080a717348cb820500a60eac984400981e6002213cc0f307320c9c3b68dbc84ef1bc4281426b803a09ac24686f104eb191c33792290ec20922135c47504d609b627c801c84d73ccc7a882131e7d09a6001812884cf08b411a8b6484cb1b1c130425784ae3cba010c0211c0d09861308fa6843f087c7ff42638d8e3d8a12fc25f1ff100860108ffa84c3376410a8fb084bf402c10a8e0484af36b410a8f3a8493399c60242459b520884796421b841a1b7c3628fad04563772106c20d042208846f9420d9fe208ac6fe4003800607f60268b7c83f72d9c3418a96834f2cb43c78b86830f36a41138dae8267364410c8d8c82473a0c74281611b0d046e091811b0456089c6f341239fa2379411b8fdc823737840b08fd2822f085480b410184563cc203fcee104563b6a031c1991e5d008610a822b2019001e2d987a68007095c0e7838300c60074003825709fa073c0108003056e01fc2d985eb0b76292c0bd84cd19ca0f2c929407fa7a613344d34063803a095c0e78021056e0f4408084cd07d601fc031410184ae0e0c0e740638ac22912003c1cf00060adc099811b030e001c12b812328322a5c82383cf103a09249f04007820200742b585610006001c0c386a1039e04cc0bd85330042018c0d38eb50e1e167485c80f680c7073c0d38021003a01f46e6814f1d6a018c0484101803a15ac0018007030e1a840e7813302f614cc0d38021022e228c08081c91d6904060c3811b0266073c001825702460404a0c8a970fc2411c3e0881d18b607f45b2412b8ad604aa0c3c007030e04cc0e78003056e095c9e98383099904ae263906f0256333424a844b041a18120cac76d0605046e00e85cb195e095c00180070d42046c2998021039e069c00e8bc5034204bc099817b056e065475a411b803a16cc451811b227d0656a0c87e10f824f4c08084cd26460de45864007856e073c099801d0006001c59690fd28321334823837906fe20745568acd14ce2f140fe8ae08283085476e41338042292a097c561003904462798669017a086a086cedb1dbe08546ce40a3814608441108df6814738041158ff4812336c479982151e7d011e6dc8f39042a3d12010c25f008e007400380030ade15ac2b09423131a0084048810d014629e2086c01d0ad6097c2b7898d000e000c02385612846008458f80918706091454780a316c1008600e809109fa17342f585a10ade26340018007008e508c15b802107d64fcc3e0881f0c0d0086086825f0041043600e809109fa17342f585a10aae15ac2b7898d02661584023800700060adc0a08403209e04bc088810d04c10506a1181fb032a05045358a6f03c70e0c1224141a84605041bc807f15350506540814114f906560fd826282832c940a081950fba078a131cb2d0d162f7a130ce231c4a08846ba425f803a001c02781f8813b33448cb404784be011c04e89ee808f007402384b484bf007427e84b513e104ce00e85ab223a218c099814d251e09d49ba85af06ba4e4c0b6425d844a36b212dcdb31e82089410a8f531e6a15849f6425983d62c7a080c10113621a0c4f44257800e))) (q (q (ReplayFast.packedGroup 6 0x5bc01481dd84da07140e18119019206720edc0df0a61070e066826d000645fc8fa9085007212fc2fd815b020a039429181c3038b167c003c3b3000d070e0e983b107864b9c14b9420837f384c10a900283733ac40dc8eae837b066451341b984223ab20c8cf511e92086479f40c983862632010c21b0042032410d8264805f3124338802f0806064441b41b59b36365c1138d9c80bf0754081805f19a245742a041b18006079c1a08126834b3e7473682ab2051065e598819916c9007612d801c832709d400e418d84920072095c12b00390446088801c81af035c00e4095812a00720c4c1f3003906060fb801c82ff41bc00e41739c7e00720a8c1510039054e0a9801c82af055c00e41719ac2007203ec07d003901d603a801c82c72b0c00e415f8c4e00720aed13f0039053e25a801c8293301400e404f809e00720a3d205003904f65e2801c826f192400e412999ce007208fcd190039045e918801c822b185c00e41138b920072086d2130039041e928801c8207465c00e40fd91420072079c207003903b6853801c81cb179c00e40df8ac6007206ec559003903562e6801c819b13cc00e40c789e20072060c5eb003902ae2f4801c811716cc00e40798b620072039c259165501be32e827b044a08dc7d240278292058c07e9020803308641128e0a800f007400c83c50b22001c03781d10ade15840b5807300f2009c043800302320a5465786a1131a09cc0ed8c3e804f00742b7856102d6155c0e884f1004e13f462a80bf046631446258213189901e600e80730ade0744076808680e7007403c856f03a201cc4c64079803a01bc003856f0ac205ac03c84fd046630fa03cc01d00de001c2b7856102d6074403c8233131a01c45d1407982d60eec0018421131a01c45d18079176d01be00e8007003216441dd83c10ade155c2b0856b2532358c9b1806f195e47a44c6844d0116450403880c6811700641e0876d0ece0cca037c01d0ade15849b1856b19561dcc9ce806f01161a34039c06d175501be00e939d0ad6155c278802723d211340ce4007803a0eec2c481f100de4ae4617856b00a2263494c8007004e13f400e92b9010e322c5d58237192d001e00e92b90b12105c0a78557018215ac65581f1006a1dcc10e80ab0166001c0bd8c59003a155c00c83bb078201842ce81a100e631ba060c01d0b220eec4478205261a068a055ccab0ee6022c059806d015643045d5406f803a158400e856b00dd02ae0bd8c5880df00742c484170ade35cc2ab844d003a16240f88051195616441dd8417006a02ac2b790ed040a35cc9ce939b16fa03044c6923f083e10843b681ff00de033c0b28929021a1b5463640c1833a0eec1e087610eda0d9c05a80c0818f2f0c5e58213177d02ae00e858903e2105c01a83bb0ee6000c46380ab023213e427e907323d2064c6558557016615bc2b0821d131a35cc876817b089a2e9c634821518cd026e2cf85250135030e5ff801c8183344c5dd82151a1d02ee936801c816b041c0ee40b3946a05c452b408d84ce023448e40b18ca2028e227800300b2047a04fc0031e35027600180a4812f4fb4035c003006601aa049c2111b3101be03780ed003a00a44c681d1009a2df4049817b010e07cc6c9409383a20074014804d019e26340768b7d0c4e01bc0798087252207cc04b80930c1628b41bd8180812f182c516814714b20dec6cf87651b29024e3058d9c80df01bc00e408f8a161102046c1eb04ce24a203bc0a3043d01ae01c812880d31db46d3405d9f6e084c7d7405589fa0072029ceaf1d66084c756404380060222020c0410816011a020c22f0082130c10a8da480833e842728fb6807f033c044402391320932008d003022e384a004c01d005212d400490390022010461780f30b7200fc20b8859242602cc47482e919ce0ed40c980530b9a074c85184eb09e2167c0119197032e454486b85fd0c02354c923866f01bd008e00485b920720044029803f10b2484c059841719ce010469680f311d20ba41da888f00ba008a020c0090b7200fc008841710b2484c0598041232e03942b08d7280831584876403f8012004481c85cd07564c34102803f018612d201fc5cd075608140048817025a00fc0068092807f002400883ab0b9a4c34072820680571b741314011800613cc05e88c700ee0634334812907561a940178ce6801300a400e800907c2173403e814f02be0044003864324c60a7c0ae930d03de01841da802b007e0c9c0de403f827a3722015c009002201f40af814f053e000c321815d03de1734003930d076a01841f09263157a008e13c813d1b8d0046004807d029e2af41f09213131a03cc0298023002200ac69980b10082465c06a92ad00863c2c6d281ad007d010602980f300c20104021c2c301063bf41208da68083014c6d2820d00d100ae011800900fa057c55e83e1242616cc07981d311d201040668e731906023c29f401180122af425a802300a60f8490980110082155c739401180fa0c9c18e832b02be053c61783e1242617340588e3b207a064c06380110ad6140a008c5b303a615ac2ab86f70d22067400886010895008e0298009004612d43b6856b0aae37340ce87ed0139008e00483e1242603cc55e82e90512014c11f4009931a002402a8023041a03b402985cd01e605fc04b802b0806) (ReplayFast.packedGroup 6 0x86402e40dd9bca378c10c8de681a31c3c066c0d501810296052824281370044001809b04c102e600880031e223c3c1088f0c816f0914108822b1b55028e02c80a281630044001875e814b029410882271fb502be78e82111e3d02b619a833707be4822053c01100d610f2052cfd304323f3a051c0110006079c050d17b0e0d027e03c80c08137026c108822b1bad026e6ea82211f49025e00880030daa1b747dc40278022000c7e086e7004d025600880031f761b8c80d40919d0606bc790407b832a08ca00fc01f1b6201ec0484071800e02ac07291e9007a14b425b84ab014207142fe80710262037428b40919e7e08947a8407b80f6007c048407ba24200a43b680f7131901ce0978108801b02ac0728439086e00342fe85fb1ace12640e24071807a04c443993fe803f007c0388db1046e3d42038c04d285d007e00f907d1e6601c40e391eb01f2334489681a480e33ccc30f942f0fd2002c07c843c803f007c6f9804d00f5007e799807102c23264039801f00f603e48f5819a80f704bc03ac44d089617e40534073931a037c05c401f81560394255801f038a14ec037c44d0896004c9e640678266363a01ac003223d006600c8dff02c2403a015c14502b208ac1108ff2802b0054015801100060134052812f04a208a43b6803500de01cc03384c280df00440018f2f1e223c842058196806b0044001804d014a0054114876100021db4128802b02ae01e4088817300ea1bac0ae80351e963c44790877b167d0056008812f00060054127402b8022000c02680a5025e00ac035809701ae063c0c8402b809a004400180a504a200ac03786e700e6019c786406f802208a4001819303d900ae0088003009a0294114815702e601d4375802b03d900d65958011000601340528029131a04bc01a8b6500ce005412882290eda130a00ac01100f20574001804d014a04bc03580d7087a00540a940678022000c213821104a208a4272876d1e3d00d65bd89ef16ea0664047402b8022000c02680a500f205740568250804322942fc914b002204bc0018021049e000c044876d002208a2010c0030112072c4c68011025e055c08f92892466025435a90d302d6012c0574015802a00b408588a5000600a48ad8be4802b00440978157114a000c00a861f0eda008403b817301122d945c5809b16790056008812f0006049c452802b02da093c08f80bd006a00a44c680152466012c0914055844a08646c74035839e00440b680350226000c097824f017a109c015805516f5017680b81611c0101564f78b75011e2caa01ac15b00f247d2008c12f002100ae03780b100cd007e0ad80e50a460712008c05504da00440c9801f00aa0334136839b0021007e008826d019a007c21b8003005600d47e58fab0eda02244eb8108806b00ac0838003006a1b0c78b4035813e00ae083802b020e3d643688f5c8023041c001803500ba0044051806f816e02c47e0401180ba00d413680cd003e10dc083800300de02dc03d80111c1e400410a9012816f02c481586d1205101ee13680cd003e10dc02e81070006063c135406f806a000c789405d8006007c037810705be3d5c01ac26d019a007c21b810700aa000c01a867f1ae201bc08c807b00ba1b34068406f819a01548b34035820e09b400180b701ea09ac051806f0dc600d207ac10704da000c36a86d90146017205bc107000602c4083800300cf019c81786cd1f95019e37186c91f91007e001810700aa02dc452801f0162019c2fc80cd04da03d408c810f1ea5046637186c91f920c5c7d68237042637748a58fb4821f1b447e28fc10ef60c5c7d4810596d206645bc40f5803e3d5c001810700aa02dc452801f016217e413680f50d9a3f2c18b807b00b903d6001810700aa02dc452801f016217e4136902f062e01ec068d00704264062058c0b101a21b0436c8fcc81a302c481686c71f8d02c636186dd0daa3f0a00fc0cd0006007c07a80b103f6041a058c00301621db404440b18c3609b4001801f01ea188430f80b7020e03340d38f8d200a38dc7e5826f05b629d453b40678bf617f400f80cd04da000c0688439001e02c403340d3a1ae0712068c76101a2015405b88a5020903462fc807a816f015405b818d01a209b43b080d3019a00a419d8765131a041462a879b02490416083826d00060b7c0f040d184da440205bc0551ccd02c629e851680d301a474240a3803e09b4058409b8332130a03dc01f04da028a034ce81042639fa033c0e501560034005849900f6071201bc21500d1007e07280ab04da007c08285ff006e01342254037803e04142ff85fb0232070c02a826d0cde067201ac0b7202e3fd411b8e00803f0134068801f00aa09b401a812f1a9a435a01ac02904da0464068942f003e16642cb810f00aa2634097876d0ece049401b8035026205a404d81e50e3230ac199909700cd034600f85990b2e070c08c826d033a150406840118dba1b6400840d1889611343008013025e145a05bc1bf042608946fb4037825e01342cc85970302435c092401f838a007c33f8003038a007c02a80d1016e00dc6538c7f18ee1b74a2840d1825e05bc00181c507620f0c0ec81d3019a034414b81d7005205a40ee82230eda0ec41df8c1e82df000c0e283b1078607640e980cd01a20a5c0eb83c70386188410b862b03b6)) (q (ReplayFast.packedGroup 6 0x74409783830736065c00f86810cbd00de0e88005004a010c0ce8f1d006e3c7a021c011012100be00380ab01ca0134097810b0389009601481d1009e021c027804d004a312406a802e804b000c0278029131a001401181d1025e010c05291cd00a2065407e8057004a0fd478f87270986084479040579d2a3a441088e928087000c02780571e22001401181d1005204bc1148e83239a0144128819501fa010a02bc04f000a008c0e88029025e08a405c91cd00a209440ca80fd0816009474082111cfd01460e8802d2211013e0e88005016e074400282568097026c2058b2c8087102c012403382ee08d4041402782023662007c0f71dbe058476e400d801a1b8436d8026801b025c04a4005808607440268029025e0014038800d0066012c00780d90089012e4c68c550249003e002800701560394021804d025e12ac2cf804b001e145c94d87110edd012e00280070086039405584ab0b3e04bc014804d03a200340198071002210f42fe851700260204022c125131900ce00380ab01ca1c3c21e84390bfa12ac032400d800a001c05580e500860744026812f0066100c1028045001a12ac0874045800e02ac07281d1025e426430f80c70956167c69a90d680670014072801103a20134014812f006601ac9f6403380520744002801101ca00cc0218071025e014407e8317007e47ac011804d008a19ec00280ab03a20134014812f087a1ae421c876f095606cc614911d029a0d72022d04b020603cc1da81cd20824cfc47482e9016a0262019c0331ca900160e8800501aa015c022810922390116014804d000a011406a804b009e01ae820867b0405013e0978029009a0744021800500d6011406a80570096030c01f91eb004610f435c927308720cdc027806d114a01ec98681cd05de08c4062407b810202d406e406d8bfa035425790d70a2e4e44101406b81aa030c8f5803d0a5e1e6c21e92730bfa01ac8f784ae80d701e48b081290756501c086816a808b001406a805703a2011202bc1d1025e027c84c404581aa100c06b8204800b0744014812f000a058c0338045017a02c2022c12f03a2001403393ed0116057401f8023009a00a4022806b00ae021c02e405796fa02a402b406b80ce10f42fd85f924e64fb435e86fe80cf00e401e80fc800b00fc0e8812f23d6008c014800502ae019c3b3876101b24fb484c9121032a06ec01c8079016a0304264858d0e361caa033c04b005200fc0e8808700da03d2022c04d00521c3c03540058052012c01f81d1025e47ac0268005007200cc01e870f01c63e14022807b1d02361c1108e82808b07440148067131900160148023009a2df401f81d1025e4fb421e92730872126c03c815d114a01ac02b80a91eae3d147a78045041e0012054c98d02f602ca035c1d1025e4fb406b40579d5e3acc10c8eb08097008c0e8812f000601ac07380148087010c0148a8303a204bc8f5804d03aa06841d883bf0662315c61e8c77128e3212021c1d703aa074409791eb009a00a4021870f02aa4fb4054404380522a0c1dc83bf03a204bc97083670ec2010c55c80fb1319010e8f58057015100fe026812f03a201d2011c1d1009a04bc0258075019e010c048803f01d20744011807e819f012c044c04d03a250ba011c03f022a00a4026898d16fa036c0e8804d009604bc01180488097010c048803f022a03a4014804d131a0744097804b02da1d840158b7d0112024c06d92910845024e0498ed90282366a049c093044208ac76b4089806234740448113035e024a044c1ad01a1012e04480cf0086024401f811501d200a4026898d03a204bc8f580eb0ec244840ca81171a3a2df4025811301b60ff472641139ce208846c240eb83a204bc8f58043012200fc0748029009a2634033803d0a5e10f43b780eb2522057c0d940eb82d6436c1ec921681a314d40d58d8c812300a40e880868097012c1168232807f00a40e8803f0112000c043403f8052062407481d1009a04bc0ab803f011203ac001816b012201e406080d5034248fc1ed81c10256034426440e9802200fc04482ed01d103b673f8e81042a361a074c0e9009a00a420f923f07fe0682075c04d005218d414c81a081d300440e8803f0a0602ac014898d025e03ac074815f0bea03b43a492a302d642247338c4707b604948668167099503a602681d1022a00fc008802901d22632075c115007e0044014804d131a074409b80e9810e03a400d80eb048e1cf2083c2530616050c09f406780ce015206ec0dd020e3f640b08fda820f08941108fdc80cf019c68e81a9035e0884769406d922601b43e441019b3a08646cd406780aa037468e81ab1b3a08646cc405580ce015475082211d45035e080915f020e035c097811186aa05d206bc10122be04bc8f590f88123263404680911b59034606b84bd01a1043e2cf810ba2a204d43b7405580ce01540b08e9e821304f408340198032407c70882212029041e026810902ae041a084c101025e01e421c80292081041e0838101025e00a48208c62820f0404097803923ea10f42fe90d70186013408484af01aa041a084c1d5020f00a40d041018a8e08a203fc1b500fe08dc0b08ed88127024c6cb40f98276058408040f78442089477040f59b5a037e6d782191b55017607a805d01be088470940f5a04240441128e0c81bf) (q (ReplayFast.packedGroup 6 0x1600080030eda0744026812f000a00240069273017e003e09d80f9030d00360e8804d2099002600281cf0002000c3b681d1025e00240b69273097a019c06080d500020744001876d02da00f402a812f23d601743b58765009a00a4387800b001a0e4c1c680db059d0036083805727ae051a005c00f004d0026002800100061db40e8812f03be08a2003c001006d001600480030eda07440038005000204bc005800d00f2024400080030eda0744097822902ba029c0108014801b3154114400b800607443b68029001a021a004c001000e000c3b6816d03a204bc00491f504d2023479d825d1e8d0026000800302ae0744003801f0eda05b40028765025e01e4264815d007210f445280230039001e00080030eda0744026812f017e01d40ab813b02e6027404640058002000c3b681d1009a04bc0028f4f1eae089c0b08f3908e236e2002c00100061db40e88f4f1eae08647a24001805226340e880030eda00a40008547025e013405f844d0016112c2fc843d004a004c05580e5000e00140378009038a12b4439936300222df43b580c702a2017c00b801a804b3acc75682371b25006e0bd8057148a1cc47b3401783a200040268003017e1134005844b0bf222643b683930446350a004c12f00020744026844d0016112c2fc843d00061db40124005889a002c0c181d903a6075c0649363002d000600880030eda07440148001012206745418070800300440e88029010e0014001876500021db40e8804d00522df4090898d029608940db40058022000c3b681d1009a00a40978091033a001405580e52082068421e843903aa17f425580d2800b004409781d100061db404881110339000e0e88029000a0024008801b041201340e88003005204bc05f8547089a4d8c0224025992a32241098237191a02fc5d440038036002400181d30056205c01284ad005d00ae001800903a6006c008800503a20134014812f005a12b408683e1009200ac0ce4025803600140e8804d005204bc03e8049049601a4012898c805b0024072800300f2071400d8007009a04bc01d401b8062006c02681d1285e00140168f411e6a08546d9402d8ec20004016801b02921dec5c3403180860022016c04d03a20024a178011000a00a4043804680471b0c5af8000803707440018009018e064a004c1cf009a0744004942f000600140118029003600b408f81c90062012c03b402d809a07440028009285e02440188023030900ae6b991388037006c0e88029010e000c002802b02ae05fa015c0030012006c02681d1285e1d843b38079000a008c014802d22b6030400a83690b1a03c43958d5d016a02bc790401b83a200140268009285e00c404981ad0ec200ac08e8b7c801300140e8800902da151c03f801b039d002600281d1009a02fc1144003800a07440268029131a00240288041000602ac01980bf0037046c0d681871b59000e004804d017e000c072805300a201040048029131a0744026812f030632140d68ba8800700240e8804d247a000c027805300a201040e8804d00122264014898d000a04bc00d805b03aa03540c1405b823606b41b480ef00b607ac5be8def02f6038202dc0ff161e05e45284003819a013c028804103a201340048029131a0014097923d11320da4077805b0146000c6e3405b96fa05ec0b28a45046a018a02bc0a90439014e00380c280a307442a3800880670744026800911321d841b4888903ce00a44c68023025e022c055936303622d1c0198d1c8083013402081d1285e0022027c08900110106004800503a20134097801b00fe0394055800718ae060a01dc18102624a6c11e401b8012013405f400983a2006c0048005037200a44c6804d0082013c029803b16fa04bc0bd8a45011e269a01dc053009e00ec3b0800900522634002812f03fa014402b883502d5014e026805303a204bc5c4819916d9014e014898d03a204bc0bd817d00a6015c0de8a4480af00ec0e88023000a00a44c6801b0ec2010402b803100ee00ac0d6840b0a6a026c0198df880af00ec014804f0ec21d9c004802303a204bc0428171267200041da8535015a02d478f4053805226340bd804f0082002402980d516b9014e014898d03a204bc5228199134236040f1404f803600a44c681d1009a04bc0a78b7d02f6291402781991485013e01d801b029e00a44c6804d16fa05ec0048a43000a1d840268b7d029e04bc0bd8a4502fa07442d4804f1451014602885351f9e06ac74b40519faa06ac74e404f8a1619741b4818b009e147c426884100a219dc05d4051806200ac0d685350475013e09c80ba8083008c0268b27005200240208023131a05f406a8b5d15d90106014898d004601040bd8a348083008c0268b368077006c002803783a208a200dc00503a2006c021819c804b06ac029401b802207442818023009a2df40048029131a0014097876104ee1bf40a480870036011c000877b004a3c7c2728b40804b14d40828eac801300140e8804d005204bc0128011008600dc096819d0ece140c13b86f70dfa007c020819f034600240b590b9019600ec138831f152d0106030805b17c900de01b802903a200144c68025008606743b38023009a2df407681af1b6a36ac6d4820b009e1bf40208072809f1d84000870d062a451444990790652146c30a8029131a) (ReplayFast.packedGroup 2 0x2804d03a2002400080030eda001c007803500b20282003c0030eda001c004c0050002000c3b681d1025e0024005803f01be08840b08f3c801704bc0e880030eda0004002800923d61d940268eed007e00645be80d7001614d46fc82552011002601a81df0e11)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31909 : (runProg 6 (evenMask 217) (s31909,get4 s31909 0) p31909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h62 h80 h84 h87 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have u20 := (R (R (R (R (R Z5395 u39 39) u62 62) u84 84) u103 103) u126 126)
  have u23 := (R (R (R (R (R Z5564 u39 39) u62 62) u87 87) u103 103) u126 126)
  have good : Claims4 f s31909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,Z7754,(R u1 Z3 1)⟩,⟨(R Z771 u80 80),(R (R Z5188 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1583 93),Z6070,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),(R Z6855 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z189,Z3814,Z189,Z189⟩,⟨Z1122,Z5463,Z1122,Z1122⟩,⟨Z1857,(R (R Z6303 u16 16) u80 80),Z1857,Z1857⟩,⟨Z2737,(R (R Z7193 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z372,Z4837,Z372,Z372⟩,⟨(R u93 Z1286 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2078 u103 103),Z6482,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2888 u128 128),(R (R Z7415 u16 16) u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z531,(R (R Z5019 u62 62) u126 126),Z531,Z531⟩,⟨(R u20 Z1427 20),(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2312 45),Z6736,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,(R Z7521 u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R Z7807 u128 128),(R u1 Z39 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z5246,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6126,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2552 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z264,Z3868,Z264,Z264⟩,⟨(R u23 Z1152 23),Z5498,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1934,(R (R Z6338 u16 16) u80 80),Z1934,Z1934⟩,⟨(R Z2784 u126 126),Z7259,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z401 u80 80),Z4875,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1342,Z5718,Z1342,Z1342⟩,⟨(R Z2159 u44 44),Z6520,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7436 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z561,Z5064,Z561,Z561⟩,⟨(R u29 Z1472 29),Z5960,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2329,(R (R Z6779 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3326,Z7634,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3656,Z88,Z88⟩,⟨(R u20 Z995 20),Z5281,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1765,Z6178,Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z7055,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z290,Z4750,Z290,Z290⟩,⟨(R u23 (R u20 Z1206 20) 23),Z5616,(R u23 (R u20 Z1206 20) 23),(R u23 (R u20 Z1206 20) 23)⟩,⟨Z1969,Z6386,Z1969,Z1969⟩,⟨Z2841,Z7308,Z2841,Z2841⟩⟩,⟨⟨Z472,(R (R Z4913 u39 39) u103 103),Z472,Z472⟩,⟨Z1368,(R (R Z5752 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u108 Z2220 108),(R Z6568 u128 128),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3023 u60 60),(R (R Z7457 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u108 Z600 108),Z5118,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1495 93),Z5994,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),Z6800,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3397,Z7673,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1015 20),Z5434,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1828,Z6250,Z1828,Z1828⟩,⟨(R u20 Z2647 20),Z7092,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4776 u39 39) u103 103),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1241,(R (R Z5652 u62 62) u126 126),Z1241,Z1241⟩,⟨Z2050,Z6434,Z2050,Z2050⟩,⟨Z2857,Z7371,Z2857,Z2857⟩⟩,⟨⟨Z503,Z4980,Z503,Z503⟩,⟨Z1406,(R (R Z5789 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6664,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7484 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5157 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1532 93),Z6034,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2459 u16 16),Z6829,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3462,Z7708,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3574,Z7770,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z776,Z5210,Z776,Z776⟩,⟨Z1606,Z6084,Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z6860,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3830,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1133,Z5474,Z1133,Z1133⟩,⟨(R u108 Z1861 108),(R (R Z6310 u16 16) u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2757,(R (R Z7198 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4847 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1304 u81 81),(R (R Z5686 u39 39) u103 103),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2083,(R Z6490 u128 128),Z2083,Z2083⟩,⟨(R Z2892 u128 128),(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z543,(R (R Z5029 u39 39) u103 103),Z543,Z543⟩,⟨(R u124 Z1443 124),(R (R Z5841 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2316 109),Z6752,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3261 u128 128),Z7552,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7833,(R u1 Z43 1)⟩,⟨(R u23 (R u20 Z941 20) 23),(R (R Z5250 u39 39) u103 103),(R u23 (R u20 Z941 20) 23),(R u23 (R u20 Z941 20) 23)⟩,⟨Z1723,Z6136,Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z273,Z3882,Z273,Z273⟩,⟨(R u23 Z1164 23),Z5587,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1943,(R (R (R Z6347 u16 16) u80 80) u128 128),Z1943,Z1943⟩,⟨(R u23 Z2796 23),(R (R Z7295 u16 16) u80 80),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4879 u39 39) u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1348,(R (R Z5727 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u108 Z2175 108),Z6534,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z2975 124),(R (R Z7442 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z567,Z5072,Z567,Z567⟩,⟨(R u29 Z1483 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3337,Z7646,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z999 20),(R (R Z5288 u39 39) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1789 u33 33),Z6194,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2603 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,Z4756,Z294,Z294⟩,⟨(R u23 Z1210 23),(R (R Z5626 u39 39) u103 103),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z1974,Z6404,Z1974,Z1974⟩,⟨Z2845,Z7320,Z2845,Z2845⟩⟩,⟨⟨Z486,Z4925,Z486,Z486⟩,⟨Z1383,Z5760,Z1383,Z1383⟩,⟨Z2231,Z6584,Z2231,Z2231⟩,⟨(R u124 Z3030 124),(R (R Z7463 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z5130 u39 39) u103 103),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1499 93),Z6006,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),Z6807,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3432,Z7678,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u93 Z1077 93),Z5442,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z6260,Z1837,Z1837⟩,⟨(R u124 Z2662 124),(R Z7106 u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z4802,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨(R (R Z1248 u84 84) u87 87),Z5656,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2056,(R Z6448 u128 128),Z2056,Z2056⟩,⟨Z2864,(R (R Z7401 u16 16) u80 80),Z2864,Z2864⟩⟩,⟨⟨Z507,(R (R Z4989 u62 62) u126 126),Z507,Z507⟩,⟨Z1410,(R (R Z5795 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6680,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z3093 124),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z716,(R (R Z5163 u62 62) u126 126),Z716,Z716⟩,⟨(R u29 Z1554 29),(R (R Z6044 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2472 108),Z6834,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3467,(R Z7722 u128 128),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z7775 u128 128),(R u65 Z24 65)⟩,⟨Z901,Z5218,Z901,Z901⟩,⟨(R Z1629 u16 16),Z6096,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2527 49),Z6872,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1139,(R (R Z5482 u39 39) u103 103),Z1139,Z1139⟩,⟨Z1867,(R (R Z6318 u16 16) u80 80),Z1867,Z1867⟩,⟨Z2764,Z7238,Z2764,Z2764⟩⟩,⟨⟨Z385,(R (R Z4857 u62 62) u126 126),Z385,Z385⟩,⟨Z1321,(R (R Z5696 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z6498,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z550,(R (R Z5040 u62 62) u126 126),Z550,Z550⟩,⟨Z1451,Z5859,Z1451,Z1451⟩,⟨(R u109 Z2320 109),Z6758,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3274,Z7572,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z985 u81 81) u84 84) u87 87),(R (R Z5260 u39 39) u103 103),(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,⟨(R Z1737 u33 33),Z6148,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2575,(R Z6970 u128 128),Z2575,Z2575⟩⟩,⟨⟨Z281,Z3886,Z281,Z281⟩,⟨(R u23 Z1171 23),Z5601,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1960,Z6354,Z1960,Z1960⟩,⟨Z2818,(R (R Z7299 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z441 65),Z4888,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,Z5734,Z1354,Z1354⟩,⟨Z2187,Z6546,Z2187,Z2187⟩,⟨(R u124 Z2987 124),(R (R Z7447 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5094 u39 39) u103 103),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1487 93),Z5978,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,Z7652,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1003 20),Z5299,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1815 u97 97),Z6212,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2613 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z298,(R (R Z4766 u62 62) u126 126),Z298,Z298⟩,⟨(R u20 Z1214 20),(R (R Z5631 u39 39) u103 103),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2041,Z6412,Z2041,Z2041⟩,⟨Z2849,Z7337,Z2849,Z2849⟩⟩,⟨⟨Z492,Z4936,Z492,Z492⟩,⟨Z1388,(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),Z1388,Z1388⟩,⟨(R u108 Z2270 108),(R Z6600 u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3035 124),(R (R Z7474 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5140 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),Z6016,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),(R Z6817 u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3437,Z7689,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3773,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1108,(R (R Z5452 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1848,Z6284,Z1848,Z1848⟩,⟨Z2681,Z7179,Z2681,Z2681⟩⟩,⟨⟨Z356,Z4809,Z356,Z356⟩,⟨(R (R Z1252 u84 84) u87 87),Z5663,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2070,Z6458,Z2070,Z2070⟩,⟨Z2872,(R (R Z7406 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z511,(R (R Z4994 u39 39) u103 103),Z511,Z511⟩,⟨Z1414,(R (R Z5816 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z6708 u128 128),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7496,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 (R u23 Z1564 23) 29),Z6054,(R u29 (R u23 Z1564 23) 29),(R u29 (R u23 Z1564 23) 29)⟩,⟨(R u49 Z2492 49),Z6842,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3510,Z7736,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3596,(R Z7793 u128 128),Z35⟩,⟨Z928,Z5236,Z928,Z928⟩,⟨Z1643,Z6114,Z1643,Z1643⟩,⟨(R u49 Z2532 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z255,Z3854,Z255,Z255⟩,⟨Z1144,(R (R Z5487 u39 39) u103 103),Z1144,Z1144⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6330 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2776,Z7249,Z2776,Z2776⟩⟩,⟨⟨Z392,(R (R Z4866 u62 62) u126 126),Z392,Z392⟩,⟨Z1328,(R (R Z5709 u39 39) u103 103),Z1328,Z1328⟩,⟨Z2136,Z6510,Z2136,Z2136⟩,⟨(R u113 Z2939 113),(R (R Z7432 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z557,Z5058,Z557,Z557⟩,⟨(R Z1460 u84 84),(R (R Z5871 u62 62) u126 126),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2324 109),Z6770,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3319,(R Z7587 u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z991 20),Z5271,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1760 u97 97),Z6160,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2579 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z286,(R (R Z4743 u39 39) u103 103),Z286,Z286⟩,⟨(R u23 (R u20 Z1202 20) 23),Z5608,(R u23 (R u20 Z1202 20) 23),(R u23 (R u20 Z1202 20) 23)⟩,⟨Z1965,Z6368,Z1965,Z1965⟩,⟨(R (R Z2837 u87 87) u103 103),(R (R Z7304 u16 16) u80 80),(R (R Z2837 u87 87) u103 103),(R (R Z2837 u87 87) u103 103)⟩⟩,⟨⟨Z459,Z4906,Z459,Z459⟩,⟨Z1358,Z5742,Z1358,Z1358⟩,⟨(R Z2212 u44 44),Z6556,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3011,(R (R (R Z7452 u16 16) u80 80) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z593,Z5101,Z593,Z593⟩,⟨(R u93 Z1491 93),Z5986,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3375,Z7661,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1007 20),Z5309,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1821,(R (R Z6236 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z7084,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u23 Z314 23),Z4772,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u20 Z1218 20),(R (R Z5641 u62 62) u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2045,Z6420,Z2045,Z2045⟩,⟨Z2853,Z7354,Z2853,Z2853⟩⟩,⟨⟨Z498,(R (R Z4958 u39 39) u103 103),Z498,Z498⟩,⟨Z1396,(R (R Z5781 u62 62) u126 126),Z1396,Z1396⟩,⟨(R u108 Z2275 108),Z6620,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3043,(R (R Z7479 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5149 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z6024,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2449,Z6821,Z2449,Z2449⟩,⟨Z3455,Z7697,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z178,Z3795,Z178,Z178⟩,⟨Z1117,(R (R Z5456 u39 39) u103 103),Z1117,Z1117⟩,⟨(R u108 Z1853 108),(R (R Z6298 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2719 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z363,Z4827,Z363,Z363⟩,⟨(R u29 Z1260 29),Z5671,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2074,Z6472,Z2074,Z2074⟩,⟨Z2879,(R (R (R Z7410 u16 16) u80 80) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z518,Z5008,Z518,Z518⟩,⟨Z1419,(R (R Z5822 u39 39) u103 103),Z1419,Z1419⟩,⟨(R u45 Z2299 45),Z6723,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,Z7506,Z3211,Z3211⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5176 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 (R u23 Z1568 23) 29),Z6062,(R u29 (R u23 Z1568 23) 29),(R u29 (R u23 Z1568 23) 29)⟩,⟨(R u113 Z2506 113),Z6848,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3531,Z7743,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,(R Z7758 u128 128),(R u1 Z5 1)⟩,⟨(R Z772 u80 80),Z5189,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1591 93),Z6078,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),Z6857,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3816,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1124,Z5464,Z1124,Z1124⟩,⟨(R u108 Z1858 108),(R (R Z6304 u16 16) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2750,(R (R Z7194 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R Z374 u16 16),Z4838,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1287 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2079 u103 103),Z6484,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2889,(R (R Z7417 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z539,Z5020,Z539,Z539⟩,⟨(R u20 Z1430 20),(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2313 109),Z6742,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3258 u128 128),Z7522,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,Z7808,(R u1 Z40 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z5247,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6128,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2553 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3875,Z267,Z267⟩,⟨(R u23 Z1154 23),(R (R Z5504 u62 62) u126 126),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1936,(R (R Z6342 u16 16) u80 80),Z1936,Z1936⟩,⟨(R Z2785 u126 126),Z7266,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z402,(R (R Z4876 u39 39) u103 103),Z402,Z402⟩,⟨Z1344,Z5724,Z1344,Z1344⟩,⟨(R u108 Z2164 108),Z6526,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7438 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z562,(R (R Z5065 u39 39) u103 103),Z562,Z562⟩,⟨(R u29 Z1473 29),Z5964,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3327,Z7637,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z996 20),(R (R Z5283 u62 62) u126 126),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1773,Z6184,Z1773,Z1773⟩,⟨(R u49 Z2590 49),(R Z7067 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z291,Z4751,Z291,Z291⟩,⟨(R u23 (R u20 Z1207 20) 23),(R (R Z5617 u39 39) u103 103),(R u23 (R u20 Z1207 20) 23),(R u23 (R u20 Z1207 20) 23)⟩,⟨Z1971,Z6394,Z1971,Z1971⟩,⟨Z2842,Z7309,Z2842,Z2842⟩⟩,⟨⟨Z475,(R (R Z4919 u62 62) u126 126),Z475,Z475⟩,⟨Z1380,(R (R Z5753 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u108 Z2222 108),Z6572,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 Z3026 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u108 Z601 108),Z5121,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1496 93),Z5996,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),Z6801,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3399,Z7674,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1042,(R (R Z5435 u39 39) u103 103),Z1042,Z1042⟩,⟨Z1830,Z6252,Z1830,Z1830⟩,⟨(R Z2649 u60 60),(R Z7094 u128 128),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4782 u62 62) u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1242,Z5653,Z1242,Z1242⟩,⟨(R Z2051 u39 39),Z6436,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2858,(R (R Z7398 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z504,Z4981,Z504,Z504⟩,⟨Z1407,(R (R Z5790 u39 39) u103 103),Z1407,Z1407⟩,⟨(R u108 Z2281 108),Z6668,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z3087 124),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z696,Z5158,Z696,Z696⟩,⟨(R u93 Z1534 93),Z6036,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6830,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3463,(R Z7711 u128 128),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z7771,(R u65 Z19 65)⟩,⟨Z883,Z5211,Z883,Z883⟩,⟨Z1624,Z6086,Z1624,Z1624⟩,⟨(R u49 Z2524 49),Z6861,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3842,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1134,Z5475,Z1134,Z1134⟩,⟨(R u108 Z1862 108),(R (R Z6312 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2758 u62 62),(R (R Z7200 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z380,(R (R Z4851 u39 39) u103 103),Z380,Z380⟩,⟨Z1307,Z5689,Z1307,Z1307⟩,⟨(R u45 Z2084 45),(R Z6492 u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,(R (R Z7423 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z544,(R (R Z5032 u39 39) u103 103),Z544,Z544⟩,⟨Z1445,(R (R Z5848 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z6754,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3263,(R Z7556 u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R Z7836 u128 128),(R u1 Z44 1)⟩,⟨Z982,Z5254,Z982,Z982⟩,⟨(R Z1734 u33 33),Z6138,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2557 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z275,Z3883,Z275,Z275⟩,⟨(R u23 Z1167 23),(R (R Z5590 u39 39) u103 103),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1951,(R (R (R Z6348 u16 16) u80 80) u128 128),Z1951,Z1951⟩,⟨(R u23 Z2802 23),(R (R Z7296 u16 16) u80 80),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,(R (R Z5728 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u108 Z2176 108),Z6536,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z2976 124),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z568,Z5089,Z568,Z568⟩,⟨(R u93 Z1484 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3339,Z7647,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1000 20),(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6196,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z295,Z4757,Z295,Z295⟩,⟨(R u23 Z1211 23),(R (R Z5627 u39 39) u103 103),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z1975,Z6406,Z1975,Z1975⟩,⟨Z2846,Z7321,Z2846,Z2846⟩⟩,⟨⟨Z488,Z4928,Z488,Z488⟩,⟨Z1384,(R (R Z5761 u39 39) u103 103),Z1384,Z1384⟩,⟨Z2235,Z6588,Z2235,Z2235⟩,⟨(R u124 Z3031 124),(R (R Z7464 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u108 Z611 108),Z5131,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1500,Z6008,Z1500,Z1500⟩,⟨(R u109 Z2411 109),Z6810,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3433,(R Z7681 u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3764,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R Z1091 u81 81) u87 87),Z5443,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R Z1842 u44 44),Z6270,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u124 Z2665 124),Z7112,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4804,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R (R Z1249 u84 84) u87 87),Z5659,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2067,Z6450,Z2067,Z2067⟩,⟨Z2867,(R (R Z7402 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z508,Z4991,Z508,Z508⟩,⟨Z1411,(R (R Z5800 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6688 u128 128),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7489,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5165 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 (R u23 Z1555 23) 29),Z6046,(R u29 (R u23 Z1555 23) 29),(R u29 (R u23 Z1555 23) 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6838 u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3495,Z7723,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7782,(R u65 Z25 65)⟩,⟨(R Z908 u17 17),(R (R Z5220 u62 62) u126 126),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1630 u16 16),(R Z6100 u128 128),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2528 49),(R Z6873 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,(R (R Z5483 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1871,(R (R Z6320 u16 16) u80 80),Z1871,Z1871⟩,⟨Z2770,Z7239,Z2770,Z2770⟩⟩,⟨⟨Z386,(R (R Z4860 u39 39) u103 103),Z386,Z386⟩,⟨Z1322,Z5697,Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z6500,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z551,(R (R Z5045 u62 62) u126 126),Z551,Z551⟩,⟨(R u124 Z1452 124),(R (R Z5862 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2321 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3284,Z7580,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5264,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1750,Z6152,Z1750,Z1750⟩,⟨(R u49 Z2576 49),(R Z6991 u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z282,Z4733,Z282,Z282⟩,⟨(R u23 Z1172 23),Z5603,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1961,Z6358,Z1961,Z1961⟩,⟨(R Z2834 u103 103),(R (R Z7301 u16 16) u80 80),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4899 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R (R Z5736 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2189,Z6548,Z2189,Z2189⟩,⟨(R u124 Z2988 124),(R (R Z7448 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5096,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1488 93),Z5980,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3359,Z7654,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1004 20),(R (R Z5301 u62 62) u126 126),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6216,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z299,Z4767,Z299,Z299⟩,⟨Z1215,Z5632,Z1215,Z1215⟩,⟨Z2042,Z6414,Z2042,Z2042⟩,⟨Z2850,Z7344,Z2850,Z2850⟩⟩,⟨⟨Z495,Z4954,Z495,Z495⟩,⟨Z1391,(R (R Z5767 u39 39) u103 103),Z1391,Z1391⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6606,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3037,(R (R Z7475 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5141,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),Z6018,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),Z6818,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3451,Z7691,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z163,Z3774,Z163,Z163⟩,⟨Z1111,Z5453,Z1111,Z1111⟩,⟨(R u108 Z1849 108),(R Z6291 u128 128),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2682 49),Z7180,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z357,(R (R Z4811 u62 62) u126 126),Z357,Z357⟩,⟨(R Z1253 u84 84),(R (R Z5664 u39 39) u103 103),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2071,Z6460,Z2071,Z2071⟩,⟨Z2873,(R (R Z7407 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z512,(R (R Z5000 u62 62) u126 126),Z512,Z512⟩,⟨(R u20 Z1415 20),(R (R Z5817 u39 39) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u108 Z2290 108),(R Z6712 u128 128),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7497,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z722,(R (R Z5171 u39 39) u103 103),Z722,Z722⟩,⟨(R u29 Z1565 29),Z6056,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2496 49),Z6843,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3527,Z7739,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3613,Z7803,(R u1 Z36 1)⟩,⟨Z929,(R (R Z5239 u39 39) u103 103),Z929,Z929⟩,⟨(R Z1653 u80 80),Z6118,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2549 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z261,Z3855,Z261,Z261⟩,⟨Z1145,(R (R Z5492 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1924,(R (R Z6332 u16 16) u80 80),Z1924,Z1924⟩,⟨(R Z2781 u126 126),Z7251,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z395,Z4867,Z395,Z395⟩,⟨Z1335,(R (R Z5715 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2156,Z6512,Z2156,Z2156⟩,⟨Z2942,(R (R (R Z7433 u16 16) u80 80) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z558,Z5060,Z558,Z558⟩,⟨(R u29 Z1468 29),Z5954,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6771,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3320,Z7589,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z992 20),(R (R Z5275 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1761 u97 97),(R Z6168 u128 128),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2586 49),Z7039,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z287,Z4744,Z287,Z287⟩,⟨(R u23 Z1203 23),(R (R Z5609 u39 39) u103 103),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1966,Z6378,Z1966,Z1966⟩,⟨(R (R Z2838 u87 87) u103 103),(R (R Z7305 u16 16) u80 80),(R (R Z2838 u87 87) u103 103),(R (R Z2838 u87 87) u103 103)⟩⟩,⟨⟨Z463,Z4909,Z463,Z463⟩,⟨Z1359,(R (R Z5745 u62 62) u126 126),Z1359,Z1359⟩,⟨(R u108 Z2217 108),Z6560,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3018,(R (R Z7453 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z594,Z5115,Z594,Z594⟩,⟨(R u93 Z1492 93),Z5988,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6793,Z2382,Z2382⟩,⟨Z3393,Z7662,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1008 20),(R (R Z5312 u62 62) u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1822,Z6238,Z1822,Z1822⟩,⟨Z2626,Z7085,Z2626,Z2626⟩⟩,⟨⟨(R u23 Z317 23),Z4773,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u20 Z1219 20),Z5642,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2047,Z6426,Z2047,Z2047⟩,⟨Z2854,Z7356,Z2854,Z2854⟩⟩,⟨⟨Z499,Z4962,Z499,Z499⟩,⟨Z1400,(R (R Z5784 u62 62) u126 126),Z1400,Z1400⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6656,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3044,(R (R Z7481 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R Z692 u16 16),Z5150,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),(R Z6026 u128 128),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2456 u44 44),Z6823,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3456,Z7699,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z180,Z3799,Z180,Z180⟩,⟨Z1118,Z5457,Z1118,Z1118⟩,⟨Z1854,(R (R Z6300 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u113 Z2720 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z365,(R (R Z4830 u39 39) u103 103),Z365,Z365⟩,⟨(R u29 Z1261 29),Z5674,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2075,Z6476,Z2075,Z2075⟩,⟨Z2882,(R (R Z7411 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z519,(R (R Z5010 u62 62) u126 126),Z519,Z519⟩,⟨(R u20 Z1421 20),(R (R Z5824 u39 39) u103 103),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2300 45),Z6725,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3216,Z7516,Z3216,Z3216⟩⟩,⟨⟨(R Z748 u16 16),Z5179,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1569 29),Z6064,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2507 113),Z6850,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3533,Z7744,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R Z7762 u128 128),(R u1 Z8 1)⟩,⟨(R Z773 u80 80),(R (R Z5192 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1592 93),Z6080,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6858,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3823,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1128,(R (R Z5465 u39 39) u103 103),Z1128,Z1128⟩,⟨(R u108 Z1859 108),(R (R Z6306 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2753,(R (R Z7196 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4841 u39 39) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1292 93),(R (R Z5683 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2080 u103 103),Z6486,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2890 u128 128),(R (R Z7419 u16 16) u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z541,(R (R Z5021 u39 39) u103 103),Z541,Z541⟩,⟨Z1440,(R (R Z5834 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z6748,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3259 u128 128),Z7525,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R Z7811 u128 128),(R u1 Z41 1)⟩,⟨(R Z934 u81 81),Z5248,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6130,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2554 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z269,Z3880,Z269,Z269⟩,⟨(R u23 Z1155 23),Z5505,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1937,(R (R Z6344 u16 16) u80 80),Z1937,Z1937⟩,⟨(R Z2786 u126 126),(R (R Z7293 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4877 u39 39) u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1345,(R (R Z5725 u39 39) u103 103),Z1345,Z1345⟩,⟨(R u108 Z2166 108),(R Z6530 u128 128),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2970 u60 60),(R (R Z7439 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z563,Z5069,Z563,Z563⟩,⟨(R u29 Z1474 29),Z5966,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),(R (R Z6781 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,Z7643,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z997 20),(R (R Z5285 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1774,Z6186,Z1774,Z1774⟩,⟨(R u49 Z2591 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,Z4753,Z292,Z292⟩,⟨(R u23 (R u20 Z1208 20) 23),Z5618,(R u23 (R u20 Z1208 20) 23),(R u23 (R u20 Z1208 20) 23)⟩,⟨Z1972,(R Z6398 u128 128),Z1972,Z1972⟩,⟨Z2843,Z7314,Z2843,Z2843⟩⟩,⟨⟨Z478,Z4922,Z478,Z478⟩,⟨Z1381,Z5754,Z1381,Z1381⟩,⟨(R u108 Z2223 108),Z6578,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3028 124),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z605,(R (R Z5125 u62 62) u126 126),Z605,Z605⟩,⟨(R u93 Z1497 93),Z5998,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R Z6805 u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3415,Z7676,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z5436,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1831,Z6254,Z1831,Z1831⟩,⟨(R u124 Z2659 124),Z7095,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4783,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨Z1243,Z5654,Z1243,Z1243⟩,⟨(R Z2052 u39 39),Z6440,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2859,(R (R Z7399 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z505,(R (R Z4983 u39 39) u103 103),Z505,Z505⟩,⟨Z1408,(R (R Z5792 u39 39) u103 103),Z1408,Z1408⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6672 u128 128),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z7486 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z714,Z5159,Z714,Z714⟩,⟨(R Z1552 u126 126),Z6038,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6831,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3464,Z7718,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3577,Z7772,(R u65 Z20 65)⟩,⟨(R u20 Z894 20),Z5213,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1627 u16 16),Z6088,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2525 49),(R Z6862 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1135,(R (R Z5479 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1863,(R (R Z6314 u16 16) u80 80),Z1863,Z1863⟩,⟨(R Z2760 u62 62),(R (R (R Z7201 u16 16) u80 80) u128 128),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z382,Z4852,Z382,Z382⟩,⟨Z1309,(R (R Z5691 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u109 Z2110 109),Z6494,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),(R (R Z7424 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z545,(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126),Z545,Z545⟩,⟨(R u124 Z1446 124),(R (R Z5852 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2318 109),Z6755,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3272,(R Z7560 u128 128),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R Z7839 u128 128),(R u65 Z62 65)⟩,⟨(R (R (R Z983 u81 81) u84 84) u87 87),(R (R Z5256 u62 62) u126 126),(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨(R Z1735 u33 33),Z6140,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2558 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z3884,Z276,Z276⟩,⟨(R u23 Z1169 23),(R (R Z5596 u62 62) u126 126),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1954,Z6349,Z1954,Z1954⟩,⟨(R u23 Z2805 23),(R (R Z7297 u16 16) u80 80),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4882 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),Z1350,Z1350⟩,⟨(R u108 Z2177 108),Z6538,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2982,(R (R Z7444 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z573,Z5090,Z573,Z573⟩,⟨(R u93 Z1485 93),Z5974,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3341,Z7648,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3712,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1001 20),(R (R Z5291 u39 39) u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6200,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z296,(R (R Z4760 u39 39) u103 103),Z296,Z296⟩,⟨(R u20 Z1212 20),(R (R Z5628 u39 39) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1976,Z6408,Z1976,Z1976⟩,⟨Z2847,(R Z7331 u128 128),Z2847,Z2847⟩⟩,⟨⟨Z489,(R (R Z4929 u39 39) u103 103),Z489,Z489⟩,⟨Z1385,(R (R Z5762 u39 39) u103 103),Z1385,Z1385⟩,⟨Z2241,Z6592,Z2241,Z2241⟩,⟨(R u124 Z3032 124),(R (R Z7466 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5136 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1501 29),Z6012,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),Z6812,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3434,(R Z7684 u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3765,Z159,Z159⟩,⟨Z1095,(R (R Z5446 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1845,Z6276,Z1845,Z1845⟩,⟨(R u124 Z2671 124),Z7158,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z353,(R (R Z4805 u39 39) u103 103),Z353,Z353⟩,⟨(R (R Z1250 u84 84) u87 87),(R (R Z5661 u62 62) u126 126),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2068,Z6452,Z2068,Z2068⟩,⟨Z2869,(R (R Z7403 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z509,Z4992,Z509,Z509⟩,⟨Z1412,(R (R Z5805 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u108 Z2286 108),Z6692,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7490,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5166 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),Z6050,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),Z6839,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3496,Z7733,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3594,Z7785,(R u65 Z28 65)⟩,⟨Z926,Z5221,Z926,Z926⟩,⟨(R Z1631 u16 16),(R (R Z6110 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2530 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3850,Z244,Z244⟩,⟨Z1142,(R (R Z5484 u39 39) u103 103),Z1142,Z1142⟩,⟨(R u109 Z1905 109),(R (R Z6326 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2772,Z7240,Z2772,Z2772⟩⟩,⟨⟨Z389,Z4861,Z389,Z389⟩,⟨Z1323,(R (R Z5703 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z6502,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z555,(R (R Z5052 u62 62) u126 126),Z555,Z555⟩,⟨(R u124 Z1455 124),(R (R Z5864 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2322 109),Z6768,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,Z7582,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z5266 u62 62) u126 126),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1755,Z6154,Z1755,Z1755⟩,⟨(R u49 Z2577 49),Z7027,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z284,Z4736,Z284,Z284⟩,⟨(R u23 Z1173 23),(R (R Z5606 u62 62) u126 126),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1962,Z6362,Z1962,Z1962⟩,⟨(R Z2835 u87 87),(R (R Z7302 u16 16) u80 80),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4903 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z5737,Z1356,Z1356⟩,⟨Z2209,Z6552,Z2209,Z2209⟩,⟨(R Z2997 u126 126),(R (R Z7449 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5098,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1489 93),Z5982,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3372,Z7656,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1005 20),Z5302,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1818,(R Z6232 u128 128),Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z4769,Z300,Z300⟩,⟨Z1216,(R (R Z5636 u62 62) u126 126),Z1216,Z1216⟩,⟨Z2043,Z6416,Z2043,Z2043⟩,⟨Z2851,Z7345,Z2851,Z2851⟩⟩,⟨⟨Z496,Z4955,Z496,Z496⟩,⟨Z1394,Z5775,Z1394,Z1394⟩,⟨(R u108 Z2272 108),Z6608,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3038,(R (R Z7477 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5146 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),Z6020,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2433 u103 103),Z6819,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3452,Z7695,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z172,Z3793,Z172,Z172⟩,⟨Z1114,Z5454,Z1114,Z1114⟩,⟨Z1851,(R Z6292 u128 128),Z1851,Z1851⟩,⟨(R u113 Z2708 113),Z7182,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z359,Z4812,Z359,Z359⟩,⟨Z1254,Z5666,Z1254,Z1254⟩,⟨Z2072,Z6464,Z2072,Z2072⟩,⟨Z2876,(R (R Z7408 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z513,(R (R Z5004 u39 39) u103 103),Z513,Z513⟩,⟨Z1416,(R (R Z5819 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u45 Z2297 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7500 u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z724,Z5172,Z724,Z724⟩,⟨(R u29 Z1566 29),Z6058,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2499 49),Z6846,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3528,(R Z7740 u128 128),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3614,Z7804,(R u1 Z37 1)⟩,⟨(R (R Z930 u81 81) u84 84),Z5243,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1654 u128 128),Z6120,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2550 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z262,Z3861,Z262,Z262⟩,⟨Z1146,Z5493,Z1146,Z1146⟩,⟨Z1925,(R (R Z6334 u16 16) u80 80),Z1925,Z1925⟩,⟨(R Z2782 u126 126),Z7255,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z398,(R (R Z4868 u39 39) u103 103),Z398,Z398⟩,⟨Z1336,Z5716,Z1336,Z1336⟩,⟨(R Z2157 u44 44),Z6516,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2946,(R (R Z7434 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z559,Z5061,Z559,Z559⟩,⟨(R u29 Z1469 29),Z5956,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z6773,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3323,Z7618,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z993 20),(R (R Z5277 u39 39) u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1762 u97 97),(R (R Z6174 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2587 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z288,Z4747,Z288,Z288⟩,⟨(R u23 Z1204 23),Z5610,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1967,Z6382,Z1967,Z1967⟩,⟨(R (R Z2839 u87 87) u103 103),(R (R (R Z7306 u16 16) u80 80) u128 128),(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z466,Z4910,Z466,Z466⟩,⟨Z1360,(R (R Z5748 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u108 Z2218 108),Z6564,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3020 u60 60),(R (R Z7455 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u108 Z595 108),Z5116,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1493 93),Z5990,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6794,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3394,Z7663,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1009 20),Z5431,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1824,Z6242,Z1824,Z1824⟩,⟨Z2628,Z7086,Z2628,Z2628⟩⟩,⟨⟨Z328,Z4774,Z328,Z328⟩,⟨(R u20 Z1220 20),(R (R Z5648 u62 62) u126 126),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2048,Z6428,Z2048,Z2048⟩,⟨Z2855,Z7362,Z2855,Z2855⟩⟩,⟨⟨Z501,(R (R Z4964 u62 62) u126 126),Z501,Z501⟩,⟨Z1402,Z5785,Z1402,Z1402⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6658,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3051,(R (R (R Z7482 u16 16) u80 80) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5155 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),(R Z6028 u128 128),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6825,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3458,Z7706,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z185,Z3811,Z185,Z185⟩,⟨Z1119,Z5458,Z1119,Z1119⟩,⟨(R u108 Z1855 108),(R (R Z6301 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2731,(R (R Z7191 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z366,Z4831,Z366,Z366⟩,⟨(R Z1278 u17 17),Z5676,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2076,Z6478,Z2076,Z2076⟩,⟨Z2885,(R (R Z7412 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z522,(R (R Z5013 u39 39) u103 103),Z522,Z522⟩,⟨(R u20 Z1424 20),(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2301 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3234,Z7518,Z3234,Z3234⟩⟩,⟨⟨Z750,(R (R Z5181 u62 62) u126 126),Z750,Z750⟩,⟨(R u93 Z1580 93),Z6066,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6851,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,Z7746,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R Z7765 u128 128),(R u1 Z12 1)⟩,⟨(R Z774 u80 80),Z5209,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1595 93),Z6082,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,Z6859,Z2522,Z2522⟩⟩,⟨⟨(R Z192 u84 84),Z3826,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1132,(R (R Z5473 u39 39) u103 103),Z1132,Z1132⟩,⟨Z1860,(R (R Z6308 u16 16) u80 80),Z1860,Z1860⟩,⟨(R Z2755 u62 62),(R (R Z7197 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4842,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1293 93),(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2081 u103 103),Z6488,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2891 u128 128),(R (R Z7421 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z542,(R (R Z5027 u62 62) u126 126),Z542,Z542⟩,⟨Z1442,(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),Z1442,Z1442⟩,⟨(R u109 Z2315 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3260 u128 128),Z7533,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R Z7814 u128 128),(R u1 Z42 1)⟩,⟨Z936,Z5249,Z936,Z936⟩,⟨Z1712,Z6132,Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨(R u23 Z1158 23),(R (R Z5508 u62 62) u126 126),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1940,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1940,Z1940⟩,⟨Z2787,(R (R Z7294 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4878 u39 39) u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1347,(R (R Z5726 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2171,(R Z6532 u128 128),Z2171,Z2171⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7440 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z565,(R (R Z5071 u62 62) u126 126),Z565,Z565⟩,⟨(R u29 Z1477 29),Z5968,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3333,Z7644,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z998 20),(R (R Z5286 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6190,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2602 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z293,Z4755,Z293,Z293⟩,⟨(R u23 Z1209 23),(R (R Z5623 u62 62) u126 126),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1973,Z6402,Z1973,Z1973⟩,⟨Z2844,Z7315,Z2844,Z2844⟩⟩,⟨⟨Z483,Z4924,Z483,Z483⟩,⟨Z1382,Z5757,Z1382,Z1382⟩,⟨(R u108 Z2224 108),Z6580,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3029 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u108 Z606 108),Z5126,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1498 93),Z6000,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2398 45),Z6806,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3417,(R Z7677 u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨(R u93 Z1076 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z6256,Z1834,Z1834⟩,⟨Z2660,Z7101,Z2660,Z2660⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z4800,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨Z1247,(R (R Z5655 u39 39) u103 103),Z1247,Z1247⟩,⟨(R Z2053 u39 39),Z6444,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2860,(R (R Z7400 u16 16) u80 80),Z2860,Z2860⟩⟩,⟨⟨Z506,Z4985,Z506,Z506⟩,⟨Z1409,(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),Z1409,Z1409⟩,⟨(R u108 Z2283 108),Z6676,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z715,Z5161,Z715,Z715⟩,⟨Z1553,(R (R Z6042 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u108 Z2466 108),Z6833,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3465,Z7719,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z7774,(R u65 Z21 65)⟩,⟨Z900,Z5216,Z900,Z900⟩,⟨Z1628,Z6092,Z1628,Z1628⟩,⟨(R u49 Z2526 49),Z6869,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3845,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1137,(R (R Z5481 u39 39) u103 103),Z1137,Z1137⟩,⟨(R u108 Z1864 108),(R (R Z6316 u16 16) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2763,Z7203,Z2763,Z2763⟩⟩,⟨⟨Z383,Z4855,Z383,Z383⟩,⟨Z1310,Z5694,Z1310,Z1310⟩,⟨(R u109 Z2115 109),Z6496,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z546,(R (R Z5035 u39 39) u103 103),Z546,Z546⟩,⟨(R u124 Z1449 124),(R (R Z5858 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2319 109),Z6756,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3273,Z7567,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R Z7845 u128 128),(R u65 Z63 65)⟩,⟨(R (R (R Z984 u81 81) u84 84) u87 87),Z5257,(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,⟨(R Z1736 u33 33),Z6146,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2574,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2574,Z2574⟩⟩,⟨⟨Z277,Z3885,Z277,Z277⟩,⟨(R u23 Z1170 23),(R (R Z5600 u39 39) u103 103),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1957,Z6350,Z1957,Z1957⟩,⟨Z2815,(R (R Z7298 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4887 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R (R Z5731 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2182,Z6540,Z2182,Z2182⟩,⟨(R u124 Z2986 124),(R (R Z7445 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z579,Z5093,Z579,Z579⟩,⟨(R u93 Z1486 93),Z5977,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,(R Z7651 u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1002 20),(R (R Z5296 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6210,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z297,Z4761,Z297,Z297⟩,⟨(R u20 Z1213 20),(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2030,Z6410,Z2030,Z2030⟩,⟨Z2848,Z7332,Z2848,Z2848⟩⟩,⟨⟨Z491,(R (R Z4935 u62 62) u126 126),Z491,Z491⟩,⟨Z1386,(R (R Z5764 u39 39) u103 103),Z1386,Z1386⟩,⟨(R u108 Z2269 108),Z6596,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3034 124),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5137,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),Z6014,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),Z6813,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3436,Z7688,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3767,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1107,Z5447,Z1107,Z1107⟩,⟨(R u108 Z1846 108),Z6280,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2677 u84 84),(R (R Z7173 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z354,Z4806,Z354,Z354⟩,⟨(R Z1251 u87 87),Z5662,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2069,Z6456,Z2069,Z2069⟩,⟨Z2870,(R (R Z7405 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z510,Z4993,Z510,Z510⟩,⟨Z1413,(R (R Z5812 u62 62) u126 126),Z1413,Z1413⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z6700 u128 128),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7495,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5168 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1557 29),Z6052,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2491 49),Z6840,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3509,Z7735,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3595,(R Z7786 u128 128),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z927,Z5235,Z927,Z927⟩,⟨(R Z1632 u16 16),(R (R Z6112 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2531 49),Z6887,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3852,Z247,Z247⟩,⟨Z1143,(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),Z1143,Z1143⟩,⟨(R u109 Z1906 109),(R (R Z6328 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,Z7248,Z2773,Z2773⟩⟩,⟨⟨Z391,Z4864,Z391,Z391⟩,⟨Z1327,(R (R Z5707 u62 62) u126 126),Z1327,Z1327⟩,⟨(R Z2133 u97 97),Z6504,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2934 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z556,(R (R Z5056 u62 62) u126 126),Z556,Z556⟩,⟨(R u124 Z1458 124),(R (R Z5868 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2323 109),Z6769,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,Z7583,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z990 20),(R (R Z5269 u39 39) u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1759 u97 97),Z6156,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2578 49),(R Z7030 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z285,Z4738,Z285,Z285⟩,⟨Z1201,Z5607,Z1201,Z1201⟩,⟨Z1963,Z6366,Z1963,Z1963⟩,⟨(R (R Z2836 u87 87) u103 103),(R (R Z7303 u16 16) u80 80),(R (R Z2836 u87 87) u103 103),(R (R Z2836 u87 87) u103 103)⟩⟩,⟨⟨Z455,Z4904,Z455,Z455⟩,⟨Z1357,(R (R Z5741 u62 62) u126 126),Z1357,Z1357⟩,⟨(R Z2211 u44 44),Z6554,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2999,(R (R Z7451 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5100 u62 62) u126 126),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1490 93),Z5984,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3373,(R Z7659 u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1006 20),(R (R Z5308 u62 62) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1819,(R (R Z6234 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4771,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1217,Z5637,Z1217,Z1217⟩,⟨Z2044,Z6418,Z2044,Z2044⟩,⟨Z2852,Z7353,Z2852,Z2852⟩⟩,⟨⟨Z497,Z4957,Z497,Z497⟩,⟨Z1395,(R (R Z5777 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6616,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3042,(R (R (R Z7478 u16 16) u80 80) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5148,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),Z6022,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z6820,Z2435,Z2435⟩,⟨Z3454,(R Z7696 u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z176,Z3794,Z176,Z176⟩,⟨Z1116,Z5455,Z1116,Z1116⟩,⟨(R u108 Z1852 108),(R (R Z6294 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2713 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z360,Z4826,Z360,Z360⟩,⟨(R u29 Z1255 29),(R (R Z5670 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2073,Z6470,Z2073,Z2073⟩,⟨Z2878,(R (R Z7409 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z517,Z5005,Z517,Z517⟩,⟨(R u20 Z1418 20),(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2298 45),Z6718,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7501,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),Z5174,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 (R u23 Z1567 23) 29),Z6060,(R u29 (R u23 Z1567 23) 29),(R u29 (R u23 Z1567 23) 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6847 u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3530,Z7742,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3615,Z7806,(R u1 Z38 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5245 u62 62) u126 126),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6124,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2551 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z263,Z3866,Z263,Z263⟩,⟨Z1147,(R (R Z5497 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1931,(R (R Z6336 u16 16) u80 80),Z1931,Z1931⟩,⟨Z2783,Z7257,Z2783,Z2783⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4874 u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1341,(R (R Z5717 u39 39) u103 103),Z1341,Z1341⟩,⟨(R Z2158 u44 44),Z6518,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7435 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z560,Z5062,Z560,Z560⟩,⟨(R u29 Z1470 29),Z5958,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),Z6777,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,(R Z7622 u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z994 20),Z5279,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1763 u97 97),(R (R Z6176 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2588 49),Z7054,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z289,(R (R Z4749 u62 62) u126 126),Z289,Z289⟩,⟨(R u23 Z1205 23),(R (R Z5615 u62 62) u126 126),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z1968,Z6383,Z1968,Z1968⟩,⟨Z2840,Z7307,Z2840,Z2840⟩⟩,⟨⟨Z471,Z4911,Z471,Z471⟩,⟨Z1362,Z5749,Z1362,Z1362⟩,⟨(R u108 Z2219 108),(R Z6566 u128 128),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3021 u60 60),(R (R Z7456 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z599,Z5117,Z599,Z599⟩,⟨(R u93 Z1494 93),Z5992,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),Z6795,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3395,(R Z7666 u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1010 20),Z5432,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1825,Z6246,Z1825,Z1825⟩,⟨(R u20 Z2644 20),Z7089,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z331,Z4775,Z331,Z331⟩,⟨Z1221,Z5649,Z1221,Z1221⟩,⟨Z2049,Z6432,Z2049,Z2049⟩,⟨Z2856,Z7364,Z2856,Z2856⟩⟩,⟨⟨Z502,Z4979,Z502,Z502⟩,⟨Z1403,(R (R Z5788 u62 62) u126 126),Z1403,Z1403⟩,⟨(R u108 Z2279 108),Z6660,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7483 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R Z694 u16 16),Z5156,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1531 93),Z6030,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6828 u128 128),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3460,Z7707,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3813,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1121,(R (R Z5462 u62 62) u126 126),Z1121,Z1121⟩,⟨Z1856,(R (R Z6302 u16 16) u80 80),Z1856,Z1856⟩,⟨Z2734,(R (R Z7192 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z369,(R (R Z4836 u62 62) u126 126),Z369,Z369⟩,⟨(R u93 Z1281 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2077 u103 103),Z6480,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2887 u128 128),(R (R Z7413 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z525,Z5014,Z525,Z525⟩,⟨Z1425,(R (R Z5827 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u45 Z2306 45),Z6735,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3235,Z7520,Z3235,Z3235⟩⟩,⟨⟨Z767,Z5182,Z767,Z767⟩,⟨(R u93 Z1582 93),Z6068,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z6854,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3538,(R Z7747 u128 128),Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31909 ok31909)
