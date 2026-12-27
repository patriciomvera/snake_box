import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s40885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 135255768875116) (lf 57349)) (node (lf 972878684850667656) (lf 100065759117336) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564851) (lf 698140415009931276) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 1130537662727225452) (lf 16980353181) (lf 16980353181))) (node (node (lf 9731907719) (lf 3359023) (lf 9731907719) (lf 9731907719)) (node (lf 1035927981531652230) (lf 94568603549726) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6778691653) (lf 1130511268542185492) (lf 6778691653) (lf 6778691653)) (node (lf 15369543845) (lf 127552744914956) (lf 15369543845) (lf 15369543845))) (node (node (lf 711647915559436422) (lf 3440987) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403384971431) (lf 117659287601196) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223377) (lf 17180917883) (lf 6510223377) (lf 6510223377)) (node (lf 1080994218402152620) (lf 8707610881700160389140) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7822122132367603810436) (lf 6420178585559972954128) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 8855401031261475225664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 1130531062167699512) (lf 118211661586583) (lf 118211661586583)) (node (lf 64329148440629) (lf 108862791794726) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 1409392645) (lf 3457291) (lf 1107986671322202160) (lf 1409392645)) (node (lf 85837127663780156267462668) (lf 6420178592157042720796) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 1130522263121756172) (lf 4094074925) (lf 4094074925)) (node (lf 106390194929471084095537232) (lf 7305577260705321746440) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 9813857012692421804043) (lf 3424567) (lf 9813857012692421804043) (lf 9813857012692421804043)) (node (lf 127555698196616) (lf 100066161770526) (lf 127555698196616) (lf 127555698196616)) (node (lf 15638077639) (lf 747682760361295894) (lf 15638077639) (lf 15638077639)) (node (lf 16577847527) (lf 7305586271203111387150) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389073414974177288) (lf 3228009) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 62125695688721) (lf 8855301942174068244526) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134419) (lf 1153059504323035172) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 114359276273686) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421443301523) (lf 9297942718657935556624) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091751) (lf 138552693194836) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549287205854937112) (lf 1071964473856475204) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 13798700558169410289718) (lf 15972810800) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7231862348606289805445) (lf 3408153) (lf 7969930289725995352120) (lf 7231862348606289805445)) (node (lf 999886538786652302) (lf 95667980976156) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091037) (lf 16845488142) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564909264) (lf 101164197019656) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 3020136461) (lf 3547567) (lf 3020136461) (lf 3020136461)) (node (lf 59926672416805) (lf 131951999451166) (lf 59926672416805) (lf 59926672416805)) (node (lf 972891882010476680) (lf 11007123492) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1908967) (lf 828740400520232974) (lf 1908967) (lf 1908967))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319253) (lf 1098969578946330662) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926084153393) (lf 1107967979624464406) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 6715326495144419672198) (lf 8855446040869469945872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 85221278965768) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765696389844770111514) (lf 1130534361642156102) (lf 12765696389844770111514) (lf 12765696389844770111514)) (node (lf 2072701) (lf 129755526299716) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 9076770976141740277840) (lf 11208351879)) (node (lf 125906229502117) (lf 8855392004271011168284) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862534705) (lf 1071941932995690510) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047258149) (lf 7969822176946659196936) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603766799) (lf 3359055) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062944631225090188) (lf 7896026213243641315372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436399631) (lf 14496784472) (lf 5436399631) (lf 5436399631)) (node (lf 8389501035) (lf 6789077440436839301140) (lf 8389501035) (lf 8389501035))) (node (node (lf 99516071190675) (lf 6715299469142098378768) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740181) (lf 105565330604086) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 138004279394352) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919587536) (lf 9002983967960930648086) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 48932092846089) (lf 86871619387416) (lf 48932092846089) (lf 48932092846089)) (node (lf 516157) (lf 16845438984) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1130531064315183192) (lf 1810525) (lf 1810525)) (node (lf 70926084087873) (lf 130855843250256) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 135256305746036) (lf 1106053)) (node (lf 253979) (lf 105563317338136) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 738675560435449868) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 1130538762373087342) (lf 794719) (lf 794719))) (node (node (lf 84122371432581) (lf 3178801) (lf 84122371432581) (lf 84122371432581)) (node (lf 12416508041) (lf 7822203200455068467230) (lf 12416508041) (lf 12416508041)) (node (lf 125358554259588) (lf 1130517865612050452) (lf 125358554259588) (lf 125358554259588)) (node (lf 7986815079) (lf 135249326424076) (lf 7986815079) (lf 7986815079))) (node (node (lf 783713206178758790) (lf 3375457) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458745999) (lf 1409068) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101206673) (lf 828752501791981604) (lf 15101206673) (lf 15101206673)) (node (lf 1957999) (lf 7674737328758622568468) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309060) (lf 6420241635954756255760) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772796967) (lf 123158187999296) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 1130537659237564472) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724904574675183108148) (lf 129753513033766) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 972891874627551280) (lf 4630683653)) (node (lf 990878240020267148) (lf 86871887822876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107757) (lf 1071941932861472780) (lf 8389107757) (lf 8389107757)) (node (lf 12987084341976450662480) (lf 9445399573259522048008) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 11476787339) (lf 3359035) (lf 11476787339) (lf 11476787339)) (node (lf 11745468587) (lf 105563719991326) (lf 11745468587) (lf 11745468587)) (node (lf 15637995657) (lf 1130511268676403222) (lf 15637995657) (lf 15637995657)) (node (lf 16577781927) (lf 90169483231246) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724190736521) (lf 3506539) (lf 79724190736521) (lf 79724190736521)) (node (lf 62126769446929) (lf 116559910174766) (lf 62126769446929) (lf 62126769446929)) (node (lf 48933972369477) (lf 1130511269750145062) (lf 48933972369477) (lf 48933972369477)) (node (lf 70926084202601) (lf 130851950936086) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 100615985504407) (lf 98965710602256) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669479) (lf 9298239994716249522262) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 1107993270875504708) (lf 14564384981) (lf 14564384981)) (node (lf 135805928259766) (lf 107764488110136) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 2617319431) (lf 3375389) (lf 9076770962947600744504) (lf 2617319431)) (node (lf 1351717) (lf 8855247889082935050268) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 85221681004558) (lf 4362592287) (lf 4362592287)) (node (lf 1594336947366314084) (lf 118756383326216) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 95118293049483) (lf 3293509) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307651620) (lf 7084333445201925619756) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044953874766004360) (lf 1269808) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1974505) (lf 1152999578522746894) (lf 1974505) (lf 1974505))) (node (node (lf 14161436819) (lf 3375485) (lf 14161436819) (lf 14161436819)) (node (lf 16308920467) (lf 105565196386356) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 1153012774474874918) (lf 119311307415701) (lf 119311307415701)) (node (lf 111225898279994892218925104) (lf 7969822184643240591382) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7896026205551489900678) (lf 9298239956233342550032) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1405158271937314840) (lf 2056219) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056413) (lf 1130538759688732742) (lf 2056413) (lf 2056413)) (node (lf 141304224719085) (lf 140750642741316) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 9003056057440805912656) (lf 13356032135)) (node (lf 1324087980348203014) (lf 117658213859356) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 11806492703664705601584) (lf 1107970730014720014) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7852564549) (lf 8781713103371979554824) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154239499) (lf 3162451) (lf 3154239499) (lf 3154239499)) (node (lf 1433647) (lf 7896071249239915102252) (lf 1433647) (lf 1433647)) (node (lf 7449665551) (lf 15838961772) (lf 7449665551) (lf 7449665551)) (node (lf 8389501029) (lf 91269397528596) (lf 8389501029) (lf 8389501029))) (node (node (lf 117110136283283) (lf 83572547584016) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573461) (lf 116560447045686) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003847) (lf 134150821412912) (lf 65426781003847) (lf 65426781003847)) (node (lf 1990771) (lf 9076897045045469675542) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560988168) (lf 94568200896536) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516147) (lf 882790748243132424) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 1098997066737025112) (lf 6510321693) (lf 6510321693)) (node (lf 141303419248833) (lf 127557845188696) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 828753594659766310) (lf 1204359)) (node (lf 1302683) (lf 117657945423896) (lf 1302683) (lf 1302683)) (node (lf 2056363) (lf 1130504670935449612) (lf 2056363) (lf 2056363)) (node (lf 778271) (lf 76974940848136) (lf 778271) (lf 778271))) (node (node (lf 10268778629) (lf 3326257) (lf 10268778629) (lf 10268778629)) (node (lf 15637880997) (lf 95668115193886) (lf 15637880997) (lf 15637880997)) (node (lf 14430036103) (lf 1130533258775068692) (lf 14430036103) (lf 14430036103)) (node (lf 7449927719) (lf 972854491231944716) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898509) (lf 3490145) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176664260750) (lf 98967723868206) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 972867689868099620) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 9003074038853966594068) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 17044108140551) (lf 94567664025616) (lf 17044108140551) (lf 17044108140551)) (node (lf 30239992635415) (lf 1572928) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 1130512371275055172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461493) (lf 140748629475366) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074084997) (lf 3457297) (lf 1108004263508508720) (lf 11074084997)) (node (lf 1302559) (lf 6715389547731715719196) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 1107970729880502284) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 6789077433839769534472) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1155085) (lf 3277117) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 9298113863140357341214) (lf 15772016811) (lf 15772016811)) (node (lf 15638143173) (lf 1130517865746268182) (lf 15638143173) (lf 15638143173)) (node (lf 1621357445551800420) (lf 114358739402766) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 936828446616682632) (lf 3375473) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11216124835161333678096) (lf 8855446057362144362542) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 64327672045637) (lf 1130517866820010022) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926084202545) (lf 747680004737122326) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 118209782161559) (lf 100065222246416) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 138552827412566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384921) (lf 936857584546742342) (lf 14564384921) (lf 14564384921)) (node (lf 1112522164304265398) (lf 129754720993336) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617434119) (lf 3490077) (lf 8781713129760258621496) (lf 2617434119)) (node (lf 1315106070263537668) (lf 7896026204447548293148) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12953575607) (lf 1130511268139532302) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 134149546344456) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049477) (lf 3260743) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 95669054717996) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436383245) (lf 13154607172) (lf 5436383245) (lf 5436383245)) (node (lf 16040960235) (lf 9076689875064563744782) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004465171) (lf 3473789) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638464533) (lf 131953475846196) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 138001863180336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363561) (lf 9076626829067826954262) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 31337759301653) (lf 138548129792016) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526455) (lf 130852286586990) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 1044949473161969744) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131196) (lf 129755660517446) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13745036271621) (lf 3309863) (lf 9076897081329353392216) (lf 13745036271621)) (node (lf 12282355879) (lf 131951865233436) (lf 12282355879) (lf 12282355879)) (node (lf 141300197728441) (lf 10403086356) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 7969633027961332547596) (lf 16443580645) (lf 16443580645))) (node (node (lf 87420906365067) (lf 3539285) (lf 87420906365067) (lf 87420906365067)) (node (lf 61027123601455) (lf 105564659515436) (lf 61027123601455) (lf 61027123601455)) (node (lf 1712209) (lf 16846274670) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 108861583835156) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516071190661) (lf 6641530507245635469328) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 131953610063926) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 882806692436803640) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 114360215797796) (lf 16443662547) (lf 16443662547))) (node (node (lf 119307280507029) (lf 6715398552731947221016) (lf 119307280507029) (lf 119307280507029)) (node (lf 352283) (lf 1044920334828765192) (lf 352283) (lf 352283)) (node (lf 1024093) (lf 1071984265065775208) (lf 1024093) (lf 1024093)) (node (lf 141303352131776) (lf 135254426697816) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 872488965) (lf 3293449) (lf 7969930279830390702118) (lf 872488965)) (node (lf 10478020865789331144716) (lf 138548666662936) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 1130512367516958732) (lf 4362575925) (lf 4362575925)) (node (lf 123160269340830) (lf 5534689829625983565832) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 1187977) (lf 3424565) (lf 1187977) (lf 1187977)) (node (lf 127555698213028) (lf 98966650126366) (lf 127555698213028) (lf 127555698213028)) (node (lf 14564253893) (lf 10403102742) (lf 14564253893) (lf 14564253893)) (node (lf 16040927463) (lf 8707800028486463782924) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175837705) (lf 3195235) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189365777) (lf 7896026214343152943150) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430150867) (lf 1071946881670430756) (lf 14430150867) (lf 14430150867)) (node (lf 131957436268718) (lf 10066722838) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 30238650327059) (lf 7084333429808762830864) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 117661971955796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 1130522266879852612) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513849524) (lf 13959299120) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 13221601413) (lf 3522835) (lf 1071986461069115440) (lf 13221601413)) (node (lf 10551960982613777399822) (lf 94568469331996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 1130484879860072462) (lf 12685058205) (lf 12685058205)) (node (lf 9445746397716005191888) (lf 9445408580458776805384) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1946296333) (lf 3440961) (lf 1946296333) (lf 1946296333)) (node (lf 26941055131685) (lf 117658348077086) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564335753) (lf 1071941933532561430) (lf 14564335753) (lf 14564335753)) (node (lf 197919610052710) (lf 130851414065166) (lf 197919610052710) (lf 197919610052710))) (node (node (lf 1204243) (lf 3178869) (lf 1204243) (lf 1204243)) (node (lf 3691405331) (lf 131953073193006) (lf 3691405331) (lf 3691405331)) (node (lf 134704738771155) (lf 1130531060959739942) (lf 134704738771155) (lf 134704738771155)) (node (lf 70926084186193) (lf 972859988790083606) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 100615985488007) (lf 116557896908816) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 138554572243056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272217) (lf 1044943975603830854) (lf 15101272217) (lf 15101272217)) (node (lf 1007723) (lf 108864805060676) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 9445669823322025230406) (lf 10134560903)) (node (lf 12148056197) (lf 7822284264148849655836) (lf 12148056197) (lf 12148056197)) (node (lf 12819292319) (lf 1130517865209397262) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 828737101985349640) (lf 1876069) (lf 1876069))) (node (node (lf 774704907479523466) (lf 3391821) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130303739076749) (lf 9297969755648862617644) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495254456089575492) (lf 13959299099) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 16040943787) (lf 9445669792535699652622) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 5756068777307456864272) (lf 46732801187861) (lf 46732801187861)) (node (lf 93089501971846011145191444) (lf 1474612) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 138002668585008) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 7969930271034297679894) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 48932092846103) (lf 85772107743256) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288703129) (lf 698136016694919176) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 1130537660848177232) (lf 1728667) (lf 1728667)) (node (lf 2105473) (lf 140750776959046) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188963496369373188) (lf 3391789) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15503646887) (lf 6420241643651337650206) (lf 15503646887) (lf 15503646887)) (node (lf 140750441922748) (lf 1130494775867523092) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676933) (lf 90169349013516) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938927759) (lf 3211609) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049777679) (lf 116559775957036) (lf 61026049777679) (lf 61026049777679)) (node (lf 7584096337) (lf 16509788278) (lf 7584096337) (lf 7584096337)) (node (lf 139104396091565) (lf 130851816718356) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525670533) (lf 85771570872336) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322458773) (lf 8265096213702441074752) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 936849887965347896) (lf 135804250415303) (lf 135804250415303)) (node (lf 16309182643) (lf 135250937036836) (lf 16309182643) (lf 16309182643))) (node (node (lf 828746454143238280) (lf 95667712540696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548467) (lf 1107970729612066824) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 1108013062084804712) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 135255500439656) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 140753327095916) (lf 90119)) (node (lf 972878684850651272) (lf 100065759117336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564843) (lf 10403020812) (lf 1564843) (lf 1564843)) (node (lf 1135030266232471708) (lf 1099009161364930670) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 10268778631) (lf 3457327) (lf 10268778631) (lf 10268778631)) (node (lf 12416508069) (lf 9297933719155262193694) (lf 12416508069) (lf 12416508069)) (node (lf 1459221260487139332) (lf 891797948303196180) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 9003074085041038983332) (lf 129751768203276) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 783705509597364358) (lf 3473755) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403384971407) (lf 131952938975276) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965201) (lf 17181925504) (lf 7583965201) (lf 7583965201)) (node (lf 1135039063399415980) (lf 7969822183543728963604) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7822230220957885309074) (lf 6715326490739862650896) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 117660629778496) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 1130533261190987832) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329169461) (lf 114360350015526) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2483134469) (lf 3490059) (lf 936857579513495600) (lf 2483134469)) (node (lf 103914386137229) (lf 6715326497336932417564) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074909) (lf 1044920335097200652) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 7969660047360073564168) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9597722763) (lf 3506487) (lf 9597722763) (lf 9597722763)) (node (lf 3154485291) (lf 100066161770526) (lf 3154485291) (lf 3154485291)) (node (lf 14027382921) (lf 85222217875478) (lf 14027382921) (lf 14027382921)) (node (lf 16040911047) (lf 7674521152677973508110) (lf 16040911047) (lf 16040911047))) (node (node (lf 82209907429028706310520840) (lf 3260777) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 35737416605713) (lf 105564793733166) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309182611) (lf 91269867372582) (lf 16309182611) (lf 16309182611)) (node (lf 70926084202605) (lf 118757322850326) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 100615582834835) (lf 95667175669776) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091735) (lf 1736788) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549291054346977304) (lf 1130534361507938372) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 135805995245751) (lf 16375513136) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1105927) (lf 3424537) (lf 8560226100085774745656) (lf 1105927)) (node (lf 999903581552459926) (lf 7084360458003596869660) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 738675560569667598) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691536) (lf 107761266884616) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 80999653353768227677749252) (lf 3178821) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 138549069316126) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476048404616) (lf 16845668388) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16175145189) (lf 891790796242944014) (lf 16175145189) (lf 16175145189))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 16308936883) (lf 100067638165556) (lf 16308936883) (lf 16308936883)) (node (lf 134705007239381) (lf 1130537658029604902) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129454063665) (lf 1153003976569258006) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7895918115861830975622) (lf 123154966773776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558553) (lf 85221547401228) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 1098987171132375110) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672658288700) (lf 130855037943876) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 9445705857616602398800) (lf 13355835527)) (node (lf 125905692565637) (lf 116558702215196) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806208975238779568176) (lf 1071934784895041550) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 9445561702846107680776) (lf 7852630117) (lf 7852630117))) (node (node (lf 2080514063) (lf 3408207) (lf 2080514063) (lf 2080514063)) (node (lf 1062952877763674252) (lf 100067101294636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449747471) (lf 16846094424) (lf 7449747471) (lf 7449747471)) (node (lf 8389533805) (lf 7969669061156398088212) (lf 8389533805) (lf 8389533805))) (node (node (lf 117108257235091) (lf 7822104113566684741648) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025331) (lf 9298023804341949300790) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254343) (lf 138004547862576) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153054011731837136) (lf 8781695096670051434518) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10330428896601853558792) (lf 86871619387416) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499763) (lf 738675560167014408) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 1130533263338471512) (lf 6510321749) (lf 6510321749)) (node (lf 141304224686305) (lf 134154378182736) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 140753863966836) (lf 1138821)) (node (lf 221203) (lf 116558433779736) (lf 221203) (lf 221203)) (node (lf 1466523) (lf 747682759690207244) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 1153052356893474926) (lf 6510338079) (lf 6510338079))) (node (node (lf 9731907717) (lf 3211569) (lf 9731907717) (lf 9731907717)) (node (lf 15637880999) (lf 8855220868584682405918) (lf 15637880999) (lf 15637880999)) (node (lf 1630279) (lf 972862741596012564) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 140746884644876) (lf 7047274567) (lf 7047274567))) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 855780147877691534) (lf 138550008840236) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948497) (lf 882795697320525860) (lf 16174948497) (lf 16174948497)) (node (lf 7584210991) (lf 7969930269934786052116) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 7084324422609508073488) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 131954281152576) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 1130538758749208632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576213) (lf 130853024677926) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630814725) (lf 3162383) (lf 1044949469739221040) (lf 4630814725)) (node (lf 990895282651873428) (lf 86871887822876) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107741) (lf 1130534357749841932) (lf 8389107741) (lf 8389107741)) (node (lf 12987084341976316444752) (lf 82472499068936) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 13624270987) (lf 3391803) (lf 13624270987) (lf 13624270987)) (node (lf 11611234443) (lf 9298023791147809767454) (lf 11611234443) (lf 11611234443)) (node (lf 14564335813) (lf 891797948437413910) (lf 14564335813) (lf 14564335813)) (node (lf 15503777959) (lf 91268994875406) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059469) (lf 3195245) (lf 114908697059469) (lf 114908697059469)) (node (lf 11215908654132681342992) (lf 116559910174766) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 64327135158341) (lf 891803996086911014) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856913489) (lf 134150485868566) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171548823) (lf 9297969740255699828752) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669463) (lf 131955757547606) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441764505) (lf 1130538759554515012) (lf 119311441764505) (lf 119311441764505)) (node (lf 135805928128694) (lf 108863999754296) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 4764803079) (lf 3391773) (lf 9445705844422462865464) (lf 4764803079)) (node (lf 1315079681447600132) (lf 98966515908636) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 4228309039) (lf 828747553117241358) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 127552476479496) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720901) (lf 3342661) (lf 86321394720901) (lf 86321394720901)) (node (lf 90673421238059478307651596) (lf 7822203208151649861676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772246155) (lf 2056240) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 7674674275065304383502) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089971177462849682) (lf 116560312827956) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704738771093) (lf 101165472088112) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107241) (lf 8707691947592964833302) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551422750854) (lf 131951059927056) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719541) (lf 10402881584) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 1153059506604736582) (lf 1810587) (lf 1810587)) (node (lf 141304224653533) (lf 114362497499206) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 8781713142954398154832) (lf 7305658333200028598407)) (node (lf 1324114369164197927) (lf 117658213859356) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 11806492703664705568816) (lf 1130538755930636302) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7852564517) (lf 5534662810227242549260) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603750407) (lf 3391829) (lf 25840603750407) (lf 25840603750407)) (node (lf 26941189349415) (lf 8855301941074556616748) (lf 26941189349415) (lf 26941189349415)) (node (lf 1504262754990161990) (lf 16846258284) (lf 1504262754990161990) (lf 1504262754990161990)) (node (lf 8389500973) (lf 9932505108) (lf 8389500973) (lf 8389500973))) (node (node (lf 86321931657349) (lf 83572547584016) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447589) (lf 117659958689846) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 138005084799024) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913395) (lf 91270471270436) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573028832560971784) (lf 9297933715856727310360) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516139) (lf 891797947497889800) (lf 516139) (lf 516139)) (node (lf 761941) (lf 1108004265991782488) (lf 761941) (lf 761941)) (node (lf 141304157569248) (lf 129756868477016) (lf 141304157569248) (lf 141304157569248))))) (node (node (node (node (lf 1204363) (lf 3211529) (lf 1107976775717486630) (lf 1204363)) (node (lf 1269907) (lf 131951596797976) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 882790748511567884) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 6789032397843495747592) (lf 15101321431) (lf 15101321431))) (node (node (lf 1122437) (lf 3195187) (lf 1122437) (lf 1122437)) (node (lf 15637717129) (lf 7084360459103108497438) (lf 15637717129) (lf 15637717129)) (node (lf 15503777927) (lf 1071941933398343700) (lf 15503777927) (lf 15503777927)) (node (lf 7986798663) (lf 7674674273965792755724) (lf 7986798663) (lf 7986798663))) (node (node (lf 26939175854089) (lf 3514795) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176664227982) (lf 9297969756748374245422) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 1044925283906158628) (lf 5839167571) (lf 5839167571)) (node (lf 131957436268774) (lf 9445831925420820168724) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 30238650343447) (lf 9297933711458680799248) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 138551351017536) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 936856485035114564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664330421) (lf 12348489776) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221568645) (lf 3490065) (lf 1153040260453302320) (lf 13221568645)) (node (lf 10551816850382935736334) (lf 8855211860285916020764) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559197) (lf 1130538755796418572) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474265) (lf 7305586267904576503816) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 24740957888523) (lf 3350935) (lf 24740957888523) (lf 24740957888523)) (node (lf 15771984011) (lf 116558836432926) (lf 15771984011) (lf 15771984011)) (node (lf 14564237449) (lf 1130522263792844822) (lf 14564237449) (lf 14564237449)) (node (lf 1621357445551800420) (lf 118756785979406) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 114358941237388) (lf 3408241) (lf 114358941237388) (lf 114358941237388)) (node (lf 11216124835161333661712) (lf 123156980039726) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 64327135043605) (lf 972868789379727398) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856716849) (lf 7305658333195195957270) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985488019) (lf 8855301925681393827856) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 131956428636256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 1130517868967493702) (lf 15101272277) (lf 15101272277)) (node (lf 2056315) (lf 130854232637496) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 9002947964452679057476) (lf 4764917767)) (node (lf 12148121765) (lf 100066027552796) (lf 12148121765) (lf 12148121765)) (node (lf 12953575599) (lf 891797947900542990) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 135249057988616) (lf 1990887) (lf 1990887))) (node (node (lf 6346382602072256233604) (lf 3293511) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 7896017206044386557996) (lf 130303739125901) (lf 130303739125901)) (node (lf 7315529741) (lf 16845930564) (lf 7315529741) (lf 7315529741)) (node (lf 15906726091) (lf 7969930266636251168782) (lf 15906726091) (lf 15906726091))) (node (node (lf 29139004497941) (lf 3506557) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864357) (lf 9298239976024551850036) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 108862053597232) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 9445561710542689075222) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48929945346069) (lf 7084252369413516525592) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719513) (lf 138005084799003) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 1071971070926241872) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 130855172161606) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9739988966106397196292) (lf 3326247) (lf 8781713156148537688168) (lf 9739988966106397196292)) (node (lf 11745419399) (lf 138548935098396) (lf 11745419399) (lf 11745419399)) (node (lf 106115624304824) (lf 16845537300) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 82472767504396) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387275) (lf 3359063) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026184060943) (lf 8855392013067104190508) (lf 61026184060943) (lf 61026184060943)) (node (lf 794705) (lf 16846323828) (lf 794705) (lf 794705)) (node (lf 139104127639725) (lf 114359142055956) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108257235077) (lf 7084252365015470014480) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025317) (lf 138550679928886) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 1130511270958104632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 118758262374436) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007063) (lf 7822203197156533583896) (lf 119309428007063) (lf 119309428007063)) (node (lf 1007659) (lf 1130533257969762312) (lf 1007659) (lf 1007659)) (node (lf 761885) (lf 1130534363923857512) (lf 761885) (lf 761885)) (node (lf 1157563658807279808) (lf 140751984918616) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1409359877) (lf 3326217) (lf 9076734924254977064998) (lf 1409359877)) (node (lf 10478164980977407000588) (lf 1245208) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 936833944040112140) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 81372987424776) (lf 1843297) (lf 1843297))) (node (node (lf 1253513) (lf 3473717) (lf 1253513) (lf 1253513)) (node (lf 127554490237064) (lf 7084369466302363254814) (lf 127554490237064) (lf 127554490237064)) (node (lf 15637995717) (lf 10067337238) (lf 15637995717) (lf 15637995717)) (node (lf 16577798375) (lf 9076734909961325903884) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361882121) (lf 3342691) (lf 44531361882121) (lf 44531361882121)) (node (lf 62125695688749) (lf 100067235512366) (lf 62125695688749) (lf 62125695688749)) (node (lf 16309199059) (lf 1098968479434702884) (lf 16309199059) (lf 16309199059)) (node (lf 131957436235950) (lf 101165136543766) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 47830836371475) (lf 7895990169053459496976) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107957927) (lf 131955623329876) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 1044942876092203076) (lf 48934106603545) (lf 48934106603545)) (node (lf 1103514964915290292) (lf 14496235568) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074183301) (lf 3195157) (lf 1153056753127964720) (lf 11074183301)) (node (lf 105014031999119) (lf 8855220867485170778140) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091061) (lf 698140415144149006) (lf 16980091061) (lf 16980091061)) (node (lf 1013431976714764496) (lf 90169080578056) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3020038157) (lf 3473729) (lf 3020038157) (lf 3020038157)) (node (lf 59926672416811) (lf 123155906297886) (lf 59926672416811) (lf 59926672416811)) (node (lf 15638077577) (lf 1130534358420930582) (lf 15638077577) (lf 15638077577)) (node (lf 197919610052708) (lf 134149948997646) (lf 197919610052708) (lf 197919610052708))) (node (node (lf 1543675923) (lf 3195253) (lf 1543675923) (lf 1543675923)) (node (lf 7717969971) (lf 138550143057966) (lf 7717969971) (lf 7717969971)) (node (lf 119311307530389) (lf 1130533259983028262) (lf 119311307530389) (lf 119311307530389)) (node (lf 70926084186161) (lf 1044917583901753366) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 118208171532423) (lf 9298113855443775946768) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 1966192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905638552) (lf 1130531063107223622) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2072827) (lf 114362363281476) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 9002983994349209714758) (lf 11208302727)) (node (lf 15369412773) (lf 8855301932278463594524) (lf 15369412773) (lf 15369412773)) (node (lf 12819226783) (lf 972862741193359374) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 936823494652854280) (lf 7315726437) (lf 7315726437))) (node (node (lf 774704907278172292) (lf 3457357) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304812884109) (lf 98967589650476) (lf 130304812884109) (lf 130304812884109)) (node (lf 1495245659191148556) (lf 13959913552) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 15772246187) (lf 9076770939857856561166) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980732527781374738436) (lf 5829855753602429288464) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337380) (lf 138550545711156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834291348) (lf 118757658394672) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303419347153) (lf 8560226081394077073430) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 31337759285257) (lf 9297861658262689251352) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622745) (lf 698139315229851656) (lf 12416622745) (lf 12416622745)) (node (lf 2056395) (lf 1107999867945271376) (lf 2056395) (lf 2056395)) (node (lf 70926889525345) (lf 118761215164496) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1188963496839159814) (lf 3457325) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15503515783) (lf 6715389548831227346974) (lf 15503515783) (lf 15503515783)) (node (lf 140750441922744) (lf 85222083657748) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676901) (lf 9395634188) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 3277145) (lf 96217938911371) (lf 96217938911371)) (node (lf 91276186993368266130636814) (lf 8855401020266358947884) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510223377) (lf 16846340214) (lf 6510223377) (lf 6510223377)) (node (lf 139104127590573) (lf 134150351650836) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136348821) (lf 9297861653864642740240) (lf 117110136348821) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 116561118134336) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 1130517868027969592) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 140748495257636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972861642219094152) (lf 7084360455804573614104) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548459) (lf 1153006725885853704) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 1130538761970434152) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 140753058660456) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 135255903092846) (lf 155655)) (node (lf 1269787) (lf 7822284261949826400280) (lf 1269787) (lf 1269787)) (node (lf 1564827) (lf 9396248588) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 1130537662861443182) (lf 1826911) (lf 1826911))) (node (node (lf 10268778631) (lf 3506479) (lf 10268778631) (lf 10268778631)) (node (lf 11208532105) (lf 94568603549726) (lf 11208532105) (lf 11208532105)) (node (lf 15369674949) (lf 1130512368053829652) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 130851279847436) (lf 1892455) (lf 1892455))) (node (node (lf 783713206245908618) (lf 3539291) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105015105872015) (lf 131952938975276) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 747687708499165220) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135037413930598572) (lf 9445561709443177447444) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7822230218758660702340) (lf 86871082516496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 117660629778496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 1071957876786708536) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724936101522781798484) (lf 118758396592166) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 4630618117) (lf 3522827) (lf 972886377069330480) (lf 4630618117)) (node (lf 121506572181645) (lf 7084261378811794538524) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107765) (lf 1062934733606715404) (lf 8389107765) (lf 8389107765)) (node (lf 12987084341976450695256) (lf 8707529810309797806088) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 11476770955) (lf 3211577) (lf 11476770955) (lf 11476770955)) (node (lf 3154468875) (lf 7896071241543333707806) (lf 3154468875) (lf 3154468875)) (node (lf 15638143175) (lf 1130504671606538262) (lf 15638143175) (lf 15638143175)) (node (lf 16040911015) (lf 7969669057857863204878) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750796) (lf 3309929) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 62126769446957) (lf 105564793733166) (lf 62126769446957) (lf 62126769446957)) (node (lf 1089988771796639890) (lf 137999849750566) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129856946257) (lf 127553416003606) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118207768879251) (lf 7822230214356251344912) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505339063) (lf 138552693194836) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549291054346960920) (lf 1098986071620747332) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 135805189939383) (lf 16509747248) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1006706695) (lf 3490073) (lf 8707800052675719594040) (lf 1006706695)) (node (lf 999903581552459918) (lf 7822230220953321111580) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592311) (lf 747682759824424974) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 108860778528776) (lf 843877) (lf 843877))) (node (node (lf 86321394720907) (lf 3195205) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 1294366) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874094915720) (lf 11141341222) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16175145189) (lf 936826793187737614) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 7822284277342989189172) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 1107976778201088038) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926083956785) (lf 7305739397988488773654) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7896026205551489900690) (lf 123154966773776) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953542169) (lf 85221681618958) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 1130537660177088582) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672121417788) (lf 134153572876356) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 8707908152260916215888) (lf 11208417415)) (node (lf 1026919682631049348) (lf 9298113862040845713436) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 96718788228421268288241712) (lf 1130534357884059662) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693637) (lf 7969930263337716285448) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154255887) (lf 3457359) (lf 3154255887) (lf 3154255887)) (node (lf 8707709974640019669132) (lf 9297978762848117375020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862215) (lf 15570526312) (lf 7449862215) (lf 7449862215)) (node (lf 68727060930605) (lf 9445408587055846572052) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626131) (lf 7895891089861657165840) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 105565330604086) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 130852286480432) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731804368) (lf 8781713111068560949270) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10330573011789929414664) (lf 7895981166252251250712) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 499755) (lf 747682759421771784) (lf 499755) (lf 499755)) (node (lf 794717) (lf 1071975468972752984) (lf 794717) (lf 794717)) (node (lf 141304224686273) (lf 135253889826896) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 140753998184566) (lf 1204357)) (node (lf 221195) (lf 116558433779736) (lf 221195) (lf 221195)) (node (lf 2056371) (lf 85221546786828) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 1153059509691744372) (lf 778327) (lf 778327))) (node (node (lf 9731907717) (lf 3244337) (lf 9731907717) (lf 9731907717)) (node (lf 15637733513) (lf 95668115193886) (lf 15637733513) (lf 15637733513)) (node (lf 1468229559387742214) (lf 1130522263658627092) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7047274535) (lf 828739301008605196) (lf 7047274535) (lf 7047274535))) (node (node (lf 9346855575561) (lf 3440993) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664260774) (lf 6715425586424339398702) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132506252353681) (lf 891802896575283236) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503521126143666995246) (lf 9002947938064399990804) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 17044108140563) (lf 8264916043329066860560) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424767508519) (lf 131954281152576) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 1153059505665212472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576181) (lf 134151559610406) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 9463472261) (lf 3375377) (lf 1062963868517138480) (lf 9463472261)) (node (lf 990895282651873420) (lf 6420241642551826022428) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 95509714830349899516968988) (lf 1098963530625744908) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025179345) (lf 6124994647185017716744) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624500363) (lf 3473723) (lf 13624500363) (lf 13624500363)) (node (lf 15772000427) (lf 105563719991326) (lf 15772000427) (lf 15772000427)) (node (lf 15638077637) (lf 1130512368188047382) (lf 15638077637) (lf 15638077637)) (node (lf 9076870068535266164902) (lf 9529851918) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697059465) (lf 3244399) (lf 114908697059465) (lf 114908697059465)) (node (lf 11216124835161333678124) (lf 117659421818926) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 64327403610181) (lf 1130512369261789222) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856913457) (lf 135249997512726) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615582834823) (lf 98965710602256) (lf 100615582834823) (lf 100615582834823)) (node (lf 100617327796375) (lf 138552827412566) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 1153029267149291588) (lf 15101272279) (lf 15101272279)) (node (lf 1112522164304265398) (lf 114361557975096) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543626759) (lf 3440925) (lf 8707908139066776682552) (lf 1543626759)) (node (lf 1315106070263595045) (lf 9297969746852769595420) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 4228309023) (lf 1130504671069667342) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 129751499767816) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743109) (lf 3162439) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238057828838834188) (lf 8855220876281263800364) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15705137290) (lf 12349300792) (lf 15705137290) (lf 15705137290)) (node (lf 7449976939) (lf 7674737325460087685134) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 117659824472116) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 138001057775664) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363565) (lf 8781478923887937257494) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1253401) (lf 138548129792016) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 138001057775643) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 972891879123910736) (lf 1827027) (lf 1827027)) (node (lf 139104664527069) (lf 118760544075846) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1122313) (lf 3211559) (lf 9445831958406169002064) (lf 1122313)) (node (lf 1324114368627269638) (lf 131951865233436) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 11806492703664571351088) (lf 1152999578523361294) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 6778560549) (lf 78074720927756) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154370575) (lf 3424597) (lf 3154370575) (lf 3154370575)) (node (lf 26941189316623) (lf 105564659515436) (lf 26941189316623) (lf 26941189316623)) (node (lf 1504253957957533710) (lf 15973179502) (lf 1504253957957533710) (lf 1504253957957533710)) (node (lf 110016824881924623630630956) (lf 101165002326036) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 99516339658901) (lf 5829873768000938803216) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447573) (lf 117659958689846) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 135250333057072) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852679251) (lf 11006246948) (lf 7852679251) (lf 7852679251))) (node (node (lf 84122774184073) (lf 94568200896536) (lf 84122774184073) (lf 84122774184073)) (node (lf 516123) (lf 936833943771676680) (lf 516123) (lf 516123)) (node (lf 8389369941) (lf 1130538760896692312) (lf 8389369941) (lf 8389369941)) (node (lf 141304157569216) (lf 130856380121176) (lf 141304157569216) (lf 141304157569216))))) (node (node (node (node (lf 80273610948740) (lf 3227913) (lf 7674737338654227218470) (lf 80273610948740)) (node (lf 1269899) (lf 9298239960631389061144) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 1130511268005314572) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 78074452492296) (lf 15101321375) (lf 15101321375))) (node (node (lf 10268844169) (lf 3375413) (lf 10268844169) (lf 10268844169)) (node (lf 15637880969) (lf 98966650126366) (lf 15637880969) (lf 15637880969)) (node (lf 126458200121478) (lf 1130534358286712852) (lf 126458200121478) (lf 126458200121478)) (node (lf 7986798631) (lf 7674737324360576057356) (lf 7986798631) (lf 7986798631))) (node (node (lf 44531361898505) (lf 3539297) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959233624260750) (lf 98967723868206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933395) (lf 1062939682415673380) (lf 5704933395) (lf 5704933395)) (node (lf 1080995317913796782) (lf 90170020102166) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47830836387863) (lf 94567664025616) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633159703) (lf 117661971955796) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 1130517868833275972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980628) (lf 13153894448) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 10000375941) (lf 3522833) (lf 1062977062656868400) (lf 10000375941)) (node (lf 10551960965571011592206) (lf 94568469331996) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980123837) (lf 1153006726154289164) (lf 16980123837) (lf 16980123837)) (node (lf 141302345474257) (lf 7674521149379438624776) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1946263563) (lf 3375425) (lf 1946263563) (lf 1946263563)) (node (lf 1053937981860438154) (lf 117658348077086) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15637979273) (lf 1044920335768289302) (lf 15637979273) (lf 15637979273)) (node (lf 1621357445551800420) (lf 127552879132686) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 114358941237384) (lf 3457393) (lf 114358941237384) (lf 114358941237384)) (node (lf 1466419) (lf 123156980039726) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1130522264866586662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 828744798566744086) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 105562780467216) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 1835104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493337) (lf 972886381565771846) (lf 123709622493337) (lf 123709622493337)) (node (lf 1024123) (lf 135252279214136) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 7969930297422576746566) (lf 4765048839)) (node (lf 11611185285) (lf 9297978754052024352796) (lf 11611185285) (lf 11611185285)) (node (lf 12953575583) (lf 1130512367651176462) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 140746616209416) (lf 1990891) (lf 1990891))) (node (node (lf 702640716170477700) (lf 3342663) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915460010125) (lf 8855247897879028072492) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241689613) (lf 13288824902) (lf 6241689613) (lf 6241689613)) (node (lf 15906726059) (lf 8781587005880947834894) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190542357) (lf 3539325) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864341) (lf 131953475846196) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 138001997414448) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363537) (lf 7674737329858134196246) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 31337759301641) (lf 7895909108658213191704) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 135250333098102) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 1130534362313244752) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 134153707094086) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9739988966106397196292) (lf 3162411) (lf 9003083094431732973676) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 1277980) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231151800) (lf 738675560972320788) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 675616913140924428) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365063) (lf 3424599) (lf 87420906365063) (lf 87420906365063)) (node (lf 25841409253391) (lf 116559775957036) (lf 25841409253391) (lf 25841409253391)) (node (lf 925777) (lf 16509747227) (lf 925777) (lf 925777)) (node (lf 139104396091621) (lf 118757188632596) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136316053) (lf 7822122127965194256400) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 1490998) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 891813891691561016) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880275) (lf 129753378816036) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 95667712540696) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558540946620442) (lf 1071941932593037320) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 1099005862830047336) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 129757942218856) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 2483101701) (lf 3358987) (lf 936849882931986480) (lf 2483101701)) (node (lf 10478164998020038606868) (lf 138548666662936) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 1130517865075179532) (lf 4362575901) (lf 4362575901)) (node (lf 70925010329689) (lf 6124985639985762959368) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 1138699) (lf 3506485) (lf 1138699) (lf 1138699)) (node (lf 1044936279761125512) (lf 7896026205547059920926) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13356277897) (lf 16845553686) (lf 13356277897) (lf 13356277897)) (node (lf 15638257863) (lf 82472901722126) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398541) (lf 3178857) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622097) (lf 9297978763947629002798) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295916691) (lf 1107975678689460260) (lf 14295916691) (lf 14295916691)) (node (lf 131407344877742) (lf 107762206408726) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832446984211) (lf 8855220860888101011472) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107957911) (lf 9298239993616737894484) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348761) (lf 1130531062973005892) (lf 53332287348761) (lf 53332287348761)) (node (lf 1135041811574325428) (lf 15570108464) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 7969885253729721565240) (lf 13221666949)) (node (lf 122606218043535) (lf 95667980976156) (lf 122606218043535) (lf 122606218043535)) (node (lf 12684992669) (lf 1130485979371716622) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942040) (lf 91268592222216) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1946263557) (lf 3506497) (lf 1946263557) (lf 1946263557)) (node (lf 33538393350181) (lf 131951999451166) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638143113) (lf 1098963531296833558) (lf 15638143113) (lf 15638143113)) (node (lf 16175145191) (lf 135249460641806) (lf 16175145191) (lf 16175145191))) (node (node (lf 82814444134824463330082835) (lf 3309941) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11289920813158069854226) (lf 1425454) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 134704470319301) (lf 1071947981182058534) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129722499121) (lf 1062931982679670806) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118209782210711) (lf 116557896908816) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 138554572243056) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 1130533262130511942) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 118760409858116) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 8781713137456840015942) (lf 13355786375)) (node (lf 15369281669) (lf 105563585773596) (lf 15369281669) (lf 15369281669)) (node (lf 864796144030826654) (lf 1130522263255973902) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852597349) (lf 972852292208689160) (lf 7852597349) (lf 7852597349))) (node (node (lf 774704907479523460) (lf 3490125) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 846771849111306380) (lf 7084369473998944649260) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1495254456089575436) (lf 13959651408) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 9224444023324234301610) (lf 9445804900524521013262) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840614172431630340) (lf 6420151563962208682000) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 7896071254737473241142) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 138003205521456) (lf 1761367) (lf 1761367)) (node (lf 141303419314385) (lf 9076734915458884042774) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 48929945329673) (lf 85772107743256) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526425) (lf 1130484879457419272) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 1130538760359821392) (lf 1663131) (lf 1663131)) (node (lf 70926889525313) (lf 127557308317776) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1188963496839159812) (lf 3506477) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 100617059360903) (lf 7895981169550786134046) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441906360) (lf 828747553519894548) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547845) (lf 114358605185036) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 3359067) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122169870) (lf 117659287601196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583965201) (lf 17180917787) (lf 7583965201) (lf 7583965201)) (node (lf 1135039063399416036) (lf 135249863294996) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 117110136283269) (lf 85771570872336) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 9298113881832055013440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 972878684984377400) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 11140464678) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667668) (lf 98966247473176) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548443) (lf 698136016963354636) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 1153059508886437992) (lf 16980353237) (lf 16980353237)) (node (lf 3227907) (lf 130857722298476) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3416479) (lf 140753461313646) (lf 1161938600137375748)) (node (lf 237595) (lf 105563317338136) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 16845471756) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1108016360619688046) (lf 6510338135) (lf 6510338135))) (node (node (lf 1122439) (lf 3522863) (lf 1122439) (lf 1122439)) (node (lf 15637733541) (lf 6641611579735509680158) (lf 15637733541) (lf 15637733541)) (node (lf 14295801989) (lf 936833944576983060) (lf 14295801989) (lf 14295801989)) (node (lf 7449944167) (lf 134149814779916) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206245908614) (lf 3318163) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403384938639) (lf 138550008840236) (lf 131403384938639) (lf 131403384938639)) (node (lf 16175079633) (lf 90170355744804) (lf 16175079633) (lf 16175079633)) (node (lf 1135039063399366828) (lf 9002893894868871446548) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 7822230220957683957892) (lf 86871082516496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 8855446067257749012544) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1130534360702631992) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724936101522781798452) (lf 127554489745446) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 2483200005) (lf 3195149) (lf 1107994367903711280) (lf 2483200005)) (node (lf 846763051944411276) (lf 7895918118056491204636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 1130533258238197772) (lf 4094009373) (lf 4094009373)) (node (lf 12987084341976450695248) (lf 9076464691784659927048) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 13624254603) (lf 3277113) (lf 13624254603) (lf 13624254603)) (node (lf 10994736874783114616842) (lf 8855301933377975222302) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14564253833) (lf 882790749182656534) (lf 14564253833) (lf 14564253833)) (node (lf 16577781959) (lf 9076473702282449567758) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035389090457605750792) (lf 3342697) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 62125695672337) (lf 8855392014166615818286) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 882796796832153638) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 129752439291926) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 87421443301511) (lf 8855247882485865283600) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107859607) (lf 131955757547606) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 1130537660042870852) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805928259798) (lf 17180917808) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1543577607) (lf 3522841) (lf 8781587028970692018232) (lf 1543577607)) (node (lf 8191210140077751713934) (lf 7896017197248293535772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 1130494775464869902) (lf 4362592303) (lf 4362592303)) (node (lf 942187) (lf 114358336749576) (lf 942187) (lf 942187))) (node (node (lf 95117487743115) (lf 3227973) (lf 95117487743115) (lf 95117487743115)) (node (lf 90671650296583557193433100) (lf 138549069316126) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044953874766020744) (lf 16845684774) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1908965) (lf 972855590743572494) (lf 1908965) (lf 1908965))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 105565196386356) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 1130538757541249062) (lf 134704738771141) (lf 134704738771141)) (node (lf 111225898279995991998988336) (lf 7674674279463350894614) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7896026202252887867526) (lf 131951059927056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1405154423445291032) (lf 137998641618964) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810635) (lf 1107994370387132486) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 135253084520516) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355901063) (lf 3309861) (lf 8781695128555888640080) (lf 13355901063)) (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 11806492703664705601592) (lf 1098963530759962638) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693605) (lf 9445705818034183798792) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603750411) (lf 3539279) (lf 25840603750411) (lf 25840603750411)) (node (lf 1062952877763625100) (lf 100067101294636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375923727) (lf 16846225512) (lf 6375923727) (lf 6375923727)) (node (lf 7584194605) (lf 90169885884436) (lf 7584194605) (lf 7584194605))) (node (node (lf 117108525670547) (lf 8855121781696298680336) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322573477) (lf 116560447045686) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 138004682096688) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153054011597586640) (lf 9445804904922567524374) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10330573028832560988180) (lf 8855211858086892765208) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499739) (lf 828747552714588168) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 1130534362850115672) (lf 8389402717) (lf 8389402717)) (node (lf 141304224555201) (lf 140751448047696) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 8781713118765142343716) (lf 1138823)) (node (lf 1286299) (lf 8855401009271242670104) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 828747552983023628) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 1153056754939986038) (lf 6376054815) (lf 6376054815))) (node (node (lf 10268778629) (lf 3309873) (lf 10268778629) (lf 10268778629)) (node (lf 12416491657) (lf 9297942726354516951070) (lf 12416491657) (lf 12416491657)) (node (lf 15503909063) (lf 1044920335634071572) (lf 15503909063) (lf 15503909063)) (node (lf 7449927751) (lf 891789696731316236) (lf 7449927751) (lf 7449927751))) (node (node (lf 26939175854093) (lf 3473761) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071952929991475342) (lf 7822230230848925761582) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131956429430928) (lf 1130512369127571492) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507192090799) (lf 9445705824631253565460) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 30238247673875) (lf 8855211853688846254096) (lf 30238247673875) (lf 30238247673875)) (node (lf 65424767508503) (lf 138551351017536) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 891820488761327684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461525) (lf 135251071254566) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10000343173) (lf 3408145) (lf 1071971067906097200) (lf 10000343173)) (node (lf 8117414155484147122316) (lf 6641602571436743295004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 1130537656284774412) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490649) (lf 675614714117668872) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 7453250302387237781643) (lf 3506491) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 116558836432926) (lf 11745452171) (lf 11745452171)) (node (lf 14027366537) (lf 936833944711200790) (lf 14027366537) (lf 14027366537)) (node (lf 1908841) (lf 108861181181966) (lf 1908841) (lf 1908841))) (node (node (lf 79724123619464) (lf 3285391) (lf 79724123619464) (lf 79724123619464)) (node (lf 11216124826914795126800) (lf 117659421818926) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 936839992360697894) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084202577) (lf 140747555733526) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 118207768879239) (lf 100065222246416) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968320663) (lf 1753174) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509721) (lf 1153059506470518852) (lf 123709622509721) (lf 123709622509721)) (node (lf 135805122822326) (lf 118759604551736) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2617368583) (lf 3473693) (lf 8781695115361749106744) (lf 2617368583)) (node (lf 1315106069726666756) (lf 98966515908636) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 4228243487) (lf 882790748645785614) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 130851011411976) (lf 1990885) (lf 1990885))) (node (node (lf 95118293082253) (lf 3211591) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 95669054717996) (lf 95119232770189) (lf 95119232770189)) (node (lf 7315529797) (lf 16845832248) (lf 7315529797) (lf 7315529797)) (node (lf 13355992209000642732074) (lf 7969885230639977381902) (lf 13355992209000642732074) (lf 13355992209000642732074))) (node (node (lf 15944596496403) (lf 3441021) (lf 15944596496403) (lf 15944596496403)) (node (lf 29140480991253) (lf 117659824472116) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 107762541953072) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 9002839852772854530070) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13745439023113) (lf 1179664) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 107762542403652) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 1130522267685158992) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131228) (lf 127556637229126) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13745036271623) (lf 3227943) (lf 8781713147352444665944) (lf 13745036271623)) (node (lf 1324114369164140550) (lf 9298239962830412316700) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 141300197744825) (lf 698140415546802196) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 7305550241306580729868) (lf 15906709733) (lf 15906709733))) (node (node (lf 81604190059559036492267526) (lf 3490133) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026184060967) (lf 9298023798844391161900) (lf 61026184060967) (lf 61026184060967)) (node (lf 1504262754990161934) (lf 15972917358) (lf 1504262754990161934) (lf 1504262754990161934)) (node (lf 139104396091627) (lf 107762072190996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525703317) (lf 6346382602065745772560) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702859493557) (lf 131953610063926) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 138005219033136) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 107763145932836) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462613) (lf 6641611576436974796824) (lf 101715094462613) (lf 101715094462613)) (node (lf 1007679) (lf 1130522262853320712) (lf 1007679) (lf 1007679)) (node (lf 6241820701) (lf 1130533264412213352) (lf 6241820701) (lf 6241820701)) (node (lf 141304157438144) (lf 134154915053656) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1089541) (lf 3260681) (lf 7969885243834116915238) (lf 1089541)) (node (lf 1286173) (lf 131951596797976) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 891797947766325260) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 6789041405042750504968) (lf 14967038111) (lf 14967038111))) (node (node (lf 10268844169) (lf 3391797) (lf 10268844169) (lf 10268844169)) (node (lf 101166211170440) (lf 9297969747952281223198) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027382981) (lf 1130538756333289492) (lf 14027382981) (lf 14027382981)) (node (lf 6912794663) (lf 7969930265536739541004) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398543) (lf 3162467) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416622125) (lf 7822239238048180518958) (lf 35737416622125) (lf 35737416622125)) (node (lf 12470512451469814947858) (lf 1130533259848810532) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1080995317913796782) (lf 91269531746326) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47832447000599) (lf 6715398548333900709904) (lf 47832447000599) (lf 47832447000599)) (node (lf 93694038668630720082395158) (lf 9298122900026426048596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 972885282054144068) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980596) (lf 13288128560) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074117765) (lf 3358995) (lf 1071984262045827120) (lf 11074117765)) (node (lf 10551960982613777399830) (lf 9297933718055750565916) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 698139315632504846) (lf 12685058221) (lf 12685058221)) (node (lf 141302345441489) (lf 7969669054559328321544) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 24740957921293) (lf 3408193) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 9298122870339612098590) (lf 1417261) (lf 1417261)) (node (lf 15638143185) (lf 1130533258909286422) (lf 15638143185) (lf 15638143185)) (node (lf 197919140266084) (lf 129751902421006) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 114358941221000) (lf 3482023) (lf 114358941221000) (lf 114358941221000)) (node (lf 3691421747) (lf 131953073193006) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 1044926383417786406) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129722695729) (lf 936831191234248726) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118209782145171) (lf 105562780467216) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 138553498501216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368537) (lf 1130522267014070342) (lf 14564368537) (lf 14564368537)) (node (lf 1007731) (lf 140749837434936) (lf 1007731) (lf 1007731)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 9076734941847163109446) (lf 9597689991)) (node (lf 15369347237) (lf 100066027552796) (lf 15369347237) (lf 15369347237)) (node (lf 12819292335) (lf 936833944174329870) (lf 12819292335) (lf 12819292335)) (node (lf 133056612319460) (lf 7305658325498614562824) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 774698310208405636) (lf 3375437) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884133) (lf 98967589650476) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315431437) (lf 16845946950) (lf 7315431437) (lf 7315431437)) (node (lf 16040943819) (lf 9076734911060837531662) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801155093) (lf 3383707) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 138550545711156) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 114359611818032) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347177) (lf 9002902903167637831702) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 48929945346057) (lf 8855139800492854706200) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 698134917183275016) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 1098992668690514000) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 135253218738246) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1188959098322862084) (lf 3375405) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282290311) (lf 138548935098396) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620231151800) (lf 747682760227078164) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 7674521151578461880332) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387271) (lf 3178841) (lf 96216999387271) (lf 96216999387271)) (node (lf 34637770711055) (lf 9298113870836938735660) (lf 34637770711055) (lf 34637770711055)) (node (lf 663569) (lf 16510050422) (lf 663569) (lf 663569)) (node (lf 132507057823917) (lf 129752305074196) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626117) (lf 8855139796094808195088) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 138550679928886) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881943) (lf 1130512370469748792) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880243) (lf 134151425392676) (lf 16577880243) (lf 16577880243))) (node (node (lf 119309428007061) (lf 9297942723055982067736) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564861) (lf 1098963530357309448) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 1130537662458789992) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 130857453863016) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 4630585349) (lf 3391755) (lf 972878680487821360) (lf 4630585349)) (node (lf 10478164998020038606860) (lf 6346391615862070296604) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 972862741059141644) (lf 8389140541) (lf 8389140541)) (node (lf 70925010280529) (lf 6789068426640514777096) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 1006739467) (lf 3359031) (lf 1006739467) (lf 1006739467)) (node (lf 127555698213000) (lf 8855256897381701435422) (lf 127555698213000) (lf 127555698213000)) (node (lf 14564335815) (lf 738675561106538518) (lf 14564335815) (lf 14564335815)) (node (lf 15638257831) (lf 675618012652552206) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398537) (lf 3211625) (lf 44533509398537) (lf 44533509398537)) (node (lf 62126769446959) (lf 100067235512366) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309215443) (lf 1153011674963247140) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 108861718052886) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 95667175669776) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669491) (lf 131955623329876) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287332377) (lf 1130533261996294212) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023543) (lf 15838576688) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221798021) (lf 3375385) (lf 9076689898154307928120) (lf 13221798021)) (node (lf 855771350710796430) (lf 9297942725255005323292) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091053) (lf 10403037198) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942032) (lf 9127198728) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3020005381) (lf 3522881) (lf 3020005381) (lf 3020005381)) (node (lf 26941055082509) (lf 9298239963929923944478) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874766020804) (lf 1130538756467507222) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16175145191) (lf 140747018862606) (lf 16175145191) (lf 16175145191))) (node (node (lf 10134659219) (lf 3162487) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 138550143057966) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 1130534359494672422) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926084153425) (lf 1071939182068629526) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 118209782145159) (lf 117657408552976) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 2064508) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 1071965573368102982) (lf 778323) (lf 778323)) (node (lf 2056427) (lf 127556503011396) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 9076897071433748742214) (lf 10134610055)) (node (lf 99517413499013) (lf 105563585773596) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 1044920335231418382) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 7674674271766769500168) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3539277) (lf 1171471) (lf 1171471)) (node (lf 1062952877763674276) (lf 7822239236948668891180) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449747527) (lf 16846028880) (lf 7449747527) (lf 7449747527)) (node (lf 1941613) (lf 82473304375316) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 6641512492847125954576) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973740197) (lf 8855301946572114755638) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587207) (lf 127553751547952) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153054011731837160) (lf 9445669796933746163734) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 48932092846101) (lf 6420178589958019465240) (lf 48932092846101) (lf 48932092846101)) (node (lf 864792845495992472) (lf 10402988040) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9224371956932425629850) (lf 1153035864219058256) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70926889394241) (lf 129756331606096) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 84122371432583) (lf 3522861) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005875364007) (lf 8855211861385427648542) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 882790749048438804) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 118756651761676) (lf 16443547813) (lf 16443547813))) (node (node (lf 6420178585566483398790) (lf 3391835) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 9298122878036193493036) (lf 96218744414351) (lf 96218744414351)) (node (lf 7584096337) (lf 17181139072) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368016167084) (lf 140747421515796) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6641530511650192507012) (lf 6346391609265000529936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 116561118134336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 1130522266074546232) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415253) (lf 107763280150566) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7969822186296669536392) (lf 98966247473176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2056381) (lf 698139315498287116) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 1130534364192292972) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 134156257230956) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p40885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb14127502f827e0612816c0a301ad1ebe3dd87ee8f571eac32987aea05740b481787212055432e10890cb0bbd46ee0b391baa3871aa414051c188a6447a321c5f70911190632185c30c8122864a188a0a37f193c29184890bfe059c2aa51bd8cfa12242ff854f08d946ee2ff846ca3730b7c17382ab01a908b6107822ca36f185431d51b5814603528d9c215041e03528d8c51b0ef524ee4a3893aa35f028c08051ad86c205fa8d5c2ab002946a61c6826ea34f114c23951a580aa12328d1c33f082946861fe840f05b9467e3528656a33b09bc8cdc71b1021466614782dca32f01dc431c863232b251c4095193924222364a0888ca3231ad4136918f8e362472444c9451111463603b918b919a251440851898022004c080518785520c2a476c94311d9461632b87bd0eea177a8c1c5b30fe5252e2238464900f252c4039181921618924b2c94511992586185871692b725944b0819f12b545fe1398716a2fb1ef43b885dea2f70d44330802704a145e632f86b6a2ef45dc08e810f1d6145de73681171cf945d63c987d2a2e704fc0c044db8bca136a06ec1ab0c2e091a06cc0d9001603728b8c501024942c622c90b0a2c7458c312516f841211340c98236a2db082422780ed0471455e2239156a2d71e3c3c58656a2d310a437587c4a2cf107c2f3860722cb189c8b1c46922c3244448988bc8487084412150a78be21b8c85347d58ae6202442c447d97122ecc3ee8bb683131eec3e987d50ede19dc32b4183830600340c4447b88fa0fdc23d47fb90261fe600387fb0ff144f636b84cca23b029c06b486980ce21a2421c943108521a62c4911a8f9b1cb434386b8800b012c08c80051f2d041e330824e800b04640238f19000a04640858049008a010c7568f7d1f420c1c08340058232046c0028f98820f444c3558107037a1252002c11900de012402580431efa1aac250849f092a3e747cd855d092e1a1c7ca8869227a00147b685270a5a3bac7d1813f00760de40c287cd036244728afc54b0b7544f6000913ca2bb0d1c20a515b867e0eca8acc03d0309455e20f8468a2ab004c0e15153928a247289dc13f038d229e49788a68f9b1aac08c806f008a010c6658ead19920c1c25084951f423e7424f855d0b0e16047cd84d7000a21a47cf8eeb1eda04fc01d867b002a44ec05585270a5a177c7d187cd06f21e728a8c03f0029453e29385a0a29b19e4244493d85520b7241dc9471075200e401893ca297319463085dea293451c48f48f9920e2322002c52f000a000447c5147928e218a3d6c76f0f5945161a683dea287050420a5141827e44fe01d8379030921a6343865f00021adc05d8927049e20164028868815f0854057513b8002197c343913aa27b197c89dc6b7227343d424148f98b4223e44a380b91076056a47dc92f11f54406055810090ab440442a51378d461aac1865135a1e63122899c2550029203e42f8627101e2452891d12310a944c6405885aa25f2424313512d80260702895c6d10e2544a60a281c0a24f04fc0e0508b8bf6422a892c43d0455448e4ab8908a24305e40b3801482e7058c0b98014a23f0aa4188511d9f2e444c7be422b8bfe08aa88dc6a7092944668818626a22f0f7486e51158d561252889c6ab05014446219847890532504414510f886a11e2886c3dd143543fe10790fe91c3255c470483d925e20f2885c76f0f2944262fc843b220f1eec3ea5105928e2312479c95711e52396419890a9017202c4724879929a21e2881d0a3121544064ab89489013202447a50f1841e43c287fc433045943f6464890710cd43ee21890d4a1f322644a1884ca1e3180487850f78552433287ac8c5128e247a879c211042a0402878c441045943be36886fea1db22644a1894ea1d70aa418650e98c961ea2873c6530caa1c4a872c64b0c9a1c4a871c85112a5438605886df21a9437e35087a8926b202c49a50dd886211ca86dc3dd08e543661ec9092a1af0eec2048314a1ab0aa417150d390d6251446150b58f6a42d2868c05f020142e622290b8a19f42fc2334875901620c4092484b916e20ce4a6884a901b42fc23247f7917a04944068832854f1fdc43a82a6a19b094c21b82dc848b03f412250cb828e090a44bc94d112d432621485f52111429628985728e9342943a450c7867e431615484370829430e10385f5043943060a681e6a17f428c45b50bd887205b423650bb845a08a421c8184a1730cdc1cc50b787aa080285ac5f50f8542ce0ba8202a16308440d48242a15f218438dc94510d51c6638c86510e350416082800f020d22fe40788be910f203c44349178fee245c3244883926e220a498c4530fd9220617e893112ae2202856c13f002942ae1088244a15314642aa50a78e8e1f14852c933214725344a550a180ae040284fc209065211242348239213b22d484dc95710a92176489885ca13302c4171509787f20eca84ac3d7212710bc23950918552423e21b82dea11b0fac165508b887a08b2428c80d10a1422610380b7043e421e092884b129a20ba842c0c101722642841c4f921031824313507f8caa1934220860108da08ac3eb816d0f3508ae107816f045511b6107822a88d711b41f0846aa0fb081c2f4841d043941ee104860b089208da315c09b040518a631585bd0c5141e61e1844508d541de36e840f0bbd) (ReplayFast.packedGroup 6 0x42aa83bc699225520f62fd8228800f20f400348c98cee23224abc68d23e9253610791da928f1ed485349458fbe459a4a1c20f217524de2139088925f1a3494f49298cb649aa48dc68d2505244e02a925c922310a48ef4907801a46fa482c7bf20ed240e3df907e9203011493f48ff8092488a47ec055248d23de02a88f691df05048d648e98f6a45a246ec7bb22e9136e27984da843b081c10e4233841208ca11cc20904711f1e3da87c6843f081c10f4221840e088210cc2070431086e103821a91830efc85c4237841208da11ac2090469091622d82448f871ed43e147c58f6a1f1240ec8c11039208e460882290bf230442f48539182214a423c8c1108d20d646088349043244c41048db9226244246cc91311dd22ce48988dc908b244c42248919166224240dc8b310352006483880091a7241c46947ff926e1ffa458c93711b520c649b88309133250c44c4839929a20e2412c94d1049207e4a6881e915f253446c489392ae224a09ec957027902864ab80a0913f255c44f442d925e10b219ec9470679209e4a388268a2f251428b47f5928a1fd2367c9290d9d192648d86488b8324142e048ad92021702455c9030b81224e47e85c0907323fc2e0451791d2145a216c8b108590fd645783f4906f22b41fa482591560fd219ec893067904f641b813c903b20e409e40a1903a0282411c8250141208641180a08fff208405040078ffe001a3fec7fd000d1fd63fa800690032004003520b8f9219dc9055259841e4962958c5fb236d47be2d391eea44f015491351b18f7a46c28e2c6672389037610880dca2db18448b650dd88a64372845c20f2115052e109814a8ef71ef43bd4227841e089a114c20f045108be107822e8dbb1efc36e47d38f761f4a3e8c7bb0fa11f3e3dd87ce8483084412042478422091a11fc211047d1f5e3dd87d6a16b10ac85a511380d2444a957c40908060eca956c5190b154aae0d08014a5531c7c38942e781e20052170c2e107f60b9a953c2db08294a960149296a2a71b4437e486b8d1621ac8a991d6a18f115c86348cd869a0612435c86b119a09bc24683870aba071a951c39b08294a8635087a6a53f0bbc3969190a53b00a48bc90f5252d23d62e088f50ae54a6e32f91d6a533242c475c94d11d54a5e32f9200a52b212c23147ad8d520ea43d6511580ce4452949d17d0bbe051c292529180d24452947c1430bbd47462a691d0a51b197435b528b821a01da944c065075e470a918c67724614a1e00d81dd00f14a162b2848ca5071d0435c52818b8223d647a8943120149fe3469222a4fb029c2ef527b80c6125293cc65f0d0e49de39686b4a4eb046403b52738cba475a8d4c76f0cfa46a2938c6d30bbd49be368926d8f921bf2493c9271035471e8e3881aa4d71cdc35a4585a33601ca2bfc5850afd206640c832f120e223a29dc53b0bbd24ae4a3892a928319a4299878890572514415492d928224b2934c889065d499e08482e9065d499600981089153255c45483f4a4c710dc1c152618ede1e9a92ec56524b9497e33786d10e961c0292ec69724b623de1c592268ab723344a288f70b41155e2ab85c50ab5493e02a924ea4b7485c24652598bfe08a2444c88910d5495e1fd830aa4ab0e2c137525387560712928c3750a961e6a1b6c36d06c21052927c693242e01f2926c3750305492e2ae87aaa4930ba40815247872a47fc9139217a42e234a2bfc57f0bbd23164a388c50b2549160d88200a487012c34952418ee6105291fc7c90fd948f63a591ce9233251c48c8648a3071c2c5dd48c98f92460c3ca4785803e14b42c987851007200c464493f928a24fa8d4c54f06ea1e6a03ec695235101ee3688700800301ec000807ca477007c241523983de44ea91bc74b0d321c5a91ac74b225548ce0588136a413482437e52318ede1f243ca522f9066215a916c2b1082946568ca88c4a457007c2c952298d2a0e5413752278d2e09ba40fc81f014148962308330a33b07541c5919d00f5488e176826ca4430ba4084521f806a45ca349c6930ac6123290ec9250d6d21ce4938872a437039413652198a92060290bc90710e1485632d86b6a4271a843d892118caa1c722bbc5770aea177a907c96512394836177826ca4171bfc904c6550f29164e334852d090516462c885cd0b25481e2d592058a32163a901c76f0cfa195a900c52f09050e161ca8384924f22cc49386b2a3ff1a4c2b7848ca3fb475c02591fb924a47e603c83b9920e20621dbc3b708020ee28fbc02d025240b28fac38d04de463c35c51f3801a00240e051f18012070a1c2c68d00a209ba1c0c38507f20e028f7c5f723db184c31d51eb82de17fc2aa51e9883e106420d8ad88393072477681dd1f5d07260ed81e11de907160e480110389479e8058f7b06ae3bfa8f2ce1b1ca20d5c71d51e38892182c8b151e1827e05fa3cec78314c51e662fb85b30c751c1e3ce864f0f311c0e383864d0e05477e3da85f1017645a437582cb23bb254443dc93710f5476e114813f217547663f6864090ff230443f51d78d161ada8eac68104c9474e1d783ab0531474629f85dea39f1b4438a51cd8ede1e5a8e5c3a5073e10528e4c45908b60a02823c4570761411609f81c29dab13f476a5043a086411c39090449dab03943858ed4a38f22cc49350158d161a3480a51c58046)) (q (ReplayFast.packedGroup 6 0x4f8637a911d27c150de220822aa86b02541ed8202a867184c31f48ed91da14d2a18c6f70de2195aa17c6770df94bb622892eca85b10943c187c2a857094c1a0837aa82310fca08542980ce0802a12c0cd2849509e129837aa84b031c00a542384a60a5aa10c33f06fd507e13b83b0a83b42fc3e2541b8bf21f4aa0cc5fb211611b401a80c902be0052876c42521da1f0aa08c5f92821505e2fd846ca81b10f4a0654158a3a052aa09c0f7061523c642988f0a8231f8c9f6540f8fc61434320540d8bf64ec2a05c3dd01060802a04c42b0bea1b7c3e2540784a6500ca02c7c905bd500e129837ca80310c49e653ff8a3216329fec0cf21e14fee3be837ea7f3033c11353f78c2616bc31e53f580c200529f9c08305414eae32793aaa7e3140c4a353ef80ae04229f6c6f9220d4fae4a988db0c414fa61ba8706a7cf44c427753e58c2a42c29f1c43527994f0e22d93c2a7c345f43cd53df87ba43729eec153043943b6876835ca7b70f5c23d53d987064f5e20482dea7ab11cc20182dea7a71bac9d988e8a7a305ec23653cf8dd629ba9e6c45308f114e629c85dea79717ec95953c98b9a15429e3c33711514ef630993bca78b10842f580c102b208829e1c0f920fd4f062fb863ca77f0f7423d53bd8b4e18f29ddc0f90621221e44388e6a77322c442753b79166254a9dac4cd0bbd4ece4a888b109b94ec6067822c908320cc42053af87a211ca9d6c6770f2e4eae32a86fca75311441e59092a74f0f4423d53a58a961c1a9d1c6eb17714e86138830aa73f17ec87f51718bf608b2799c45107a611da72bc0bb01c20c6411c91711c6720c442d4e2d9e6638cc02a80531c5938ce7998e5700a238ca799c0470092012c799518b80921a5c03c918b09194bf6336931c906f07b48224393808a044c039439183b64c6c4318000857b04fc0f8803525f9089601a8187041e08942ef419d902620448a3871b12ca093c913848d057a0ae41c98391033a20dc3ff87f8a15b017c856539d823e00029cdc13f22a14e6634b826ca72f4c7408c9196a72b0ee4000539382820d2a9c8c06125e54e3e2a5913ea4cb017c93281caa71b007408c919726c14e2e30b8242a7134bcc18381bd02114e1e0f0800580f2001400048838d1a01248df826f066e112c17e8883106d4e16346866126414e0e00d9287232a4a5a9c0c037026d4af629992bca4b715741c3925aa6ff441400f865f090617ac277937d901622aa9bdc68d0d6d4de6346917890ef19543cd42f7886611ca17ac661003a1a3402288131022451c38d810704a224048df826f066e108417a82f7115221dc1655377803648029bac35104954dce2bd8494a6e321c41dc8076a6df19ac1ab807326db218c12848cd8cda23329b5c61721554da609a80d8a6cf10549b2c77306950f2623083c8a6c7161c24a53618cc24c729afc681007e12229aec45121b14d6e9858000a6b301dc985c3b926154d5e41288b708cd4d56345801d26a719849a05351856a10529a7c6d905694d3600f8078a6971c7c35c5349828614929a3c6550c9a1e6a9a2c6610d0e1cb4987931ca5170064022928aa68704fc1b88184a683249c03b521d8772487299fc3b9124a1f3299ec1e100014cee32f9334a67319b490053378cda093c15b902ca66b120c2f585132667137445888aaa41b1a4490653318d2223fa997c353265d4c9e3488019021a4c9a997c66b04a14cb602f9248a65714bc87e53298d22012408a932785f24c9603b9323a33609b2990c7430d6915de2a18576a63f015c09480a324914c7601182bf049d4c6e014835104a149560289254a63323b4456530d80564c341285193865e464c35c53178b86163a854c17521514c560d2814aa627114c84a5311a446463c8bc530fa28e247c35a530da28e247c8eb530b924a1ae2984c5f7260f154c982c5cd0c754c0e015866d24020d44980c8cb100a094287ec66d049e43f424152ff886211cc20182e28ab74a142b2855aa5fb152c0c252fb8056198435a891f228e093c97cc2b723ed2336015848304a2149c46651df8d1a477a97bc049250d4b0e38d9249244e004c96152498d2e015438d924904d94bd64df89c30b3226e2979c30725e31a9414052ef827e0b9c82245458a461ddc0a5453b8a8a14ea942c05325094bb61e98472a5d70b4c36a92d8a5d3114423a52e78c4a20e44855159827e4562972c34723614b8e1588656a5c343d435c52df8a9e122296ec7430d714b6e32886fca5b3029415a52d788aa11e296ac55103094b4e27f89c68b471a4c2b185a2a5a317e43e752cf87f608b2358c65d0d614b361ba8550a5971a8c24a52c98bee154a8efd1db0e86477a35dd1db0e861c6c35d52c7923a475a962c6d124054b0e1c381c6a58305a40a552bf8ede4a8295ec6690905496e92d826ea577065c24652b98cbe24ba95bc3f707754ad62e7863ea56710cc236529f88aa08fa907d20f0d71168e46888fb0b454a0e1a0814aa4ff1a6c930526b868a052a92ec5cf0c751aee48e86b98d76191435c52478c2a0902687cd0d1a1e177a86bc45721ad485e20483baa3eb200443851dfa31e46b289ec0a7227944e68d6865f005244e28edc04f24fd46fe346826ca35b197c35a5175a42e489a8b4c88904d1459e32e86baa177031400a50b9a1ce4a82853c7e908f5422622c907f8c2a) (q (ReplayFast.packedGroup 6 0x134ca788dd1007e1cdc7b8936110c22194433888d07720cbc17494fb0262315c022896f07255386024868d29ed4c76a73801729c2199c98e95072a1d25be00b820f12de134ca7880b5007a1fd40a78c86aa1f134ca78849b1b614c76a708667263a219c1dc890529ce005c10a821109424e5c945804b0092314ca718d2aaa1b135c6c7550588c22baaa70c90502320b0ca73801707fa103c17182130b96176410a950529c2454401d867504b20a44a8684d729e235c46938c7f03b6012403988110e3601f46d4876f0f3612dc2a9550d8b960ff43eb84d729e235c46d28c7f0ea60d5456a86e315b1541614394e0aa07085410894e3860e0422a70d4e109ae12b468554e189a63dc2482c40f080a241418882e929ce085410894e12a0a005ca7187272a062f5c0198031182630946048665065e093ca84d1471115540e39382c3065e222c8a384d7238a540c01f803317c5540e5f480311a15538e6148bf500665422a70c40f080a241418682e929ce005ca718c252a06199c1278865111a538419787370e4e1cf46f88c291ba612846df950780964e5aa70c40f080a538418854e3881e1014482830d0622539c10a821129c654160858100a9c700ec17480172a0a538ca83550b874e47caa71c727042a084c8a88077102a223419782c318261994a7182871845541e1748c2905860a1c6f887372325541610a821322a254140008813102a441444695071852542626b8da0aa0f012c393832f0586304c5ff8c170cca4ddc60f849f29e15416023804b042a084c8a88211039a541c0e181c12a0a0e9c64181db1ae954160239507050654142bd81db03c2322aa83cc0109ae329aa82cc0f09ae35c2a81c017184a302468c81190e4e0cbc44783b909ae342c01e8c75000a54061098211039a076c0e78d09193e34561d381c0920b34544828cc0a9d7182ca4e54dfa38e01da482c9051a2a33b46128727238a219444694e5042a08440848c3e920b537c1fe840f05c6539c68a8ced184a172c2e985dd0bb2241400b8c0917ae199c12788610e3653ac60594ff80924832a75c6cd0e4e30243338017049e451c48f886107fa102ca758c230d3e0a2c60794ff29e2540448b87690cae19c43628c2d06fa0d4c56a55018d1e128460b54ff981e30241fe840b007a2ffc1bd835115b553ae34386b4a9bf300ca7380331a2a33b43938c25042a0844a6f91c510ca223426b94f129ca53ac62754e585e6043c19754df8066135c6854d1599da539c393803b006208541099151002e345416184d717d231fc08c94df1a4e0bbc3488049065e2226444826ca9bf0854109915105060a1c6b88d9b03b61a1c49491c700093456393803b00620854109915118262f5c5ff86651a2a302c1438c230d0e537a68ac21504220bbc348804904da21b48829377183e04245fe84e909c6305c24f8c1a984b3454a728c249a2b0afc1618d14a9fb53f417982ed1a7953f62ee85d30b96176462282ef229553ee10a8211021153e636484c2a9ef0854108810921e60ba40859324a9eb1074a79c44908cd53c6a7884d3099e304aa78cc1b09ae364aa77c49d09360a6aa76c099053553ae09680fea43b012c345865f243a01daa74d30f020d539e1098215002953961608c08a9c70854109868729be0052a70c10b21e5537e00b803100762f5c5ff86b5124a0ee4a6e81db0506303aa6ec215042200041c9810b02022ff2a6dc195046923762fe843b11b95366060821ea9af09c41ea829ea9ab13cc2f280c1043e4ee4a5e54d38cf219dc2a854d18fbe179c86787c4a99f1efc36b85dea99b17fc05580a30bbe0ffc11654cb8bd24f72a64d0f1006a51a2a63c1b503760052a62c5190b52154aa61c279053553061bc9480a97f0abc18854bd8bca1372a5dc6f50dde195aa5cc78d0f22195aa5bc4590c2e06f412154b58c0e2e12a59c6530c961e6aa58c4c909821a7424a54af8bd25262a56c459035208faa55c61703560902a54c6170356090aa53c459037208faa52c8e50c49528e27d8609294317a4a4c949f91ca189a41ac629024a20d448a549d8472526e8918624a8ef16aca3b5499884e02dc10f54978c162ab203dc74f00f55256329879b23760052a49c271061d524613b83b6a91f192c32887050ec1523636984cca917020409a548988821f4aa43c5130b3614d2a1dc601287551a63009468a90b106c18b947ca82709cca095483812a04daa40c67f04c951ae300946a862709cc14b430f8626100c187547f82de4962443c439110d23a62f293eb11d151f615182caa8f7144c449547984e20edaa3bc16f0aa551d62f59332a8e706bc10054718cea0992a37c50d0fd951b62fd90bca8d705b4a34c44108d9519e458885aa8cb184c2d7863aa8a317e4a28546385460c6448854618f060d72a2fc7d908f551760af945b8a42052aa2cc45321b5515e21992eca8ab10d4883494f886a1f9c23c48ed91da253a443c16d044d0bf617e888709dd4fee0a693faa8a7114c86c48778cee21dc38054518fce441aa27c5f10f8951361d38065224d512e3bb939288ef10bc23b434f869e0bf21f1c3e3072d0d3e42e888484430d3c11053bd8bee4ef2a24c14d044d511e138830ca88b21f44288220a8871f9423d54418cfe19ec3eb543f85460c6c165543d8dd617c43e3543b8882441aa1cc5f111d1) (ReplayFast.packedGroup 6 0x346462194f702120c1c68252f38d5e17742e985cb0bb2343c9c69345009201140238dbf1a56314c65592f32a6b0e9c15054e39b1e4d5468554e180324e243578213042a08448a895351b1e364c26f84e11b42313ca7194e0aa6b00642688db10d16012ca6f552b97be20a46648bd9267e547c10982152a563734a988d1122a254ce2688d96aa634e349a28049008a3794699950318b554ae4148cc917b22f7c99f951f27121c7ca90952b198102ce05987f4aa574cfc4148cc917be2f64a8f952b0e3e4e24a908213042a454400a803b2a52368463f952d0f9954be32a8704aa5b006449283b9000a01cc0e69527aa1e549aa94c0192a5a24941dc952909a2001403981cd2a1e32baa96d279235a1a1434485791c0d54ae38f93892616548aa94c213042a454400a803b190e134463f55278426085464f8caf22a254962688ca6aa470064002928b00ee073402480472a1e3284a818c3aaa43006415f9361271a21944338045008e22341dc832f000a0ba40e6950f29f630eaa8fd3890e3e307ca8d951d18120074a6e83b9124a4d2aa6ed4dd00ee0734023951eaa3b546c10982150cf6454400a8c13002e00ec5ff951d29ba01cc0e6951faa1e3002a8ec8130772441449292bd24f246b46168c290d121a343688c3118161dbc8cf551b8426085460b95190d16012c8a88c13003e537ea6f91aca713047c08c8c1aa67f2f7c6649389267e545e08c8c02a67f20a43a7871f199217742e985cb0bb2545ca8c933f1a1e4d146df533f80321c7c025935500ee4cfc68c55199812305c9aac04b26a9545e414874f1992084c10a91512a2e304c6148c17003e49e402594deaa2f085410991510e3e54646d08dbf0d16545aa8cc2150426454438f868719a2545e00c91ad124a0ee4a88c077009633529c4cbd9270f127c67052cd822604645fe4ccd80aa24ba2bcc57909291eb62bc87ac97b33324109821517b233345eb8be922a22f8c9b09147123e0854109915117c6198435c91d70e862fac24b8bec999b333466852a990521314937c6a3225534562cb81cd03c207746b88c7f00764b32666ccc91052103c10983fd041e08548a882dd199a3024330801d1a2a247c492914707720944a6e834d039a075c0ee8c0117fe00f48f04d15842a084c8a88c090cc21ae48eb8743182e125c60d4ccd8cf234549378ccca53b1d0435c4d158232085410991510cf234541dc89250d721f343a18d1900f63dc268ac019042608440028077039a07840eb80491a12327c68a8d04a4df19849b0914929e1333600c9361271a4d144339147009601241dc891f0d721c7c3808ccd0da236fa926cc311a3a4e349a28049008a381c6a2950318d1383e0008005023e306a5ecccc917b220a26a4cd490d4a1a846a24d499c0e1aa469e4ccda49a1a8c3538e06997b012c2464bd997b2204c1dc9105124a1ae46a4917897b32f6400f8e0f0cbe32f4882891f0d7249e48bc94f123ae1c7c342868d199a493460b8dbf1b8e34ac94583a92722314a926c5970ba6176410a8495249a35142c78e0718624e249458c68a49b21a48958c292a2232e2666d12b1b0932f600f865f08fe4a9424185930a4e33349378119000a01dc0e68cbd0092083c6a0924d18ed32f6937800503ae07341098215050632f40208014997b083c1088cbca4df083c5ff8c2d06ea060c0e681ef00f2011c6004cbda89a060c1ba8cbc97f3084c107803b03012f667078bd717ce49bc34286870d121a345fa8bf917ca0ea4140939105060ba45ec8be3021e0afc9b0919310ce23e46a4526f804a197c109820f0d6e4a7448f8bdb220a451c241859325fa149c5fb8be306ea00ec0c34e0f8cbe084c1078e0f0d6e4a7448f8925220a451c1dc923117ae2f6c01292fd0906164c5f1852717ee00ec1bc81869c1f1a14343926f1026247c70786b90da24aa2937c213042a44148a392a51a921ae449283b924622f5c5ed92fd17c600ec00a5231803e078400294dc9c1f2fd4614801f270d352634686890d0e1a1432f871f0e8235248958bf49a93007c91584830a4e35248958e029a9319dc6a48e0724de383a6a4c6770ede48c47058d492a2b1b448cf52cd8426083c2e585d903024b340bf551183ae0012a87c213042215ec0e1550d8cbe19846a7803f1a0d53c634486b6a63b1f2420783fd24161c1c94bc25f05b947160258c2583c201e23c2c6690f0925be3288704905333244148ce880e7011c0e780729053539c4148bdf12de00cc26b8cd092df005c5eb8033006200bc6098c2518122ffc4b78c23097653c24b7c10710ce23e42679297183612e460f48299052300a482c04b042a08440848307191e302a414c90529ce005c08c931d12de54340258829124e317ca7d83071a6e323e34b94f6924f012c39b865b0d164d02414c04b02320b0c00b809f124e135c6cd803f007a344c64791c510c2219443387f510520ee4061814f00e5249e39b865b0d16249c945550d802e543c08c82c31b721cdca88881310da222c19782e92a1a00f464194fb18a6476c1c98d2b039e076c35282811956544e1d38d74aa23177410985d30b96176410a9147238a343c8a8950caa1f085410884972a1e5444084830709ae53866cd94e11a4d544626b8c4eaa1f135c6cd87372a0f4c2c945496fa63a0464161806d29ce005c1fe840f05c6)))) (q (q (ReplayFast.packedGroup 6 0x296e52d80c106652e1e2e585d30c72306c6148c0f183e30d439984610c3e2e1a5f3cbd9094a172c24d82150426005400b8cc9105217645f38c0f1826307c9188813220a164c61687c9263a4eb40be855297cf2f64252849b14f201046648be71b2635e46e692311026451c97e82871ee12f9e664804117b2129424d8215042629e400a8017105213446b88be71c1e204c8a38287081e0ff416e8d0b0e064cbc3e48da497b301045ec4be79ae207846cb4bdb9916078463e4b0f85ba1c0253ccb0f008229e45ecc49b17da2f5c2688be8961f3324020938914f220a4337840f04260ff410a8bd91816012458786cb00ee204438d920d17b630a25f2c077233648325f1c03d190d1616024858524192f666648041271229e4414866f081e084c1fe8215161e2f645edc6d10e961c0489982dc97b300645ec804900ee204438d920d1ba613446d04b3196622f666978bc189a2349a598c019009201dc4098811228e1c6c9068d1925fa3682587c49b14f301042bc8213042a308c6e884d11b36454414d40418af2010467249b38426083c01d837103ee05fa4cecd3d1a5626662748c4480830ff4207804105ba084c10a913290cb0c34a7d46cb8032007c609453387fa101423942a7854e0cac4c5831b13650cae18b831f131d0a9e4c488651339010641484ad054e1d645ec8cc9081e084c10784050b96176410a8015065614cc25b855105160a44186804129f64b34a7e86cb07ae0f740c146cba9f6332441486df0d9604bc4c48865864a2662365c20f159a2c8451d899d08361424a6a8b308a670cac10a8213002a005c25682a717b2332420784050a660a1c01d830d096e1284a7d92cd161e2194409910514f21b2c68a8d9690cb01dc432804b1ae92c3e0008813220a29e43658da129c2363a53ccdc31c0613a463346cba57a48ac64545338b960ff419582150426005400b84ad054e3324107840b0bb201041be84b70aa2060c0e684b70a6630246858d111a3600148ca922a8a67545c25b84a10a6621944099147265e369497e8c2c8657085410988290eb2005400b8703095a0a9c5ec8cc9081e101410887c9096e128419594fb05d20c34143828b0a66040408588650d963302432c0770002012c0f08db48d97205444686cb185230d439892248d9720544468813228e0afc97e832f1b421cc46d64533981e35d46b88d09009619b49cb432b825e12dc2e988290eb21c0c3e485cb0c7a143a153cbd917ae20a43ac8cc90e062fa45fa840f080a0a9c143830d05221d641438be505de14cc3e4832a8a672f9c1fe840517f611d4398846116410cae5f38be90b9617645fb94e7007609645ed85590a660d5458742a797ea1d6433787010d960a9c3ac8be3057e0a2c1958be707fa10145fd84750e625412195cbe717c60ff420587c917ee0df41a98ad6854f2f8c33682bf17ea2f042078205041e10141088be5061a0bbc34892fd14f228b4566886110ca0a5c05c80b50e621c6c48b888d077a0cac153826b0676112420e9356a70f007400c8c08a49b00eca604bd98af22f64672518d80964634921521d8aba32f25fcc74f22552f6641489d78e9e41da2bcccc9042608545ec8bdf0af249348a889d70032046490e938717f2012c03b83b9124a5372a89d27929c313a462754dd99da49e4668538797b24e1c2bc5345821204ba99fcde524f2365a954c045093e316a5fcc119003208541099151042236fc6c792790cbe247c49291050772120c00280770a4e0734024804717f234ac6558c830382076ca89521d97b215e4926921d17be33244eb8119003220a499f92a9093e44ac34286a51a560124a7b807718a62044979c71b12014aa699f924d042a084c8a886af25514a766cb849f1b1d487641486d117be33245ec8579249a275c08c8019042a084c8a8867b267e012c03b83b9124a48748eb865d1b4a49b494e8daca43b2f7c6648bd90af249344eb8119003248724ebc2150426454466488290dbe307c609801f093e275c9798c170d16012c8c68cbca5e7007c278849f13ae4d1460b524d8af213c46648bdf17b220a436f840f07fa0b74926872d25e6307c6048c29003a127c60b868b0096275c03b881112ca32f49a28c130cf201ea9a2c04b1786081403b860d1026441499d52f3999215e45ef8bd9268a4bcc025938d19814d16a6e8cc8a49b15e46648bdf17b2493400c8119268a4bcca6ec49f2a6234429a2c68b00964d5403b8d11077224948d684ab1a1549366648c1f093e54644ebc10b21e64b322bcccc917be2f64414938913ae307c60d87432a3654746048661003a53741dc89250d6a1a1434485792499275e6648bdf268a275ca70874319b5275e10a8213268a20a433d933f002a275c36882550e01275e10a8213268a45446648bdf27122f64a8f953319922f645ef9389268a547c3a182150426005401d915104924cfc414820f2a5231fc6d0952d0d0e1ad432e8da52a46275c33d825904aa1c0432a85b70f35275e4eb82550182279aa91c1cd039e549aa90d50f194d547e10a821322a237346e98d930e5a54a29a2ccc917be4e245ec951f25e633049b093452a62219ca9083b90e86548c6e9551f80320854108868b00964e34a9b533f99922f7c5ec8829042a084438f933f2712547c00c952b29c24bcc345804b26aa54de7b884df09c2) (q (ReplayFast.packedGroup 6 0x364c6e98ddb0da2480c9398dd69827099c6a48ce909562fe46d04bc38d1608145e18bfd180244644098811220a2594246928509ce138460f8c1b09561b2c99d8c12988b1a2c001804319d2103c202830b188a1b2c00c8c0d17fa302c48084e909c221c46148c1b11a61b443a784ab091a4c7460f856318613116202840f061601b4001806b0d16010c4828ce90bba174c2e585d9042201dc40883b90e362594492848d0aba317c6248c45241a489c8a583870da207146a58c6926964c726a5c07710221c6c8c6807d18b607cc6254c5f8d16000c021890500ee20444b2848d0aba1c6c202840f061601b40358ce9042213a42708c5f1aca348c6ab86d1244e1d3c1c3931d038a35b48c6807d1ab607cc6a54c5f89c233a48ed899d1a5e1d3c38c48658006010c4828d5f1846317c00c807710221c6c4328cb500ca34dc689c69711fd219662f80030e2a01b40c5806b19d213a46f886a50da213846e8874f22fd092e38a8003008624142078405270e01dc409914710ca092c139830a90cb36e46a98865020e3432125c00300da0a6c13d890500861c54689824b24d24d548a7938d0e5a30a2125cce90da21c5c38f874f26aa092c7b84d13800601b414d827b00ca2414021938719d201dc40889651026451c6af8d131846317c65a92fd272e13a48ff8d9b0cd637c46fc92c51be949a662184e91a31453e6a98c4909d2359238ac00300da01a414d84050006018c20780690616010c67487151302125c8a78d651a4631249938c0ca29f453c6308c5f188a4ae4627514fa23220441dc871b124a266c48093311be1266e69b8d3d24f2349a4c0c6d10d4620a63a787168e2b01b40018069080a018c207830b120a04c438a806300ce01a40218981184632d462f8d37105249a24c0c04300d2019c03180ef0422453ca7e89810922266c9798c45187631845fe819500321612979d11909c620449798d3c81df315c6578c1b1a5e446400c809f05da03ba8a7cce90da219ec351865700c6019c03480430e86453c6228c3b17fa1a3400c807710220ee438d8925070a1ad46348c678cba1dbc633514f80d24464408871b23b6331288cd28b18051c56202800300c6103c034830b00ce33a46918c491abe30346518d570d1a0064994928b1aca20441dc86d10d461c6c49284d1070a353c6b692031ad2197435a871f0e29327e3ed91190f8925063528bf891a319e468885dd0426174c2e585d9042a00f441580151a1e01943458c9f03ae159494288d111f6453c244480390062502a6ec129000553068d98002a71300240168002a6af0ff42e587030e0219dc3e9531d8d421c5a966c2e925994c3e0ee91fca59b1c6c136526980324a2c04f80ef81de2042933c2ed03aa0e2c1c99237a33609a2918d0af049d489601c91b2a32f103c1fe820f042a035406c803705bd20ae109821500d200523fac66d0056465c127419983aa0002077c82b0e3609a407781990fe948863469352a433018ca7d519580120422842c65b0d69383e03081089c17537c6c94ddf9aae374c9068d2e9b6b36fc65c8d3d14b6379268ac5f508561f12670cd5709be354a647d09d08cd322e09b810498fb142c0824c0997d6138c5fdc4e11b7d2fd643d88ba97e3138c6144beda10a25e25f5c5dd0ba6172c2ec8c572296137c6294be98426083c90c4be3aa120cba5ebd1c712512e1e177926924192c3e1618737065d29e687a928c94b7075c2b2918a920b000c6648c03021e046461f805717bd000e001809329cd223e9b08661261d21962ee85d30b96176460b82bf1a1d20a662f82ed1a6d209e68282ed1885206636892368af334148ed8d12849713846214041881e10144324003881e101410a82110082296c0018db10496374c2bc830d021213a462b45798082000c5f68a5b1b622fa46649389183615e453c8213042a20647b8828b1af2005402582bf00ee4e5c409866d228e364c9ba8be290333324020857914b60a1c53c424b90521b4466485790082296c53c874b0d321c5c0018bed1b62012c5f4840f080a092c1858c8f1a5d092e4148cc90af2010452d8a790187103c1fe925f050e0b72001cbd717d233242bc804114b629e441480030186134460b8905161d030e6c7804b09be13846d08c4f0da21d2c34c8717060e323c693400397ae2fa427a8cc900824e242bc8a5b14f220a42ee840f04260ff42e985cb0bb208548a882dd24be2c3c40c8d0f1b7e0afc5c3888b111e209c8a383b9049601dc7078003018600540a9803d190520662ee85d30b96176410a82110096137c2708d1922960afc084807705d22062587cb0f182d2fa61098215270e45443654bd7999215e40208a5b14f220a4207821307fa08545eb8beb09a22fa48a882dd24be137c5fa4be78d3248d25ecc3db052d2e1e10a82110e665394197922118a52c3e26f8c28920b13844828bfc94f3308c5f88dd11b724e2402580190426085410884d11b36454468982bf00ee205444684e109ea499c62f4a5b8af2339453c8829081e0ff43378a5b0da21d2c1438b0e94b729e414586c9199201045ec9389094a126c53c83fd080a2f9c23a8b8714b635e45fbc4d11ae1296e52d800103c2338252dc20f102a22345fb8dd31bbe1cc42308a5a97ef2fdc39987451c152fde40a888d1026451c1078a5b08c236b497e82871a3d) (ReplayFast.packedGroup 6 0x41c66048cf97d2084c1088813119e01dc03c8113039a3354345848d0aba43cc0e18c37039e30ea5f4c2150422012c02480451a56314c18380fe97a300dc01a80390162083c10880d902162f4440980770002012c0248047039a363c6418d0d1a5632ac32f83912a1635d25e8cce9228e2f4463f94e31a161c7c33082510e020d5c33b8da497a3451c8828ce90cbe120c2938bc51906343495e82511b860d340ab867700021e6c38083b90ede1c7c4928dc70d1246b25e2c65f040a012c345807710220ee44b28925091a30b43db87b9122d2f0e674820f042a354c025868b178626cc03b8813077244148a38925178a036c01c80352a1a353c63d86b509064af438f85271ad2482c9ab4bc599d20adc16c81071a0d26ce107821513652f0e025820f042a042c5e1801701a92f0e085820f042a0354085868b179602c4102820f007200dc6a78d0701b20adc083886110ce259447c848d0c1a13dc99d471581661c540858bc31aa6359402591b3002e1a2c5e580b1040a083c01c80371a9e341c26f80d9056e041c430886712ca23e424684e526752f0e08585dd0ba6172c2ec8113023e2f0c5e2914b236600248794bc58d16083c3968bc52366036400b8039006e0adc685866129d12f16345804b01620814108801f24f2247c48e910512ca123427291b3267600248d78bc49787083c6df91b3244a036400b80371b1e0adc68692792292041a38ac0b30426083c10887151786300c5e88dbf0d0e1cb45f492790cbe247c49291050772120c03b80010a4e010c02381cd195607041d38d7503b6487c6414be999d2084c10a8d8f007200545ff804326a52f46674820f042a012c3458077102620441dc9105228e2594492848d18462f445f48107188b0adc06d4c2d8c1a1a2c6164bd197a2183434580b1040a00e46d08c2d8cbe4c8499a4c2399d21cb427484df24f24d546098039006e538a609c20f042a2f5406a80db0256303616c8f70980733a41098215002e00745f48bff09d24fd45ea4bff8bba083c2e985cb0bb208544bb8d0e97d3083c10a89771a312f56107821512ee310a5e1c715016635945e1914e9367005c4d94bc380c23384432c12b21e51c56059840f080a0c3438a8d531aca13a44328c4893670074683897785b2036a432c21119c204ac08247158e2a02cc6768049041e0854396920d170e21c415b83b900ee005c06d4715816633a410782151a4634ac69e872d26aa3414125c2d9006e036a059c003120a010c38a824b00c2017c059886512ee348c6058d2b194234f400c868b09be01dc6978811077225944929285133612ac69949778006092c03080b30e2a219402f8043120a1a344bb86cb0032006c6068c171802304c6148bff199a467432e8c0f235230b24bbc68d0006017c021890500ee20441dc871b124a46fc4bb82ef1aa6328c52d8ce10e16356c25591ad1a9d25de00180430d1a241403b881112ca204c207840500c20c3402f80df00da08141088dbf19722f446da848d0c1a15ac082813709e212ac9bf8da090cb000c02189051abe308c69b8df100322f92059c24b10ca33a4368800300be018438a8043120a25dc0598c171a5632ac00c807710221c6c8df838505d24c746e340b3920a000c02187150496018402f8ce90da2219405989771806037c00c80771026204438d896519321a2c246860d09e233a43688709040a47fc942856b136646fc174931d17aa37ac9bf84ab1b5126ce3848ce91a9244aa4bbcdb9184634dc65a80190d2e23f403b8df910224b3498e40b390ca33a436880030496017c0308715016625dc6dc8d37196a23f498e8df892ef1c54125800300be010c004890512ee21c41dc88d300ee000436580190036073460b8c0117fe2fa43459285183d25de38a824b10ca02cc67486d10006017c030931d12ee34ac65583851b8d25de001824b00be018402189051826311400c8077102225944bb87431a5e32bc47e8dda92ef328c8ff8d6c8167000c02f806100860ba407b80b31b7234ac62f91be8167000c02189050166308c69b80190d2e4c92059c00300862414036820f1786317c8df8d23181632849c68743003234144bb8077053e131c40888151366223463b832f027602ca62fc0030086241443883b900ee00646014bc3983634bc00c9371237d219667486d10006092c02f80610e2a010c4828c5f18c22f0c17489050006010c38a824b00c2017c38f886518ce308c6058c130d1646fc3b7871b185a24743584c678006010c482801900ee204438d8003049601840218ce5237e3312630c003049601840368ce90cae19ec14d4c5f8e3e1a846228db9182e34ac6558dc700324dc41c24c45982600649ac8d37196a23f46fc4c139802302c47e8c309787092c674874f00da084464548659b72305c00c935884971c541258db918a6354c60b8ce92516204438d91db1a560ee449288650da21a9462f8d5325ba36c2432cc1718a636fc39695068497092c38a800300862414432868b188a01945e1801900ee20441dc8965124a352c6248c3b250a316c6098beb18c212aca894c138086019461d91ff18d231243458ce90cf61c243688c13233e319c9904d4b8006019467484e109d2304c65789411971317e3a7871298271a2c021826719d247fc9428d492536317c6098bf91bc9317e1338d4919d2))) (q (ReplayFast.packedGroup 6 0x240018037006a00e42528351023e0a2c102435180e600240018037198a129401c80170af20a2c40281dd0002204c40b9105228e229c1a88d71267234221a8c009000600e401a8037040a0ff4205837b0bb2172c2a9801719d20d44685852f257a346c1e487570f924eb21e4c3fd0ba610142e584750c72347c230861f16f10d4667483510e2a4dd499782b71b4a209c1e48dac904f1d5c90548059b2e34446be87ad8cda0e4238ac66d26351aee35d895f02aa25c235dc15902ae25622bcc009000600d463842f59196206c00042059b26321c7b88d7926063732059c1dd1b2e07340e7952080f700dc00a407399ca02cc0368ce9041e08542bc86bb00e6005c00f801d003620ac38a80db092e3032039c6bb0af202cc6748805040a01cc432820519d2122c4159503007200d401b8c4f1b26353c63f8d0b008a044c94e807703ba204c9b7914700f63692039c0b30af21aec402820505ea20ac01c8035006e353c6d0872d00e6042c08990f3189d0bd605985790d7620141028213042a0bd48a884971ee2374c6ab8d2f0cc2220a17acd4f1a4e1eb40248d4f189e044c03b8d4f29fa231a102cce90162081410782150012010c034806301b646cc48082d90216125c6858077179e349c17a8c4e900b1aec2bc80b319d2103c1078405042a11fc402899b0012010c031830b120226048d980db02160adc16c80770fea341c41388c69203355c4808d2e90cb21946978049178521962078405130221941854bc3978a1a345e194f71203315c089937112012f0e674840f080a2f0a5e2cce9081e10146918d5700921a345e1c98129ee0c2a4cdc805016601b4a738037053523460898076918f20441dc871b124a46fc4cd4883809224ba3d6c0df21e61eb4085812b0d0e1cb469780491c15201635d8579016601a44158035118e042c6648113100a43cc61b480591a2042c415803700d2197c08987ad11061a1c396891f124a44e48a383b90a5e2f0c03c90f3100923464158037006a01a4a8188cf11a2355c4d9c11318ad2346085820f093e036415b88d1008a044c9c18d5a91a3310c9958c5a919f31ec0898c36918f02cc2bc882b006e00d4355865f0d7633a45e288c718f6321c93c8bf91925231e2bc882b016600d401b865f178a01a435d806d041e231c4099105228e4af495288cf2a0623447b88107056e4da2468cce9093e34446f4807b820e19dc15b807a919f233c6ab849f1ab5233e23f9279267e127c6e948c7905600d401b865f178a01a403b8001008a0774402950311071eb493c8cc8900b01149548c568f5b17742e985cb0bb2452c4328dd28d7715e405986bb119e002401c8035006e220c4688cc90e8626cca8180730cbe2f1493c91ad1a32324c34483911c0e36141d491c305d21eb446388cb111a206c40283310002094422f81cd22891eb693c92bd254a380c3d6933e978b0024108891f124a44148a383b9090601dc0008047039a2f0c637950b2a1e2f6a5e1cbc52a0101ce1088d0b18fe19846d086870d6a247c4929147077245ec00080731ae20734a858ca693671d0c004803911a200dc01a8ce91786342c63f8c4f0cc2011403b88130772451c49282510d6a0d5c34486871b4a36a44d98da097871d0c00488d1006e00d4278806d19d2083c5e5813501b20adc5e888130772451c492810724f246b463a8689257a2f0a5e8c077008a30fa5e5c2111196441440d891f00ee00048d68045008e07343448c3b18d20ebc8f94bc582ae09425e1cd191a3a346c4d9c6d10ede19dc8cf48d18422042c08f8115235e3122441c8cf0012220c085811f022a44d2441c0b3119e00d400486bb0af2220c03b80010092011c0e68c771942543c0ee8d32910702cc4678037006a00e435d857901620ee449288d11366012444149b387722494409910519d2348c693899b18ee1d0c36886a3257a46b46a086890cee35143b7865691071984409914704a2041c21083b9124a204438d8205270a48848df8bcb0e560a8c17a888291a3342c6838d050cbe1d0c34686b4919f15e441586bb0166083c10a80db23660adc08588cf020e219c1dc807700923312467d1b3021633a410a820f01b60b644158d071a0a012403b88110e36240446791be8d7715e40598ce9041e085400b801d136620ac08f874301b60adc16c8d050d76464c467cbd505d2486238acd0b18fe19ec16c826506e20a7a2bcc0b300da33a438a86d11786233c00b801f003a006c5ff857909e2083c10a80db05b2342c63a867909121524263457999d2083c10a8c1301b60b647b88d0b18ea19e424484ab0a9e234468d8579231e49ca467c20f042a233c5e2810b01a92f165e888cf19d2083c10a8be9009601dc409914701b62f1415b810718252f16025807710221c6c4099147220a33a436880b1041e172c2ec821501b60adc16c8107178a3dc42bc8d0b0e9e1a9433c848909561bf4468916b0aa92fa6674820f042a36c48d9812b01b6314c15b82d9008a343403b8863020d2f46467811f17a2204ca884bd1823e02c467485dd041e174c2e585d9042a44148a38bd119a2036c15b82d9020e2f146874bd1823e13c40368ce90bba083c2e985cb0bb2085433c848901b6131c2a382b705b2041c6878d1b00961a2c32e8077238e4c82467cce90da22f4401b803500120adc06688cf228e) (q (ReplayFast.packedGroup 6 0x30960248c24990f00ac87e4c838cda4c3263fc68b264131ee024919c96f3181c5bc48fb80d223ea63bc65d29e10e46335839086570c741954c758a3251da637c0f7291531a627994bc98cf183ca6d4c6188464f72002c0190009317e21b940298b7009c9ba4c578052480240ec04f24451ee6105881c827b082c09e46cf8f721b3a410c20d1041028610680a09047083441147ff841a1ffa40fc20d103d314e2138c1a92ef10ac4bb4c4f80aa4e62625c5ed2859312601492bc988b1a8c9b14c4383de513241bc059106d30fe214943c987710f49d84c378bfe4f42029c05323fd30d622a907e848b08441224959886608aa453c67b12b10da61b488a6902f19f440b4c31886a5142616c601291130a601f91d498471154a544c1f8bca13fc3134c1b8be6536260bc5f3252a5362609c6150b6a18f2607c5f308ce212ca6c4c0d845a532406b4c0b88da08b40519120981309dc02b829a980705e41174c01885617d441990a3043a4fec85a4bff8bda0554215821c97fb09c48234bfb88360c8c2314bf98bde52624b0c5f312c12fde81481d71e6d2fc621e941897d72f6c32b87bd068643125f4c0cf110d2f6e13a871121d52f560c9907a97a3181c2f486248fab1f5411b4bcf88060fdc16f4bcb847238cc0934bc5887208aa5e1c60f032a08da5e0c59d0c512e1e3f2910e96f316648524b3188ae4e824ebc5eb0b8126ce20483f9133b094c16f499b861a0c4405193f4933310dc9eb837c92ef17d410f49718ac63a924b0c0b9043d257e12982a085f7111418b82a308c60fd41c482fa92b300dc16c8264920319dca8a48ff803e197c8fe868b0cbe475c00f891f123a44144b284830b3632f2386c6cd0e1923ee35584950c2e233e8e48242918f007433091fc914f05049b24883809246fa432d105228e233240bc03d25bd2016015866d09051b2e02c813f03da071a2eec195032e2a822d2c213042a01ea2d0c677241116163e486370fd50f2601c80da87230d5c12840ef80be0422020c04101de2f7a1a8c05729b903be077938904260854102c081002903be9c480872981030e336802b257a0d5c98040b3805619b4127407380c60052020c073008212840594041808202ce0598cd48083010410a8213002a030c0398ce9093601044158cc9081e083c20282150086018c185820512ee03ba102c69d247903be2c2820501de364c6ef801f26e1081610782151a32368462287f481df083c10a8733188a2e1c68287f51a4d030e0598cc9008233a40398003120a03bc061882b00c6126c10291a124be2cc45f88bfc8187010466480b300062414077804319d201cc60b801900ee204438d80c300c234ac9068be71b7d030e0618c08840b010466480b300062414077804300e620ac033806309361b2c1488205181630045fe9267181d08165e08bf72a4a499c2688c4e81df010c6d8882b00ce018c07740b381660e44365938726be01cc1c880b300321b2c2588c1f009624149c38291181e0784000881112ca1a4c618869b102e23ec38d8ce90082081460d80031992149c2d085a50aca187c6008c3500be01943ab912b06a10e46059801d198233a4020820f042a25da102c01d003e083c10a84ad0d9625dc68540b3809601040398ce9041e08541c883c9016612b48d9812b01b6042c15b82d924d21fd443240b38792122c6648041016608145f58c0909d2374a102c213042a4fd2059c04b081e1014108830d040a0414085807710221c6c059420589162fac60482051a5d161608f89b2879301cc5f38ce8872333a40398be70721030e34c86d10e96103c20280c312c10e46025890500ee204438d8003199201cc1c8835100ca0f24322868f18524e5c14392688793012c03b881112ca17742e985cb0bb212341e4914b197213842b28dd3096e37921e4c4df09d2315c61d84b70aca316a1c8c04b120a01dc40889650e36000c030805f072212341e484df241a34bc65084b70aca34ca1e4c00300c208442078405061a041402f848b00da36d425b813687231a3c34b8d3c86a3122c4ce94fd273102ce676920d198901066648009000600dc01a8039002e01cc059804106a20f2414583910096161440288650af249a2432d4e11b4120160048003006a324c2748c368b0b36142748c4a8af31c540ed91f910cd0e466c78c831a1a314c6ba866d02260e421e4c009000602cc1a883c9042246ba1e4c12b19aa336c26f8cec86a301cc020869f246a33a2020c351016633a40398be7001234ac69e804113310d46059800900e633a4133804906a20f244eb804129fa15e4408871b241a09b434b8dbe8af300240018035002e01dc03c8113119e077462d43c98012000c01c80b306a201b42604351816633a403984b717ce099c00b800900822fac102c04904ce044c03b88110e3648345fd8dde816700240018073040a128425280490d3a00dc01a8039002e0024674866f01660d4463a8c87023e01dc3fa8811056e1c6c906925f19250d460248037002e33a41a888131022441438d920d0792047c2bc93771a2237943fa82b724bd15e601b8ce90c8a19b41368d190a5f0ba491e43c99ee24ce46e6435180ee4a1c08f8dcc816701246748c7f1a16364c6cb80b3023e4a1c2c2936f102236846d2871b0da2195c3b78da90d2a23fca7b8c4e840b01cc2508cc500e6) (ReplayFast.packedGroup 6 0x55161a383b2aa871d7c143830eaa8309c4a9fc45721d554f6291877aa7e30ca49f8553b8f7a0d2420a55398026003406a553780260352a99c7830bda055c87653af88a24eba8bbc41d22ed54c62128ce0aa5b54248718c4aaa570f144208c60aa5313dc27754e582b25392a93c02d01a9436e22a90daaa4b0d141da552388aa10c423c5521832a079a3fbc7f708d5547e2878e7c905b1b243b34723a2fe04941f5882d105e238443c84ef0e460b2aa8ec0e318cd546e0a98218a87f114c9d74dd38ede1ea223ac45107a211d21adc77d06b506f622c81bc983750fc6e98c1aaa331dbca5987a8aa2f11545c355138bfa1e6aa88c27121ad47d602a91f5189d5436a868b30aa1f113444f909b072e08cc13380df061554362048bfca7af4f5c426534f868a2ff2181c303269d0eb61d6830aaa170d1420a435b84920d6aa30c15928c1542621185ef02b20872a83c8b72a0b111423354fb885617d441990a329f5540e017817eaa034b148718ce099cb113467254fd8c961e5aa7dc97721c21f12a7bc01102fd53c63388796a9cf114c23a54e5a1f20d72a71d22f18a5538608a8e3ea9bf114c5c342c988360b22a6ec6c90541536e20d82caa9b346bca6ac06300ae130aa68c0090301533e188830d00c246baa66c00f0012035aa60c43b0f2617f43eb54bd88b611e2a45d12708d9522621791a6a90b1c0c8015477891e131aa28c44508c5513e33a867107014286186830f055e42828eec84310b10b368ee82cca89b015c8d7543d8cf61bfaa16c275061d48b63df922ca83f0bfc82341b9837206cc00a541980ca0c2aa03c44d1a5d355e3de8d56a29700d48a554038012040a99ad33518594d3e054934e97eb2fd49fa53fb887205dc8a553f5883611a20f2c14d03c94f7642c93d79086079a9e8c64d0f294ec6851882ea75b1df40a69486a43f116490f4d05867e34121a7c2a3069d344627b8d10a743210c9ccc1e7029a51a29c4c8591086078a9c3c8b309b94e0e6e982caa6ff017c0e053778d3e0a029bac455215506f630b81bd048d424e22a9092a6df1a9c3d4434f8e160d3a9b4c6a90f511fee3fd8078a6c7374c163535788aa43629a9c5c30aa54d2e2eb85c90aa54cfe0c581e6a67713dc99cc0e502494cd61ba9468a66317cc68d532b883a44e4420c84b08cd1f56289860f0fa907ae42081eaa63b17bc98e53298c0251a41ba87d6a64f1af43b053218bde107498ec15504394c6e204836705bd4c4621b837905b208ba986c155290d4c0e244935f00720b72979c43704be482a911c43704be488a978c4370f221bec3e852df8172086a966c5cf019202ba962c42b12c1430e21590c2a57b0cfc1d852ab8486017c8554f7d886e05dc068822685f33df475682f91f414aa61779004a54b01640e0529d8d7e195a945c40905b949a629285dea4cf0d9420a523d886e097c0bb837aa46b1494a67522580b2071a911c02d05b9488622a909480b7016c978521f8372507a90cc37105b9431622d90c484c31bdc130520b81a20b72852c59b214948260c983989a4f17fc693520188ae0aa421b8253079a09c416f90eb0e960a628ffc4450786119a8fec2ad05bd2f2e0718611179547e63f78fa6a3ab107c3e14d038f5e340a8dfc7f11f4d46863f88fb6a33b094c170518f8dbe0b2a8bfc4fd1a5e038c43a4bf597ea52128bdc43b280d45de6dc8960a29f48bc4b0514b84b20dea843c0b9210d451627e8124a27310744b051358072154a88cc1f30485443e2248d2ea1fb06bc2488590a1e722dc23450b584fe43aa842d0e312ed3a960b694269caf178485e4e0b8f7e0ab420a4e07834e4aaa701cdb9218537d618e8df490eb21d442d4df9834250524ccc2530dbe1df44cc4df5820a3ab26f8c5f50f8937ae22782389bd3084c1a090c49baf17d42158dd7043937962d882009bbf165c1004da181fa36826edd439276e34726ebd0e32169374e43d884e9ba3097c8da4dcda156028c6a74dc782ca05dc00a4cc18d9233026e1d09d046536fe204830c9b73212c2344db5a13a11a268fc6c91a3d36c684e82389a3b17c43758d1c9b5b4d7c1504da9a98e090a6d2c6d105bd368607d80149b37096c04d82a09b2f058400a4d938486432c0e34d8f8fe63e9a6c2c3430ef5200e4018c489afb0d0400a434fa2da113c1a74d79807213226bac46d045a35c601a80d69adb08b42368035205935a6425846a92230c8c4884d6584a60a6a6afd1771cf63e640888eac9ab7046c73d4d57868610526a9c19f046534ae21b8d2a9a9f090c8558d4b80be040a6a4d09d08c5351601c84889a83004c0e3424da28e093269ed0af04a134de3ba86569a67143c7f34d2f81c6184411c4d2b85be0d7e1af84149a4f05ec1174d23863a455a605c5ff1815347e138809b053d347605d8d1b89ee137268cc51b0aa133463758cd09a2302ec0924d0f888a433a686c8bf08cd342e36487609a13183c11c4911883e50e4488895507d6341e45f84689a0b116420a4ced831607f261bc439186d33960cf860f046d1d2637185030e923386371944e99b7096c1504cd5996a1d7a668c0bb05953326459887c998b10e42364cc18136257a130c43704c232e615482de996b1c3c3888656995f113c72b4cab804e4dba653c68d2621328e34690849943083ca664c93883e5342645c42729a9))))) (q (q (q (ReplayFast.packedGroup 6 0x597402a8dcf096635fa6e7c4b31b9e37b43a18956acbb12cc6db565bacb61f346e0565b8f9a4a6c6d184af25ba3752b2cc4af1af5373e2578dce9a6b34d46ae91db18b9595e32f865d1b4d207634b881d215e02cab18c4352c615956160824eaca7013c1769190919f0e9c467565189fe1b8c64f49c98dce1bac4e4564f8866089ab26c6990d4a0a6a8c8c68d23210eb620483acac9705549eb931cac9311243059164869f03b41a7564781c613ecadf56458c2a11541215643832645bc1e093dcab3b007c3328482a3f70b04ace4f0f803e1a2c8fd91ac9ccf3c3c73381df1c513c3e0f081db1e1d49d600c9274ac83007403b563f809201da8d2c697234936e66dc907cac7b10ccacd563b8dd62bcab1cc61327fd534600894d0ac6f086cb1ac8e50c45521e2f18607290e4a64311563383261134a4d56318fce1f4aa69c5fb045d49c6a6986fd0f7e49c2861d0c32c5f48bc11b562d864a4fd2b15c41f064a1b94a0e93f4926b24d44875629877e1192b13c0ed27cd23b6625878311d94b7e2f992de9a3f0f5468f45858eb616128e2c01d23892bbe20e8aee9aa711346a9534f87aa4d3a6fcc1631bf1304e2fb8c128723009c1c854cb8846532aa9ec3492a7931160338c44881f103c02086df07fa0b8a442c01d1ee1067602a819c85f7221417d486b80aa21aaa4ac64b29294b0e02f92c2a66f00ac99b52ef80be4bba60bc427182d327e2f38c9e8a3b121c28e8014ac3b1074b0e553b842654eab11d62301b558962238445163d1f0e21487c2ac47004c0c05621884e087a577c42715dd587e007800901b55876420821ea62b058498a561b8c16181c55c56198cfa1222adcc0e12b71585e3058986a1c7438ca1c561588922f0a84ccc0112ee102484c4deb81c237aab09cb0b258a28e2ac7d5d10c4d538635586569cdb182c42488332136242c11c81170c4d3846ac78e111c2a04647364543a9c2150c70a811f1d610ace15986dcac2310ec3eb560f86322bc2b06c31d06462b42b05c40107ee0df2b04c6292c0f458423556058026003406b5603828606026e8c43705be374417156018c021f5aaffc0a908292bbe2158aeea583444c14f4d278872349a28ec51d258134161088d04981f109c60755fd8df25302afdcdc708d957e605895f7883a087a98ac521262956ee0d892bc97df36dc6108bef1bc656ec6f055f58c0243c40518c0cabe71afc140532988764ca25bec5e70bc62df2af8ca5f017226daaf7c59f165557b64ca89a3062e26daaf5caaf0b322ad2709ce131cb2047472f531b886e4c6aaf4cbaf0b322e8aaf3c43b29721f5aae5c43902ee00e41134d5bab96356a934c34124d154be327952ea4d310341a1926886ff10e46be8dc706fd5796944858aabc7062ca4d555b87b605d4aad55e1888a458a50fc0b9143d452e305880f04692ade8a580da94fb29f43758ab6a5830d04960531586824c524b7c64b12dd150ea708113022e391a07fc00b001203fa29cc5430a7129962f385e90bc62992aefcaed18a62972aeec0990269576e20e841f14e5365e01a8d96abb3036c09b55d79066314a9ecc43727b1575633c8d44aba710041fb8382ab9f0d041c14e118226043c7084a37883a106c20f8a36822b573c08a8e7d021a391a08ac111022a3842ae8d123046d573e7588e6d02363852ae6d1130535538675694e11f31526e305949b046d0dae2248db086bf0dac1af55b18c0e1892505d5b11422166450555cbab9639f408c8e46ab97047408f8e10ab9310241fd83829ab73e646ad8e3eab6f56dc5c155c79afa1052ae2c2f305da3e2a97ac61b25e9570e329864b0f2957064f0859f155d2f661298bd8ab7f182c22495bd8c4e448c11c55bb8032046449355b9889e53aaadbc59916f556d62e2814aab67032c09b549d8c161124a4e55b18b3a396e2cf8b9497ef2fdc72d55af8b3a2e0a6a0c00f1a8156b62ff8c3aab575424ad4d22f19c9569e629884b27e9569604a8134983703043738c1aaaa317f48b587d29be310ac41990a312ee37c40589550ab4706549ee8bc2aabf107caaf55a19106466c97b559f8cfe1e5a63ac5ff18e915e600f8578ab3b01e4431824eab3717fc116559987a20f5c1a5559780be070a761c5651d855656ac5937ea4170954905559381a205ac113559187560f7aac7ce7b1c7e043475654038016500aac6c00b00120402ac5c013002203fa69bcd370bbd562604d8296ab0f11248bf55858eee0d2aabdd46902be55eca56534f83464d3aac1c41f077e312cac0d0bf129511de1eb8476aa1f064ca87423383c647741194c038bfe10f40688c02aaff02c48785389a71208daa72c33729c955f620c835caaf753246d05579883e1f128c2c6a7230955de1ee9442aaeb0a8c2108824a4130cdc1e09208aae701b40f455718ca64842ab7c3c106b955b60058013030955ae30c85deaad351a4a648184aacf110496b5565886611d2ab1d0e522a5558621992d6aabf1f7484f555d85060b728a7d14f1a5d35261df8d48aab716dc3155559887e1052aabc1470bbd4a7612b82e08d8b1b1494e555585ba1b4433d86fca9cb108ca729508aaa7004c0088102aaa31b7c17053c788964f1a3b9c7730f2d43e687c8c60aa0310aca80554f806a05faaa6c4232a1243e4a30554b8ef214841a555498fb25002aa3c14d06b1) (q (ReplayFast.packedGroup 6 0x325432e801b18ab1ad48e3963e8d5b012490691db18ca1a04346826f070e1efc2ed84130ba217243568e09230a37046359275000230ac4538dff194624744b291a5032e32ec02f8c5498d720444b2924b23491ab6024920d23b631946e787bd0f761e7c1c286ad1976018c62a8c2b24ea0ee44928c771a75315602488a7014637fc8a88ca3027e249464a83b9003601da199cbef1a5a476c6e7888305d21a34024826f194e1ef43dd86a118aa34c493a8c6b066634e463b8c97197e229cacf8c2e997f1ef43dd959f1c01325e34087bf0f760dcc12987051c010cce6968ca70d1a012413791db17de373c3508c5511060ba46988c6b070a0e1c48e892112ca22348d28d430aba1c64199825307ae2c2418b8b9086671c7c6968ca718520adc65f8d4718b234d408f81f3192e0cca65fc71f1962047c65f4d4780fa174420392651a8e042c6a5cdcd1ab5351e38f8cbf80020ccc0e68c9788be0f7a635c04924ea0e1c6358ddd18661d0c08f80770002006c0e68c9706e2229c8008ca3123a25948d2855d032e32fc02f913a9a630ee4492965c98ab373c35086a323b61ef43dd8c551b9236cc1c2811f195a34c41dc892518ee371469fc3732b3d34c602f804924ea01dc60c801b01464e6c6424bef8092483469691db1b9e220c174868d1a62247449283b924ea34fc35186a117de31546e48c19070a04ac0518d4b19592fbe6e78d2d0d1a476c024920d1a62247449283b924ea34fc35086a312ca09bc1c3888305d2329c148807d0e321d3c6a184ab23b637b45f78c5d070a04ac051932d1965350e8d2855d0d1a4a1497b9243197e325c635805f247134fe4b28c65185612ac24b812b0146379c6e09249250a017c65d4d31809248346e786811a5a329c148807d0f7e176c3de84130ba217243dd8d391a621a848c28dff1b821c149398d651a77567c7024d319b9e34ec3518d309a77373c24b86ac9a731cdc6514d319b9e220c174965d0d5934b6653829119cd34a60e6902e9a4b45d48d2420d8d2e01543de87a724b61ea2105c20b041a2002646c1e103b63232667c69d053d329e03e829f0cea1b046234c798d1a012448e89250e3625941dc9227091a065c9a64c478f7e1ef432b4c3d87fe2c9e20387bb08e61fb24cbc04f194d255e2c687aa8f432dbc1e18b8a8a5b2c0c59b8317171501f614987a100fa36ec253852c80fb1e841498d250e360a1469c8d6112ca01546279227234a4834174838700fa15749098df28a5b0a4c142828f0f42358424e8d250e36360469c87bf0822176c20985d1080e1724623830d1be6128c34882ef04d614b41c691851bf514b66f98d9d1bc235842e485d70cf619fc6f78df70aa214b43938761164d1e8669289650e360a3c14287bf080e103466587a1076231e434691db132e255c3de85d10bae329461e8057199e32fc6948cad0b1a01543d8920d0d4232ea694c7bf0bb6104c2e885c90d4e46146e7867b195232dc26784a31961333e65985d10bae1e7c1c6924f0b1e09ac65682ef259632ea4cbc997194a333c65f838d244e129c6564ccf894e32b402a8c4f234a4834174855d242632ea4cbc68d0f7e255e0289255070a09b49068d871b160ba4b2c47a1850a0a3c6658957123e44143d086850d1a265c69647a19a4a332c38d87bd0f4231e4137838700fa333c35385890f61333e4b2871b241a09bc1c3826d05d21eac3df855d091a34fa03ec28f199e349438d807d19f531e61428cc6932f10342038285051e265c1d980310f7e1ef42e485d71b9e195c694867f04b6350c6248c790d9607b409f857b25a9265e3df85db082617442e486a7230a373c251867b1a5234c42678d3a8f431e8443489969a7f59646e04997850a265a3d0c2850f42265e66b8055198d1e86142828f0f42265c6634c47880e0a3c25382930f7e1ef41ff85d10b921a8c3898657094619ec3b384730c761eba4cbcccf071a33ea3d0c40d080e0a1414783b31a4a332c38d87bf08221e841858997188e476c177893f18c9311e3df8c4705e624fc69f499784d6311c25180991a62045c4cb47a1850a349438d87a104d6331a3d0c28519961efc17487a11a8e0bbc704893f8d461c723d0c285198e0a141478d2519960bbc174840d080e0ecc02c893f013602643df87bd020635042ae848f0f42195c38e876b0cfe3812692c28f050a0a4c48e965f1ac234946a696631ade1a349468d6b0f7e4de46a886b924061a842578d670e563562b31c68d0d721adc32f8d511b9e12cc2578d5d1ab2493cb30c72b1aaa1a8c6b3565f85260a14147891d12ae339ab2dc64b0f4d5966350871c9b9f1efc3de86810cad255e3df87bd12ae373c34086570d461ae43e68743092e37526e7c7bf0f7a373c32b86850d4645e43e68da2a2cf37fc93c8d9e9b9f19ec33f8d950d1a34ec6a1873722cd3656494928d1c01255eb2d8dcf1a5a5974174965f2cb2255c9bc8d9092af4a3449487bd00aa313c43888d3234a15749bc8d9f1b4e36544ab92a11b5536563df871f0e821d0c3898daf1b2a1a842c28dab249e3662b2fcd2d0f7e1eec6b991ad0e3e1cdc87286fd1b0534b6345868d1a59597635c871f0e315966696929b1a51373e3df87bd0d02195c3508dcf0d7212bc3a18d309b9f373cb2c86b90e86597492784af1b6559762578ddcacb31ae43a196589b9f) (ReplayFast.packedGroup 6 0x14c1b980a0831f09e402980a105060a1c0c7867f075e35dc6dd8d55023e1d0c2ed8d9106661ae22edc0a1031e19fc1d780530bb636f43df87bb09a21c1416c8c188bb70284029818f0cfe0ebc2ed84cf1b21176e13c80a100a6063c33f83af1aaa047c1438dbb050635dc6e7868512520cce49283b90332000465681cd03c2076c6db8c850a8e45020c7c27901420a0c143807d0666063c21686ab075e373c32c85db0c8e1cd435a89250772133c6b98d511952047c0cc4647899e36722edc0690d564dcc27884c88a634dcc264442d80a6335a0c7c0530142063c1b9c681075e335a0c7c373066609e40508283031e19ec12e825b1b06367c6b18e011b2a047c48f8925220a0ee419d8c49033200042938c911a5232da0c7c05301421efc3dd83af1b22134460c818f1b790ebe3df87bd29c10dce02980a1050e1efc3de8dbb1bde1aac2ed433384f2014c0508283050e1efc3de86851b9e0dcc19985db1bdd0cce05082870506014c13c86851b9e0dcc1d783330f7e1ef4344842d023e14c42edc67b0cad14c66c190011c021ae448f8925220a0ee491581991bc614c465b442d80a61efc2ed84130ba2172421643af80a61efc2ed84130ba217241d787430d1210b66aa8d6f1ac619ec8c243af81420a1c3de8d611bde1ccc33d95151be50dce1b9873d0e6a35821b9c4cf066735cc6ce8d511b221a2408f8dab0d7224941dc8199195216241d7427980fa2f82029c07d17c2014c12cc0a1050e339a029c0a10f7e1ef434582590d02467c02987bf0f76485435c871f04f21f3437e8dfe84f31efc3dd86fd1ac5014e19980a104b2373c354827b04f209d43df87bd0d02467c665868b123a259465e855d124a0ee41b98053248633ea1b9c4df19e1014e02586470036014c1b98001039a071c09f8c8d095632221b9c10b02260dcc67184ab03e23222029c42d00a637b42558ddc8c8f01e403b81cd03b60754085811306e610b665984ab19610dce6a081c7020604fc61c4333814209646e786a90f7e1ef4340919f050635346c38d8b0e5a1ae448e89652486137c6bf84ab1af50966345804b01420a0c1b983331a9a35cc6c4864704b2094c2be91ad0e3e1d04216457d803e24941dc8077021604640898c11205a3132199c3730d16028414187b3066623fc3678bd30dc2076c35645318afa14c2370cd6b00963c3c38f8741187a3832367c04b0f7a1eec33f864706f21b3c9a68813220a1e54293833a8d9f23fc34587b303b62f1c356d29b123e24748828965067632f42f585130a6a183498c46478f7a1eecacf433386e6369c19981cd03c2076c0ea8d99190232a42a5914086670dcc6d38d510d16012c32383331979191e46a88d31036249403c80051252006c60a8d9f19020e161bc88a6866715741b98da70cfe02846a8868b00960ccc65483af1b56490c6cc8647182a0e1449283b900f2006c640837905790e163df87bb12521ae46cf871f0709191e3de80190232001449383b91b3e24943e695151b450ebe3de86a9075e1ec2199c55d0f7a014c1998daa86e7334c050828306e6012c00f88ff067631242959273123a24941dc934d00ee13dc3458965197a18342ae85eb0cba1ecc298864703aa2f244568809199642943b581190226224c41c88d711c61374a9486cd122d191e3d98bcd1b16275c029884703cd14c63de8332885b30f46c643738d1629e2199c6a90f4d083601d934281430284663420b914e04da09ec7bd26dd028603e8be1194e0dcc69680a10e36247409e820b066634e443883b9009249d434687bf0f76595c35a871f041a31dc61783851c01083669680a10e36247409e868d0d6a1c7c0248ca704160ccc4978d3910e20ee493a88d3234a1574106842d0f561a841e69167114e30aa216c7bf0f764004619838585b250f2106c7bf0e2608347044333a5363542105cd2d027a028438d891d194e0dcc10592731ad5082e6538d2d014221c41dc871b123a04f41b9804924ea34e49398c2f192e229c700413d81421c6c48e8d2d0d1a329c3de87bb06660e1469f8dcf0416197409e92dd1ad50cce199838586e61ab219dc65f24750cce27887bd0f764dec69f813c8417082c35a87432cc1082e6ac8db30d4649dc6ea418f85b21c1209ec65d1bb2125c6e240a1994e1ef43dd8d3f1a5a0ccc356813d014233ca09ec049194e34b41998ccb124a0ee493a891d12ca48348ed868d04de0e1c44182e91b46314460a80a3027a0e14654805f031e36448d292490aba042c91c8077003632020c7c7bf127d04f66d187bf2cb236aa050c049194e34b41998ccb0d5a24941dc9275123e441449589232cae220c17591db0d1a09bc22583bd0f66007c91d8c490a624d342c9963f0416047c190831d0632028448c833b0efe1e04376818f09ba0fd446f842d10a6086a050cca71a5a0ccc66586ad124a0ee400f963f023e247c882859300924d34b2b923b0a5614c462492751276220c175920d23b61a3413783bd0c8e1b3c0c786e111461e1c19b8821070a079c41f80a1027a1fe2410cd2d1106329c1de868d009209bc225892507724d3419b92090732062c0cb84070f762b0c9c58bac831f211441081e7031e1fe2367d3870d9d1ab6b2b937a86e71ef43dd8d3e8667332c0248d2d0d1a329c148920d17de0ccc6ea8743023e1ab41b983711c0a))) (q (ReplayFast.packedGroup 6 0x144c31192990a69493eabf8c689dc70aa4771524b8552447c771c30b21aa3b8c16e52498c2a41fc8568242a4871124918d3dd046d485621d87d2a427426c8b65013ac4e45b2653c5ef194d3cc62848640994f0564653438f803a0124918826e85a30b4416b841487170e3c1c59012871b3d041c68f308123024404280148d27483c3494c1180c23042904c0a3006a42b2901d0ab23370fdc11649018bf21854220846d22e2532483f8243014642b2382c9010da21e2c38248d1808a23425a9c1cf16a50e4e8ed919b072547ee36886a30cad47c62f186248ae3144c3038570a38f184c95651918c1657443115187825640b28c2c0392baa122433e87d6a2f31b4c05384cca2b31d0c08f935a83e315240f8915891db17b44764b53803a011c03c4865827e07b4017886492af0efca82413d8ba2175c09e895695b31ef42e487bb0bae1e5c383867d0aa52b5656c86eb0dc62b5256ccad90dce2d4a37fc66f0eae1bfa2d1c04b0b4545d60249640a2cf55d445b5149a6c245249c251618d161eca8a8c11f26a9450600c82589987014c661513b860e04d2899c7370cca00ac16094e88d230bbc348804926465902891cb2f0e162eaa87ac69b0f4d43ce1ca8b6aa1c7050c86583f708d9433e27d90809cdb112420e85e9043e20cc73690f2a1770f146b750a58a32169c2a8508582aa086a818c2e305be028c899502588120fec1bd4f61819642ea787cf1b1c82073c7764ee38cf654522d2c5a50005383600691f09c13080c1ce81fa9c0b15bc7e6433d867a22a2700c0f9295937ee28283292c1136ee7f08dbb1f952de63cf8b789bef2374afe87f09be710641e284669bdb116c9dd4de39f5a076c7794de18b92174431f42f981be0be26eec56f1f2d376622990ea85f3571417c4dd7819e0b726eac59f1069373e3f595609b933fb47e684e91d653716080830e9b830f74a2f4dbb89d23ac26dbc7d927c536ce3f584789b5717b4289815711d9369e94090a49b47014c16e4d9f886651626cec42f1909315662a94ca9893167c6244d998862436a5e6c0f91799365605881329b231124b164d8d87ba0bda6c5c2650535362622384689b0f0fac1f082ca9b0730ac14490dc9b03527c6294c1b884e306a6bfc05308220ffc16f4d7b81c654a243ac875047135e63738c8a9aef3f2c7ed85651e4135ce0ed8ee2824f0ca40934cc78bd2331a6b7d615213a53ca6b5c41d2c95359e2f4841d2c91358e1e18f1a9ac34c740aa81ea9abb22c44874d598b3a32ecb0a4d55816231a26a8c7df23a935364578c689a8f45842334d43abae242a69fc43f220d34ee27986269a6b142cad24d318b3e188c472931c9a5b32ec8b64d298bd224da678c1572c85331e3118cbf91ca532a65dd1230c4532ce8b680ed09e64f9a658c4f5276532b621f86f90fa132a621f93ec981b1be46064ca7aa1223c429a4ca589ea1372651c5fd192f1f9437c9454992b1be465c4c918fca2372646c6f928753226220822e990b0f2c9744c8187b211ea406c425101a312a63dc56f1ec131de04b820298d717f42a949b39366317a425c84b0439319620f91fe98bb13cc4744c5998a63156472862898a31bac6454c4d9216428c6254c4982aa58da61ec6130b1530e63768f229147228c8124c338c261632617c45526d530ae22991869843185460ec5fb0c7930662fc86130c71305616080b298230c1c0814c0188b652a25f7c5c308d92f4e305844d2b1d2f3622d90aa97931ccc7cb4bc78822014c16f4a798c5e18cc2ef493f82aa3bd249dc33f086e509a495d0e318a524a61e795ba9247116c1214919885e0cfc1e58c00922f1df40a68dd691eb421468a48e3805a35e2050c65f0141231633391fa914740c42b78f3887430e8495148478da21b5418848458c96194438047b1808e1ec2410c71b12ca1f3695d826e8f67198435a47b1803a075403c47878a324d4c9ff478188664f323b5c6150c791c867cd8e4902263aca372c4290dca179c3e246ed8dda3c7c2b38fd68ddb15942b18f2c8dc3199cb2a46cf91ca1882356c5f70c751aa623d8473086a1faa32cc8db0c49191e3308c7e8bb71a5c08f8c7a8b2717e4b18457d8a4e4d7a298c55d02164b0a216c42b219e34521d7c61b0fd50dce2d9935e8667017c8d742f58b524d7a13cc68d023e1d0c62a425d8092464212cc11900924c920ccc59321ea45e20c7c1d90ab5028648f891d124a44144b283b90d1648ec0cc8cbd0a2618342f588f480fb012c00d81db00f1014e2168333031e09e405082870d560ebc33d867f04ae097403e80528333011c0ea934c80fb339c03e819904b2358a0ccc71f0f7e0dca03ec10b003e01f408c8113033230748168c588333127c67986b9123e44149158c21205a317203ecd6b1ab2127c35c8d5d118a247a029c0a1075e096c12e867f0cf61aac1998053031e09e414182870b92175c03e8d611a9a358c6ac82590332127c2a885da84b31efc38f87210e26359a03ec0a1075e096c12e82570cfe19ec03486ab0666014c13c8283050e01f43df82f504b2191c0cc8ca5008e15f435c41998d7224941dc819919390bd629887bf0b92175c24f855105ea176c323c71f06e71cdc39687131bfd0bd600f8d811bee37841b982f50b25176e00f85db1b1235fc97085928bb74d6c1b9c1cd205e3232199ccd300a7) (q (ReplayFast.packedGroup 6 0x15842af807910221c6ca7f9005111e012403c88110e36489c1c38c4f05d2499411e823b05d6037c27882910406071c9618139026e1fec058913d0ffe364c2f088aa90432084447c4ad1fc921861458fb4904317042978f8f0b2e3bf44108fa5004e12d424d8e531fae047c0ee804b273a137c4628813200a40048a383070e960a2c3158fb512ba259c18d8c5a904313c47d2869f004e19cc08584b11fe212d424d8e53026e3f5c0ee804b09be2314655900520024024368874b2baa45ac37e45c189623fc2297c19d1f4912a624e8fd6833b14bc729819d1fae12a424e8fc6895312a42e08fe48953208475e852f1ca606747eb84a909a23fe4744868d0e864bea410c52f1ca606747eb85c11fca477c2548ff88b8314bc729819d09463f5a297c52f1ff220847e38049033a3f5c2508fe5023e17043fa9005099e0adc92f90008a5f20847e3866d003a01240ce8fd70d1a44cc297892f04f24004174900513023f92410c01d033a3f5c4108ff90cc2125c13c8fe490430674348c49b1fad14be024868d11061c6cb3144d590ce0ee4468419d833a1354729965f09763f9226ac19d0d2e015400e852f1fca1354744802302320964333869105d2400440c90048a5f00740ce869700aa137c08f900522ea1a644098811228e1c6c370826d0a5e400226ac01d033a12b47e3866d09aa204443088d10dc2093c75e9001056e1d6226ac69700aa1c6c906826d200a0ba43a98718833b01547fc866109aa394c00e8279004606747f244d59ff21984666869719ea33e4b2f8fe510424d84447886110ce1c6c4b288f923b64694257860d1f8e201426a92c7a736144c9be48219ff2067674486610d2e015467a8cf9258e394c00e96630e36344c4418ebd05d204ac051810300be3cb4410819d00f1598e00e86611022218448e8077049e0c9c35a52c78cc24b1cb30c71b263e476c75e565f8d2e138475e965f1ff2198463f9341123a4c7c744565f89c23af4b308e89005a4c7c0948861266e597ab30c4d12cbf12d47e353418e86223a2e0c11f0d210ae600e8ebd014602c467a8cf900c2005489092090272050caea8f2d1f8e011c33680770fea137c40982b91fae44143fc923b1046456c2f584a50b1e3fc430285290b811d663ac918702561c0ca6480d8a22b1cb4343811f09be4d0435a8fd7008e249479683b92412000477e81dd222a15ec7f8565d83ba075c77e92091e5959662f885c0ac031104b00519b848208fc2e1919aabf71524aea550b801a00240e3439b874e0e6c0a5546184265094207524b85522cc2781c45705520c2c13e87bb087e3c0ca1282132a153c0e21f87bb08ae0aa4207915d2495398678181cf1cc12fd618b8bf49a5313ec69445718b3215c2168c05305a142a62d590a8a177106485d50858bde4212862c21121890eb620083ac869f0c6c1a75275809249d2683c6c71a0d32be3058caea38f169c8e353978862539a852c5f7214908360f7820c9a2f014c68b4d2180a63482372c7db0dc9364e9558d9297d709845f542fb917a0bea5fac44717e949a621c95fa8817102c9344d9b88565182668c42919a1341e1ed8d9a8047008c9cb435f80a60d7a2dec3470ef50bf622385bd09de0bf447383e51a0d351e6a38624acaf484c48455598f765562b2ac0b911e9538620e94e09baf10f46eb56378a1216e48db4eab85f23aaab18c5f32c3935262248d4919c930362208601181955f61df83372af958ae30491649b631074224860b1ace11a40888db0ac4f1fc48034c95887e3252755ceab1d720bbc7564db9883a36e2694c31901ca34a2b04c42312c157461ba83deab8b140c843d087227156ee22b83baab3f1d3c187558f89f2359aabac41d0be60872a99c7dd2c55329e2898ca693930f344e4491786fa245c1bd53ed8c2a090a9e4c507236d39e62d6864085871ab42fb93c8857f0afc74182c327da39e285fd0bf07d254ca6a8c5e71aa1553618b8462a3e310744209320a043182c2f484672c3a22d445e80b12136236c11c862701be13c409850118b3e47c27a0c4c1052a12fa644c6090c450e363008c8887173d041c5838d1e690e2e1ca838b20213d06810838b1e8137ae3058deaaa571c743b155078a121e62a74c6ed114524fe2cf893e88cb25444aa887b117e536c1f58464a9cb158c7ec54e1877e37c4a83514581c64512a2fc3372a9942fe62590bf1be5490e3078195248550f6104861126655076211952aa7db0b0473d53e78fe2441a9eec3231cf50b160ec8e48857f0b0c7ba82bf1f3d0b0e16282c31ed94eee1df94e49dc7115c1548311041e10f420a8345068e3b8c9d9c0c901a200529cdc4f509dd4e2e0478255052d42a63c990a8a2b71a7493d49c984e2456a4c9c0bb017228e24c7c9c9131e1b8c4c95387862254541855385889a2dd29b9cda106214dbe0298411178e0b749b5c74d13354d6e007800901a94d4e22a894e991f323c11b53438f6a17b441c5339888e0c5cad34db588920c746da8deaa65b116c83f53258bca1404b245323832a1674a4d5319863a4ce2974c45b01f208fa970c13f08d94b76375925aa5ab116c924509da13a45b24a5c31712954aee21985fb22e249dc23652ada1564aac60552a38c0e47c294dc0b102414a662ce8bd0a50302c48665277ac8a482461a525b883e507423452558b32) (ReplayFast.packedGroup 6 0x4012198c0051f8e007c46887b10a5d08f60028fc7050e3de43368fa5051a394c0138fd70096008c744801f0dc202cc80082b724be1d6480284e91d79009e0028fc7051a394c00f828b1f6a3e941438f790726204c40a9105228e223440286e101664cbc2939001056e4024413925f201a4014398846109423e941438f79000a3f1c97e8e8905723bf41468e531fca08f401382f306610e4e15c8efd000a3f1c1468e53003e0a2c7da8fa5050e3de446887b11d7a3cb425092091fca134474442b9800a3f1c1468e5305163ed41438f790e2a219c1dc807d1fae12843d6823d9fca394c08f8fa4804f00147e3801f0cda093c15b84cf2002497c80280351d7a4cdc0518fa502160ae406d4005800a394c0138ff9047a0a347c7423d804e3fe40028e53031f0a4c0834027847a3de40028e53095e3f942598ff1031e3f5c3458027072624744b2928509c23cb475e92091f4a4d047444393847a3de4330818f23ae3f5a11ec0270afa063c7eb868b000a394c2598ff1047a3cb494288d3124a12bc7f286b10e863e9211ec0051ca608f41428f8e847b00147298027027e07b411e90090cba01640c7886b1fad08f62a7913e831f001424e8e52800b063c7fc8691004e063c7fc83931ef20a447da8cf7007a12d479682871f1e04fc2588ff103c233ec26a8ebd00be48248568e8901560064002918b1022157438d9227070e072c11e91d126bd13561c98f79031e3fe41438f8f09623fc41488fb503c23e946898113272a21c225ac18f1ff212c47f883931ef20a447da84b51fae244c1438f8e896b063c24d8ff887270114013818f1ff212c47f8849b1fae205c804886105d719ac00e91c506a64db20c7c02707263e3c1758fd70d16205c80484d509563fc40c78f79118e49cc0f081d7123a3ed4796896500ca0e9c90e9238831f13542558ff107263e3c1758fd70d1612d4141935f00ca3ed4293818f1e5913561c98f8f05d61abc03680271fca131c26a854926be3de226ac3931f1e0bac7eb8fa50e8645421c9c393077224940138817201219749bd4393820e3e9493a8e89004e0e4c1b888a72002196c7d287372ca63af49048f2d1a7224744b2868d26be15247f8965d250a15821c9cfa51f6a1abc03684d51d120a7c00c82eb1fae012c9c68f79096a01840328ebd1e5a07541c944d58b821354175c06905d51706357806d053d14be79692091d7913567eb8fb50a5e12d403080651d7a3cb408981d509aa17047f8452f8d5e01b415044b59f4a0bac7eb804b0d16009c1418fb50a5e3a2400c8119096a01da2bec817201114be7eb868b0a5e3cb40ea85c11fe215f40c745c18d16009c25595fb1fca40045eb939c8a5f009c9048ebd022613547f8854926bd13567eb868b004e078400084b58772205c49284a9a51a4022175cfa5092e3f9417584991fe21aac8ac8027007a07840eb8fb51e5a04fc62183a7002a47241408da1297d0bae24b8fe509323fc4355802705d63ed47d2915903ae3cb462183a7188a47249c890aa85d7125c7f284991fe207848ac8fa484b30a147bc41078a5e3de2022c52f1f1d009e7d282eb1ff2009c7bc810704b23f5c022855d095e3f943a182851f1e483c8d24045820e12cc0138f79008a4d7a1c8c103047657fa022c2eb020e12bc7f282591fae011475e80271ef20a3c2938ff90e863fc43458fb5031e1ae4796891d01320a1404d92c31f1d096624e810785d63bf4729801b020e09647eb84971ca63e3c02483911ff1096672981071f1e01241758ff91dfa006c12c83919fca1d0c08f935884b3096477e801b05d63fe4255930f1fe109661758ff9008a3af40138f791dfa006c0838f8f04b24014340865d0cb6402480084ab0e9e1b447f886fd25ee1f241dc900d124a246a12cc68d009200fc177892f04b2196c744900105b2461a083c10720020bac7fc80271ef23bf41418fb503b615843458bd700f9041e0138f79008a3af41758ff91dfa041c80283070d4a1b441418fb503b620a425a410785d63fe4396930b004e3de477e81071fca125c2558fd71fe2012c9434107823e00040ed82831f69009e0228ebd05d63fe477e8027033a19847c784a91ca6135480086790b82247c8a39361020e0e4474482b7201200e4aea91870e0a3f9488a90048b83394c0ce8f8f1ff217047eb8647009645847f2938d0e5a3a2480280a3025630422e0c19d1f1e3fe441086ab060e1b4438e44d59ca606747c78ff9004e092439b86e110ce451c1dc891f0f662d4c3438f2d200a54d49c844a99ff213548a3891f0cc212bc7f28c7f095113569b0810725f23a22022c7fb0b823de40ce8f8f05d63fe477e8027008a23449c684d510260ee47449001228e249433c95d5020e0e4415b90090e0a208680286870e5a1eca26ac5c11ef23bf401384d50dc11ffe37082c117c5170677e85c100361fea2e0c5c10ff7394c24e8fd709c212bc7f245c185d63fe477e81130726076c7da82831f1e476c43883b92c7d0e4e1c985619fae125c25ad1591fc90e4e1c98f8f0226249c27484e1200240144a08fe485d71a4444782eb09c23af2175c2eb00be015c03180611e5a394c7eb8f8f0a5e3de47d284b50abf0a447da44b58bb6223a175c5c109363f5c7d288211ef212d472982871f1e3bf40ee801b0092165c67a8cfb19f2296c8c58f2d0aba)))) (q (q (ReplayFast.packedGroup 6 0x1ac635883c107862d1a358c9fd077e281a352c5f90fad1a467b092cf015d19960af8f608c8f00d4a9b818089ab18540dc8242805700ac26a4645835252b40fc80f101ea05ca1b1c7df06c5170610790e30bbd161618e91648afb1104afa457b8dbe1f64a1d45738be624da2b0c319054634746648cd08abf0c94ac745498ace158c7a24531872a15bc80b452f802a05fc0c280c92b3514ae06f95be8a2b10f411644e79fa6158c7f644e581f20c3a26bcf451ea2158c7a444d5900a19b498044b580a248a2254d2410fa51206113822907ee11862e182428727141c32043918d9253b21c4c5fb28c90bf627c870b01da0bf4adf4385883235221b2c50112890d8e3058db48663179c86742b98c22038caaf428d8bce4fac625425f866e209212cc5e70fbe496a11ec45b2ab1067612b8cb8833307640ea8e48831f258453b40e98eca1b443b340a18b5a47b2012c25f1af9008e14f8031053100060008fa4800b5814ab4400181423e3c0128e53000a3f1c00f80e9124a0ee44688ebd00c2008c0008fe50986132408f86ab031d00060508f8f004a394c0028fc7003e03a449283b911a23af4030891f228e33dc67d800109ae30547448f79014604ac8d780370206116c6d091b501ae0bfc21e8415028a0504083cbef0485000627880a11f1e009472980051f8e007c07489250772234475e806100463fe448f9105067624744b2865f19ea33e480081070a161d3c802868703323f5c24f8ff118ae3bf400081191d1246bc90488fa820f400427880a11f1e009472980051f8e007c07489250772234475e806100463fe448f9105067624744b2865f19ea33e408390050d0e06647eb849f1fe2315c77e8001021604642878e89014646bc01a92d502050006074891f000a3f1c0128e53003e24941dc88d11d7a451c0508f8f00024cf4b2e8fb51d120a0c97e8f78833317ac00f804b197a01dc272851302324cca083c6a5060e473a074c0a11f1e008c7fc80051f8e49e480286a501d2400436881990e3e041c1838716820f008c7fc81071fe206643a18fe5093e3f5c3458741201a18dc38f80e9000a3f1c0128e53003e33d467c8ebd11a2204c408910512ca139c19d8cbd0bd6144c2879333016204ba0ccc0230d723fe2074c1071fe2008c7fc80051f8e197c39b86b50d163f5c24f80e8831f01dc02384950af63cb2083c0231ff200147e39279200a041c80087370d71041e0118005004a165c26484c50e9e49ba050c0051f8e008c7fc865f26f6009472980051f8e007c0118ff90cbe09e47f280a11fae127c7f88049123a249438d83b923b64d3493a8ebd2cba3a22050c0251ca601240118ff90d1a00147e3801f19ea33e424588ff098a041c48e892518f2028438d896507723cb47da91db197a01dc0f985311d79041e0118ff90d1a009472980051f8e007c32f82791fca122c26291ad1a7240043a0900d0b0a12a203ec3630ee500960118ff9000a3f1c03e8f8f26f2063c7f284a31fae008c7fc807d1f1e1a347d280051f8e24740839661004a3a220c7c18f20023e9403e8f8f033a3de40118ff9000a3f1c26891df1d123af416c91f6831f008c7fc807d1f1e1a347d280051f8e197c39b86b52ca6247475e84d71d124c7c7eb84a301d3133c7f2407d80463fe47d2807d0d163f5c2518fe50e86129c7f880051f8e197c35c891f220a451c62b84d11dfa3a24142818e80fb3e940028fc700463fe4074807d0e3e1cb439b87430e8240148008fe5201a1b4425c8ff10332402433b926c80fb03a40028fc700463fe432f86b5020e3f9426784d120023a2403e84a71fae138475e92fb23ee0b647bc407d800a3f1c0118ff901d2197c35a81071fca1344744891f220a451c7f8819918ae402477e807d031f3de404d80b3056e00b446680992c09041e0028fc700463fe432f891f220a120c293891d12ca12e42518ff11fae066462b928520123bf479681ed10ca04fc89f8f7881d300147e3802b04b102763e485a0808b0d14a2d40278caa1c02011c0271ca6008c0c78f8e804f008c7c781070abe008c7c78049000a3f1c00f8cf519f2009c7bc804510da21c488283b911a6309403c8ff1039a076c0ea8efd1e5a04fc252938f1fae40248d286690c1a48ec2f5852b1b4d01160118f8f009200147e3801f008a230c46589651036309403c80771fe207340ea810b047a3cb42528fd7234a15749614045804e3de40118f8f009200147e380451fae12947f884a124563f94804807d0c8a1994136809d200101f60028fc718ae133c2688efd20020e147444045804e3de40118f8f009200147e3801f19ee33ec47b8c4f244e3cb41748387008a235440d8c2500fa01e403b8ff11dfa0734085803b027e4e3c80486692476149c0c2836506ee03a411ecebd02263e92074c05f07225652022c0231f1e489c1c48c4f05d223dc0138f79234a01148008819200a53fc7d240458c1a01240028fc7003e33d467c959d0a2617ac02288ad102620246128572813b0ba40118f8f10324aa47d240458c1a3cb40028fc719ea33e428984810bd622b4404857318ae3bf4022803b0ff2027407490ad1d79011628a87b913ad009e022802385723bf40028fc7050e3de4336828d1ca6007c1458fb51f4a009c7eb804b00463a241988813228e1b84059823d20020adc7f2925f09be) (q (ReplayFast.packedGroup 6 0x4d060c2801501920e3299ec51f0ef54bce00985212769482e21e920aa5ab0aa4866831325e64b52189c3db04a6020c1894585883216124abc41912ad4b0e0d792c2a66f1bec3cd532f8df2435298fca1b0b3e2e8a987c625122a22fc985ca1b1be62d623d8c5e50f62591c5c852f9868a556296ac0c90029034621e85c50a42145423680d1030949e628785428f631ec45624dd584a63252650cdf315291ec697c86171722300c3d88f7d25f64b5487880b10192531c12080df14362e8c27d8b3d063a37523d8d2f91722286ca5b8c0316b22e8c5ba8419078a178c2cf84450f61300ea5b8617087a083c28c85ff186e46ec6019279255a3284236852f215a101c03185df0b2a4c0626686550ca21ea297bcc2d2c021be43f852d5a96e4becb1285e525ee4c2c20f93010b3e4b54595530b96ee2cfc86783c3063a581a980d625083e4c0458f86090786351a980c41f063a18248b152f793f24bdc50e52fd88064aac8d552fb8c2e116c8558243036a368287ec5b121f94be6562843d045652a4083844325f213ec5c88b3d177e2e8c18e946b0bc618248b2841916b14be6a548443020e179c5c88b3d25ef107c96ac31d0a0258aa382c3bf0f061c12967c1af28154b36557878315294b0e0d28014a553124426040918b62024294ad1ab0829024600a809128e54a3630484f305194a1e248858ca50b27443ed89caa507090c0da8c2f08aa4aac21e81031b9a002c297964ea4fb032405785c70a2949e66018c249d4b10f47524c11982231a2407c60b101e37aa93ac3d121b949ce8129405070149b61b493932c02009e327802687430e848718cb5061908ce2268232a4b745e4ab55241802200240c2523d839e3c1291dc2af224148ae009814126a148a6a4088a72c01487e13f95baa43b0f343d5520d81764832480c45b1201483e0a6957c948f107420c8a46a41b1b9c26e51ed883614142f280bb0dce137446f88bf10fe473c1f5962ca3bf457c7f951cf81761b9c16551c98fe23f9a8e2c6fb0de6195a8dec3cd04a60cfc6829025243e48f41558165002946b630480e5234b1c2c9cd519ba1720c328c5c457288d45d63f493be9227041475d410788b60aa421e913f020e244c6d08e07259a42aa083c1a102be041a8b0c0b9109e20c498c515d8846087a8acc8e5227145462ef87790a491ab62da86aca29f1f643c0513f887a564a198c8db0661440e2f38627220650e284cc833213144ce0b580d12c9d2fd63738bf4a263141c3cc5115888a2db2871c7bd22b9405e129908ea023112455a4a9d88922a72468c5fb11a10f96072870b07c940361fc8bfc928f4e5c1458dd8910310c423a43e58dc6140c19089470e8e0f941f08880a01312b42a8500583ae3cba800cfc90c6e3ef27a2c4391e893fe62fa8c609fe3111c5974fe5855210f422d821104c2355c9798cb506224dcc07e80fb1bd217249344fd79bd2431c0e34fc7a246401a5f5c43717d6094c3788cb89f6b0f5c4af4fa59aae1e9a736c4252ca12a762228a9c86c7107c1b14db19cda36c4087811d2b7d36ce21984531b653e3e50585bb1f353de604d94d69ea3116c9968243034236827a2c5fb22e211b401a845909aa028c83f4f2da8d248248784efd8dd650e49db8c689d7b50c403d4e8988a20f4417b4e538c02325a6fcd33508f537c6308870b01da45b46d3d1312735245e21b8253067e245a6aec2531be1352618f844722c90bf618f82fc9a73428c4104999877a266268accb5299d344e3f487809a1f1f9ca004cfb9a86307a67cc449181d33de2db882687970f2ca444cf585ce42aa666c41d033e183c6474cbd88925872655c6d3220d2f8e22a861717c630ba119c1930465327e30b94c7048d31e67b090f098bb19c4337960098b708ac1fb94a882f305e4a344c57807246f24a0c22b28fe0fe41fb80cb018a250240ac16d262a221c7b081af00fe07ea240c481295605ac0af82e682f3185c28c816702f2309465094c7002a124440a4c258c2e14642ff820f048242ac90194c7080e49f260ac43d27f112060d594a92956120420083f701ea11b4ada8f6096a7185c173824116a6480a5ebc5ff0a322f5a608cd5d0c412fbe30b8c2f08aa43c4a348be3a412090a0bdc6010a321e4c0bd8bd78b5215525a9c0c5298d296e3048c5c93fb11146a34981a8720c5cac049678a4206d40b2928292bb18242764945834606b47b049419bf20b9c703823e926f466c173c0f505cd246ea5688f905cd244e22d8da1047d23fe47c84590bfe08fc85581b30b9e3d8434888f091f303d4a5348f78bce1f7c31248f1a2424962476c43308aa4ab246ac4410c0246141c6803d102e122433c960091a717e43f3863c91a310f484580c908da034496a48cd8bf21f8c31e48cb883a0f1494a8c60918f0ca48bb48c38b5a028432088ad8bf21fb2455c4872989223e478931c90e318542fd863e90db16cc31e486b8dbe5802432c507014121862fd863a9083025c0fd4829883a453a413c09703fd20863718d14903713c432048158c2e4ffa404c0e501c62a2a1c7c395071d20165da87fb97221ee63ef8bbe8f670b3c1af47b18c12351a3d6c3cd284101ee15483f9068a0b7c03d90d48eb32394b0442199082086238bc42b193d16fe2cf8c4b11da254c2df88db20211c5621e80cf21a91c1620f8d0f23a9) (ReplayFast.packedGroup 6 0x30bc9558243036a500c343d1ab2061156e2ad82f28cbb0a6cb26828089d33aec7d181131ca10ebe0ab8efa85e703fc3d8846f08620ebc15b854305120a3c25384b309f60bca1d7d403020a554c30b92ab1b9a46ac8cc8d5a85e73e647588f831ee23f2c40e8fba81ff1ec4237843101fe0ebc27482f30eb61d74366865d18fa500c349465d9afe14641eb83d107ba10c46178e11232e4d6c3248a890536095416780d5082a004c477958526ca4c5c2aa42f38f620ebc07f846f08620bcc0828543051e0a2436486cd0e9a13ec7cc8eb11fba3e0c7b88fe1009e198449744e98f620ebc3f280ff08de0f5c1e883dd0fb210c4532865d09e21d6c3ae86cd2b76444c248829b04aa13a463e95530c2e1a1a274cc2f09d11b36049828f23711a4eaa9861725561a1e97e90308cbb1ec41eb87070e3e1b241799142875f186c28783ae8c9347cc9ad8e66875f0ebc29380ff0f6211bc1eb83d107ba0bcc0828d5f0a860a2414780930f6210c415b85012a4e46cc66f8f7100260aac64392a5082a3eecac294ef0b210ebe1d7855b8c36143a274c7211c225704058860b101e189c484890b213620ccace821f04360f84211823703a627ba1d7c7b108de0bcc08287b101fe10c42a1828901260a541478d5f23721404aea899685e710c430b8c2f048606d46a58093051e4bf4a6380a305b903fe3d8846f07ae0f441ee843108be0adc10780ff0e3e1b241d785270bfe46ec601846d045a4ecc08280430922021c26285430e42315c3ad87551afe13a414180650b224da43b4855b0d26222408982f31c963944726832d0cba1a1c36688910c91222670a8ea91d6e3a740eb801d11891a4e75c81131c9d156e71f8f191f423e5c0eb868f0ab513a615b829b059e1054a25800109d222247c386931f01222634a89e311120cb24f1c2f905de3ae2274cfa11f2e13a475643af8f6203fc729846f07ae0f441ee87d9238613c43aa89e3020a4c7c7cd8fed075e0bcc75951c38f620f5c1ee80ff1ca61c1c364871f08de278c8a1c1050a860a24835c4fb1f323f8c7ee8f831d621974b2949e38c2e4a0a2dfc3af101e278a1d7c5bf13f103fe3d8846f07ae0f7430d83af17de51a487880c901fe4484043810524f103fe87894690f622fbc3dd84310c3655a407f8b1705a6140428787191f323f7c7588fe10e4e2022833d0fb2ad60b7a832c0e301ca2a4264fc013001a554c64f504b882a4eecac2858e9ccf54dc0e049df9cce398c4ef904aa057018402b829e8393072470d8e4103be392272ec64b25b517662ec93ba9c5f39740ec8e2e9e0b3c1481549979fba3eec7c18f99132e3ac2782cb1d20ca1cb48354b1d8e4e1cdc8334b178426450a544d113238616424efc1dd1e0903a63b280e90e3916fe31489092136277c305916f161a2c5c2df8b1c93bf277c5444cbb8c1632ec6f540ffab1603fc0c2558f85c619ec16e40d18a320342ab7cac1158e2a643048e6ca777175caa58414a63300549d980aea4fb182c31391619212426c698d16f163d2a1e155927c93bf2a3c54385bf13bd1ec63d889ce991b26d43ef89cc8f632e448b0965f0f621f6464687fb11ba13ec53a8ba3083a44e405c86091092213c698909b1062286c8879319158a563c59e4c8d8fb232343fd5161972255bcb2f87b10fb232a42fe8cad0efa1be4a1d843f22c20aa464a932f14ea2e8c5ac8037236a4eec5988b74a2c31ec427d965f0fb255bc65485fd0df250ec53a953522c22cf2ab7c7fb0f6143862f284db21c213629a1c33702a655ba326c6f70c9a192c0ce93429a6317a46985657acae1f843ef8bbcacbf597c5c84c498c123122b2fc7b12cbb1f845dd5657971a1f6c5c9533f90864cfaaa1ccb52a8558fe30d8d32ac0f03b4a0547b18f622e42affd657210542a62fe90a89117143c7ed424d8e3e0d3415b82530d920cbc7bd8ffb111619841265543855210dc16f8dd12a8557ee6ea87eeabeb100c80b55bd83ba39523d8c7b1139d56ee26384c50eb64d7c17080392371481628c858b00ce4812adac4451545567651e8deb1451566e24595938c1213cc2764d89863a36223d8d5930f6132ae65581888f631ec453a40dd81be0372acac7092a51564e20e85e9219e242c41989609b6317a46d852cda59a2b0aac7c43f08b63254997956b01b954d65ac9535174508f6154823cab0302e452e556b806e46d2aafc3df0d623edaa9ad50914e953fe20e8a7693c72acc54c8ac70b7e278aa76c033007a07eaa2fc79b0ee2162a8d0cab320f62dfa73fc3bf28bd26961ef86b1234125d620e8d4892c739fc75946bb8d7625d44b18153134939fe0868e7e99830f6c66054d7898e1304a53c6730911520615682e2a8e7192c2445447887a11b2a05c60b2b79501637993f9a68e58029f5c6d7140302ac26646b194021ac45b0429d853a4d7c262537386520c7459b4a018d6228020dfc1bf036e0052500d37314014ede5a38b8f0f062dea3d8c7b1139d4e7621e820f082a382c154871ca72f4ecc28a53178b8a4c5a9cac9b9139a1e0c4d453938c961a6c24484c4a71f26e42cf89689377179c2f189baa6871c743af47a58f4a1e8c32b43e787ce4d0a933c05324cd4e369bc8a03077e27fa9bdc41f16b54de61e19373878a2d0a2dfc1570b7d4db63ad82e0a6b3171c05753518552482a9a6c02f0719))) (q (ReplayFast.packedGroup 6 0x91e59e824713fe2e44612c5e50c1234ec48a88bf16122c462238c248f5f186c3d742479722091c2f28b110c1234ec4858833192d2c4622385e50c1234ec48a88bf162228e4612c31727e92c4699c8b0892eb239499042478bca2e443048d3b121620cc4ba8b1113f21be451e843f0f76185c10895f7264202c417182ab055a13341238b2896231be42f286091a76245445f890b1066111c53a95f70162467498549758bca182469d890b1066186c3f8897513f229049908c611652237458849758bca182469d8915117e242c419844712ea29d498588dd184925d64ee8975142d325e51e8c8798a62b3a63ec41d2a09309620e93211a922e6a5a9c0bb06324cea5a2c70b0e8d2c8648588332bbd27fe9fe87b093031c2c5c6479188761e443e8496782aa2d123a3c6e70e8d23c630b8a1d1302259c07a80f1181623c41fb80cb1b5126060bb94b7271a260450189ff141a27b43c18337087a033ca2490ec9297106c4a547af8f5e2c824c0c41f13012b36a1290cc92cf17fc30b8c250196480a0bbc61712ce05dc06580c505ce531c12041778c2e259c0bb8937298e0b9c5664177887205dc113474786361d1a590c6170f7650ec30090f1299245e42e08b528f5f185c10787ef0f5e180422090f128d253245a9816523761704979917927f12bae58286e316152b265758b21064e2b22575c32106322baa635d60f164931563049102959b42ac201935924050ace26582b286570ca4195832315990e36132803b006e0e32624c02d26992bbe577821e848b0aa412249278036249a4f1c04113c6103a544ca890e392416851890497c72f8c4c2405b80b6273a5f1c0ed133d265e06f818b22952416a049098903b444caf246cd8f4655121c7c657238a520207fc695071d016e3d880ff2802016a35ccbdb05520a0c139893d19724ecca9d9430865b48f47a9405b8f6203fc218847908a21154221847b077a016c22f82b70c360f5c08284fb103a143c38f86c9158a443430580e304723ab475c8eb510b21ae44508921111a0cb41778b5916ea0cdc0c983968cbb2efc9628a748c9b2d6462a8a7485eb29d46248ba2848f14642fe85de80b71ec407f805b2a460412117c60909dd06ee8d582dc81d3131c26182f50535016e3d880ff277e016c34c88190e3a0ab43d8843105be03fc4cb405b81fe1ec4218847501fe1ec421880e908f64f6c0dd805b0e321c7c366874f0dee1be4ab8879720d506ee3d880ff086203a49ed847b120a1c2438c864d190e55c40dd8e1126b654e432e825502fe08bc64b9513195908be2a184f10bca1e5c5628d150b2e4c7c5f184970aad06ee218861708aa327c1239599037619740298255252903a638480ff0f6255841178719190e2b142f280e917c613ec68a40e989461a8c074422f8f6203fcab089050e1210c438c8e530c9a31ac064913d1f6a2b142f28c7d0e9e35fc643822f09e234563058623121223846bd422fa63e2f8c28c85ff045e177a643d0df0d424842117c5ff0922161c890822e98fb1d9c07482d92c9931ae384811509e21d3c56285e51afe0b8c305840908064e7435186a118d62f8c65d91610c452f8e30585970b22062c0718be3046931ae562860b13f203946f58be390b6202ca944a89855a36924cbc29108f5180e1ee829e872b0f8411c424584fa265c2d2841481ff1ec407f93df0f6203fc93a824486bf30ac13e8ee2848b1ec407f890508a60aa4218861b21ba091427d8603072a0d7c6ab82611a2a24f21cac71f21ba114c15482e90862117c15b86f12b1a46249b7841517ae56140008a89050637643a6875520623e647908f8300860cb41ca916895130aa449e8cb90e9a533a378c2a908624704615874d05060b7a301d0dd120a114c15484310fd6143c3dd9559151256348c4860306be0db416e94692369180e22982a908620d2c87385759bb2533caae424581fe1ec448284530aea4254a6f861708a6090c0da8c2f01f64bec12282a90862186c9dd9351206209545ed86f1286224f426687bd17c600e42ef84150c064d942d485568aeb1ec461780fb25f6185c2298243055210c430d87eb0a1e1eecaac94c918061f2c37d85190b02552c2ba930324461302601c2a90862419a3e5c7cb0de64ed25ebc05f22512a266c18542920b010448289e38dbe465a4cbc34704fe3af2497c173040523161af82dc91231464635488983aa3d623c3c0ab29191da632790e88e5b1cb47f045bf9d9640740898e5e81ff1f643d8843101fe11cc201845508a2041444494430f0e13c43ad875505c6405c16f82550ed2026c04384af0972128c6e4931f11221924a9385bf002614ba448d1bb27651da627887b1086211cc22a84430ed216c4100818b158a182411b909b0bca44ba3b4c7b1086211cc278845508a21da23c3c7b1086211cc22a878691131ec421880ff08e6115430d850f0f0f041444445bf8f0e299498f85be911313ec40ed0651d6101467cc8f211f063eec7ee8fe100a24ae2117c22f17ae4ecc3b9945a806700cc01785528ed31da42f289f924fa2a323b4cac50bca203a179c51f05e51d76944858c8d27094c939455b894a129c960406b892201aa0dbc4c1098e00e4a534045836e0112179c7a30b7903fe07f85a901fe165c3d8846f07ae0f441ee87d905e613c42ad87e50eb617942df84310c2e) (q (ReplayFast.packedGroup 6 0x31544c4481d93a250e44ca42e38176287a054c2ef02fa053c4fa80a905c6207430b88ed263d20763048d3b1212426c84e42e38866016c64f84550c2e4dd412194b71ada0b8c2e2881c993f016c69840a98b2e27d4177805b02fa34c430b814f26ea500c22a8c9f0866083c02d92ad1b9a353c6b6964f015217240c2836d05ed34c6314890b2146242484d916d0e2d2a3e4c889cd125625e24fac2ef02fa182469d890b139e27ce419865c85c73f6c7f98f851f361d5417142ef829e27cc0be89f51a620bbc2198a8d0c361fac96b4a8b8c1228864728d3a93e705f44fa8d3105de27cc0a782ef13ea05f430d87eb0e32548c7d390070e06400c3938b3693e72a2c5478a21085627ca617cabf287229fa38bd14315850bbe4fa817d029e186c1778dcf1a622b12177d0e91a6227d40be814f21be1c5c61780df20ce115430b82430b2e167c30d87eb0e322e8c7d390070a320bbc40e8f908e2f2af45618a290dc6182438b50df9a6227d40be814f0c361fac86f8c2f25ae037c217864d20cd43a66988c869f6b2cfca1c8ad09a6327d41188fb493eb2cf40a789f50a1634c42cb8c87158a115430b8c2f01e2090c7f394c7011a4c7c09b851911c620743a8906a9a63053c4fa850b1a622b1422a8617185e03c412180992b66531a698c14f13ea43a2643d4b7158927d68d985e50c16189c484909b190e27d43058d30990f3a2464351b38bca1e228ccd3a91629465e1778f90a2d32b1c54c95311581458696b8ac4a28750e454050e9a1d244f69108ac4a25f4db409b4a1d943a58cc5bb50ed94ae58cc4ee50e98c9a286a643c3d1121620cc2288473147a10c464350df8c52242c8518a2b158e20845605099a1321332835cf991fc20bbc7c14a159c7e3bac0e78f1893cf279ca1c8a1493d71b8c37389ea95071b8c3738a8295cb1b8c3738ae485c70bbc7f64263a84a471417182e1055a46ac13186569db3295c6298ae68ebb1d742c54ec9a2da28aa6c3ca170b3e2e7a6bcc6bd0ec9306e5428c53145527e619386e70176361a0bec4f302f90bc6a5c8d8482fb053c21a85e502fa016c60d8d7928762fbc082861b17c63b64287874f1d923b7417889f9152211d493e42f185e2502c4c38319150935e60be8c1b00b603647458bed93262fb260dc14f0fca3ed430d814f0fca143c02d8bef01b21c6460d8d791671306e60d8fe11cfa1c2c05d8b04983725f44ca8c1b139505f60a7817d20d642fe2858fe6a13b45b4562506b886a4b5c7da417d829e1f940be8fb49af329046bc8ad09f6b179430486271212426c7da8b3d0d5337c4562417d829e1f9421a87bb0c36084422a861717de30bc12194b701be03c40c581b50d52531c1de906720d6165c2cf8ba30bfa146424388ab0bbe15440be84cd26ca426636d8414a0d718a4484890d11c2210c0f3814d045e22ac8358b9b02aa29c2455c5fd115541ae3858a4102aa2caa833c5e520ce2424840506791c2182450b939b0e1627e27dacabd22da2cda7c3c6091a753d4e58f963315213b8e4f0916d13e92d1627a8b4497c741945f14ecba3564c6275ec43d23793ad619391ce928f1d5c4a34dfb8fc237ea666c44d199905e62d481788ae70c8c2b945318ace14c2754c7b52cb134ee2f28d3a9a970f1485f4ac98c0e352a4ffc7dd13fd0cae564810b065508be279822e963b1cf458e4ea588464d0a733c50125a50dde1bb92669bd700dc9144dc9886e50aa6d5c3db1d4936a62cc92a28cc3198412844d588b213526d2c59b1b5511f6b2b847c9b071124ada4d7b887e4cba6aec05b175d272622b89c89ab30f5c38348c5a1ba0aa4229840f0862231217dc41b05f5119620d84649a97178c92a4c8f8892323a696c59d290d34ae6bf8d2a9a2b183c6ac4c978bd2188a63ec43f0df21f5a5b1c44708922a425a9c0cd026d2c4e22389a2961b179c20f8d4695bb17a420e8d4695430f0c63e40e98d9203a23d8c43b29721f4a0a7c4f3167a1ec40a78b910ff62b1422387e10fb2286c5dd8aa10bfa23746548b5916120f1420c8317213a118a550c5e50c164c7c69649ff8dc655e23d8c7b1167927de20e907d03a253ca3d8c5e50f62053c56280ed2b7d27ce304965082ef111c0bb4259863e1b8c12c49f1883635224f7c31f157924e615582ad0999241683c8aa091e32d8ca1c8adc8f63053c2f294970c4e242484d916d15511e2622796068e0b29d44958b08848f1114607414f829e091c3fd414f848e2e440a78c250c122cec8818ad08a2f106c8ff4177862e1bac12c414f9722091c0a785e50f6256b40bb94b72c4a145c3828789117a236caf786288f1337cc5868c6516251c164fb89f313de1c144f84517a96e05dc2f288f10bca182469d938d122a22fc6f9937b08cd053e0a78517148217943048d3b0dd3242c4198c868a2f111c51b85e50c12459418b8b08829f24144fc8a410bca182469d890b214620cc484855d040e41f49908c61029e2cec3da957923aa224c374876d0a2e24e43c449759aba242a482c4470bca182469d890b122a22fc53a841d08ce0ef49858bbf086e24123d7cc6516dd091e59e8b91048e1f644ba89ff0f5e50ec36f8b09139e2d4c05d8d4d105d25d63ec89750bca111c50d8a7516120c5c06088cb05ea23745ac49758fc21f6430485e5143629d45dd8ca90bfa4c7c5d189750c45) (ReplayFast.packedGroup 6 0x179485f88dd14ea1e146298af126422be285fc5e514ea1e146a74cf9877a02a46d98db702f62e445848cf914e936de3dd8457055210fc6bd8f03019a031c07b8015162e01126d9c17b0c3620143f784f3217d31460ef81e103b23bfc72a8f2f011647821d0c61b100a245445f94f3172105ee054845318a244443ec82f70c360e848618db71b6643c4058817b2b82437c99486df0bca2af427f86091821437e6db80a918a20e8430d90c31b6605ecae090f1016251a4a64845322221f64219820f030a0504916914282f743c40bd8deb21bd450e30087bb041e17949798605157a13fc310890b115e2a04874c6e718d136de30d80a918a20e84861845322221f646db8db3228630dc8745143a1e2114c88887d91bd6437c874d31f0bca58cc5ba50df88a64274139808101ee0c3c185964d05621c4a6d9c61b015231441d08db2a187114c88893fd0fd536de7448c50874302a462883a129be2b0c6db95c108a644443ec86b914b62a0235cc45305ee444421987150d721d346ec509d886658f48dd8f6087433144054845322221f643058d3b1212242c84d90a322de2dd4a6f845305ee44443ec84330742419e5df9439161136de2299111086658f48dd8f6104e603dc6378cbf8eaa0c3a1d0c0cf0741314665f8c510152419c1ae8db70151419ea6f8bbe9db32424485909b106645bc76c5013886a11d41fa4d558c1617946aa8a1e997f32fc5624d87957a33ec5404cbf94ea361c6288cbf0c162c2467d8bba997f02a465f85e516ea064c2798bd2997f0aa42188453079632fc78180f301ee5184771d559068a0054a12825505b932fe3058bb916ae32fc60f4ea98c1634ea6c3cd8701523144a6f8a769b0f2b140548c510bca182c6c38d3b1212242c84d883322de3b646298d4f16161f946ce4d878c16179469d8d55921620cc6308909213645bc1548d5516ee34c437c90169aab537c1e58b5a9a9f31846298ada9a632424485909b106645bc678cc61168532ce30587d90c46331c4848b5921363674643d16f16e931460548c870fb2500453a8c511611231605888c4990f02a46438704993f04cc09a802d01b5321e30484311a76242ca7d8a7487430aa449e840f2b1e014c1d04935926a188262acbbd1b0e2e7c9468b548d5322c4634414f91ca325a054cb3d0bca02a2074c6e7279d02a60a780e901522a3c3548caf18aa2fbc5624c5581d21aa453a8d29151d1aa607489ce8153053c05480e90d52016c3ec89cf16122b1418c82a318aa558453a4c55884e1f6c3758bbe8d5303a402d86a8900725dc6298b0a8d53273c6578b0881d3053c074843501521f648b0880304621aa45dd4bffa7fa29d2417c4ff1775200e0a780e92a2e2b140a780e92a2e02a43ec8803105e2ffc4f68c5313ba50ec87886df1dc602c4a338c6897ff182ca8b8ca3263e2ffc771482f9092426c77148038c16053c07480a9100620bc648931f188745b45ffd09b1212287e2798622905f1f64227860b105e45b442b88af143e064c53a827b28d211ec98f814d077a48c250fca57287643c44fac6df1aa920be228911114e9200e305814f01d202a43ec8803105e36741facb7507ea2c22417c60b13ea20bc56d83f5168527d621a84749007113c0a780e901521f646518cad0df24c7c40189f5032613cc8c849f59b3a2dd2401d4b3268e2d643058cc709e254aa3edcc5301824e0a074c0a901d20d723dbcb070fb62c0a1aecbbb0fb62efa074ca1b029e02a40748c8706ba200a3c2c4f32c690d7615187d9158a2dd422a86172ac2112c121847908f629d40c58417085e0ef41038c5301822d64424884f109a0cdc0a988b110862264454835d03c6079c3da87b70f0a136a401c0e9029e02a43e3c7d9158a548c58440e981d2286a26cc60b196503a60a780a909b21f649ed80e88edb182c5ba8a7507eb538c8b740e9943e0a8c227860b04122d645ba80e9084245bc19b931f10ba0fd467887b5174103a650f82a3089e182c10482310fb22d645ba89f5084245bc0c98337086617fc42e83f52c7a46ec23d92b319363d842858c4300ce4a9407444d99436053c0548a1f0fb231542178b0909b21db488880cf080611ec90c964e8edb182c53a8b7522de215c4198bbf17fe2e8a26cd5ad14ea113c5ba81930a16182c8b78857214622bc42f834d0fb22efc21590c309e6082475490130e121d8c36f87c709b21db44014c55943e08c43ec8b59161210c462a931f193e29d488880cf080611ecb27920b05ba49040c2828f00264d1264fc60b02a6590c5ba4c55ab5a27d250fc7d908a236748888a1b13eb29d44178b58931313cc663482f98c21afe909884884f750ec37a8e53071a30b4377916b086643c48dd8f610d7e09ec040829a85df10d43dd861708aa084428c8c910bfa441c3e985df0dde133405580ad037a4d9a0bec6df191502a6279817d015220bc17780bb167620d62f293d285df20bc05482ef00b605f40a78a1f134120be05482ef00b62b3a054c5e5029e05f417780a91312203c02d8a8f28c60c6405d89f5106a2b0c30b88ed26ea037c092882f115e428c26e86e713ce167c5ce483581760c640728834951f016c584498980b626244e68a1fa872440c4a986050c16236c314938f130a23b4547498980b62642054c17d05de016c0548989159e376c59d49899342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2afe41a89eb00b6186c06c8a3114fe02eca8f4a8f81761794629884f116213743738bba94ff27ac5474a3193d6273a50cc83513d6186c476c7eb1a6520d62798a1913d601c4054883517de2e4241ac05b0c2e2c244768b93136e02ec41a48ed88b623b417b8243263e0ef40c586291216243485188432872079c5d28157262628c250cca190152537c5c84a1993d6016c30485e50c4e242c4198a192206314c5394a19ac26273a4fbd4b700e10bbe3f287bb0c2e08442fe82ef28aa1bbc97949eb80e2185c5e680a893cf182469d8cf9122a11141e18d0c8e0b1c145df47db8836569c1f587da93b7142c496c099026d2416abe8dd718d101c60388a1a903f033c86647fd8e06279c4f58fde8e1b314c4ec468f8646106c992427d8a02440a0c8d103143105ee2f286272206242caeb89da80e32b1403881910742186c0bd819104fa01c43ec805b0152201458480bb0d1e1804a1d8c2d21e215f4a6494690dde581412387b122d60612347cb0901b239ec1918b90848f1c44a164191832202a403887d927c60d720c8c0a929be09f4305807102f6016c5848191048e2dd48b78857115e0e5668e8bbe848f1f64ab2419196121f6423d83d10ed9063653f86eb157d01c612380711d520e52038c18d121622bc2f2819100e202ec3738d1a80e305ec02d807115010646123807115790636038817b130901c6123817b0c3609f428080710fe258fa038c27d048e05ec02d80a90a02242484d860b22de242c45785e505d201c40c6920d15cd0636229890911c2426c0719529046a1c240c583d104e236fc5fe40718a02182c4878831121622bc48488e1213617945828d2f01c654a4ac980bb07d608d4090868f09ba207c0c8818d00e21c3449687fc84fb05ec4e7424782f6179460d89f702f6016c054890b122a428c45f824704fa1c5c2be8601088243c46ba80a5130a2cc4554890506462a02123c61b02f609f468189092136182c8b789f7041e016c05482470c0211048788d75014a35e45ba8d8788ae468a6bcc915117e361c5c8424782f6091a67ccb7722062b9a4b6c96d018225fa4fbc17b0bca27dc60dcd3b219e585a4fbc17b00b6242c4198c1b122a22fc48588331212426c4fb817b04fa242c419805b2bbd09f60bd80a929be091e48590a300b6419a0bdc27d02f60e8467c827d048e05ec6bc8ac49baf22cc44e4d798152182c3ec85e50c362014220943b0dde287c98f95510a161c446bc4cf984fa091c0bd861b100a1f64a1d86df121622bc9274a7b96de0c9453d4c878552375a297cb170a5d2d0622b820f087a0aa406790d52b1e438ca188cb5216909f613e8ac493eb03cc07b801484fb182c69d827d048e27d43058909213645bc5b78915117e05ec6438d9115c6242c851860b1212426c8b78b6f0bca27fc48a88bf0152186c21e82a9019e375c86a8b730c022d0498892f6968311246f9860b213645bc5a04c8782f627d43058909213645bc5b049f59d5202a4123860b13ea1124484909b0472037c38a845704fa083c0bd861b19f21104771833f245a1fc46434ee38152091c13e890913ea182c224909b0472037c38a8915117e37cc56b962d16a136de1389217166133e6305844919f133fe48590a320cd321e300943b108a1ec23d6c053048909f612380a913ea33fc3058c870c1634ec22b84410c021124305820f1212245484d88bf20f608e40c580df1b0e0cfc916827d061e0eec38887a32976579a13ec7bb041e110422b833f082a0abc916827f04fa52e46e387ac9b0f11249854cff93ea182c12380a919fe321e69d89092136321a67fc4490c1634ec67cc9091216426c851823901be419c38ac457041e10f415480cf0e2a438c628d58f270d28c65ab943915ad27d60bd8b90934b3644518424d9066297c5c98c6129f610dc5a4424782f6091c12683a1acba2e42126c24d048e0e843048d8714510fd65178d9114910e86126817b218509360bd8247015209341fa861b134a27d4457843705520e824fac90b072b18241ca43f58552186c4d28ea9121622bc21b83a184a643344fa82de850b0a14097424d81520aa40bd861b1a06091c22b87f1049a33fc863924b2ade03cc07b843f1dc50e5660f8abc849b115c154861b05d21fc467f8fa7049a10fc781955921c603cc07b834504c6509400a868504fe0b7474580311f22450472a424d8c36340c67f90c70bca09347db924b18a2037ca4e8b90849b182c1de924b01be3aa448483a121360e52123c61b02f602a467c8247049a1f644028ac50c1636dc1fa8a749b6f32546bd86f9195a32a4066867f0bfa12246db86b10f1a32d46d9c50b0ec50936562824d19f236ca126cac50c1633e40bd85e5015209346bd80b11a762424485909b106645bc52b95f716c936de7d88fa9099e142c7d6424d8152042c30d87ef049a557a123ccf902f602a430d83df048e1f644028ac51baa2374305931f217d091e0548cf902f60f7c1de861b021609346d98aa314562a141238aac9b67182c76c8d3a849b57ec7d382e9049933e656280a902f6182c6d98db719f2430c3ec90bf0c3e4c7c5c888dd0a162d641e28faca187182c69d89091216245484d8833117e577c4fbd07b13ee29d267cc0a91b6636dc305817b19f21f6485f90c311ba4c7a861c59704e2142c3648099099230a414d50bf8fb2) (q (ReplayFast.packedGroup 6 0x140467f862285f301c417a8baf0b3a186c4e7850107ce0be4365cc370b76222a272d0f111d90be603882f5175e0f9c2f286070b3a1894486884317762d647368bbf0c020be21f3c59d0bca13941f3464d986e2aca272c4e52c6644f2272d3a916e90f9e72986070b3a18944868843177e2d646d28ba30bfe0be67448b75032e0f0441a42f580e2273c17a82f914ea14045478b0885f32fb428083e705f229ac51c8607220629dc3f293da85f30be46298803210a324457c43e794ea17946a782f99066242c94c8bae85eb17944e78d5d0b3a14043038623121620cc17a82f9086229d496f93db07ae053434942f98b3a140432642f58bca273c6ae859d0a02181c31189f3121507a62ce861b0fca30b48ef946882f701c40f482f902f652d45c28b8d0b3a179427f8621121622bc17a8af10dce23a4634957f17250bd685193fd2b5a2e4c5bf8ce10a260f9a0bdc07102f63a2446282f50c0e16742f28bbb09fe188448588af09ca43c405890e91611139630d8dce85eb231422a843317562c0437382f501f22f3497491a70b864acc87f92390d9602c4032806718d2139418588b10db243944a887130e0250e434c88ff17610bd65d58b010dce2cbc17a8b452c7a24cc0588d4c85eb17945d5912316022cbc5cc84ff0c121d1c2cf893482f701c4b0d84330bca186c0bd84ff175e1674310890d10860bd49e691a7077a1faca34814d158a1674a90417bac3610cc30d8bab158216740bd8195279a469c31283bd121a4e843f548ffac024ca462b82bd0989231622a80cf1876593c2e182f7255648e41214835a1824aca386c0f90d710f2e50e8ac682f72b040bd8b3885f307a4038870d04221edc303859d05f2297c5c6929919f613fc4858af1198e428c5a4882117261eec1e5845b01f24ba415494191fad0f2e592861b0e322604b1342f994ea0f2c2f286070b3a18944868843121620cc03882f901f24ba441a818b2a1635046a780db291204bc1de957285f316745dd82070e322cf427f85e50c0e189448488e105f10f2e2f286070b3a1894485883311fe29d42f286070b3a189448590a31066081c6308821118a0ba407c83ca918b13fc2f286070c4a242447091990e320be63858cef273613ac97380df0ad24a7c000928905f120d607c843121ba470461590e721ca54541418cb88e1b07a42f280712c3620d42ce8625118a24244858a5f155a1c345c6909b1066428c63396331042577c06f8b651e062e4a462d61b12322b142f2859d0c4a242c419932302f643b476c8d3107c23d4c462821e9233586c2f2859d0c4a242c41988ff09fe4ea432643cb8bca33ec63083cb23323c0c9d48ada87972d6c1e58b3e91ff29c463093a916a920d6b0d85e517562e145358ab9183e2424485909b106645bc6308b6d27522d3a378c7bb21e2532437880c503724ba23fec2410d9604ba35cc459215608fc2e188f911fe06cc7b08943025e00bc114420da99208321cac4592156090c07890ad005e09362858136841b40bca3441e980e209341068b9108a644440f480f9179a4ba42e192b321fe04fc7b0805900ca32fc09a41e988a60bdc1de8b87222210cc35c85e50c36586c1ca859d0c4a2424485890d2136428c4218717032a58cc63381e703d2037c0a6806d08da04d42ff84f10eaa16ec67c830f074e3c8a1cad61b1a76242c8518453170e1ae41ca420d841a2e42378d0f1018a51a42208601041e116447c8f61224249a491586ef27f1083612685e500e20bd4a8b820d175e181c2ce8cff0c49083622a82f72ac2033c61d95ad2c9e170c9ba824301e242b4106802f225d0e565d6943915f9093653a839500e2093437885e5296a56bc312890b1066318407c845b0422577c154911f168e098421b8d5719691bc612683952a2e1c1407c95230de24372126c3950bca01c4b0d87fd2b5e1894484890b213620cc6308aad170a577c5a4824d26460654afe83e1263a46823fec0712c361edc94c859d29be242c4198c53214617943fe87171a9e2c2c48c8ed88ffb10c4a7d8d55158d1ede0388bae86b3396c1ac470d955a2c940bd8b84872b01c417a8b91175e11542ce84f3212a193217ac5e505e90d665b6963315710bd65628b3d175e05ee227932282f3143c73391c880e313cc03840a9940e1f84509407182f205ec1d08179015201c430b8bcd00b605ec3ec82f5086a52f217ac7d90f6e4a1405d95610e06186c28780d91d320bbe37393a282f3286c17789eb02f602a403882f514fe273c05d87d90c2e116c2f2835928761b7c63488af121632240bc931e86b32e4453a90ab01be15ca17ac2ef0ff605ea177c9eb00b601c40bd87d92ac229fc5f6835905de179417a43598fb255844e78a7518a6213c458839483230b041ac417b89e606440bd89eb106a1c344b58a17064647b2386c19113d6186c0bd850f00b620d403886091a76242c41990a30e1a28245f787fc82f727dc4f588350bca05ec0c8841b0c1225ac5018323143106464f5805b106a27a20bdc835140e02a4038883513d6016c4f4817b17de18240c8417b8c12537c0bd47db8dce0c943ed4a19888a459241ac4f3106a179451889f714fe106c1918b75088a58aa41ac9eb106a399c41a89eb00e2179450c8abf17de2c1460d80bb171a1b9c8408d0d9a9a242a60dcbef136d2c165f7805b15e1) (ReplayFast.packedGroup 6 0xfbc6a58d510f8a2da43be86df21c217fc65c889308fe092428895470ab108fe6c18ca081032ebc2808bc1122a22fc4018080845f01ec0388baf0a022f0448488e1047e492caa080df0e1208ba11fc267087a05ec03d8071175e14045e08915117e242c47585e51a2a08fc1428c3706b2348c75e837b0f762e921acc37b16550a1621e837b0c9908fe0bd823f048b0f145ac423f82f601c403d8baf0a022f0448a88bf010311ac18e8b3c80f7099c0bd85e500e201ec0408245175e181c2ce86251212243448a909b108622fcb0a828506b208fc4ca8517136108fe22d859d01f208fc855818b0b8633140a6880303cd0d66542851715450a16303859d0c4a245445f962505560f0c14242ab95ce2c4458f42858c0e1674312890d1086351c20d841f15ce2c2c0cb9398848b17949bc8191048a2ebc4d886070b3a27f2122c24503224de42f282850c0e16746a386251b06243442192e9031613cc9cc89e6850b44545b68467116a22f484d88db17aa2ae45e686051a7509160c893790bca58945d786070b3a351a0c8c41b08322b6a040c5e5010206444e782a9103d06460c889cf087a033c12286070b3a4c8c3128915117e0a147be8c3b044e170c0b282e70ff90a167a98aa320f231948ce831f07961be45604245819e349c21e8b6d17320d641e1859f27fa2ec47be822718ca05340b288b9267e24da040c19126f202020c8c443088a58946c189b1055203e4067830b050a321a040c5e50102181c2ce8d47083e10645ad93fd135902064df8b4f27fa56b45d88d4b173101ee133817b0bca01c403d8191087202045d786070b3a1894484890b2136428cb0a82ab130e20743dd824485572b1407c8bcd11f24ba42e185cf03661a44934408180f617945d786070b3a1894484890b122a426c85188bf2c2a0204155837f932a2c444d142ab91f20aac30090f1018a49a2155c8f9067e3ed45888b0b1aa20f349fd877d06fe03c435c419180e205ec133807b0bca2ebc303859d0c4a242448589152136225c45790a3117e58544e781910e1a2b120c8c2ab0bca2b4458a8fb508360f146f990f128d213cc23583e9016205340c884dc8557111c5888df315b502065428b11152101ee2f2843d0556181c2ce8625121623ac03d8081186e26f41bdc33f079a094c1bd93ad18bd01ee15585e50c0e167431289092136585448590a3041e0e5422b82a909ca261c4d6841900f62744aac834526a23684925407baa621f1403d89ca89cb2d049fe871501f245a21cac2ab0bca181c2ce86251212426cb0a8915117e242c8518395135a2c4c6f94395872a37cc22393fd2b5a2cfc6a58b2a872b033c21e85e515324ff4ad68b5b0a2a089c4ff85c3072a3152155c9bf0c121b2c2728b4f0103033c1e68253219a40941558dc7010209dca1146cb9fe2404407c871489cb37cc1f1c8bd11b634ea133c17b0bca01c41338501175e2f042ce890b122a20cc45f91390d960f8c2728a5711160f0c6328a411bf629dc6ea8a708d97042c5f680d927ba28e21f1cbaf0a022f0448588332272179448488e10b3a181c1f18a410f5e1b2a1f1d24b2a82037caca426794ea05ec0388267175e1794303859d0c4a242c41982f598a62c22133c5e50e8e13945d786070b3a189448489152136227c45f961511160bd44be8a2b1482295c154845b01f20f0c22281970616541413383e285eb18944858833086e107410f931d01620bd441a8443088a58946c189b116d20aa407c82112982355c6284835883a189448a88bf10690bd620e8625121610dc17a84452c4a53ec5bb42f58c4a245445f890b08ce0f0c17a8b769117181c2ce888b118b107453a488b8c4a245445f8447106b119c401c3c316e913969bc84e50c0e1674312890b1066200c2228cf114ad200e3128915117e37cc6a3841d149d139688a84e48e8f17943a3833f175e181c2ce86251212242c84d88332c2a1ebc40187bb106a28ac8628a40906b1eec19f845f0c36107410f931d016220d48628df7165520d6548840f218d200e2f286070b3a1894484909b2c2a1ebc48590a3067e200c5158a4114ee431420f87c50dbe35fa401c41d0bca181c2ce8625121620cc10f80b11212426cb0a87af067e10dc4018835086e0aa46d190c4906b1794303859d0f5e2cf2401cac729f62a423d7c44714ea18944858833067e10dc20e907d1a8e05341de94268e8f1b2c2f287470c0e1674312890b10661ebc484909b2c2a273c56280f924951ebe58a94cb14811d1e2f28b4f14d62a2c63046cb8bca111c27286070b3a4c3a272cb4f283a29aa1f3d281043d0be620f96510f5d0bd6851841f1aa21f144cc8d4680f71b7c03d417b82f62e42122cd05055e07c619f83cd27f606e45fe41e99316314c4b940fd962e061203dc2a908b210f410790d505be35fc0648245082a0c2c07e807a82f705ec4e7850100e20bd45d7859d0c3607c40f486ca83e3179403882f5175e167430389cf0a02188c486884305f2186c1f3860103d21d1c27292b30afa53246f596050a1e053494f81851fb63dc40c581f10a4e457c0f38fbb1fc60d4c01547478e8e17942ce86070a02188c485887915b62d5454c89f926451d1e2f2859d0c0e1404311890b10f22c245628bbb064e1b9c05d8421211a4c8a0f4c2f500e22ebc17c89cf03d20f9e2f2859d0c0e))) (q (ReplayFast.packedGroup 6 0x1b5c8cf48e9ac3e036c0b9913491570d140b19414914330a4150488b812e16dc101487b812a42da43bc43b27cd0c0620a8301077521ae2cd964a90cf115c6db438d88821804a20838c8d8b257c156878d0d89217604b8de490b31df463e48358eb61d54af382b11bd920be00a8173115520b60b981fa8af70a8c18b889b112e21ec45b82cb0af6252a412c0f1012a05840fc46f58dea1e6a40fc0cf05ce24dc0d38eca844f10f489f80cf044e05c40af89f4845305ac1144803928a07e2400c0c7284a4b0c03f82008ffb09540c347c59c0e08021cbc7f1072d0c4e98a83128f730f6c31547afa5d203e40d081a7284a05c23c4c271269e492c1ea80f701e64e2c00a448b8e12122a189c2a906251db642b8d5282e30254097416182c205c400a44eb8c0242f4a1b8397a87621dc616415199ca2164450885b1016067c3088449077e0cdc1c28151072e1cc48fa84ea86270c4c566474787aa543238bc0a302110fc62f887b50dd60c8c05d8d1d2666237c1f8887f19a11c56306947a86fb0f341be470d86160a2409a435d87a2429a19cc5f70aa90bee1fd82af1ae90b26283882c81d71e34a5d40e7887233140b28f61045902fe3da820906ba1bac18b82a3083e111c42b885d10f2428c41282fb29b60b2461f833901d6039c05f866b1002219c12846bf8d7e314a365c0c126c6314a1f6c5f107d90d7622383bf066e459c1ae46b98be61b9c0608c5327723292326c7e727c5188e1df8ccc8917122c27545bb8e663fda2cfc43f0df619c43eb4559887e1bec0ce45178552115c97c44e5ab423e42233c9d3140a05644fd44638e0e3ffa1f6c317088e4b721f4c5f113fd0f861f08c6086f7179cabc42f5ac0a53340e1427b8fca09ea0f8c3c50832118a03dc2f500f61f640f8943b0dbe01c45d7859d2afe13cc30385e51a1a188a0f8c2f500f607c43ec85e500e229d45d786070b3a13cc1bd43e3806a588a1cacca717450dee3118cc712162d6441988dd26422e8a1aec41b088e553217ac1f10f7201ea0f8c2f503e20e8403d42f585ea01ec3ec956100e20e541ae85e5175e2c2453a860706bf1e14629435d87c60bd60f882f506be20bc038807b06ba2ebc3ec943b185a19dc38083952c361794311890921362b145e18c670886113c06f884716790d7e0f8835d05ea1804038807b072a586c2f28baf06be140461d92d286bf0e84311890921362b143dd8bc318ce45bc22780df16ea0d7c59e42f580e207c41ca961b06f620bc2f28623121620cc17a8a7486f701c40f8835d072a20bc1bd43e182a64f5a1cac59d175d0deeb0d8baf158a17940ca86232322242448583e1089e113484d883318ce037c5ba8a75167a258478189ce86bb0d7403d425f832e065454d41f186f601ec3ec807103e2097c1ca956717210f2e5928c6b28f90e561bd825f172201c403d81f10fb211041ca8baf0b3a179456289cf032a140465d9191167a1134a7383d116e90e563ec8071185a1104300861b22224f8c959847b21e25324228915f266a03140e287ab04f64904a4a800114160a047918f850bba43ca12fc25f00e201ec1bd81f1175e181c2ce90bf00f601c4a8b81f084bf01c403d837b03e22ebc2ce961b217e01c403d837b2c3607c453a87d920262b120f8c7d90c3620145d7859d03e2181cab0861b100a11543ec8477072907c65d7859d0c362014584961b158a06541e581f116122ebcb0d83cb16b210845628baf032a082430d88050fb244443c0844308a22cf45e181c516ea0a8c42b8c9b04bd0f2e562861b100a1f641e5842f190a1db21e5c59d072b29d44c48b5886f701c403d837b07960e543ec8ca90bfa32b43be86f928760f8c52f8b7f02aa13cc69643e380f61f64a9143cb8fb2548c5c1439580f61f6430d952310090dee1bd807b0fb232a42fe86f9287601c430d8a0b0b760e541e58ac5032a3c8c706917314ba24fc5bd43cb80f61f6465485fd00e2186c2dd8a0b158a01ec3ec8071032a22040e28f22872b2e0c3ec86f9287632a42fe8a0b2c361794a6f8a6b15722cbc22784f32322331c0c98b4f1b3a2db21bdc07100f62b145d781950b3a186c40287d90bca13cc659919114ea110c888432b89fe0c94b2442a786560a9a1adc3cd25790d6630483e2866b0c7c5194259888e0962142c32715d9099e3be886b18d109161f08960845f065c0ca898283e330dc2dd8f23275207120bdd63b17390206279878880f701c40bd807b0a022ebc5e08915117e02040f88803050907c6040817b00f601c40858baf0a022f0448590a30bca3454133822f048a0cd421c8457041e07c44e480fb055e52fc3508fa4866b10e410787170f7618046ba82f9855e361a122c17b048a05ec03d8071175e14045e08915117e0204142c46b047f0c8c584422f810205ec038807b175e14045e08915117e2c245888b3c810305ec03d8071175e14045e08915117e167430385e51a2a099c1178081047e0a147f282f9100610f4154820f08b6355c7f28dfb177a4d4412987bb211e37a437d8da1270d0a165d7859d0c3607145518197186e16ec791423f855214045e08915117e242c85188af112e24242ce86070bca345410793791bf608fc22d82852ab20cd45ac86010832255c5b78c9506b631f2142d379050a2d0c6328b5a850b10f42f2841912ae37cc5bb83e907da) (q (ReplayFast.packedGroup 6 0x5b4372949b0316026c0fc4569a62615a45d7860b2b6e1894484909b11e633944c583db16ca25d45bf45698bca1b9458485690836478c19189ce8ad34c4c4da898b12520be472b93130dca182c3128909213615a22f3c60128761bbc3d843cf8dca179a15dc3cf05751b962cb898b05f205b43dc45e796122acc41286e5157e179c2f18ba48dcb182c5be86251216428c5c786e517152afe20d91e3064a2eea55cc5e70bc62bda559c98b28d60be2558d08316050be658482f900562b1254cc4ff18b10be653a82f9153236c4224842713161c142cb89cf0a16025c81083bd0d922a8e6d684c88e0b17a43058d430c490be63828a9913160be43058a212bbd0be621d83d905f12a6653a8a990abe2eea54cc98b151f514c5c8492988ae24a2542ca2118a529a604d8200927f24fc5dd4a3bac8e297a516d4a3145124a6138892892eb0cfc4e48a2d17f921de4ba8a68906b2bf42cc8af4904b514c4c5475b8056262ca298aa88af32b0c5548a81122226122b8c4fb01c6502a2b4d40716c111860cf8c8e85f31f94a734247842a0be20b8c5b124f6130a015c98b005602544c583db131600ac5e685c301f228ec22d861b02e210ecad28461048e1d6c41a94b90dde441a230c43b0fe221dc3e98677108e1c020b8c98b0056380422d94a90f56000430480f9104a28ec30d87ef02e2569405884f10bca189c485883315de29a423090b312ea3fca230ccfd1a02165c24f8fd90ad24b9a015ca3b08b60d344c58a3128d610e4443822b02da42f42e184612156062c81691f7006e572ca548609175e179430d87ef1caa3bfc7e48f7b005657a47f9402b8b2e44643128fb7121215e401588f3009615c23adc7d30eb61f5a53fcf432066159c81d4a3b88b643644c54a31961229d4a5189ce945b062c5bc421b8bd2529410d4269809234f41344a1da1a60cea50cd1892b2d256e4c2819512b523964728c96942f1b8c6524a11a0c63d7c2b29058941f44dc93d481f861e0c2c34c92e2865b0cb440f4a059dfe076c72a4a039eb215bc82a49ff884e17a410e49fd8d821b1c32b49fb8c024a4cb0049f984ea1b0414f49f1855210dc94b49e99ae638da05fc0bf19c90a9e1538bae928b1b2426342a7854e01c44f489f88d7f1c2c56044d9a4120802153cbaf054e2cf430d89ef172227e44a288050fb229d435f8d5d0df213643848db28d7f1afc58449458fbe01c44f8946b160e32bc4a28c8c93f327bc4fbcb3d13e71794040475da2261d724f8cbe91ab9203e280880e93df05e4562471d8e3a1a643b349eb82664fbc09b49e599da41ea1e3c08900290d3e2f385e315610a9e1d083c7054e2eec17e8b3c854f2e2c59e83c702f20a9c1a78a5d0bd257fa452ca81267228a21e3c179167a0a9c1a78aa9157a1b2c514434f869e22945f4807b14210d3e1e3861b13d60d3c3f98b8313ca221c0588703200627bc5d4817715f527be3718bf515fd27965d38c371416113c305831f13de2e521a7c60b28d60d3c03d89e5141e179427f89f093df178c8b1841b15f90d3e574834f170127ae0388945a62a05b444380cb018a3d84961807f07b607e23bfc0ed29d50f1e55a83c70efe27bc55448a597d201c23bfc61b1b1d0f1ea358070854f2ebc02d82a70c3646fa19ec41b1b690aee0b68887128a24320cdc449083e182c10485e70f6a16646d491e3161a526c484890b033e066c85183c71aa20dec452877f05760cf24f4c7d91901279e0cf8bd293a728b41928a3a91cb2394a5749bf8ca653f20bcc17916b1262621a90da86971de41a5432d865a076c0ea8ee4903f38e473181d11c5105e640f817926ae2e424bac59914c510a62148a34903f05e403d9221140d1f4660a8c3b227e057c2e3881e82f305e45ac46cb8bd210744c4417982f22cf2362c4f30c410cd618b833482f305e422f89750d8a0e8430d845f0d8a1fc45dd831f1f4d1b1636586c513151b2e22f898b0d960e84a358a750bd22c245dd8b11117a236c84146cb931651ac53a898b0fa251ac223841d16120c5c15180c1182e1b2c1de8249012a39ec14b82a12c3e57ca4bac45f0c3620144df81791316209453a8bbf12ea3e1a4e5c70b177926fe22f861b100a3092412d0bd110e032c0628824937b236c7c349b3a93e44e20bccb3d16b205e44e749898c1213e46a44179931226cc02d8d5d0c0e05e43ec88dd131651ac53a95e909f6456464b4179936635744c4817928d6181c18e84470bca13ec462916482f326cc18e898900b6117c30d81790c3657f47c749b39312262ca358999961234a453a498b80f6286a4c4c9cf08be186c402831d08be186c8fc492f974629d45fc8b08915313ec64442cd8b5624ba110c5f50f6a108406082cd287225244a988a910a20882401d47f02de200a166c6eb01820b34a1c4983834654924c0d1571a7222da49fc4490bea54ca49bc3f9256d24d67f58e4d03ba3bda499c05f22aa03ba3c7cef51dbe075c70d475f80ce070a34fc00b23290816046820482574bc415486f91af632b4654878d0b8e32d436e875f0ec652e434f812b061d1bee37d878f2c01246603f850b0b624aa2362c6f9202e02541ed86c51365209670385c50b86090c120840101ea0b9c6cb814a8fa352b40d488f9079e20923c8c50b0dbe1e443e887630f1a32d2486c09503f123fe6e3946891db) (ReplayFast.packedGroup 6 0x181c53a83c78bd2360217cca391bb629da155c1a9139d099e353927a84933cdc8148565204508867ae90610aca415a0d4c221033e06a45ba82f9172106a613381a9167a0fb458442218352099c0bc8b3d04922c2422582a3040e0882133c09501f206a409780b11dfa2c220d4c19f051a099c15581a916da0be45c241a9833e250414682ab0bca099c0158a4716d652b470088f9035218240788ff1115605cc00a80890c8a07ec1de85971a8d0aae133819f05562dd417cd4ad11f206a41e980f111560f1c32242ab972209243038267033e2dd4a568e0111f206a407888ab02e60054044864503f60ef42cb8add17a2111c374428da95603d40788173035616ac420426784ce2e444c48bbe84cf1114015824916b20be45844249833e250453a422986b2255a0cfcba3079e0aac114819f184652ac60089b715e22c942be94631725067e11483cf05562ebc303859907e205e413385e309e6067c310828d1212242c4878b9313a22c2c4708879106210841518319017603948d682c702462ef4124806d07ba5372133c2ab175e43c40589469029a144c2cc86070bc613cc310890b115e23ac133853487e3144c2cc86070bc600ac2798621121623ac1f88481051a367c5c9448180562b6c52d8b5a87e3116c10887bb28d21804a6490f12af611040a6815f1aea14d4157877d082a30b4b00936b24d908a61e782ab005606441148baf295652a460094b701be15f4221817907e2583423488b71176428c41884f3024a312c05d8b0a87e3117c2bd89d08453178c1e782ab0c0e1664289822907e213cc1468bbf0b32178c30384f30c42245445f957b12ae2dd2114c5990c0e178c0bc8229090115ee4d195ed2b0626c2240c5990c0e178c279819f051a111c2bd89d0845305e4a3490f10afa053405894ad2c4a15ec11443f189e600ac4d68adb09020fc4abd8b5a845326544d18229136118a63c1900a8af700ac0c8960d22c5067e4d1819f167d12060158191135a2b6c5a183232bc10f3e5d183cf05561204af481a10d2205e21e7c3cf055651a4a6490f102be03141738e07253e2e421e7c2ab09020f3c2bd8ba515f257a452d457b855606841e78b2908be05e4015861b28d243c41cb814d01621bc457c822916d10f3e15581a102f2120431488350af60aac2408629106a178c22f81a102f21824015861b28d243c41cb814d01621bc41e78ae68c530aac0d08179090218a4af48691a51a2efa314c62908be0aac0d081790056186ca3490f1072e053405886f104522dd2314c2ab034205e42408629165a16649468b3a8c53117c15581a102f21204304802b0c3651a48788397029a02c43788b2d0bc616641e78b1a8af74a3458543cf89e618844858897115e099cabe422985460c5c20c83bf0af6252cabe88b70efa21e48c7960083432f3497480f90b86173c0d381a11ec21a44114801486c7528c576434f80562b5a19ec3d528f10aae1558a30866b189448588332a690aae1558ba285f30efc60742ab8bc60be40bc8a752a1220cc45b890b1b520aac19e8b90855736a40bc85e305560cd485881a90c0a18942cb887a855752dc0bc895705550cd64ab8b1916222b8217cc5e3012a03e43048a75069e0be419a81352a1213c4a4f434f94ea300430480f9012a2e441a78363144254221b1c02b150a2b4a1a7c5e31b52242c41995f9025d0cf6611860916024f142798833121657a431043358056308c5a642f985761664304918110664f1458442bb80562d620cfc4fb0519066e3f593be817f10d49764081866a274a015c0bf03360aec040834d005605e40cf8ac3125628a215dc0bf13162f1405f8081069a00ac153860702f22cf40cf8a29114a2aa467d8c911579067e1a682f901031794040419b978a262a040c02b01022cf205fc34d005605e45628629069e0d3401582a70aba2cf44c583cf067a1dfc0cd8877106a1664adb82bb174202fc5b3419b867a0f3c1a6802b167a113c314834f054e181c4c581cd0c4a526c4858915033e428c45f836314c629cc51a819b14b90d8e15d88f116222b8a19ec3cf0c520d3401582a70c0e157459e833d0dca4bd42cc95b706c62e8219ecab916fa0cf44dd46e5869a00ac59e82a7079e181c31295b9122a26d445f8b1113210f3e1a7834d00560a9c2ae898b07b21b941e7859710ee05b463b43cf8dca0d344c586290efe00ac59e844f069e0a9ca4d818b033e0f3c0b6935d14a51b961a6898b0c521dfc01582a7167a1d6c372477f9cae29923adc55d106a32bc97a46e593160f640158b3d089e0d3cadc897902da026c2b4462980560d3c4c5946b0bca0d341538b3d0aba21dc30381790c4a242484d8ec88af3157443b85e52936067c529434f869a00ac0bc8ac5069a00ac153855d2bd20d3a1e7c3d912190d3e0158b3d089e17a43bf42f9805605e4540402b8056556c4c541719216428ca1c8ac680570be44c5857902e2262c17c857915661b9422f83cf0056186c3f9870320060d3c15d8fa715021d6c53d434f931622dc45e90a311b60d3c40a85970c5213fc617434f869e57acad88a7c8af300ac1e786e508be2acc2bc475b888a58b455e46e5879e1d6a2b4c20303f2165caf143cf93160be42b483cf02e3221c065816d07b6025410186c91a0e142c4fc848902e256922b4c5e50ad211244c582f907b6)))) (q (q (ReplayFast.packedGroup 6 0xbe404f80910b2e025c42e821b03624e1210dc5e90c1615a4100814d031658bc4ff419b94c60be404f82bb000e29d41ee885d031606c49c2860b2c5e542204fd5e90123027c0cd8091012e16c42858d35026e028c06592c303f6199448c849109121b0c263409181220be410d821d05f1086e10d8a752a5a2e8a10ec02b0439066e003809102e3186c0cd4091812201ac04f409185f200ac048409f8bca027c0b8860b177e201ca1c4171813e17940cf817106a5027e003819f013e1f9423d822928d207dc7f94229958a1c1453a421d8e0a293a04fc19f013e586c5dd90f10162179437384ff1821027e015821d16b2182c1148a6d013e2e6a114ca9914e9027e060809e843b067c0158a95156a181c2f28abd14522abc27f86cf2789086e3058a6514e62e84a529508839704fc0e540918c16179419a4007800e2e42010c6770f2d001e003821b012208741148f8708321794224860b1212245484d88bf20f608e4a79818b01be264457183bd101e543456740078436024400382fd069e0084195802b23d2182c3838b072ca22bd458187830a1613cc7f140218bca00ac8f4860b062e22f446d86250b2e008441a4317869e00ac8f4895729e62b8c57e8b07077a020457a809510050bf6003821b012200ac1c6943728d243c433285e5043a01ac20c807f0892182c41a949d2936351c06f818b077a04d410084b727e50876048834e8043025c0b7888b03f60ef4010421b8a5a024617c85e5043a0244347802b05fa0d6420d94f312ae0ef44d781b1043613cc29542fd8d1e26a20bbc1b1216d024610e8007005602441b1860b089205dc18b943905fa440c4a484f1213608e406f837f02690c5e2f2841b0892182c1cb831729e622d445e909b11b608e431380df09e2569218bc09508360ef41df820116e6165ca4e91e301be0c5c3a38b3a872f062c0d88c8f077e2dca0bbc60b02ee2d5a1bfc13300fe19920bbc2fd02ee440c0af816b167a13c44fa95a486c702440cf8ac3287226f44a94091800e0874035d46921e2199403f94c9018a4b0c0af943711aa16c40488491098213148c3828b00d50cae0b785ab18ea496401c80c52586210217ec44928720bf44a9859711b623da163c4452c51087620d819f043a0c8c9928ac4843b273c163819f000e50dc0b79259043a586c2f2844902de0caca1c82fd12a6165c32c432ba86e2efa17ed4390dd62524649909b077a2792163c19f158a186c2f2832b0fde0bf41639484865700ac2f2819f000e2b1430d839705fb57a4a4e80df1a690b1e2f2841b06564e8a10ec0b11dfa2b0a10dc02b1352255c4d7950d06fd02066268da8800f001c04041e9889e2c920d1c5e5101d001e53a80070346037c2f484f32b7d068e53a852d033e03040264159834622aa09dc50107e1027e0ac821a800f067c003813b09e6525c04f85e90c4e242c419836303d1027e4b9809f144904ee0cf8007027608743058db109e60f1c4c8421d8bd2087417195f7055720cc48590ce843b18242f4897f09e6360209dca2b12fa027e2f28a3a81032a2caef40079a6a001a026c5e514522a2cafb40218316323a003c0071716008430580071642307a010c481000f013400380210b2e08747c3402194da013417e8021083a182c60f89091216245484d8833117e41ec83e94f303160202010c60b0056027c5178021183d027e3058d91117a236c60f404d833e2af416387db0a59001e17e85e5009a182c3128915117e242c41984492936062ca4e8527039a001c20c82ab1a8e41f4040c3bd029a33da026c2c7033e0f3a010c4190892242448a909b117e41ec4ab808108d1001e026802b07ea41f4afb80210276057404f80068a5b067c54042fd85fa2e42240c19f15511186aff8b3c85fb0be417e8b0914ea0aec5d184492a1205644198db9116e0c5c4ab8b3d1a3e2dd21f6c3bf08c10bf617c83ed0bd21204296855f15e6420c17e8909122a2b2c84d88bf20f6255c0c5874715bd157e2f495091066242c558452d85f20fb4240852d173610742f48d91064a22dc6b3883309e2365410f452d883a1124a848159109220cc6dc909b116e0c9483d94f312ae062c1de852d2a1a2dba240c02b15ae00ac2af8b50843b10742f489091216245484d8833117e41ec10e94f3031605341de882687db28d417c83ed090215ec53085e5210515ee1f684810bc6420c53644818892242448a909b117e41ec4ab93f50103062c04043ed805629245228a2f064a178c20d84f92c910f3e55e8a9915010d4e30486c485f3067c56242c7833e28a2155c4490c1610648f186252936351c48a818b077e22fc040c0810e8e26945b741bd830e084c94741a997da3a620cfc1a9058e2ebc0cf84f318b60aac1a982f90c2e06ac90385ab0a32163410887bb0bfa15fc1e781bd1156018c055882e879f185c0d59207042216ac28c858d0bfa1eec2bf86a70f52195426680ab29550d4e304848114710be6a5182f8858f2c241e7819f286e0fb4a3f822b0162105c4ac860700561794279857b0c420c8c31391651216243c48a83eb088a21e48518831117e0b1c092846b06a6037c3e194ad16ed18866ed8b928af7376c5ad43ed879e067ca3f80b1286e06a44ca881d13a2254437586a8879f13cc1f683cf0c0e06a4240c5e90056265456d83f18eb2189a1f6ca35079f) (q (ReplayFast.packedGroup 6 0x4efc04887b681831ed45df406b972202445d7861b100a0dec3ec807100d629d4304812b051a42a42fe85ab158a2d64654817d08922c243be80c118a62124427884d213622c444c907b0472062c06f916d09b62cf423f87471122483c5ba412b81222ebc30487d90c3620140358a7506f6087c5ac82a7025610ec58487911915087e5c887d90c3620140488baf00e201ac53a8ba32a12213c458884911c2426c1bd85b10a16025c10f8ac5089208e406f84f3026202c463484db0dbe11fc3b1848b0981087e0488baf00e2025c30d837b0a1616c4402806b14ea2e8ca84884911c206ac30b824101be276cacd81b680d701c49fe806a8343109c2f280c1043e213c4588853040e06820ffd2c328ba00520d0c44d03fe275a048c98b1b820242054c599194d02461d0807b14361f649df807b14361f643fd844b11ba02a42f2834d0c0e157453a95e906be2c240958091167a0684562444b9316142c22587fb015229d42fe817d0fb232a45848c53109e22c4303844f012e187c2cb8a75161203042ae84db08fe132426094b124fe587c0338e9b0ace39da0bec7d919522c240be87ce889f1f642fe8ca9161211366298833121617a450f444b815229d42f486070aba57a43c2953487eb119c13d896687e3381c12043358c9649ea13dc15302ae2962054c98b01520fa49fe87d909d502a63ec83e9287630b430087bb041e157430d80a92a2e37e487f92b3066a09ecab4814324b50cd63778334815301ec50d80a904620fa43ec943b0dde30b42ae861b066b186419a40a980f6286c1f480a907e22b14a34815f299205e448d87d9185a50ec36f877d16ea51a40a690f1016224121f8caa907d251a40af94c905ce34d21f4c7d90c362014198c07b221a11ea0d0c5e5188502a63ec878100f60cc43f083e9185a1df40d080a9286e51a45cf814d09e62b220d0c3e90fb250ec616807b0342157430d861914361bbc19a433187d20cc43ec943b0dde30b403d81a10f02157430d8619140e0cd6a1b946b06690fa63ec87810ff50cd633b8601041e1e6c8be84cd001e004c63c43318fb21e041d041a18342262a189d0bb155d08de026898a83fb03d494f8059026901fe0fe820100fe05ca0ffc52909b505c6592844b16c90136003804d27be001c026878906620c4c30581710bd213cc3138b7517220cc4484909b02e2339430582370316242c4198097066a41f41de814d03fe0e5e2d88bae844f004c1134331800e01343d78ac484fb0aa422b8f032ab203cc07b81731c11013659e89f3009a0934562404d82e2001c026834d167a0244554839719822af2026c00704fa2e4459e817108461824198804d02e22cf42f48007158a142c22380971a6a04dc07880b1019a587470383bd10ba2eba026c171167a108c303804d066305c42f484f306622eea026c607012e001c28583e90b2e16645628d35026e013407880cd077a1f121f4c171012e17a4312890b106648cc8ae42598a16025c69a813701be02c411c922f22b901362858007012e05c42f48217026e04d405880cd018e0134b0e83e901ea111c12c8b2a87d3381c07743cf863e2602189c44d08922d8213ec091152909366cc800682e3001c0b88a75012a033c12642598b6e20b2113c3db02c237220b8c25902e2089a12ccbff000d089e003827d0fa230ec5f4822727fa178412c831308c22e2a189ca93154e2aaca4b8e6c84b309f4003822713ee09f400387d1157a001c61d85e127fa089c5f487d104b2106427f8a8d0c120cc212ccb3d04b22a5a13eca5d14da0c4c13e85e50c1610641e783e907e213cc19843f19cda28fa1f4c3cf0c16001c27995bf0c4e037c48a88bf12ae492c7368a54879f182c20c83cf000e182c27995bf0c4e037c48a8f03117e255c52b427d8c1228ac13e8c1e879f13e41988a40862729b41e783130c16307c48590a307d229ca189c3cf062637c459e4313879e292c00385e509fe56fc06f8f030892186c3f888dd0af2001c1898a6a879f001c0488a2884fb001c3e886090f5e0244484827d11c252b406f91a5148109a600e8268858f106416343c78bde4c321cbc7e10d950bc632982f0871b0ca4ae2437f8e96251a1bdc3a1176907a622481e886c703344f843598426145a11ec21104790d4e3ef837a854f0d34153434b82920d2a03dc1cd00f50d3e3dd87ca866b107481043318fc23522195c5c719550c5e21b869285fb084c97942f98d4e4e4a15dc7bd095109f648a88bf14be10645208a57063e0b1a048c7af02f1001e584809105f2182c00384fb2941001e4e782f90c16001c04885e907ba025413e84f129060aecad24091800e02444ac8a74857702c406f9621109220cc84d890b046a18940c58dde84fb17a43058627121620cc4ff9621029a02c40fc8997025d027e280949e81232c245d1819f0056027c048827d05762efa13ecb57152a182c13e42bb98960cc44a9419b8d7e2a4204fc0072aee2eec04882f90a0a0c9c04f90f10162178c840890f1062451204fc091013e528c536409f8122178c04f85050c16189c4858833125d027e048819f145902464e78007013e02442cb819a8453520c10ed5a504371364101419b812e142c69a813707ba025c26c8c76813f02442cb8007013e00ac0b883dd28d2057c8788f61071a025c1008065052d027e00383dd0336) (ReplayFast.packedGroup 6 0x22d4451889f01c20e642b2902681c3460c2988f3e81bb17ec30a820f286e43c4a6487e3282230b49f0943a8153001c01592bb1721027e1908b8a812316e4610407b863e271a015cac5013e01ec5b1802b084a183c4e780910b6a51fc0588b3d01c236d418e88750fb2206a048cb3d069a1f0438380e101222e8a04fc0051576001401587c100f6117c40284250c1e270c6da8b3281231e0c489407b80f625645d1802b00f625644e7834d0f821c1c082878320ca3aea03dcaa9005601ec4da8b230ac22bb203dc02b224a26d41a687c10e0e4edc59180e1122500ae0158b3c80d70ca48bf402b80562b144e780e11be9013600289c2805701343ec93bf171e01343ec943b0dbe01ac015943721e202c44db8b7f15e213dc2f5842109ba33241e5406ba86e01aa026c0050c1a041403d843312b202440268bb7158e2e945f187e9041217ac2898c6d1e6620e43b68b76809b2564082860d158e2cfc5de8ba517c61c6410489cb00990246abb810517c602443f38ebe8123001438c850f1766271476a8b3480f72e3c08290f1286e02c4035807b0fc650ec36f89b7155a2dfc5f185130bd613dc636943c80f700145c4406b820a18345568b2516fe2e345f1871904121c2c026c5130bd64694631937c80570014a088b88800f2ed4002c007012204ac002806b005601ec154898b009a116c10884371aae098465a83111ba21be42f286df01ba181c27986271216428c09d835329fe027a03dc13b00f610742f4809113160374035802b009a001415480a9121620cc1f3413b8122262c5478004825701ec2f4809113160374303806b009a0014a29812b130e2ab428089b2825701ac048898b009a00ac4f1807b0bd201ac048802b13160014a29861b009a037468189cf218e36c40cf409181222d6204fc00700d6274404f818e8123024403d89cf017204aa040d16b25c901ee53a800780f6286c040800500d6001c0838ac4810302042f2813a83470fb45ba41798552115c8718cb502f1067e0358b650a02279a0bcc2a908ae438c875827f0f5a50c416f413b84120374035857109f6038c86783ef229624244708607112615ac4ae40dd80d6001c0268d5c800b2cf403d800480b7055c0a98a66800b286c00281a300d60932002c06b009a001c6ae80051722037402d412b8bd201ac155915c80b701ac02689ce800b00140d1817900d608dc2f2812b000e3574303805b010213ec0cf408180d608dc4e7405b834605e4002812b0102016a095c5e500d608dc4ee896b0c1204ea040c5e500d608dc0d18179000e357430384f30c4e242c41989cf010204ac53b8423031d04ae0358007046e13cc30d8ca306c90206035823714be57c42f4809f22b9016e035823700b600140d18179010228344ee896b0c12282c280812a810301ac11b89cf034601ac00382371aba05e4303833100d608dc02d95e90c4a242c53a88332c11001611a8005034605e4035823700b62ebc0408ba2800b001411ac2351435067e03584470b0900160d1817900d608dc02d85e5175e181c2798627122a22fc00284191b12273a002c5e500d608dc02d8baf0c0e13cc313890b11d62424470835f177e01ac11b81a302f20d34878837b1ca6067c002437b80d608dc279861b06cb1c6428791831fc10d7e035823700b62ebc2f28b9314122dfc4db860128d2001c2cc8513235a053429a88591719068e0358237034508d60358234866317a42f18a6683472b144e78b3d00d6068a153d1c519710a364d59139149903b607180ec846b449400341a18e4e45120a7c143030901c61ea8983276606b4a48405b80d601c402d800681bb111c18e83648153181c0358e670c4d024611b806b8c3602441bd814f054e0cc40d0898b0fb20fa4054806b046a116c46e8ba314ea2c24280828d0ae603745d7433186620fa20d0c7d907d2053c054806b046a06845844235995a1be498d823c80d701ac56240a980d602a44f7406b8122186c1bd806b0a020a9a035c7d907d2053c46e82a700d6179411a8b0900b632b437c92f12bd21e34a1d8cbb2a862cf211ac3e9046a0cc60a7946b131508d61538a75295e212484d910f03430a9c0488a7500d61f641f4814f01760adc06c8c0511ba06820a7cb590153186c054809106f504ae0a795088153262c11a806b0fb204ac5848d5d195a1be4654877d287617f453a80a9174504ae198806b139e02ec1af823507421f64a1d86df18d2237c45f812a87430d7c198806b139e29d4a578833116e04ae5c88d1f064604ac5ba41a18bca0e8430e81a116f50e8603589cf295e20cc48588a8872b501c8878b6486630d7ca6f82358c3620141af914f046a1fecaa4835e846b186c4028331175e01c453a8baf18460d7c5848ac50bd201ac4e794991092426c30587d901c6501c11a8b7503163ccc1e9900c8663370453a82a70bd20cc4419890b14361674454435f80d60d7c6ae805b0fb20fa465686f919521df4a1d85fd2bd20e5453a412b877e04aa146c60705190d7e59e80911612108430d8805054e1f6418c82a306be50ec36f85e501760b2c43e88b31a350d7e4cc82a6866317a4a4c94cb13d90a9e03589ce81db03b44d0428d8b322392120ced71d4615bc766412581c604947198234843f3b5c76985631d9905f602c81c282571064a2840918fb20cc2035c7d900d6))) (q (ReplayFast.packedGroup 6 0x10f422b827126a2492c05181bf06b6033c0ff8a1b0552083caa0822b1afe0b7c20a829305220d141968185277a2ed2126d24b2a8209c41748387049a10c421b82db05aa09f414d829707aa286c130827f019a041c3f690e729e209a40c191e1126e42e42d4828d9caa40147f94269a3ce402c8018f911caa3dec3318268850b395477f81dd1fe509fe130824d0862041c9259541049a10c421b82d504e209f414b8261050a0f5450d83bd082e02c4146827f12ee214c4aa8821177509fe13f8833116e11ac5dc832913990a3605880df051a25ec537850306521fda146c4170e1229b49f88978850b297400391b5006a00e41ea90e50fda0a141fa93b70e0e041c78942858b66155c873879684fb028c094952684c3093416a924b014609c413e952704c109fea8d828c84fb093416a924b04e204a4130c6c90535093692580a32a820aa422b824d04b20b7c0ce8037196a0354a9d89f484b31b7c37b804102f10936aa0924b04e20aa422b824d01ee5184a128345082a43948a98d7e849b028c9ad9539236a549c81882550473454c337829a846f0aa4aaa90d4815317ec85e80a8846b002c0048363021108ae33791528413028c06d416d8216020e042802b07b636ac0b68baf0682221c89f80c927664b0c04181f883ff02146d5834125a9069e2fd8cc48113022400340bd8dce3e7a044cbaf017a02242fc9636811302f49e193e50112106c06081ff14ea081c5ac8bbf167a2dd45d182a3077e0cdc9e381a6817b022405e8a7504121ae45dd42098b72503a05ec08914ea02f40838ac5127e1f6c5dc40bd958a14345df8449017907fe30a8c1328de1ab20b7c063259502265d78005176a2d64044816f03fe2efc9e187dd27ca589438f87ed16ea2cf460983bf063e20345d141ff81122efc5ac816f14ea1f745628b090c460f3c5ba8789167905be5ac808914ea05bc5df85f50f6a18549f2820717762dd428683bf066e1ab45d18715034f22546cd416f977e17d45628bbb0892183c12c41518dda381400040bda906569405880df12ee48bc68440b5aa5a2d9a044c16f16122d640028bb50bf2069c5d78bbb14ea17cc27a9637158a37c459e808916ea3394311838510ae1cec41988af194a55d405e80b502a1069e0028bb50bf22e8c5d78a752c6e2b14224860f2a6a56ac4248b75213608e406f8f0322da2cf2044c005176a16d40ac8f0313ea03dc044946104f90646a12813682df00145da9411161102a6054800700562ebc2d786130bf605ba054c0a900562ebc04281a68153001c87885fb010a00ac5d786130b5e233410787bb299244742ef8511286e273c0ff819117462b1458480a9177503860708285171507fe5568b4916fe2bc45c684210151069e2be94aa8237396480e811b1d19063e2df8117023e385a042c085087a51640c7419f887a46ac9d982dc831f067c042913300562ebc6118d8d259e10040c781fe83473f8c728811f1f45067e0158396831f0414543416f8c7a21943f64085800e17ec0158baf10ca001c04285fb00562ebc30985af0fda18f2042c02b175e001c5f8843d0bf644fc115908b0c2616bc8c294050f76003c0158baf041e133487e8491010a0be42628c5d1a6d00ae0158123a8da001a06ec5b9279102460839002805700ac5ac406b8c2a3d42015c02b00d61f643c0806b0fb2001c06e812b0fb202445c88ac51776273c0918b74825716e41c940dd8056001c03587d901ba347c083cbbf17221f745dd40dd88ae17ec1078441286e30b4a1d86770f36438c038c2a905f501ae0158d9f000e00ac0358b9100e204ac4e78b75158a0efc08380dd161104ae5df8901158901c620c812a80d7001c03593e517222b14003802b08ae01c45df89cf02de2e8c8928911161105be62589492136443a09dcddb15d901c62fd820f088250dca0887e305f60aec61686f5287501ae003807100d61f043f68b9101222b14212812b8c1e068a035c071000e2e445df802b12022b1487880b1005624046c184190c1e273c1f6806b16dd048e194838481c30ca41918b0280e3001c01580e100e21f043f687070c522e8a070c45727ca17eca1b816f0b6a08aca3f87ed07f618f42e6855323d619f43cb90e7299d01c6003807101c243c45df40e1800e03845df407180561574038908a81c300ac138934f28d211043dd845727ca17ec2ae820f1ada0bec6ba88d509d60c5487180a7254214942ef833d188a18bc3188837098101c622b9541217201c206ec3230dd602ec2329438815313f405d86e70bd63294a1e88df07e621fc75a402b800e00aca368b5880572cf401580a9139e1584584402b805602a400392bb27ca18540e68bf1224a44fc00783f101be2e445d180dd063a273a06ec5ed0f0617ec4e780e10fb221c45ba84f101b90386ac18b7481bb144c306843d08da03740a6957d112a2274470889f11b213b446085650a690376002843d0a2a11b4058814d2afa225444d889d11c220c446c84ed0246168c29a40a9967a273c00380a9177e00aca34815f069a0374878943708821eec2fd86150aba083c070857d1aea491c05385df13f6009e013852481c351a40af94c921e250dc3dd831d0bf64f9430a834d0aba083c5f894050192069c38c84cd07e2177c03080630a4a1dc461687d9088e15743d58b75066e0efc1c582c703ee) (q (ReplayFast.packedGroup 6 0x3d1c72f81d720810ed6376924286a30d445c643a19fda393c0eb8f28873315548a686a4872f171498243939fb23f9c26f90068717152481f437b9e4e0dec72643858a8e58621bdc1cf1ded0d9679481cf1df10d8e1b18f770cd23dba1b1c66d0cd63f120ffc67903fd0d4e224835286bf0784791435b8f1e0d6c0e781dd1e450d6e72481d31c550d563718cb110410d4e20f8e0286a31c2c592434785ce491a040c0810cad0cf62e392b48667171c92e4331a62e519218dcb5102ae298217dc5190a420612177c6130b5e234a103c5f9242906d632088ad0c7503062c193010bbd02f661a80f101ea4d4cb2282d7018206d428482050e3e04dca12870316120c6c05e40c1986a037c9a982d705b6030412e871f177e2ebc8c18a75174617c43068207258d0b6e30a950685af4f0c59e42cb8bee21b2163c427288a0b2a086ce4d1d06043475b42ab9e1e38ac0ed8ede83bf0aac4f481e103be3862155ce311e92077477042a3957a1b8c56140e985de2baa061c0e9146500164c78c3101861b9c0024269832a065c54f400384d2084c1fe821113ea03dc1a88003275e00d49bf8a1b050b31c45ef81cf193109a61ee845307fa11ca130cfb11c9a076c77b425da576001a11cc6c9053d009621b84152b8e009406680fa83ff00f424441b9963a3c14399874320e504b637187dd089210b207dc3f9251503e67f485651f9d03463dd843b1a0a116430a82110bf20cfc32a86510daa1b6c3d3961129824a4c1e683b4819f4aec0544005800a2702061c00513190066aa080cf0186098407c8f79143603449259541003209c406780c3054608dc21883f905520b5c096828f01f624dc0ff89f50a1e42e42d687ed020e1e3cade8ff281f7115c07d81b90fda041c11c41b980be283c0e191890a1211f43f9825c81f703ec0dc425d80be070c8c4810b1ff63bfc72a8fa72006249c7ec423985d201144fa850f0b5a3fec77f8ff309ca3952096c457070e411c1d988690fda041c85c855d1fb234947c840f9aa82006413880cf01860a8c11b843d08620fe415490cd08ae08ac25d82e10522411c1d987ed020e0a12068d54104e2033c06182a3046e10f41fc82a9219a115c07c822b05c20a4482383b301a2478207cd24b2a82033c061823704e20a8c00c80f9087a10c415490cd05d23de40bf9189025a142411c847d0fe60b5c7fd8e551f4e3e44801865b0e6e097207cc0f901f613542874019819e55040618271056e0ba41c3826900320a5414782e122a619e415582c71cfa3dc47cc8f8326c21a34857826a858f0b1c73d84d11f290b1e3a184f723250aae7ee8e8109a23efa00cc26904e2550406780c3046e10c411c82d70522006213cc4c706e6130a00cc7ed020e3fec72a8fe71d163e9c7c890030cb6006413c42a384aa024c11c426984e209a412a8093052d09a622b8271019e5504061823707f20ecc823843d08620aa4866826904560b843f6810705260a160688a1b23c209fe5028fb684d3115c13883f90766411c21e84310552433414f82990136026416b825723c247343f681071f6e3f9c7fd8e8b1f4e402c8018eff0e6e04741aa89a684c3558c170423984720b820ffc6a10a8a01143d3417981f61352068d0e703624a82061c0cf081e0aa4aa0924b04e2115c0688cb521c610c40bc874d0e9e0b5c3a580c301f60a6c04984d503fd030e1388457019e103c154954101a232d4871817905ae1d2c14d874f0e9a10c45ed8c47068e4e74866924b27d6030c04c9188818709c4604829907aa286c1de829b00da105c04c809302fe07fc3208597096609842d9876f04d213dc7b88fbb1fc6030c779426992f235844dc41ff900a3dec7fd8e8b1f4e3e448a48fe682f3115c067840f055255040688cb521c610c45ed8c47068e4e74866924b04e20b8412a8179001e004c07d86c903fe0f541478a1b02fe09fc134893703860a1499e850723de1c1a142c7ef100a0a12134d5910f4609a493d84c684ff286c9f582612b221e8c93d82690ece130c1b987ee84d31d54283880504b109861a3893704c2070c383933c84c30d1c49b91b10aee070a0ffd24b2a82033c0688cb508ae0d1c0bc800f002603ec13886cd208e347c0e14179819e0b8412a954101a232d41a3924b04e207fc14887530526411c09b817883ff033c17082552a82034465a8347249609c40ff9047053e02640bc41ff819e0b8412a8457081e0aa4aa080d1196a438c2188bdb188e0d1c9ce870f219a492c13883d5051e286c0ff82610ece1fbc26a8d5b026e05e449b87a504d22eba130c2e90eaa09840dc89370f4649ec7458fd91f4e3e4472a8697228109863aa850b143605e48c4817f04b33bfc126cf2f039e39520ffc7d9059220120bcc1b921a1034637b929c819f492c051824d041e10f40678259033a05e2067c24d26a2033c92580a301a206e419940d184e2115c1ad824d1d12098406780d1175e07fc50d95410e12001c468826916b209fc20c90bb158e4fc4560427fa496037c5c98b8d155a54c442a8c6684d326d44d690bb130909863ec9565020d06fe3f693cb0fd5034622b8271049a4d4492580a3037e0d6c21e80cf03fe5504068943f296e1fb4083826104d2558c65c4269800a09349a8924b014606fc21e82a9041e033c02991af00c640ac8e585950c262ed2130c005049a) (ReplayFast.packedGroup 6 0xe6e13d963108c90e5e009801102110b4e0038419087e1eec10893530c2a03c407a81370c7e509406684d505a60e5c200823b07361f5c16c834f02860e0c1da85b907bd0ed60fc8a1b0d623c3a1cdc419087e1f2416f867f073245f4129879a87331754266814b06f24d1a1cbc211000e55640a293ec85a7100c49c90ca82d305a429a854705a505a60b48134868727f4150416982d20b4e09b8419087e46120b4c16905a653043c986f318be257c1a189fc82eb03340ba42d3800e05a41cb8419236e10fc16980cd06a10e5e10d813685a7001c20c91b702d2503421f8137018e286c31d81c90ba6205c0bf87d70022050416c82d302125564182829682d305a409b435184aa05d649e869e82d310641cd843f230a033429a80070b2604d41cb839902ea27d41ac816302d20f7a0bac135073610fc29a80cd0832001c1cb839924121f5c05082d3230a031c8db86df0082164ca06810900c60d440ba852c86a3001ca088719029a0ef4a068a1b11de556422e83a507420d4489183b5033514d620c843f0fae1b7c02087d3000e18bc09b80c7230a14dc1a7439b883210fc1cd8547230a04da1cdc007281a106421f8137230a205c29e87930f1614c41cd94650a5b02245c8439b8a620f7c29584c707360a0c296942500ce1392296d26b068a0e8c296439b887e0a6ca6180690736098a298c0070fce3cc2296c52b098e0a6c03382cf0b4a5562295c43f052227f437991fc87c314b45368b510be614ac1f0452d800e50442968195174d14b60039411157907460e881d903aa388a295c3c5171514a63a1872c8a2f1d0c7fa440f9f3e103c7d045158e6a1cdc7cc45119f3a16ec7ee450f9cca076471a450d9d562cf2227c50d0e82113a286cf3f0e523cea285d29124f60c2a13dc1cd04f50d5e3f483568a0b1d4496584c68a034b2c993849483d731840a981ea89ff047c08c8e9289f74f0c0034073815601ca27ccf990e563e82279c4e11fa513c605c933089db54e4aa74247848e55b2275c3cd122d0b8e171896c89cb0d6c50d44db9cde39ac2b28e7089b3388470c8e1d11fa389a245c5651fa9068e032828b09160a2426c81a5034604dc09a80a311c600520d1c48b09b20a2400394650c261ab42fc83db139e1c1c1b481a287130e2400344d9800e122c1458289098e161c2758861074e019427281c1002647cc26d84c909b20a0409b91ef026a453406d830505fe34ac00183de89d70a2424584e5074e01940e09189000e02842fd8649022a273a272c3a70516122c26c80650502139447192fa89cb0a241d3800700ca136414093c309bb356c4e744db842247cc41544d98512122c145947689530e5c003448ba52212061458289098d0d562fa835487cf1f8c60c436997462d643c18bbe86972d445dc87831735025e2848096858716bc0fd4025a8c20092056c0ad082908de87c8ea482931024a0f40af855e52fc057830b21ca439c476400387921fa4229894f08620aa486e800305ba0a0c11b830c8007503403e90dd07ba4c4c0c182a908620f243f48453129e087400195d5069619bc28480990992130c2d68a0f0e19000e86e83dd14360334a06807d2626060c154843107924f0c10e845305be35fc1478283061a0c2c9f5800301ee27d420a912902920b0a1a5ca1b27861b7c37e80410f7e211c369922d17ae04a41a582c394f20d6a03ec3e708a6445c1f390dd281a0aa42188453129e08742fb85090b66541c1cb85d10ba6105403e855306d20b0a03ec485090e23bc03e855487cf16cc1f3447d8bba286a1f3c50907ce0fec1578099026a04dc07b8c0b08f911fe26f8f1e88fb47bca58848701b5103e3928f9887cf14241f393cb0bee0f24229894f081e11f4a2985b50d5a0e5c2aa85530ba219f43b9841508e231da23ec3e7279611f4009800d01b624b223ed1ef043a4f0c0e28a1b07ce114c4a783c90fd24c4c23e870d13ea022c2d9835a88fb4f0c0e28a1b0e0602641308f0f15aa0f045728b6e84d309a45d5444d81164e021f3c44d01320f9a235c2650531113601a844d213a036c00980f3262605fc28495a4889b114ca0943c988f60f741abc3c9043a114c226847907f611dc23d94012222253c9e182e90216286c04c85091cf23cc409a8137038a16cc0798a0f0e0e036c2618017006e0a2c36487031c5a0dec56a91e508c201dc408871b189e3e3477483571ed511a62328153082d119653181571495016e02d8ad68793114ca0091110132142409a813701e60f22230cf1f039e3bc2227c7311ec511367988453222211dc2d9818288971cbc3a287390e7e3e847cf90771f39087610e87d9274d10963ce8a728843060c29d93c087eb193cb2d421d843a108438f83f508a609c49d783fb23350d761ae8006843b3a2453a800708a6253c5df8421043a20844a988511ff2286c1e992ed03624032210c00707a2429c5dd421da7522d6204bc5b907d2025c10e441ba06a1c9481b44198bf2001a20bc1551695103e10a8003193d0fd61e883f487fb001c3f48bba87eb115c8d383f904e20eca1f9c69d291d09ee1fa827b14850c6e5a8815306350fc6775811f1de50aee3e9910705764cda1f7c41d109636221f6c3cd12750fa604b83e78a1204da1e7d043079e414439a904e879f410c1e7872b20990f3e392904287973d2c3928f4c877f))))) (q (q (q (ReplayFast.packedGroup 6 0x2fac12a8b9114ea101489887d9177e2d64a7080b4880b116c9f29175172208445f5941118262efc5ac8b751cfe2e8a11fc23f1721100e01c84c282070414081805f2c890f867d98e4f03aa3ca21c5c4d7071640f42b79048871715941c54219883a08621bbce411f5e075c78d426386ee098a1e7c5fb00564fdc5d743c19ad24c821dfc42b08510ed65098a6d17162d445d3815324850b2e32082cb095e1734964437786ee31ec838439b8946127498443999fde122c79543939fd2159c7924245848a34ba1c7ce951d2e159473b43839d2239d42b28e8e86ef15942b18f6881f303e479241258c2204920bac1752b190d9689b850a866316bc19840d181a2001a002c6df000909ee13d846686a317c450b4239813208e2044c45f011105e60bc932c844f17f411340cf8216033a115c74b045502a608580a882e358940b842f18caa0bc218bc4192bcd0c06a078006817b02f40034207840e001a16bc2d7000d0bfe326800685ab1064b0842d1819a2002156c45706010aae7638ec31d3d060634f8397030105460a88c3884c7417c82d8f570b22159c5d7422984c6271a0f7d0990bbd063640b84c482db11e4229810482c72a0c0c6404d8e0603a44c98e82807f058c0b68497093a00fc09a804c80d30bcc31d403f8d0200fc03484970d56076424a41b983723c1418b841a83b3190c0504163a6be05b4029803f1056125c24e82ab06a214fc0b183652159058e1a8853f0556014c01f882b02da125c24c82830d0212741438383060e0c1417f827106ee09940f7816303b2286a0f7c82b00d200544fa80ab009a0bcc2ef41d986ee014c0a08b1705a20b54218876103b20f3c09b89c683b307bc11481d9055a2d421c1c06900a600fc41582ab06a214fc0b68497093212741b2810906fb46dc0034365814602ac2ef82f3026e01321a8c283093a12640e942ad878a0f045af42ab89320a0c24e854d03a505b624b849d1ab60aac01f82ad0216286c816816d23690c5e782872b0e6a40e2179c6ab00d2184c24a42bb85b21c02156c49d092e150a155c49709320a0c24e82bb05560ab4169818f831e3e4a156c2ab092e1264141849d077e0ab408f901f03ae3cd2169d20903910aae15d84970932127416981ef0a860aac90481e103b63c2a169c497093a150c24c82ab023e07847cd42ab85560aee24b849d1ab5046e08d84ff1c250aae24c8283093a07240cc82aa855b0a0c24e8e408557482471542638e16268a021c0070a12010a02cc059244a42240e141d38406072450d41d183a60744155423583f61392097d179099a02ac09741df86ca393a021c099008506ee288852909f105a6a1281ba826302ac0994045a3062cf2021c007083205a4021804502624c1a0e9c1df1cc2074c0eb8e1e826305a40218419099204c4022852b044f1e2c68c413182d2001c02181310402089c02284190992167ca06843f046a098c32a8651071e52c406694f684c7132413185510f1627f2131c51b13f908d620c94c10f26094c62f86f30aa21de41a141d98e7a1ccc7b281d920dd08a671781e103aa3ce20f7c50f03c22222098c043044e04c40f78228844f01140f9d1ef000d04c602280070832010c8db940d087e38340e291e10f260cfc129837c808b05a402184c903e601148ad8134808b010c20c81690992001c0f98531236e10fc3dd861328ca124431c8045044e04c417e86550de614ac3528317268d04c6a309425038204c41a889f523561174866904a844f010c00384190c2618e40b484c903e61244a3291b7281a10fc0c18227284a06041a88130844f001c30984190f760bf40a08655055a08d2022c043000e1064309863902d213240f9869d09225194a0687bb044e0bf402283450caa0ab40c182358a5645ea113c043000e10643098639236e10fca12826302620d4417987c90d0d07ce0b484c1008704d4003940d0832010c00180f301ee2d4c00a81f328ca089c29641f3846a010c07b80f3000e000c27d801506b207cc1ef83b50b5a07120f9c04301ee03cc00a81f328c210fc15484190f76571c18282bb099a177c29189fd1ac90aee02182a9087e1bcc4ce423583e603fc02180f728c203cc15484fb000e503420c843f0f7607dc0c182351afa005485696030bbe133436986a507320b7a0fbc5b9000d07ce07f804301ee5184003843f00060aa427d84190b9a184c31791070fa604dca1282d906b20aecaac830503e6052c16981f7052d0b4eae8829683e707140f98296857710fc2008341057503fe2d980068087001c2d98042818f066c0ca912280870b4c02180c701de001ca0883970d3e253ca0685b9143606045dd8b91167a0c7c50a40438086031e063813680870b4c1cb869f02d2001ca08841902160adc07781091c1e010c03180ff0fce30c4228813705b24efc3f394330e32286c1c9838304d211f42258fc687073c7c26f8f2881ff117407f840507062f64003940d03020fb21c1c007083205a4261859f0b2e5034a08810b056e1eec3cd93470ede1dc426683b70bbe16e42d682910c5e286c1c1839308960f821c9cfbb1c8e1fd47b84383800e504438c839281ff10640b484050802001ca06843f056e164c3eb87d30fb218bc22e8137069e02c416c829707aa580c1c1845d08860ef41d283d514360e6c26c836300023ba476f80ff1dcd) (q (ReplayFast.packedGroup 6 0x7449ff818484672ebc0e287ab0715030600386130f76503404285fb041e131446a91c72c720304007912c80e7001ca06808500ae02941ef807309360a7a039c007281a021402b80a507be333c03941e3800e1eeca0680850bf6184c24881e3031b501417e934080e7001c039940d010a015c05283df0d62286c3dd88d10bf60634309849103c6501417e956883c7001c30987bb0bf6083c37d8519044e53142ef8657099644820c6c007281a02140e2837680e7001ca0680850b6616b424a80112ad1015e003801906b25034042924b1e5a55a4003835926a2492caa0843d28221eec10782a908ae438c039836521720edc0f18c0b000e10f42fd8057181208b423682d90b660634b0041e385221a64153412184f2001a089c2bd022501ce00386130b4e01ca052ce89000e2344562800706a2029486e9401281a02141de87d908a6253c9cf80b12796053450d8d1305520cdc61580df08de04841198b428243078c5b885032a624ec4090446f96b6078c5bb4337800e4e7c06490dd08a64f2c21e82a9051215a45f08b1683c7064c19b81e32a1e20fa1a8c00708a6253ca0689cd000e50344d48007281a50043ec8d13138e4e7c058953112a222c41a8435fa522130a1a1c451212e4bb218cc6d50619082e105829a85f304d409b80a3156d0bde38e8762858b0a6c88984c6853b022c2a3415f8bfe119c598923b08d903ee58b817f007600d407d41139c560b141bb41038e321c0c0b1819b1bfd040614b829f007651c2056c007014b01b403c810b08664e7c9e585fb006a040450d8085079e51b44ac802b28ca18dc3f486310206044c2378707223a083c6ba8703014a02b2089c1011436042c036802b0bf651941e78637020618c43f4939f279600d4042815f12b251b403c8433041e08040d792c3014a1c0c38380350216447403680ad080e114c11287190a3e160436e811304ca0d0a089c06d0c960a04363829c815b17642ef840d00a602b42c584a1091e125c3418c46820317ec08085ad10ca184c74481cd273e4f2c03c810b04ba083c08982f9057a0bdc893845300ca0c62089c1cd00da042c28c835f24e21c840eb8113224e003c90294cd1afe030217cc1010b5a17ec309863d08de3a240e6939f279600d4219820f07ae04f2056c76905f2311c3d48775015904f6817818505f605042c7813d0159040674481cd273e4f2c01a806d021609745d7857109d204042d983d7030a46242a144e98ae23a2412e8079175e4f2c0a6939f086613a4080c1cd038a042c3d5847d0226028c080806302a1044e74e81131e3113a61de810b175e01b42cb85b30c6e11e42218453020a0f5c6ac84e92b464b322b8ce89039a09740e282bd0ae218dc23d4571a7963a240e6825d038a0af42d9939f006a15c40c2806d02160bdc2a184532b1515c674481cd04ba07148538baf29122eec23e8b3d06423c621afc0a30202482494342bd80da0ddc0ea835e820700ac1e9924480f3001c8788561287645e412e810b086611e4229810508a2110c23d93350c021f4ca348677079e286c03c854b2ada303415e40798ac2042c1e7825d086611e4229845100f218043e99469249a15c203cc5612876180421987d30cee042c12e80071ca61bcc9cf93cb010a286c6878079019211ec4a79335088611440819179057a15c646986410c262ebc0e2844f8f56054425184a12b990af638c83bd029a083c2cb82bd24a245f4302862d0c262ebc2a18295089e031c918819a889f2eec23e844f1ecd15a69a88273002915863f38006809f013c90d455f8bf21f8c31c45578a4230ca2a6c5b114d115262d780068a8f00e409b4085a8da02122a2c9310eae2f3a2a0c5b914350fce0b783f324f514f609b95d50991100e2018136885f166c4dc41ef8a824d22056c0ad03dd0ee621783d7212a094cb0585a127a90aee2fd840707fe492423640798cf60aea014c029123e249488291470772120c128815700f114de9ad9539038514d60248be4825b25e44c289b5025a2732298d0950fd901ee04f89b500f6267a047c08f272914ae7f08727081d02261ed80888a530c6c1a58f108a232a940c98b5c8a1f1d940b784c28a170264a6e44ff8b72456c26044f989c6137c75744d98bf6039a0b0d43507b650a40b042eba0de41448078e6920ba0bac83a40ad815a177a1c0c3cd0701135e6a0950b01b5030e06186e714690b4e09482d286d70daca7a44d58162561a109c2132aad03f61548457218e03f2245c453055210c42ba446787ee495a232cf9b0ac63e5a22fc507000d10a632a92d91aad10162028ed28443106c08b82211406159c2b18f548837106c21485670ade3b3a214c9711d41106e7688edb0aca3a9a202cecd0aca3a8a18cc1050e321432075c00722ea03ac00383dd21ba429c5dd8327161109568c4818681d72cf41908bba805700ac5d740d381d6081a067c1051c2100c6016803101f502d615782a901a5013600380b522ea013459e831d172102d602680b5013f4dcc04f8b2280e717dc28c93ff00e6177a05ac04d1b3202d418c8321160502d659b8327159d0136026800680d739142b18e48809b01346cc80b500d5023e1a58329276d01ae5c8832917750136035845b265a033c05a823f129e0f7404785b90436013205ac00708b6185403593e5019e08448ba823f2822) (ReplayFast.packedGroup 6 0x63631f800682c718f4003414f8c76001a0a5c637000d04f631a8006825f18cc003411b8c62001a08cc5fb000d044e42280431cb9040e369812e81db129c064c16f0269030e7cf85151f39021693d9291061d014e61e8006805f4e54231402d800e1eec2e4840708be1424016802f1ada1c0c83f8053020602146208ceb01da1b8c40440858e321eec381811280a7101c22f87bf08221ef4185831121ca467a017c007005e1724016846d045a00d4014850908be1eec06482bb00a602146bf95630915021600387bb0ba21724061863c80a7001c2e485d1005218f422f87bb0fda001c2e480290ba2104c2eb8509005a11b4116803508be021401780530822101c3dd82df24e20f5c744902f027a113c5d741138452263c6ff40c388be1fb2016c007005a17442e480290c7a142422f87bb0fda273c0758cca80b353c4804402f800e17442e480290c7a117c593402d8052117c01680070ba2172431e84070f7614c2016c0070052286c284811b005a00bc63984ed17c2301c08c8cca805f338c0ee8be0805b001c0148a1b0a12117c0298411094612bc017934b01862f1c16e80070f76175c2e8845f2ac612ec2518a1b0a12014c20884072a7209f4016899b20fe052c5d7805902262abc0cd859b1bcd052e2c5858d23a61922061c7bb0e0633ac56a80c302a631ca017c007143617442e480530822104c20387bb0bae13b40c19503005e49c4009813f0aae0b949248baf02260b8c0b18c268237001c014850908be17242eb811b15b231cc2aa86ba8237014c20884130ba217243dd85d709da060c93882e5131e33aa014c11b0296001c3dd85b9097216cc24f84b70a1212ac3838a1b0306053c0148c72830b10945ac402980a61aec0378cd31986335c67383630052475a0a7c46917b9052e0038637080e127c22f84b7095611dc1a687bb020e053c690411b82360d340a580070c6e348424f84b70956053e6e58dfd190636ba0a5c0070c6e101c3dd845f08f2041a08dc0070b66001c31b80c1079e1724116846d006a174420387bb205e090c2d68707175e286c67992cd0227065464e40c18a12001a039c5df0a76053a034c00700ae503404285fb26a209c413980690c2601cc9b486550f7a030408985a705fa0612089c00700ae09cc13888d1281a0214034807326d20304893851f04ea374c9a88c330226067c0c2803f2149044e003805704e201a403993690f7a195430985fb05f9030600387bd0caa184c21e85fb29a60bf49d94073800e01a402b827304e24d44a068085087a23442fd807308da001c3099127023501ce003806900e6504402b827326a25034042843d0b4e0634383953d27660614a694069800e422c003805700e603044688271281a02140e28a1b04e6029421e85fb2766052c03483df022501a600382710512141c03482328297001ca08814b031b09d4a188cb9050e06740038cb519aa18dc3b0414b8a460d243bd93a50295030613887aa80e7001c02b827304e24d44052940d010a10f415488d1041e1ac41ef8073018217542eb8415060a3b2c29081c08183001c46880a500ae09c413980c10f5616b40038057087a09c446880a504e603043d58613281a02142fd818d291616320c6c00700ae09c43d58613014a0a9ca06808507be1ac42c481b509460dda060c007281a02141ef86b1087a17eca4580070382184c2d6858e80e7001ca06808500ae09cc9a8843d05521004206852f044d015e003940d010a286c003940d010a015c05283df01820634039829f0d9209e408381bf13bd09e6003940d010a015c05283df031a0a7c36393510d62030403988d104f212841bb84ad038a40bc30982fb0b1647348524279800e50340428057014a0f7c0c6829f0d92030403991d884af505c003411b85f6163a060c007023650340428057014a234435883df03c62ebc4e785070181046e003843d0bf611b4003940d010a015c05283df0d62063403988d10b5a16cc5d7924104ae046c8d7818e84af1c1c0e2939512b63d3a0c6c007031a015c052940d010a23449a885ad010e16cc25e83df0532095c11382792ada3712153c007281a021450d4279800e01cc38388d100ae503404280a5175e0f7c3588227030a1eac4e7953d196a03020c6c007031a2344a06843d0bf608b4a26830f00ba01cc02b80a5010a09e465c828f046509e600395632b3e1d34320405d80ba4b2a119c6b1046506360038057031a503404285fb0c26089c01782fb0b1a128c0504227800e10f4a0b418d800e5034042843d11a217ec97092a480e7001c02b940d010a2344039822703c60634952813f28d1078e2d68006831b089c0038c49010e0634b1c849d091e078a0c6c0070c261eeca0680850bf60632113c007281a021405283df0d62504446881c1975e273c060c1c517222eec23e83291e6901ce003940d010a015c05283df0d6210f4a0888d10bf6083c03980c1175e156414b822d08da02c416c96012876152c3cd87d90c6e18bc8be89cf038a063c06f93eb17222eec23e832907961fda060c0070b5a01ce0038073281a021402b80a507be1ac450d843d0f7623442fd820f0466184c060859f26a20a5c13c82a7238e146434d85df0f52374c1958227120e1a940e0800f069d0a9e0038613281a021421e902f29a60b64b00951928bd09e600386130aae))) (q (ReplayFast.packedGroup 6 0x3fc060801d089a055c059817b09620a44a388de300860b9439e824e82f7078c00e815b02f5093e18d870705a20d2c2678f0682f7030409a8bbb024205bc0dc4157818204d40c182e528e2099419a8120816700740fb815b1436030477581db1f260a440618bba803b056c03980b31eda2eec333801d018204d40f1810b081e05bc7cb804b00ee204c8a3824e8167030409a813702b601cc0f181f7021602cc01a92ef17761cf439b8f7103f6011c0258f5b094a3d52059c1f702b6286c03981e301fe02cc13d8bba816702cc5a8831b02ae51a4172817a8167030409a810b0e7a1cdc0598f710a563f740fd828b02de01240258f8084f7030409a810b0e7a3dc429581fb02de012c784424f8dce093a0adc1f7018204dc09a80a302b2126425887670ec206740ad850b072259341ef8277060e152c08441fb803a1b84431964082b7030409041598182078c364876101da130a059c1db1f5902461b9839080e701cc7cf40758182042c252807480e7056c04c80ff03ee03040598183248255b409a807302b2100408483c90121056605980730132056c0ac87ec80e707dc07f92410306026406081371ec2088c01a81352ada042c0fd8d0b04661c7c0fb80ff0306046467481e302de1d449f5807317e636f46f793551a2d07ee17280c106b21d8c200810906060c2458b40b38a420264060813703f602ca130c9fd053d02ce059826102b61fb404840b384c202640f180ff03ee03040ac80b3069e04d41bd80a3038a220406d426184f602640f181f7018204d4130837b07be0e9c36483910ec205bc09041fb82b602640f18039019a07ec060813507e653e213dc19d059107ee06680cb0132078c07f81f704f602cc0fd427b81fe056c383809903c607dc02d8f1106964edc18f82d703f738341bd415b8132078c07f81f70182042c1888043026e14847cf815b28d209841bd83df074e07ec00b80371c1a0e4427d871900b63ff471285351e0107ee0608099026a056ca3481370146057602180da82b707dc07f818309ca580202dc27b06360c9402d4159862203fc38381f71436078c060813701663ffc1a592cd02b209841bd8471275e07120acc0c1026a04dc674812f046600d48178baf1fbe065465b8f3d00e61ccc9f58f6481670c44383838b04ba02f429440759fa2012c00d807500ee286c0ac84b103c605344098811228e1c6c09b81351f820dec1308fdf19d60a2c26f8f891ffa313c9f5922705d20e1c499819f0476364c08c812f09ae0adca9180b307be094c7ba4159829a24d203acfd10096006c0a681cd03ee0fa429d81fb00ea130409a805f102619cc01c8015107612249618e0702720564293926502ba056c03e834d042e14b20c9c9d5032629422b8c41d191d15a6060819d0335157e02194c11851156628c96028aaf00743ff454d818204d2176d1db05da21bc4468b0e8a97067c14d82a1119e0a020e8ce0d03a100a61ff80288327065c0c98a268a8f03fc0cd44e58a9607dc9a38707030655b43dd84192876083c11994c9099a01ca26ed469288e1c0a0d9c459036633d20baca75172210b45df4167a88e059c9cb4131a2f204c4a46416982ea05a2168c34b06363c32122cfe90ac63f3a0ffc84109c907d65c589c722ee29b20f6c54904e61b240da417789e2235c46f909b10a60912096c44910510356a808a28807f0a7c01f82a0813b15240cd812d0aae15240cd832b083207b404d81f3025a07fc3ab84c102ee0274381822b0b9212a41998389040207d40d2854904e648241688035044a0b6406a95892c1652fc88941f5826e13720f6c1f3025a07fc2a484c903ea07b42a6412d813615240fd82030346151c09681f303574d7c14d412d8a8e07cc195914d053a57542a48203077a07ec0d5819b08320e243ab83dd0259151e2a482030a8e066a2abc1f30a92026c0ff854789921d5c1ee83ce825b356c09689c685c30b842a0c2bf132114ee1f480a302691436187850c800f157c00342bb8576001a298d109000d14be968800689b3136400342c38586001a27fc4ff000d14862a0800687370e6c00342cb8596001a284d175000d141e61980068a074b2400342f385e6001a1abc357000d0ce619c800689d3506c00340038006001a1f3c3e7000d1086210800680fb01f40034097812e001a1e4c3c9000d132e9a9800686630cc4003437386e6001a177c2ef000d123e7a28006891721840034347868e001a0ecc1d9000d11e673c8006867b0cf400343338666001a23bd507000d0b6e16d8006836b06d400343e987d2001a237d3ed000d11a6356800681bb037400341a7834e001a0bcc179000d04ae0958006815302a40034463a262001a227c865000d0b261648006884b234400344139202001a208d001000d101e60e8006880321c400343cf9186001a050c0a1000d0f2e3b58006876f4924003438ba4ee001a1bbd32d000d0d8e610800686b337840034351a14a001a1a7d3cb000d0d26b228006866f30d4003432ba8ca001a188cc31000d0c2e8b88006860b4e7c00342fda3b2001a17dd3e5000d0b96a06800685c7491c00342a7a14e001a14cc83d000d09f6958800684f3190c00342758f32001a139c613000d08ce3178006845b18b400342278b6a001a0e0c5f7000d06fe3f18006833f1854003419d8fd2001a0cdc641000d) (q (ReplayFast.packedGroup 6 0x3cba002c1f7000901665f1841a807701147d040058136016400286028017030414e82e6800b07a40418059000a0f746cc88a0800b001400583dd0c56080403281ca800b016400583d3040211ec002811b098e21a49488342800b020c1e9820328ae4ea401e8201027e061c2a7853f038206b400a92ed086230a41ff8533012e02fc17d8451000e11a48e8927101b2440424b80af0e32033c002803a81070164262800b2522180a02cc6af277e1f642b083dd012e273c005802b000e03ac5dd8a75177e10ac3a4403b814e0baa005c03b05de152400581c12ab607cc28c84a1095a0164029876f06a1002e00583dd012d002e1ee85490076001c04d8201034a06c40d7820305de002c3818083077243740c393772715002e2a48007013608040d2820305de002c041843107721ff49ea400b8076001c2a4809b04060804611800b0b8a175428f89fd013a0c14055958d01ae384400240d7821a273a055c28504e6001c96181bd05664c4c38c409d800e036401a80d704460acca2c87188017152404d8201034a080c14282730016036401a911d02460892005c2ef0076152404e84a100a61b04003809b040608040d281b1050a09cc18287a901561954266800b03d2061a055c0e919d2177c09e847a814f0434114409d800e152404d820303f208040d2828505de09cc25483330712027405382430352356c00240a78772089497f403b81360f740f480a70a920804101813f012e0a14139803b060a020c0b5911d044a16046d684c4807704fc0c3803b0541029e2a48201036206bc1428273000e070428c82cd042a177c05380ab050e0a7a149c0451d710a1e139875d08a602ba0f4c3d9291207a2142c5c9005a0caa0f4c3d9012e0a140f480070e320cdc5f18eb8850b001c02241f596de2e2c22281f483d34d5c08241d1800253947f9402d87fe00b2080ce11139d034e0f48195271100e6021925f00721d4434c80d300e60c0201cc04324be1064060869902020a5401c81f703c603fc0398a1b05aa0c5c2988375079a1e341199469026e04d405180db09ae003414292348073106406080a1018200e4021925f02021a6414a87130e321b640e88c6f2961074614381d12c02110462b830a850f030414e41d18d8e0c4402180c1091253041ef8b3101e6576201cc6990086497c0808295083203041f4853b065604d427f87130072240c06d41018832030405086990086497c188810105aa0c5c29887930dae02640e88297050e026406081b5026e0bcc0db42878876010c20c80c1046604dc09a840b0146018447f8ab683a310ec16a804301820de41b3946905f1040604b8a1b0086497c20c80c100e60df416182930cea0a1c132810103a10b0e06080990e3244ec14b42ab8132074a14cc55900a5094e129825f81fe575212dc0db2c3e4552129c039026a028c02f920909b2036c1c293d88243030409b80c10242073470680670ebe1364009825301b509561e6829e849f078c0398d450c96096c66d829b079a01940e284fb0501089eaea84c28443030408c80a1044d086e0038a1a82c325bca9787a682570364127411185e6125403383ba821f0454088849d021e0e3c08b84da821f043c08e84048223045424e82490706044415540dd844253a2003c25f000d00be32a916b23620fe4aa84007800e142401781610152117c0fb809b0d920954264803f07aa2b145ba95a90cb9001e04d800702561f6406e85e10a12058405481f70406053414c821b06ee29d45c883ef16790a6622f8d5b02c1001e09587d908be067c0fb800702c2013428483bd013602a46ad80b114ea2efc5c88d6912ed00be0178bae84f72e44a7a8a7482c305844e7416f853a52c20b0c3e903ee025422f853b1a6a00bc364825502c213240b787612baa082c179847684bf06fc095425588be07dc04d8944849f2fb473d416982d200020d9c1b321e906ae27b89ce805f117c0fb81f3005e026c551845f0a1207b2017c45f03e607dc04d81ab066200bc17d86c90ed21324a768488805f117c0fb83e703e6026c0d582c327d2066c1ed84a904e6163424883bd065617842e487d9066602741c485090e3e00bc0588225002654e4085813502120ba412a824f1fc509569db92cd197a0612127ce511ffe3e8c2678fc526be155c7bb402f826e00bc08a958d04a9090e06c80350a76036a017d395005e3f8c2698e868357026c22f81f303ee068c36481ab0991089ea39927a82671eac35087a70eee0ec2045c13702660a64185808b01e20fdc1db40d381a614c20fcc4f509ee271a0d9c51b0ede0ce20c9c1b30a222a740c991f1085a2e5a0d9c19704be06545118d8323e22aba0bdd44701ae0a620b4cddd1e31056e22c81b3048502965f180451db901fe0ad80b101460294082869f072e03bc70782e5008604a40bd816903f2061c0bf822700fd07e6153871903f2093a0b4c0a5020a056c0518e0f025205ec02182e501de0e5c34f80b108620a441ee816902fe093e50d81df03fe030459e906b14ea007436486df1776272c39788f482f70f5ca1141698d322a22052d3130006056cac680a52369056e218815b21f60aa41bf82dd050e41dc6ec415b886204141cb80c113d604dc007829302d102ce0cf818c80e7026400ec07302b600740608bbb1c8e1cf471f401d83ee056c50d807303c6) (ReplayFast.packedGroup 6 0x10a49e840258182002c006812f013204d409b803f241208ec07a80f103c610642e48089010213ec16d821109ae071c0a2808b00e610dc01280c5059e1c6408395cf2b860232062c0c10ec61b6417b408ba5d64a9a01fc0c1001600340978099026e04d416d803f0592022c3648226807f11bc22c8089007e0f7c00680c1001604bc04c813501ea04dc20c8a1b010213ec16d8719020e09641f18371179e044c046c281167a3e9c8cb9006807f11bc22c80c1001600340978099026a03d409b81e30832022450d808109f60b6c01f855b039e041c261832d26ee060ca1183e2811702640f180c109321294287400d8112020416d819f0182023400681b50132080c09b81ff11f6060c1f1808b28450036006808d818223e408694b7011a05ba006c19f018206d400585c5010213ec006875d011608e2059c0c1026a0b4c09b408b811203041ef80990d92276c6b2813511c60822006c19f018206d404082db0112542c8b982ab01123504a8580c107be068c04c86c913b6359406d400b81820df40058073018a03041be800b00e61b7c044808101661f6427d800d021a022c0ce81bf02e21ac40ba408b81820df4006810d001601cc098808901020b6c0c180b31436032c021856101160f7c358805b1dd9032e3f680bd1775002e06080b30102067c108800b002600341a08099026e036c0218437019603443f6845521260e2c8658e0b0f66498ca178d7e81a3032c005800d002602040608099026e036c05980a105b60344aea824b0eae130c948839081a3067c6bf95f52195032e005800d002602040608099026e036c0818939202d002e06580c1018a0df406882e3068e002c046815881a30304050808901a2542c91282e70269034606580c1018a0df4086808d053a0562065c0c10142039c05987ed0182028407380c5019602cc3ec80891436020427d82db008606f407882e71402081432880d1026e49eca85817101620f8c00b837b142a1cf45c58a6d0f4258c2065c0c10142039c05982db033e08443f687bb05aa177c3c68524818b032c06240e7811203041a493a903fa071a065c0c1037a03c407a82050321031606081310166028416d819f0422009c0df875712de06f4078927b05ce081420140278e061eec01385de811708440cf87bb0bbe022404082db0306051c04c8a148103067c060811904fa022c06280cb01320aec09a80f505ce039c2e0810300e5014e38c90e708ae207a01ec0c1026a022450d82130182130401e81c9018213042638673040602240908e0d00be070c10994d70026014c36486c107a204240db803901020ac48c541218242084e06084c7098219cc109829d04f1084e2a6821301820282109c05f0182131c26086730406022470681c3208a09e4a6b814724fe1552101c0c109820b6c14e94d6836f030417e4053838a4dfc0a38052836338340e18279042500f604480c1007a4bbc139848b053104e604c8e46824303042548052802f005c04c80c11c8d005e0d88089018201b410181b701fe04dc00b81210986097c127412183c60a2c14880c100da04dc09a8f830d2e017c05880df00960224085888500ee055c4098811070e1c6c4b281c7189e123409c860d0ff20a9441188e709de1c248354017802e04820dbc01701823c8410180c100da131c0d88215044207040db813684430224060837d0142071210ac0c103460e1c1d582150522221210ac0c10216055c80c918d2035055e025810b02ad04860608f20803b03fcaea801d03c6030409082528407022450d801701823c8403680c1026a04dc9048de2802f030400b820103aa3eb20e7c4b106e60a820abd371244d005e03680c1039e005c442801b035a01b40f180ff01120304779837102ad073e0e782018112286a0e7c0c103ae3f6c03680c1039e04da0f6c9650e361a5c3e641cf839e06c40608ef3016203fc0f1804b021601dc4099147220a03040f680730dbe57544538baf19b233747dd8f710ada15ac3369475090507b6060834d06ea0dc47b8866104a219b433590690962414a0f4c25f098d072e94882f30b1d06f606095dc836303047e541af8b12494a0d6c291098d06a6251819a834b001450d4187807208aa0b9c57f223503f601a824701fa35c201fc0c101321b2411c835f01321b2401f83730a1500fe060803e82d729d40b58ba281670304059403f899200fc263416b911e0f1a0aec0672089056e28a80c30e7a3f7209fc195032e2a6c1348329045d04f61838e0e824753cc2248dc2821b067c0ad40eb973629b46b58b8a81d34e5407192cc81bb24c487540d79fd23fb43958fda819f166c5cd40bf877e28dc5c740af861e115c1868409055e434490f40ab8636284a053c3f3098d02760298baf02fa037204bcf1903ae3e6a04ac465000102260fb80c1000a001c17e81f7012a030409a83e90112131c26488e3012e088429d815c812f07dc0608089012a14ec09a84c700c61324254819b000a001caad846903e605cc179833924f648fc4df855f29dd02260fb8095018214ec25483e9000a001c04481c105fa50dc02188e88113025c0fb80c1012a022442083e9006a04d48ad94d6812f03040028007079d0226060800503da07dc04b8095018204d41f492090336001400387ed28d202245c8409b800a2e42041c151175d01967f98fd90aca)))) (q (q (ReplayFast.packedGroup 6 0x6c023800d004e030409a800b026e028c08480410cde1b4401c86fc8083115c337953f061a0ac438040278d920122006c01b009200f40398521001a1b2400d80c100da04d4024915b002e00f402086d107c2009c5dd40418092006c33786fd00861c02013c4df1791003600d8049018201b409a8047001604dc0518109001a19bc005808907920d5c17f807f08a643bc18c86fe801b0ef400d803d009201cc29080ff0b2e03040368135001604dc051810922b6005c0239179016202241ef84d90d920a440068027172229d42258d83049a0862013c66f0d82311c36480ff0dbe0104119812f0bbe01d4a12802680eb1b04364866f0286148c4fe92e311921b44ae9830c80e703040368135001604dc0518109011252c4aea8a1b00fa14741ef82bc8093011c01e80c100da04dc09a80a30036012426384c900c6575402fc51d04150126023803d018201b409b81350146006c00581e304be535426181092236012422b83bb0812283a024c0c100da04d400581370146006c12f94d50212078c26180ed24f6194432981bb0a4203fc02380df0dbe02245dd829b04160984287835705b213641de87d9037e2e440c980bf02462b12023c0c100da04dc00d80470092078c12f835e8093030409b84c70992238c948867903b1011e01e80891436011c14582bc808f022450d80c100da04dc09a80a3001604f401e84a50516005c1f084df1e3e07547d5403f80da077c26f8460807b03040368137026a028c00d800b011203bc00e81e3038a09c4036801b006f030409b801d04be078c09a80a3001603bc904803701da061c2614037801602240e284571c1a0c3487583fb04ae096a00ec0c1026a04dc051800b01de48240cd801d014207cc0e984192baa068c264875704560374381401d818212a40cd8135026e028c00580ef00be482404494b1038a575410e845703a60ce40d187c90fda14148758757014d006e060801d013204d409b803d1c92006c02380491e463e1490481a303a5006e060803d003a00dc03980991c923fac2678fbd053a04dc09a80a30016022408581fb1ee61a040ec803f241203bc0e28ef505d20e1c00d827100ee48dc7c2403f813200740ff803d003a3c8c060803700e602647248feb099e3ef414e868103b21cf40448a1b018204dc09a80a300160af414181ad06e2018c28092cb04ca0424a9f8268807b026401b801d0182042c100803d007e075c15e8f2700ea131c78f8291009607ec78a4075807a0264100803f03ae00dc0398f27099e3c7439e801d06b6030409b81350146002c031849b02123c94174865b00ea4a4493d8f170d0a21cc4414075806a0224060827303e6122c06d818326be424201fc0c1013204dc100801d007a0d6c01a8073026a028c01b800b01123934715873d0332390401f8063021200540a0807504e607cc24580db03060dc4848407580c6002c060850124f6446c90f8268807f0264100801d007a38ac0cc8e41006e01cc726873d018204dc09a80a30952066c00584c71c8a141c14885651c76137c16083a10ea242e409e871904d22bec49b8cb8807b026400e803f010200f201fc0990402007405980c1026e04d4904893500ea077401f8072810302640608201003a02cc0d18137026a482449a807503ba38f4044800b035e000434a803700e61cf405180ef05d2042c24d8e4b0cb61acc48e89210e362234135832f070e0b040e28e3b03e64d7a03ac0c1013204d409b80a3001603bc00e81a300be48240398037066602240858c731c363ba426780491dde07ec14e8ee70d0207640e281b1035a3114a9f83cd04c901ce0608099026e04d400e8fdb1c8e08040eb81dd1e4248247794037813200747cd80c1026a04dc71f8201012e07749048eea803b022c039801d1c7e12cc2538f951f2e13442708e7b02523ab200ec08b00e600dc046801d1c9612cc2678fbe80e7030400b84a71c8d0076046865b018200dc04585210016026409a813700ea02040398499003a4e447228e2b1c5a38f463f81ed12390236060808b1fbe393425984a71f823f4426884e11d0604a475b408b806e030403680750932005c045815b0a2e030a045cbbb00da030409a81370146002c040813d012201d2039c037018204d409b80a30016020409e825500e50206060803703721d845dd4075818204d401b81e309865354076850103722eea01bc4a50962005c01b8055099e3ff426f8fd080ab005c7dc84df1f8500de06084bd026a04dc051800b027a129400b80c1097a04dc09a84b10a42078c085803f006e3f047c48fd100ea007c02a8ef700ee482440881ed1e4d00de00b80890216133c7dc8f951efe012c0fd8f6f006e0a447d485db03b63c749778eee807f39342678e42804b576c6b7400d8f4209a4075400b8132003405e8349001610640448a1b01020b6c0608137071600942b480b31ab20f5c055834b1df5009600683490016022404081e3025e11eca9183d109ad00360058419018200340f1812f013204d409b8025021a0a74066803f0e061b24287403f8182003404c8137004a043401b8135007e48240398381001a01cc012800b0b92084416d84fb083203040978099026e04d4078803f047648240868037019a022c682829d03c6022450d95c306de49ec261944f0f2a195417b810704fd022e1fd82b52b92) (q (ReplayFast.packedGroup 6 0x170c08291892b1a250c8d780a3205a01840bd8057087a0dc465c4009800609cc5d785c3001203fc144802f00161b24043828f004214043b080330082059c61b83df00aa47dc15f8d7709ee264202ac00304e6067c0af8049aae24a8402c40338006002c01780090d9200843b381bf01fe09cc0438501097e1d8414785c30b9a00cc5d7819f008e05443d592bf25420f3419c957102fe13b400c9189021e1502023c00304e6067c50c85371abe0b82010c0030012002c01780ff04e6067c2e68021143220dc281849d03361d3401d4021800600240058087005e03fc1448273175e067c0cd81bf0e9a00840a8803b0f560e948508104804309cc2e185cd093a0e6c24a85510ca60dd4010400b800600bc00480ff051209cc5d7819f05fa286c0fc80472982021c14a828f07be002c50c883702fa01048e9839b2a72025410f8d5f1cfa3f747c182ed1fbd002e1398baf033e35dc790805d0016031c7f04047800617342e1802f01fe066c0fc800904e62ebc0cf923f0aa20ce424e88371aed00be00485c30b9a03fc1448273033e046c25184af0596286c2a88055029a20dc001806d077a09cc5d7819f0c0a054495f83a5158a4284069400981fe000c024811b08be0024023802f0a4e09cc5d7819f14360a340008107139e2b1446e819507be05441c98e2b070e0bcc24b868900de3c5c78e8a1d04dd01260018009008e00bc139819f098e1324179819b0fb2121c24282350a9e01d449b8049020a018c93d921f181623ba024c003000209cc5d7819f00922f8c75985671d3901d600183bd033e0f7c4e78b91186e360c9958a7480930bcc2e985d10b9a24dc86b85bd055a32d48fd88ef2c020bf2004c047005e09cc2e985d10b9e170c2e687ab07ea0ea41d2839f0092131c0b986a704ce0044004926114360ce41e6817f0ba201d49ce8d8a80eb0e8403a84e31d3a3acc0eb8e1480eb3f6c79081d71c8d012613985c30b9a0124353849724c21542024c00308be046c023802f033e13142438a1b046a0a348d48107139e2374616817f09da46247084047805e09cc2e185cd008e1284024927f2011011e0178273175e011c8ad8151000609cc023915b0982067cac69189020a00bc364800304e61a6c3d386550f560ea493f81b30ce62ebc85c953f079a1c040fc817f2c02041c3f68a10808f000c0178273175e170c2e680470f5649fc1d485510d92126c85c830f03f201ec1244047805e011c02a849b009101562e185cd0aa257442a9404984e6020a023ca1b000600bc364886703f201ec5fb402f800609cc0cf81c514320e8c1ce83a70756011c02480ff005e046c26086730d92000c0248273175e07e410f805500bf014c18740558006067c5f1402f800609cc0cf8e0d1432011c0e283ab01fe0e9c2e185cd0a8e117c25685510aa619c41ba904523c2003c360805300aa041c017943b088247146ba405580060c3c0cf80a4809309cc34e8110808f03fc001819f04e62864706818b077a18142e180470fb2046c26380670ebe4114009817b0a6e04544da89790ae22612023c055033e09cc0e283ab0092017c2a780470006286c139819f14322ebc263845f020e273ca348537000201ac039c9630ac60774778405f84e6067c70685cd0672411403384c708be041c46e8c2d23c10126024805584e6067c2e185cd0aa605742624049833e09cc0e283ab175e0744023c4970335010e0018273033e0bd2020c00304e6067c2e18e0d106e05f4009817a807f000c131808f29d100f622288c6807736ec27c84f31d7100e600e8e7c806f02e453a4027800604aa00ec0030355006e0018104802b024c0438014802f1c6401d400d8006273a005c457092a446c1b28409243d000e00b800b000600340608099026a391c7278e4b22b6137c72240178016003400d8be70132392a005c01b0d5e002c04c80c1026e07a4261400b800600340608017001604e200bc0c100ba0322005c00325221abc005801b01820c3c03180f3004e126424e8017003a017a013c0032522002c18782670002021434280270e86003400d80991c7a390c32f86b5123a1c6c01b84b51c55009e00680991c7d002e04c800d0036030409a81371c8e002c0318e4509be393c40c81e929a9007e26f8f290aca3fb2005c00b018204d438b81368007006c06081e308f207cc00187570132005e060853c800703040f18273091607cc00d800b0112000c04c8135003a06040ff40038182078c00d80a108321c0c00182730369003600d800b011203040368135026e028c01e8047009219bc006827303c6028423c81f3091607fc12584190eae0f8c0c091530a8a43aa006c049007a030403681350036002c044915b002e003407b8819004e1d5c35e819b0a8e148401f818124820b942f38baf02c2000400f8fd30ade3ca200fc049018201b409a915b007a009c044801b0eae151c00680f71032005c0cd8521007e490435e800b0302179c1728161175e05a409b825f00aa007c023810b09be14d47c04027809203040368135001a03dc01e915b004e0124060806d026a456c00d800d01ee206409b803904be015400f80891436011c01e8fd31e523e2c0ab8197175d009e0448a1b002e002c01340398112286c00d8049018201b409a800d01ee206401e915b002e002c1d08027818e11fa006c04900da) (ReplayFast.packedGroup 6 0x60048bbb0006002c116801100020014139819f06ba07144e7847d1e423c6408b811f023a3a74715944d1ce5002e005800900020ff40cd400b8012117c5dd40098006273c00081a500160044a8e885b10620004005800900220694a8e885b10161814071817701720684a94401184e62eba004c0010016038c27e8273034a2ebca8e885b106229d418280ad253500060cf8ac50006273c001801104e60004015860501c6008427e800914be00945788327016e109c3914025800609cc000802b0012297c01080110fb2170c0bb86df0dc634fc5c940098042038c1c680088043000c13980010056001c5c6812d14e10046000800717760044009c44917210046000809b0006273c4638009800609cc000802b14e900065c8800304e6286c0058013002200040cf89cf01c600241e28b59067e00840828a1917f90086001801314360004005801104e62ebcb0a89cf01c600241e28b5910b620c40108b0906463442010c003139e117c9008b3d063a007476240098006273c0cf8009020a2cf418e8ec08027002c50d8273175e0654000819f004100460058a1b04e62ebc0ca8001033e004c0088021838a2e446b18b748027000c0cf8be30e32041414940118006273c008800b143609cc5d781950ba617445c884492c2a0f1442d8bbb16b220c4071832909fa27248638127024a1e7c0f080b113261f546938ba28023002c50d8273175e065400890b92a8200340098b8d15e213f419380bb0249004e2249615213622d45fd8b088023000c22b800104e6067c138947913924abc1d98e0d14320c541a2924b21ca05f413282968017067c56240098006115c139819f08be0024138871100160fd409992611c1a28649258467031e20dc364942108d5002e001827108ae09cc0cf9479076628641d64009800609cc0cf9493231628640a44001833e2b140008597001600241de8273175e286c0ca8b9114ea35ac5d140018006067c00583bd04e62ebc008819b0fb200040df8013004226d401289848043067c5628013001600440cd87d9077a09cc5d7951d213622d413d40138006067c005801103361f641de860513c225a450389d901c60daa000c00300020044139801322b60a542a189ce802700440058001001209cc010849d0026125403394d10469004e0cf800b0022066c3ec83bd04e62ebc302801314ea11f45c885711589004e00086a3002200241398baf079a00bc06b8033143601140098fe08067000c0cf80010d461a9c17980ae805f067c0058009077a09cc5d78a13019e0ed455e402184e6132402e81bb1775007e0fc8f988003000c008801f098e130433986c90902067c1398baf0042071450c83ab0a86017c02980010452139a010c0030022007c26386c904e62ebc0fc8d76803f000c0cf800b0022066c3ec8009077a09cc5d78605003e06fc147802102a21eac1fa910b079a0e6496680e9276e0dac0c240218006066c139819f143200ec3a68046803f000c008819f001600241398baf003e38340e28a19075620dc1e68095143601ec0018b31249602d402d8d5f085e3bd200fc011001209cc5d781511aee42e450d8273175e004c00f8fcc8027000c06784fd085d00460cf800904e62ebc22f811b1436004c00884bb0042054407c806521722b140ca8f231e521ca40674021802212ec0098a1b0236117c0cf800b00120ef41398baf038a0eac00081d1079a091456280950e82033c1da40118006004c50d811b08be067c005800904e62ebc0088e0d038a28641d5853722e600040358073139d004e001811b08be067c005800904e6128c0088a190a6e000c080401194360a3411a810703060dd4103400b80120044005845f0d92004c010874d08be00ec179850c8043000c004800b0022117c36480130e3e066c4e785430512129c25984f71f763f747588f83202a197c439804e8027000c0cf85c3231256344a195d529b100460088233045a004c001810703f23f9a009c003002208b4119800b001209cc5d7819f266a30b4a3483df041a55a4a599241231244ac93084952a2207e45f182408023002c00882fd28d243c400180092baa3d0493782f305fa09cc0cf81f90026008434e8493208a0142010c2730b9a12548e29241243a0bc2009c00304e62114a6684948023002c0088441087a1c0a008c5c30016137408d800904e62ebc1858013266a30b410694b3268e49040c48010802700d40048273175e041c9f493ab1cba1e9c00983cd205e490424a803e8027000c1398baf033e07143d58f2f14fe04fc50d400b8012002c2e18273033e38344a681c5079a40bca238042802312540a8400b943609cc5d7800b08be046c116943b020e0a340d480648017000c0058a1b001209cc5d7819f0b9a00bc1e680210466004417e86c90ec2004c1fd8b312ae24a8449b81cb00b1004e0018273033e174c2e885c308da0c2c92080fd0a020122008c2732ad2235422096012992004c0088f41292a1252010c00304e62ebc0cf82c9287600840fc8707020e0654966906c805f002c50d8273175e067c2e687ab07be069c21c837506c24ca40b28371061636142ee802f000609cc3d5819f0b9a008411987ed0d921d842808505013a273a010c2c9004100be001819f0ba6021ca668cb908ba382c4fe82c504661d9c010c1071e5d002e0018009033e))) (q (ReplayFast.packedGroup 6 0x260008a75001210ac5df40098002002c53a8009034a011c42b88330071002e0028049001e2b1400980190846003401b804b0012183c00c8001003a002c01884490081004e00780050fb2004c29886df158a005602a80188027000454a8b47149600ac01b803e801f000400287d90832003c50d8023003200540098017084e01345764017802e00660008a74802b00143ec88dd004600545a38423002f00c4006c0050fb2003200ac0050fb2107400a800d801a008200ac6b91611004e0008009000a1f6400f8a75083a2e8c0b581550bde1df429784e9040e1b7c21f8b5900162c2446583eb058d0006004855d000a1f6408c820f00020974200836300520124616943b28d243c400a9179004d00065628023000200242cb8017006e183c2908013008e216c418880b00b600ec058802c802f06940ca804723ba00ba006c6df00ad0026004804f0046003400b8019056e1b9c0194019800a00343e3401784ba2b12006c01b1612005c5df80050fb20064006803700a229d2006c0532222110c006401b84620094174801b0086005c7564025800a1f64a008b3c802f00143ec8025002e2c24218847516e9005e00b8025007a2c2400287d908624b5c5469549000900f60028731007a00dc3088da6809f00240248004801310640048bae809b00143ec80210dbe016402b804f083a237c5bd8853210900c601886b915d900b601b8df1009a2cf40168b0880b70014398939a801300143ec81e30011000600287d90001016601a8a7480af00e49dc804e801b2f2c006405582ee0032029c0ad00190146864800c809f13c4006404d9a220032003c007054501160038044809708fc0064049800e041a023d51d0019010e072800c808321d4006403f871a0032000c001080d00f6a03800c807745fc0064003800600046e6403992c2003201bc0e3001900d605c800c8063001c5c5402b800e2d42013c0010bbd0096193800c803f0ca4006401989fa003200bc321001900460038718801300040b1400580122b140088b910006003407180050012158421a816d1d7d004600b800900220024562800d002e038c30888c5213d005e0048ac5001a005c0118329000a135487840179722003403c80048017264c00640098012001401180190056002c00b841306ee007c0134017800e005a00fc001000e000c3dd82110826248c22d82a9047a05146d080311c7e00947cd814b003d00960e681e103ba3e4c775836d004900ae006832917210066003800d000200143dd8419001208440b18fa7013e03844918377087e08f401084e9028a1e1c29c81e30055002e00280090016104c0038003001a0ddc06f81f9143601345c8908714e9002e0038003001201ec00b4009899600160068003000e002c50d80050012006417d804d03ea00dc01a8b8e806f001c001800d0016286c002800900320bec02681f52a0229d201ac00d14e600f45b94019801a00645398b8f025a2b0a00cc00d000e0064ac08a5d06aa2e2a00cc00d00220ae406a4011801a001c536812d1579002e0068007177e006401a800b04ba109400887ed0e06244457590028017000c0038001001a2efc3da8019006a0ba408c81f9001600dc3f68fe719fa058c2cb84b7093e12e425581e31ff63f6472a8411175e1a2c025865f0d6e247c48e860d220a1c6c19d826d0a263e444eb827110be0e545624037800e000c08c8071041e0d3c182843308a611cca678b17082a439cacc4035977e008c00683e5167900660038019177e2eec00683e52a0228f200ccbbf000e00340018a7501720d54b2a92c512561b7c4198b03116e0aa400c8b8b0862437460182df050630aa00cc007154200645b74033800e000c38180d917da3a0a017c00d015a07941a7402da1ee01a2015c001081a4542012c3f901f5008e0038bba8043106469f40158ee207ba007c1f70795002e0168cde80130014054400780122e44000800708be06740c68a1b06b2172c19e82a707ae0464210819b0b2e17841de835d001a002c53a802116850026000845f04ea001c50d80090046117c53a8119014100260118a75000200240158baf08be04640c687d9001e2d646a58312801f117c012800d000e0f3421c81a7067e0c2c00a800f014641145fe906509ee3ac200ac025079a069c0b286c9023200549348277053d00260048bbe8057117c0048025004629d45df8ba30802123c3ec8d4b16b1008e001800d042e117c01180370056036401c402b8002000c20e800d0012117c3ec818d12c220cc45b81c1000e286c10b802500322cf4223831d03e239ec5ac864707d9008e00080250012008c2318bbf174613aca968b5880470004012800d0012086c364846316122e8c5df832302aa17bc1e0835307de0ef45628b3d02f209c4011402580162dd2010c15307e207aa005c001000e117c005819d031a286c1538009038235641ac85cb02320f5c19e84210bc20da40108a63075e292a010cefb046e105a005c00b17210046212813a8017001c50d800b0022046422740118786117c00581f3088a11e43ec8ba323e229d2005c0010012117c0038baf177e286c20f83c3032e002c53a886b04ea2e8a005c00100122ebc0038a1b032e0f0c5df845f023206340a787d90b2e319445c884303ce118c0a68ba3034e36945ac40098002117c20c81bf0319) (q (ReplayFast.packedGroup 1 0x132c562800b00020c4436f80148003000453a80230016001c22a80050fb200d435c8b092802011400880031d09001e0048001158628a4003842b00ad) (ReplayFast.packedGroup 0 0xb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40885 : (runProg 6 (evenMask 217) (s40885,get4 s40885 0) p40885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h60 h63 h80 h84 h88 h100 h102 h103 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4725 u60 60) u63 63) u124 124) u127 127)
  have u81 := (R (R (R (R Z4726 u60 60) u63 63) u124 124) u127 127)
  have u33 := (R (R (R (R Z4727 u60 60) u63 63) u124 124) u127 127)
  have u97 := (R (R (R (R Z4728 u60 60) u63 63) u124 124) u127 127)
  have u38 := (R (R (R (R (R Z5815 u60 60) u63 63) u102 102) u124 124) u127 127)
  have u39 := (R (R (R (R (R Z5836 u60 60) u63 63) u103 103) u124 124) u127 127)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have good : Claims4 f s40885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R (R Z7481 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z616 u80 80),(R (R Z4999 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1489 93),Z6038,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),Z6680,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3536,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z988 u81 81),(R (R Z5219 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u38 Z1729 38),Z6196,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2558 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3737,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1187,(R (R Z5498 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u38 Z2045 38),(R (R Z6347 u16 16) u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2783 u102 102),Z7222,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z507,Z4770,Z507,Z507⟩,⟨Z1357,Z5739,Z1357,Z1357⟩,⟨Z2230,Z6512,Z2230,Z2230⟩,⟨Z2956,(R (R Z7414 u16 16) u80 80),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3366,(R Z7641 u88 88),(R u1 Z40 1)⟩,⟨Z696,Z5059,Z696,Z696⟩,⟨(R u29 Z1505 29),Z6076,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2456,Z6755,Z2456,Z2456⟩⟩,⟨⟨(R Z218 u37 37),Z3575,(R Z218 u37 37),(R Z218 u37 37)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5255 u60 60) u124 124),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u100 Z1850 100),Z6242,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2612 113),Z7059,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3795,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1211,Z5538,Z1211,Z1211⟩,⟨(R u109 Z2122 109),Z6400,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,(R (R Z7299 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z539,Z4824,Z539,Z539⟩,⟨Z1391,(R (R Z5850 u60 60) u124 124),Z1391,Z1391⟩,⟨(R (R Z2266 u36 36) u60 60),Z6554,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R Z3023 u60 60),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z87,Z3433,Z7705,Z87⟩,⟨(R Z772 u80 80),(R (R Z5114 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1536 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2486 u80 80),(R (R Z6782 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u38 Z267 38),Z3620,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1108,(R (R Z5309 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u100 Z1866 100),(R (R Z6294 u16 16) u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 (R u84 Z2664 84) 100),(R Z7107 u88 88),(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2172,Z6438,Z2172,Z2172⟩,⟨Z2858,(R Z7341 u88 88),Z2858,Z2858⟩⟩,⟨⟨Z559,Z4894,Z559,Z559⟩,⟨Z1416,Z5875,Z1416,Z1416⟩,⟨(R u45 (R Z2312 u37 37) 45),Z6588,(R u45 (R Z2312 u37 37) 45),(R u45 (R Z2312 u37 37) 45)⟩,⟨Z3158,(R (R Z7448 u16 16) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,Z7801,(R u65 Z126 65)⟩,⟨Z927,Z5174,Z927,Z927⟩,⟨Z1624,Z6154,Z1624,Z1624⟩,⟨(R u49 Z2526 49),Z6832,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z308,Z3680,Z308,Z308⟩,⟨(R Z1144 u88 88),Z5448,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1984 39),(R (R Z6322 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u38 Z2742 38),Z7177,(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨Z488,Z4739,Z488,Z488⟩,⟨Z1336,(R (R Z5660 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2194,(R Z6472 u88 88),Z2194,Z2194⟩,⟨(R Z2889 u88 88),Z7380,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z585,(R (R Z4934 u60 60) u124 124),Z585,Z585⟩,⟨(R u29 Z1468 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6632,Z2329,Z2329⟩,⟨Z3284,(R (R Z7464 u16 16) u80 80),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3333,(R (R Z7486 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z5011 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z6046,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6696,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z178,Z3545,Z178,Z178⟩,⟨(R u84 Z1023 84),Z5228,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6204,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2577 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3758,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1194,(R (R (R (R Z5507 u60 60) u63 63) u124 124) u127 127),Z1194,Z1194⟩,⟨(R u100 Z2074 100),Z6358,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2787,Z7257,Z2787,Z2787⟩⟩,⟨⟨Z511,Z4799,Z511,Z511⟩,⟨Z1362,(R (R Z5746 u63 63) u127 127),Z1362,Z1362⟩,⟨Z2235,Z6524,Z2235,Z2235⟩,⟨(R Z2970 u60 60),(R (R Z7418 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R Z7660 u88 88),(R u1 Z44 1)⟩,⟨(R Z719 u80 80),(R (R Z5070 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1509 29),Z6086,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2460 u16 16),Z6763,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1854 100),Z6256,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2616 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z380,Z3808,Z380,Z380⟩,⟨Z1221,(R (R Z5569 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2138,Z6412,Z2138,Z2138⟩,⟨Z2845,(R (R Z7303 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z544,(R (R Z4835 u60 60) u124 124),Z544,Z544⟩,⟨Z1395,Z5858,Z1395,Z1395⟩,⟨(R u100 Z2270 100),Z6562,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7434 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,Z7716,(R u1 Z91 1)⟩,⟨Z883,Z5123,Z883,Z883⟩,⟨(R u29 Z1556 29),(R Z6122 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z6786 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z281,Z3639,Z281,Z281⟩,⟨Z1117,Z5420,Z1117,Z1117⟩,⟨(R u100 Z1870 100),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u100 (R u84 Z2673 84) 100),(R Z7117 u88 88),(R u100 (R u84 Z2673 84) 100),(R u100 (R u84 Z2673 84) 100)⟩⟩,⟨⟨(R u65 Z452 65),Z3873,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1299 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,Z6446,Z2177,Z2177⟩,⟨Z2866,Z7346,Z2866,Z2866⟩⟩,⟨⟨Z563,Z4899,Z563,Z563⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5894 u16 16) u80 80),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2316 109),Z6596,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3195,(R (R Z7452 u16 16) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,Z7805,(R u65 Z130 65)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5180 u60 60) u124 124),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1630 u16 16),Z6162,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2530 49),Z6874,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3697,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1148,Z5458,Z1148,Z1148⟩,⟨(R u39 Z1996 39),(R (R Z6330 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u38 Z2751 38),(R (R Z7189 u16 16) u80 80),(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨Z495,(R (R Z4748 u60 60) u124 124),Z495,Z495⟩,⟨Z1343,(R (R Z5692 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2203,(R Z6482 u88 88),Z2203,Z2203⟩,⟨Z2893,Z7395,Z2893,Z2893⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4963 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1473 29),Z5990,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z6642,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3310,(R (R Z7468 u16 16) u80 80),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R Z7567 u88 88),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5044 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),Z6060,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6716 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u100 Z182 100),Z3551,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z1030 84),(R (R Z5234 u63 63) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u100 Z1800 100),Z6216,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2588 49),(R Z6975 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z357,Z3762,Z357,Z357⟩,⟨(R Z1198 u88 88),(R (R Z5518 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,Z6374,Z2083,Z2083⟩,⟨Z2820,Z7284,Z2820,Z2820⟩⟩,⟨⟨Z517,(R (R Z4810 u60 60) u124 124),Z517,Z517⟩,⟨Z1374,(R (R (R (R Z5751 u60 60) u63 63) u124 124) u127 127),Z1374,Z1374⟩,⟨Z2239,Z6536,Z2239,Z2239⟩,⟨Z2990,(R (R Z7422 u16 16) u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3395,(R Z7671 u88 88),(R u65 Z64 65)⟩,⟨Z724,Z5090,Z724,Z724⟩,⟨(R u93 Z1528 93),Z6094,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2469,Z6768,Z2469,Z2469⟩⟩,⟨⟨Z247,Z3602,Z247,Z247⟩,⟨(R u93 Z1083 93),Z5296,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1858 100),Z6264,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2649 u36 36) u60 60),(R (R Z7074 u16 16) u80 80),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨(R Z402 u88 88),Z3826,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1226 u20 20),Z5577,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2153,Z6420,Z2153,Z2153⟩,⟨Z2849,(R Z7320 u88 88),Z2849,Z2849⟩⟩,⟨⟨Z548,(R (R Z4848 u63 63) u127 127),Z548,Z548⟩,⟨Z1407,(R (R Z5862 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u100 Z2277 100),Z6570,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3051 u127 127),(R (R Z7439 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,Z7723,(R u1 Z102 1)⟩,⟨(R (R Z907 u17 17) u20 20),Z5132,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1580 93),Z6132,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z290,Z3647,Z290,Z290⟩,⟨Z1128,(R (R Z5430 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u38 Z1937 38),(R (R Z6310 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2708 113),Z7143,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z465,Z3877,Z465,Z465⟩,⟨Z1321,(R (R Z5647 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2183,(R Z6456 u88 88),Z2183,Z2183⟩,⟨Z2871,Z7351,Z2871,Z2871⟩⟩,⟨⟨Z568,(R (R Z4903 u63 63) u127 127),Z568,Z568⟩,⟨(R u84 Z1444 84),Z5939,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2320 109),Z6606,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3206,(R (R Z7456 u16 16) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z152,Z3505,Z7830,Z152⟩,⟨(R u84 Z967 84),(R (R Z5189 u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1645,(R (R Z6174 u16 16) u80 80),Z1645,Z1645⟩,⟨(R u113 Z2550 113),Z6894,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z328,Z3715,Z328,Z328⟩,⟨Z1157,(R (R Z5463 u63 63) u127 127),Z1157,Z1157⟩,⟨Z2030,(R (R Z6336 u16 16) u80 80),Z2030,Z2030⟩,⟨Z2764,(R (R Z7193 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z499,Z4755,Z499,Z499⟩,⟨Z1347,(R (R Z5704 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2211,Z6494,Z2211,Z2211⟩,⟨(R u113 Z2927 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z595,Z4967,Z595,Z595⟩,⟨(R u29 Z1480 29),Z6006,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z6658,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7472 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3357,Z7605,(R u1 Z36 1)⟩,⟨(R Z692 u16 16),(R (R Z5054 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),Z6068,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6748,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3566,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5246 u63 63) u127 127),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u100 Z1846 100),(R (R Z6234 u16 16) u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2602 113),Z7011,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z365,Z3767,Z365,Z365⟩,⟨Z1204,Z5526,Z1204,Z1204⟩,⟨(R u109 Z2110 109),Z6386,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z524,Z4815,Z524,Z524⟩,⟨Z1383,(R (R Z5842 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2243,Z6544,Z2243,Z2243⟩,⟨(R Z2995 u124 124),(R (R (R Z7426 u16 16) u80 80) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3410,(R Z7678 u88 88),(R u65 Z68 65)⟩,⟨(R Z748 u16 16),(R (R Z5101 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),Z6104,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2482,Z6778,Z2482,Z2482⟩⟩,⟨⟨(R u38 Z262 38),Z3616,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1096,(R (R Z5302 u63 63) u127 127),Z1096,Z1096⟩,⟨(R u100 Z1862 100),Z6278,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R Z7078 u16 16) u80 80),(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R (R Z2653 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z406,Z3842,Z406,Z406⟩,⟨(R u29 Z1266 29),(R (R Z5583 u63 63) u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2165,Z6428,Z2165,Z2165⟩,⟨Z2854,(R Z7336 u88 88),Z2854,Z2854⟩⟩,⟨⟨Z555,(R (R Z4886 u60 60) u124 124),Z555,Z555⟩,⟨Z1411,(R (R Z5869 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u100 Z2286 100),Z6578,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7444 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,Z7775,(R u65 Z116 65)⟩,⟨(R u84 Z923 84),Z5141,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1591 93),Z6140,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,(R Z6818 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R Z297 u102 102),Z3672,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1140,Z5441,Z1140,Z1140⟩,⟨(R u38 (R Z1945 u37 37) 38),(R (R Z6317 u16 16) u80 80),(R u38 (R Z1945 u37 37) 38),(R u38 (R Z1945 u37 37) 38)⟩,⟨(R u113 Z2720 113),Z7151,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z478,Z4733,Z478,Z478⟩,⟨Z1328,(R (R (R (R Z5651 u60 60) u63 63) u124 124) u127 127),Z1328,Z1328⟩,⟨Z2187,(R Z6464 u88 88),Z2187,Z2187⟩,⟨Z2878,Z7370,Z2878,Z2878⟩⟩,⟨⟨Z575,(R (R Z4918 u60 60) u124 124),Z575,Z575⟩,⟨Z1451,Z5958,Z1451,Z1451⟩,⟨(R u109 Z2324 109),Z6620,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3264,(R (R Z7460 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3528,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z971 84),Z5208,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6184,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z334,Z3726,Z334,Z334⟩,⟨Z1167,(R (R Z5493 u63 63) u127 127),Z1167,Z1167⟩,⟨(R u39 Z2038 39),(R (R Z6343 u16 16) u80 80),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2775,(R (R Z7198 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z503,(R (R Z4765 u60 60) u124 124),Z503,Z503⟩,⟨Z1353,Z5733,Z1353,Z1353⟩,⟨Z2223,Z6502,Z2223,Z2223⟩,⟨(R u113 Z2939 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4978 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1485 93),Z6022,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z6666,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,(R (R Z7477 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3326,(R (R Z7482 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z617 u80 80),(R (R Z5001 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2381 u102 102),Z6690,(R Z2381 u102 102),(R Z2381 u102 102)⟩⟩,⟨⟨(R u84 Z175 84),Z3540,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1017 84),Z5220,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6198,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨Z2574,(R (R Z6941 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z349 u103 103),Z3738,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1190,(R (R Z5503 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u38 Z2046 38),(R (R Z6348 u16 16) u80 80),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2784 u102 102),Z7241,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z508,Z4772,Z508,Z508⟩,⟨Z1358,(R (R Z5740 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2231,Z6516,Z2231,Z2231⟩,⟨Z2965,(R (R Z7415 u16 16) u80 80),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3368,(R Z7652 u88 88),(R u1 Z41 1)⟩,⟨Z714,Z5061,Z714,Z714⟩,⟨(R u29 Z1506 29),Z6078,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2457 u16 16),Z6757,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3578,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1851 100),(R Z6246 u88 88),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2613 113),Z7060,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z376,Z3797,Z376,Z376⟩,⟨Z1215,(R (R Z5539 u60 60) u124 124),Z1215,Z1215⟩,⟨(R u109 Z2128 109),(R Z6402 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2842,(R (R Z7300 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z541,(R (R Z4825 u63 63) u127 127),Z541,Z541⟩,⟨Z1392,(R (R (R (R Z5851 u60 60) u63 63) u124 124) u127 127),Z1392,Z1392⟩,⟨(R (R Z2267 u36 36) u60 60),Z6556,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z3041,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z88,Z3434,Z7706,Z88⟩,⟨(R Z773 u80 80),Z5116,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1553,Z6114,Z1553,Z1553⟩,⟨(R Z2487 u80 80),(R (R Z6783 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z268,Z3632,Z268,Z268⟩,⟨Z1111,(R (R Z5310 u60 60) u124 124),Z1111,Z1111⟩,⟨(R u100 Z1867 100),(R (R Z6296 u16 16) u80 80),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2666 100),(R Z7109 u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2174,Z6440,Z2174,Z2174⟩,⟨Z2859,(R Z7342 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z560,(R (R Z4895 u60 60) u124 124),Z560,Z560⟩,⟨Z1419,Z5879,Z1419,Z1419⟩,⟨(R u109 Z2313 109),Z6590,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3181,(R (R Z7449 u16 16) u80 80),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,Z7802,(R u65 Z127 65)⟩,⟨Z928,(R (R Z5175 u60 60) u124 124),Z928,Z928⟩,⟨(R Z1627 u16 16),Z6155,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2527 49),Z6838,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u39 Z309 39),Z3682,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1145 u88 88),(R (R Z5451 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1987 39),(R (R Z6324 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u38 Z2748 38),Z7181,(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨Z489,Z4744,Z489,Z489⟩,⟨Z1337,Z5661,Z1337,Z1337⟩,⟨Z2197,(R Z6476 u88 88),Z2197,Z2197⟩,⟨(R Z2890 u88 88),Z7384,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4936 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1469 29),Z5974,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z6636,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3304,(R (R Z7465 u16 16) u80 80),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3335,(R (R Z7487 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z5039 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1494 93),Z6050,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z6698,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3546,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1024 84),Z5231,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1765,Z6206,Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R (R Z6945 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z353,Z3759,Z353,Z353⟩,⟨(R Z1195 u88 88),(R (R Z5508 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u100 Z2075 100),Z6362,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u39 Z2797 39),Z7265,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z512,Z4802,Z512,Z512⟩,⟨Z1368,(R (R Z5747 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2236,Z6528,Z2236,Z2236⟩,⟨Z2978,(R (R Z7419 u16 16) u80 80),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3382,(R Z7661 u88 88),(R u1 Z45 1)⟩,⟨(R Z720 u80 80),(R (R Z5072 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1510 29),Z6088,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2461 u16 16),(R (R Z6764 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u65 Z233 65),Z3591,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z5266,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1855 100),Z6258,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2617 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z383,Z3811,Z383,Z383⟩,⟨(R Z1222 u20 20),(R (R Z5571 u63 63) u127 127),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2144,Z6414,Z2144,Z2144⟩,⟨Z2846,(R (R Z7304 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z545,Z4836,Z545,Z545⟩,⟨Z1396,(R (R Z5859 u63 63) u127 127),Z1396,Z1396⟩,⟨Z2272,Z6564,Z2272,Z2272⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7435 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3452,Z7717,(R u1 Z92 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z5124 u60 60) u124 124),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u29 Z1564 29),Z6126,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z284,Z3641,Z284,Z284⟩,⟨Z1119,Z5424,Z1119,Z1119⟩,⟨(R u109 Z1917 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2681,Z7120,Z2681,Z2681⟩⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,⟨(R Z1304 u81 81),(R (R Z5635 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2178,(R Z6450 u88 88),Z2178,Z2178⟩,⟨Z2867,Z7348,Z2867,Z2867⟩⟩,⟨⟨Z564,(R (R Z4900 u63 63) u127 127),Z564,Z564⟩,⟨Z1440,(R Z5907 u88 88),Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6600,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3198,(R (R Z7453 u16 16) u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z139,Z3498,Z7808,Z139⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5182 u63 63) u127 127),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1631 u16 16),Z6164,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2531 49),Z6885,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z317,Z3708,Z317,Z317⟩,⟨Z1149,Z5460,Z1149,Z1149⟩,⟨(R u39 (R Z1998 u37 37) 39),(R (R Z6332 u16 16) u80 80),(R u39 (R Z1998 u37 37) 39),(R u39 (R Z1998 u37 37) 39)⟩,⟨(R u38 Z2754 38),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨Z496,(R (R Z4750 u63 63) u127 127),Z496,Z496⟩,⟨Z1344,(R (R Z5695 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2204,(R Z6484 u88 88),Z2204,Z2204⟩,⟨(R u49 Z2895 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z591 u16 16),Z4964,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1474 29),Z5994,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6646,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7469 u16 16) u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3352,(R Z7576 u88 88),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5051 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z6062,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z6720,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3555,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1031 84),Z5236,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u100 Z1801 100),Z6218,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2589 49),Z6984,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z359,Z3763,Z359,Z359⟩,⟨(R Z1199 u88 88),Z5519,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),Z6378,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7291,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z518,Z4811,Z518,Z518⟩,⟨Z1377,(R (R Z5752 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2240,Z6538,Z2240,Z2240⟩,⟨Z2991,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3397,(R Z7672 u88 88),(R u65 Z65 65)⟩,⟨(R Z745 u16 16),Z5098,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1529 93),Z6096,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2473,Z6770,Z2473,Z2473⟩⟩,⟨⟨Z255,Z3613,Z255,Z255⟩,⟨(R u93 Z1088 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u100 Z1859 100),Z6268,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7075 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3827,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1227 u20 20),(R (R Z5578 u60 60) u124 124),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2156,Z6422,Z2156,Z2156⟩,⟨Z2850,Z7323,Z2850,Z2850⟩⟩,⟨⟨Z550,Z4855,Z550,Z550⟩,⟨Z1408,(R (R Z5865 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u100 Z2279 100),Z6572,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3105,(R (R Z7440 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,Z7745,(R u1 Z103 1)⟩,⟨(R u84 Z920 84),(R (R Z5135 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1581 93),Z6134,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z294,Z3649,Z294,Z294⟩,⟨Z1131,Z5437,Z1131,Z1131⟩,⟨(R u38 Z1940 38),(R (R Z6312 u16 16) u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2713 113),Z7145,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z471,Z3878,Z471,Z471⟩,⟨Z1322,Z5648,Z1322,Z1322⟩,⟨Z2184,(R Z6458 u88 88),Z2184,Z2184⟩,⟨Z2872,Z7352,Z2872,Z2872⟩⟩,⟨⟨Z569,Z4910,Z569,Z569⟩,⟨Z1445,Z5942,Z1445,Z1445⟩,⟨(R u109 Z2321 109),Z6614,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,(R (R Z7457 u16 16) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3506,Z7833,(R Z162 u20 20)⟩,⟨(R u84 Z968 84),(R (R Z5190 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6176 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z329,Z3716,Z329,Z329⟩,⟨Z1158,Z5490,Z1158,Z1158⟩,⟨(R u39 (R u38 Z2032 38) 39),(R (R Z6340 u16 16) u80 80),(R u39 (R u38 Z2032 38) 39),(R u39 (R u38 Z2032 38) 39)⟩,⟨Z2769,(R (R Z7194 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z500,Z4757,Z500,Z500⟩,⟨Z1348,(R (R Z5705 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2212,Z6496,Z2212,Z2212⟩,⟨(R u113 Z2928 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z601,Z4972,Z601,Z601⟩,⟨(R u29 Z1481 29),Z6012,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6660,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨(R Z3316 u124 124),(R (R Z7473 u16 16) u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3359,Z7610,(R u1 Z37 1)⟩,⟨(R Z693 u16 16),(R (R (R (R Z5055 u60 60) u63 63) u124 124) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),Z6070,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R (R Z6749 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3568,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5247,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u100 Z1847 100),(R (R Z6235 u16 16) u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2603 113),Z7014,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z366,Z3774,Z366,Z366⟩,⟨Z1205,(R (R Z5529 u60 60) u124 124),Z1205,Z1205⟩,⟨(R u109 Z2115 109),Z6390,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7296 u16 16) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z525,Z4820,Z525,Z525⟩,⟨Z1388,(R (R Z5847 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2246,Z6546,Z2246,Z2246⟩,⟨(R Z2996 u124 124),(R (R (R Z7427 u16 16) u80 80) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3413,(R Z7687 u88 88),(R u65 Z69 65)⟩,⟨Z767,Z5111,Z767,Z767⟩,⟨(R u93 Z1533 93),Z6106,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2483 u80 80),(R (R Z6779 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u38 Z263 38),Z3617,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1099,(R (R Z5304 u60 60) u124 124),Z1099,Z1099⟩,⟨(R u100 Z1863 100),Z6280,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R Z7079 u16 16) u80 80),(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R (R Z2654 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3843,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1267 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2166,Z6432,Z2166,Z2166⟩,⟨Z2855,(R Z7337 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z556,Z4887,Z556,Z556⟩,⟨Z1412,(R (R (R (R Z5870 u60 60) u63 63) u124 124) u127 127),Z1412,Z1412⟩,⟨(R Z2291 u124 124),Z6580,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7445 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,Z7779,(R u65 Z117 65)⟩,⟨(R u84 Z924 84),Z5144,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1593 93),Z6142,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),(R Z6821 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3675,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1141,(R (R Z5442 u63 63) u127 127),Z1141,Z1141⟩,⟨(R u38 (R Z1946 u37 37) 38),(R (R Z6318 u16 16) u80 80),(R u38 (R Z1946 u37 37) 38),(R u38 (R Z1946 u37 37) 38)⟩,⟨(R u113 Z2726 113),Z7156,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z481,Z4734,Z481,Z481⟩,⟨Z1329,(R (R Z5652 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2188,(R Z6466 u88 88),Z2188,Z2188⟩,⟨Z2880,Z7371,Z2880,Z2880⟩⟩,⟨⟨Z579,Z4919,Z579,Z579⟩,⟨(R u84 Z1453 84),Z5962,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2325 109),Z6622,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3278,(R (R Z7461 u16 16) u80 80),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3531,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z972 84),Z5210,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6186 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,Z3729,Z340,Z340⟩,⟨Z1169,Z5495,Z1169,Z1169⟩,⟨(R u39 Z2039 39),(R (R Z6344 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2778,(R (R Z7199 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z504,Z4766,Z504,Z504⟩,⟨Z1354,(R (R Z5735 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2224,Z6504,Z2224,Z2224⟩,⟨Z2942,(R (R Z7410 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z613 u80 80),Z4980,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1486 93),Z6026,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),Z6668,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3320,(R (R Z7478 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R (R Z7484 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z618,Z5005,Z618,Z618⟩,⟨(R u93 Z1491 93),(R (R Z6043 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z6692,Z2382,Z2382⟩⟩,⟨⟨(R u100 Z176 100),Z3542,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u84 Z1018 84),(R (R Z5221 u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u100 Z1752 100),Z6200,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2575,(R (R Z6942 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z350 u103 103),Z3741,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1191,(R (R Z5505 u63 63) u127 127),Z1191,Z1191⟩,⟨Z2050,Z6350,Z2050,Z2050⟩,⟨(R Z2785 u102 102),Z7247,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z509,(R (R Z4781 u60 60) u124 124),Z509,Z509⟩,⟨Z1359,(R (R Z5742 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2232,Z6518,Z2232,Z2232⟩,⟨(R Z2967 u60 60),(R (R Z7416 u16 16) u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3370,(R Z7653 u88 88),(R u1 Z42 1)⟩,⟨Z715,Z5062,Z715,Z715⟩,⟨(R u29 Z1507 29),Z6082,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2458 u16 16),Z6759,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3582,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1056 29),Z5262,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u100 Z1852 100),Z6252,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2614 113),Z7061,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3799,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1216,(R (R Z5541 u63 63) u127 127),Z1216,Z1216⟩,⟨(R Z2133 u97 97),(R Z6404 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2843,(R (R Z7301 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z542,Z4831,Z542,Z542⟩,⟨Z1393,(R (R Z5852 u63 63) u127 127),Z1393,Z1393⟩,⟨(R (R Z2268 u36 36) u60 60),Z6558,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3045,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3437,Z7707,(R u1 Z89 1)⟩,⟨(R Z774 u80 80),Z5120,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1554 29),Z6118,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z275,Z3633,Z275,Z275⟩,⟨Z1114,(R (R (R (R Z5311 u60 60) u63 63) u124 124) u127 127),Z1114,Z1114⟩,⟨(R u100 Z1868 100),(R (R Z6298 u16 16) u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u84 Z2667 84),(R Z7110 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),Z5601,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,Z6442,Z2175,Z2175⟩,⟨Z2860,Z7344,Z2860,Z2860⟩⟩,⟨⟨Z561,(R (R Z4897 u63 63) u127 127),Z561,Z561⟩,⟨Z1425,Z5883,Z1425,Z1425⟩,⟨(R u109 Z2314 109),Z6592,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3182,(R (R Z7450 u16 16) u80 80),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,Z7803,(R u65 Z128 65)⟩,⟨(R Z934 u81 81),Z5176,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1628,Z6156,Z1628,Z1628⟩,⟨(R u49 Z2528 49),Z6856,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3684,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1146,Z5452,Z1146,Z1146⟩,⟨(R u39 Z1994 39),(R (R Z6326 u16 16) u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2749,Z7187,Z2749,Z2749⟩⟩,⟨⟨Z491,Z4745,Z491,Z491⟩,⟨Z1341,(R (R Z5662 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2198,(R Z6478 u88 88),Z2198,Z2198⟩,⟨(R Z2891 u88 88),Z7388,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z587 u16 16),Z4960,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1470 29),Z5978,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6638,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3305,(R (R Z7466 u16 16) u80 80),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R (R Z7488 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z5041 u63 63) u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1495 93),(R Z6054 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6708,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u100 Z180 100),Z3547,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u84 Z1025 84),(R (R Z5232 u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6208,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u49 Z2579 49),(R Z6971 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z354,Z3760,Z354,Z354⟩,⟨(R Z1196 u88 88),Z5509,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2076,Z6366,Z2076,Z2076⟩,⟨(R Z2809 u63 63),Z7269,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z513,Z4808,Z513,Z513⟩,⟨Z1369,(R (R Z5749 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2237,Z6532,Z2237,Z2237⟩,⟨Z2979,(R (R Z7420 u16 16) u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3392,(R Z7662 u88 88),(R u65 Z62 65)⟩,⟨(R Z721 u80 80),Z5088,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1526,Z6090,Z1526,Z1526⟩,⟨Z2466,Z6766,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z239 65),Z3594,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1077 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1856 100),Z6260,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2626,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z386,Z3821,Z386,Z386⟩,⟨(R Z1223 u20 20),(R (R Z5574 u60 60) u124 124),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2150,Z6416,Z2150,Z2150⟩,⟨Z2847,(R (R Z7305 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z546,(R (R Z4837 u63 63) u127 127),Z546,Z546⟩,⟨Z1400,(R (R Z5860 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u100 Z2273 100),Z6566,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3049 u124 124),(R (R Z7436 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3454,Z7718,(R u1 Z99 1)⟩,⟨(R (R Z905 u17 17) u20 20),Z5125,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u29 Z1565 29),Z6128,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z285,Z3642,Z285,Z285⟩,⟨Z1120,Z5427,Z1120,Z1120⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R Z6306 u16 16) u80 80),(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,⟨(R u49 Z2682 49),Z7137,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨Z1307,(R (R Z5640 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2180,(R Z6452 u88 88),Z2180,Z2180⟩,⟨Z2868,Z7349,Z2868,Z2868⟩⟩,⟨⟨Z565,(R (R Z4901 u60 60) u124 124),Z565,Z565⟩,⟨(R u84 Z1441 84),Z5910,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2318 109),Z6602,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3201,(R (R Z7454 u16 16) u80 80),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z141,Z3500,Z7816,Z141⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5187 u60 60) u124 124),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1632 u16 16),Z6167,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2532 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3710,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1154,(R (R Z5461 u60 60) u124 124),Z1154,Z1154⟩,⟨(R u39 (R Z1999 u37 37) 39),(R (R Z6334 u16 16) u80 80),(R u39 (R Z1999 u37 37) 39),(R u39 (R Z1999 u37 37) 39)⟩,⟨Z2756,(R (R Z7191 u16 16) u80 80),Z2756,Z2756⟩⟩,⟨⟨Z497,Z4751,Z497,Z497⟩,⟨Z1345,(R (R Z5697 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2207,(R Z6486 u88 88),Z2207,Z2207⟩,⟨(R u49 Z2901 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z593,(R (R Z4965 u63 63) u127 127),Z593,Z593⟩,⟨(R u29 Z1475 29),Z5998,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2335 45),Z6648,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7470 u16 16) u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3353,Z7597,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5052,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z6064,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3563,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1035 84),(R (R Z5244 u60 60) u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6220,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2590 49),Z7001,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z360,Z3764,Z360,Z360⟩,⟨Z1200,(R (R Z5520 u63 63) u127 127),Z1200,Z1200⟩,⟨(R u45 Z2090 45),Z6382,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2835 u127 127),(R (R Z7293 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z519,(R (R Z4812 u63 63) u127 127),Z519,Z519⟩,⟨Z1380,(R (R Z5840 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2241,Z6540,Z2241,Z2241⟩,⟨(R Z2993 u124 124),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3399,(R Z7673 u88 88),(R u65 Z66 65)⟩,⟨(R Z746 u16 16),(R (R Z5099 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1530 93),Z6098,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2475,Z6771,Z2475,Z2475⟩⟩,⟨⟨(R u38 Z256 38),Z3614,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1091 u81 81),(R (R Z5300 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u100 Z1860 100),Z6270,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2651 u20 20) u36 36),(R (R Z7076 u16 16) u80 80),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3829,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1254,(R (R Z5580 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2159,Z6424,Z2159,Z2159⟩,⟨Z2852,(R Z7332 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z551,(R (R Z4856 u60 60) u124 124),Z551,Z551⟩,⟨Z1409,(R (R (R (R Z5867 u60 60) u63 63) u124 124) u127 127),Z1409,Z1409⟩,⟨Z2281,Z6574,Z2281,Z2281⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7442 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,Z7769,(R u1 Z104 1)⟩,⟨(R u84 Z921 84),Z5136,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1582 93),Z6136,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3651,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1138,Z5439,Z1138,Z1138⟩,⟨(R u38 Z1942 38),(R (R Z6314 u16 16) u80 80),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2714 113),Z7148,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z472,Z3879,Z472,Z472⟩,⟨Z1323,(R (R Z5649 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2185,(R Z6460 u88 88),Z2185,Z2185⟩,⟨Z2874,Z7362,Z2874,Z2874⟩⟩,⟨⟨Z573,Z4915,Z573,Z573⟩,⟨(R u84 Z1447 84),Z5947,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2322 109),Z6616,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,(R (R Z7458 u16 16) u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3517,Z7843,(R Z163 u36 36)⟩,⟨(R u84 Z969 84),(R (R (R (R Z5191 u60 60) u63 63) u124 124) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1654 u88 88),Z6178,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2552 113),(R Z6920 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z331,Z3719,Z331,Z331⟩,⟨Z1160,(R (R Z5491 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u39 (R u38 Z2033 38) 39),(R (R Z6341 u16 16) u80 80),(R u39 (R u38 Z2033 38) 39),(R u39 (R u38 Z2033 38) 39)⟩,⟨Z2771,(R (R Z7195 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨Z501,Z4761,Z501,Z501⟩,⟨Z1349,(R (R (R (R Z5706 u60 60) u63 63) u124 124) u127 127),Z1349,Z1349⟩,⟨Z2219,Z6498,Z2219,Z2219⟩,⟨(R u113 Z2933 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z605,(R (R Z4976 u60 60) u124 124),Z605,Z605⟩,⟨(R u29 Z1483 29),Z6014,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),Z6662,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3317,(R (R Z7474 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3361,(R Z7635 u88 88),(R u1 Z38 1)⟩,⟨(R Z694 u16 16),(R (R Z5056 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),Z6072,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2441,Z6751,Z2441,Z2441⟩⟩,⟨⟨Z194,Z3569,Z194,Z194⟩,⟨(R u84 Z1039 84),Z5252,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u100 Z1848 100),(R (R Z6236 u16 16) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2604 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z369,Z3793,Z369,Z369⟩,⟨Z1209,Z5530,Z1209,Z1209⟩,⟨(R u109 Z2116 109),Z6394,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7297 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z528,Z4822,Z528,Z528⟩,⟨Z1389,Z5848,Z1389,Z1389⟩,⟨Z2249,Z6548,Z2249,Z2249⟩,⟨(R Z2998 u124 124),(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,Z7698,(R u65 Z70 65)⟩,⟨Z768,(R (R Z5112 u60 60) u124 124),Z768,Z768⟩,⟨(R u93 Z1534 93),Z6108,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2484 u80 80),(R (R Z6780 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u38 Z265 38),Z3618,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1106,(R (R Z5307 u60 60) u124 124),Z1106,Z1106⟩,⟨(R u100 Z1864 100),Z6282,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u100 Z2660 100),(R (R Z7080 u16 16) u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z429,Z3848,Z429,Z429⟩,⟨(R Z1278 u17 17),(R (R (R (R Z5585 u60 60) u63 63) u124 124) u127 127),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2170,Z6434,Z2170,Z2170⟩,⟨Z2856,(R Z7338 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z557,(R (R Z4888 u63 63) u127 127),Z557,Z557⟩,⟨Z1413,(R (R Z5871 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6584,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7446 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,Z7787,(R u65 Z118 65)⟩,⟨(R u84 Z925 84),(R (R Z5145 u60 60) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1604 u127 127),Z6144,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2524 49),(R Z6822 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3677,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1142 u88 88),Z5443,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u38 (R Z1948 u37 37) 38),(R (R Z6319 u16 16) u80 80),(R u38 (R Z1948 u37 37) 38),(R u38 (R Z1948 u37 37) 38)⟩,⟨Z2731,Z7169,Z2731,Z2731⟩⟩,⟨⟨Z483,Z4737,Z483,Z483⟩,⟨Z1330,Z5657,Z1330,Z1330⟩,⟨Z2189,(R Z6468 u88 88),Z2189,Z2189⟩,⟨Z2883,Z7375,Z2883,Z2883⟩⟩,⟨⟨Z580,(R (R Z4920 u63 63) u127 127),Z580,Z580⟩,⟨(R u84 Z1456 84),Z5964,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2326 109),Z6624,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3279,(R (R Z7462 u16 16) u80 80),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3533,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z979,Z5216,Z979,Z979⟩,⟨(R (R Z1658 u80 80) u88 88),Z6190,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z343,Z3733,Z343,Z343⟩,⟨Z1172,(R (R Z5496 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u39 Z2040 39),(R (R Z6345 u16 16) u80 80),(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R Z2781 u102 102),(R (R Z7200 u16 16) u80 80),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z505,(R (R Z4767 u63 63) u127 127),Z505,Z505⟩,⟨Z1355,Z5736,Z1355,Z1355⟩,⟨Z2225,Z6506,Z2225,Z2225⟩,⟨Z2946,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4988 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1487 93),Z6030,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),Z6672,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3321,(R (R Z7479 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3331,(R (R Z7485 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z5009 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6694,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3543,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z1019 84),Z5222,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z1753 100),Z6202,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2576 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3756,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1193,(R (R Z5506 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u100 Z2073 100),(R Z6354 u88 88),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2786 u102 102),Z7254,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z510,(R (R Z4783 u63 63) u127 127),Z510,Z510⟩,⟨Z1360,Z5743,Z1360,Z1360⟩,⟨Z2233,Z6520,Z2233,Z2233⟩,⟨(R Z2968 u60 60),(R (R Z7417 u16 16) u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3373,(R Z7658 u88 88),(R u1 Z43 1)⟩,⟨(R Z718 u80 80),Z5067,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),Z6084,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2459 u16 16),Z6762,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3585,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1065 u17 17),Z5264,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u100 Z1853 100),Z6254,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2615 113),Z7066,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3800,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1217,Z5568,Z1217,Z1217⟩,⟨Z2136,Z6410,Z2136,Z2136⟩,⟨Z2844,(R (R Z7302 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z543,Z4834,Z543,Z543⟩,⟨Z1394,(R (R Z5857 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2269,Z6560,Z2269,Z2269⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7433 u16 16) u80 80) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3439,Z7708,(R u1 Z90 1)⟩,⟨Z776,Z5121,Z776,Z776⟩,⟨(R u29 Z1555 29),Z6120,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2499 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z276,Z3635,Z276,Z276⟩,⟨Z1116,(R (R Z5312 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u100 Z1869 100),(R (R Z6300 u16 16) u80 80),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u100 (R u84 Z2670 84) 100),(R Z7111 u88 88),(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,Z6444,Z2176,Z2176⟩,⟨Z2864,Z7345,Z2864,Z2864⟩⟩,⟨⟨Z562,(R (R Z4898 u60 60) u124 124),Z562,Z562⟩,⟨(R (R Z1437 u20 20) u60 60),Z5886,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),Z6594,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,(R (R Z7451 u16 16) u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3495,Z7804,(R u65 Z129 65)⟩,⟨Z936,(R (R Z5177 u63 63) u127 127),Z936,Z936⟩,⟨(R Z1629 u16 16),Z6158,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2529 49),Z6868,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z314,Z3688,Z314,Z314⟩,⟨(R Z1147 u88 88),(R (R Z5453 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1995 39),(R (R Z6328 u16 16) u80 80),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u38 Z2750 38),(R (R Z7188 u16 16) u80 80),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z492,Z4747,Z492,Z492⟩,⟨Z1342,(R (R Z5690 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2199,(R Z6480 u88 88),Z2199,Z2199⟩,⟨(R Z2892 u88 88),Z7394,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z588 u16 16),Z4962,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1471 29),Z5986,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),Z6640,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3306,(R (R Z7467 u16 16) u80 80),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,Z7557,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5043,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z6058,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z6710,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3550,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1029 84),Z5233,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u100 Z1799 100),Z6210,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2587 49),(R Z6973 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z356,Z3761,Z356,Z356⟩,⟨(R Z1197 u88 88),Z5514,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2080 u102 102) u103 103),Z6368,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2817,Z7277,Z2817,Z2817⟩⟩,⟨⟨Z515,Z4809,Z515,Z515⟩,⟨Z1370,(R (R Z5750 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2238,Z6534,Z2238,Z2238⟩,⟨Z2989,(R (R Z7421 u16 16) u80 80),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3393,(R Z7663 u88 88),(R u65 Z63 65)⟩,⟨Z722,Z5089,Z722,Z722⟩,⟨(R u93 Z1527 93),Z6092,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2467,(R Z6767 u88 88),Z2467,Z2467⟩⟩,⟨⟨Z244,Z3595,Z244,Z244⟩,⟨(R u93 Z1082 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1857 100),Z6262,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2628,(R (R Z7073 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3823,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1224 u20 20),(R (R Z5576 u63 63) u127 127),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2151,Z6418,Z2151,Z2151⟩,⟨Z2848,(R (R Z7306 u16 16) u80 80),Z2848,Z2848⟩⟩,⟨⟨Z547,(R (R Z4846 u60 60) u124 124),Z547,Z547⟩,⟨Z1406,(R (R (R (R Z5861 u60 60) u63 63) u124 124) u127 127),Z1406,Z1406⟩,⟨Z2275,Z6568,Z2275,Z2275⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7437 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3455,Z7719,(R u1 Z100 1)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z5126 u63 63) u127 127),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u29 Z1567 29),Z6130,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z287,Z3644,Z287,Z287⟩,⟨Z1127,(R (R Z5428 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u38 Z1936 38),(R (R Z6308 u16 16) u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2705 u37 37),Z7138,(R Z2705 u37 37),(R Z2705 u37 37)⟩⟩,⟨⟨Z460,Z3876,Z460,Z460⟩,⟨Z1315,(R (R Z5642 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2182,(R Z6454 u88 88),Z2182,Z2182⟩,⟨Z2869,Z7350,Z2869,Z2869⟩⟩,⟨⟨Z567,(R (R (R (R Z4902 u60 60) u63 63) u124 124) u127 127),Z567,Z567⟩,⟨Z1442,Z5915,Z1442,Z1442⟩,⟨(R u109 Z2319 109),Z6604,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3205,(R (R Z7455 u16 16) u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z146,Z3501,Z7823,Z146⟩,⟨(R (R Z960 u17 17) u20 20),Z5188,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1639,Z6170,Z1639,Z1639⟩,⟨(R u113 Z2549 113),Z6892,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z321,Z3713,Z321,Z321⟩,⟨Z1155,Z5462,Z1155,Z1155⟩,⟨(R u39 (R Z2001 u37 37) 39),(R (R Z6335 u16 16) u80 80),(R u39 (R Z2001 u37 37) 39),(R u39 (R Z2001 u37 37) 39)⟩,⟨Z2762,(R (R Z7192 u16 16) u80 80),Z2762,Z2762⟩⟩,⟨⟨Z498,Z4753,Z498,Z498⟩,⟨Z1346,(R (R Z5702 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2209,(R Z6488 u88 88),Z2209,Z2209⟩,⟨(R u113 Z2921 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z594,Z4966,Z594,Z594⟩,⟨(R u29 Z1476 29),Z6004,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2336 45),Z6656,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7471 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3355,Z7598,Z35⟩,⟨Z671,(R (R Z5053 u63 63) u127 127),Z671,Z671⟩,⟨Z1500,Z6066,Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z6737,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u100 Z185 100),Z3564,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5245,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u100 Z1845 100),Z6228,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2591 49),Z7009,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z363,Z3765,Z363,Z363⟩,⟨Z1203,Z5525,Z1203,Z1203⟩,⟨(R Z2107 u33 33),Z6384,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2836 u103 103),(R (R Z7294 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z522,Z4814,Z522,Z522⟩,⟨Z1381,Z5841,Z1381,Z1381⟩,⟨Z2242,Z6542,Z2242,Z2242⟩,⟨(R Z2994 u124 124),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3401,(R Z7674 u88 88),(R u65 Z67 65)⟩,⟨(R Z747 u16 16),Z5100,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z6102,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2478,Z6772,Z2478,Z2478⟩⟩,⟨⟨Z261,Z3615,Z261,Z261⟩,⟨Z1095,Z5301,Z1095,Z1095⟩,⟨(R u100 Z1861 100),Z6276,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R Z7077 u16 16) u80 80),(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3830,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 Z1255 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2164,Z6426,Z2164,Z2164⟩,⟨Z2853,(R Z7335 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z554,(R (R Z4858 u63 63) u127 127),Z554,Z554⟩,⟨Z1410,(R (R Z5868 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u100 Z2283 100),Z6576,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7443 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,Z7774,(R u65 Z115 65)⟩,⟨(R u84 Z922 84),(R (R Z5137 u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1590 93),Z6138,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6809,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3671,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1139,(R (R Z5440 u60 60) u124 124),Z1139,Z1139⟩,⟨(R u38 Z1943 38),(R (R Z6316 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2719 113),Z7150,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z475,Z3881,Z475,Z475⟩,⟨Z1327,(R (R Z5650 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2186,(R Z6462 u88 88),Z2186,Z2186⟩,⟨Z2877,Z7367,Z2877,Z2877⟩⟩,⟨⟨Z574,Z4917,Z574,Z574⟩,⟨(R u84 Z1450 84),Z5954,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2323 109),Z6618,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R (R Z7459 u16 16) u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3527,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z970 84),(R (R Z5192 u63 63) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1655 u80 80),Z6182,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2553 113),Z6924,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z332,Z3725,Z332,Z332⟩,⟨Z1165,Z5492,Z1165,Z1165⟩,⟨(R u39 (R u38 Z2034 38) 39),(R (R Z6342 u16 16) u80 80),(R u39 (R u38 Z2034 38) 39),(R u39 (R u38 Z2034 38) 39)⟩,⟨Z2773,(R (R Z7197 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z502,Z4764,Z502,Z502⟩,⟨Z1350,(R (R Z5707 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2222,Z6500,Z2222,Z2222⟩,⟨(R u113 Z2934 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z607,Z4977,Z607,Z607⟩,⟨(R u93 Z1484 93),Z6018,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),Z6664,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,(R (R Z7475 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3363,(R Z7636 u88 88),(R u1 Z39 1)⟩,⟨(R Z695 u16 16),Z5058,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),Z6074,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2452,Z6753,Z2452,Z2452⟩⟩,⟨⟨(R u1 Z195 1),Z3572,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5254,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u100 Z1849 100),Z6238,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2605 113),(R Z7056 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z372,Z3794,Z372,Z372⟩,⟨Z1210,(R (R Z5531 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u109 Z2121 109),Z6398,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,(R (R Z7298 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z531,(R (R Z4823 u60 60) u124 124),Z531,Z531⟩,⟨Z1390,(R (R Z5849 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2255,Z6552,Z2255,Z2255⟩,⟨Z2999,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3432,Z7703,(R u65 Z71 65)⟩,⟨(R Z771 u80 80),Z5113,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2485 u80 80),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u38 Z266 38),Z3619,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1107,Z5308,Z1107,Z1107⟩,⟨(R u100 Z1865 100),Z6288,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u84 Z2661 84),(R (R Z7081 u16 16) u80 80),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3850,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),(R (R Z5586 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,Z6436,Z2171,Z2171⟩,⟨Z2857,(R Z7339 u88 88),Z2857,Z2857⟩⟩,⟨⟨Z558,(R (R Z4891 u60 60) u124 124),Z558,Z558⟩,⟨Z1414,(R (R (R (R Z5872 u60 60) u63 63) u124 124) u127 127),Z1414,Z1414⟩,⟨(R u45 Z2302 45),Z6586,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7447 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,Z7794,(R u65 Z125 65)⟩,⟨Z926,(R (R Z5147 u63 63) u127 127),Z926,Z926⟩,⟨Z1606,Z6146,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z6831,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3679,Z300,Z300⟩,⟨(R Z1143 u88 88),Z5447,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1983 39),(R (R Z6320 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2734,(R (R Z7173 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z486,Z4738,Z486,Z486⟩,⟨Z1335,Z5659,Z1335,Z1335⟩,⟨Z2191,(R Z6470 u88 88),Z2191,Z2191⟩,⟨(R Z2888 u88 88),Z7376,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z581,Z4923,Z581,Z581⟩,⟨(R Z1462 u124 124),(R (R Z5970 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2328 109),Z6626,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3280,(R (R Z7463 u16 16) u80 80),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z172,Z3534,Z172,Z172⟩,⟨Z980,Z5218,Z980,Z980⟩,⟨Z1712,Z6194,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z347,Z3735,Z347,Z347⟩,⟨Z1186,Z5497,Z1186,Z1186⟩,⟨(R u38 Z2044 38),(R (R Z6346 u16 16) u80 80),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2782,(R (R Z7201 u16 16) u80 80),Z2782,Z2782⟩⟩,⟨⟨Z506,Z4769,Z506,Z506⟩,⟨Z1356,(R (R Z5737 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2229,Z6508,Z2229,Z2229⟩,⟨Z2952,(R (R Z7413 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z615,(R (R Z4990 u63 63) u127 127),Z615,Z615⟩,⟨(R u93 Z1488 93),Z6034,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),Z6676,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3323,(R (R Z7480 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40885 ok40885)
