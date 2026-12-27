import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s25853 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 136351522422836) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 7305586271203111387150) (lf 114912455614601) (lf 114912455614601)) (lf 15638241481)) (node (node (lf 1187977) (lf 3195253) (lf 1187977) (lf 1187977)) (node (lf 132503030849681) (lf 1130531059214909452) (lf 132503030849681) (lf 132503030849681)) (node (lf 53331750395977) (lf 1153012774138593302) (lf 53331750395977) (lf 53331750395977)) (lf 62129722695761)) (node (node (lf 14026940553) (lf 136350046027806) (lf 14026940553) (lf 14026940553)) (node (lf 66524816023607) (lf 2056368) (lf 66524816023607) (lf 66524816023607)) (node (lf 761931) (lf 13154779204) (lf 761931) (lf 761931)) (lf 139104664461525)) (node (node (lf 12819095695) (lf 1835104) (lf 12819095695) (lf 12819095695)) (node (lf 4228309023) (lf 1044931879700856840) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 1153051260267364422) (lf 1925351) (lf 1925351)) (lf 9445872513900345131228))) (node (node (node (lf 4630585349) (lf 3375425) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 8855401031261475225664) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162629) (lf 9076545759876487626766) (lf 59928820162629) (lf 59928820162629)) (lf 68726792478765)) (node (node (lf 42334217707533) (lf 86871082516496) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089971177462849682) (lf 1130531059349127182) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 132505178546321) (lf 8560181045397803286550) (lf 132505178546321) (lf 132505178546321)) (lf 141303419347153)) (node (node (lf 14295408773) (lf 112161863598126) (lf 14295408773) (lf 14295408773)) (node (lf 12953526453) (lf 1130533261996294212) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 16510222454) (lf 1728667) (lf 1728667)) (lf 136905775440055)) (node (node (lf 1315106070263537668) (lf 7822230222052832739358) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 17248559293) (lf 1153035862943596552) (lf 17248559293) (lf 17248559293)) (node (lf 15638241445) (lf 134155988795496) (lf 15638241445) (lf 15638241445)) (lf 1157563658807279808))) (node (node (node (lf 13221798021) (lf 3408207) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 136354475212896) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 114358739402766) (lf 114912724033677) (lf 114912724033677)) (lf 139104396091621)) (node (node (lf 17043571204103) (lf 86871082516496) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702322458773) (lf 1130537656955863062) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 1153030367264423972) (lf 64327135043605) (lf 64327135043605)) (lf 16577896691)) (node (node (lf 14429708439) (lf 109963377180726) (lf 14429708439) (lf 14429708439)) (node (lf 1548467) (lf 16846225512) (lf 1548467) (lf 1548467)) (node (lf 1135030266232471756) (lf 127555697705016) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 1693419988130267192)) (node (node (lf 1324114369164140550) (lf 100067101294636) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 117111747289221) (lf 9002650696090946486284) (lf 117111747289221) (lf 117111747289221)) (lf 7986798631) (lf 3260681))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 936833943771676680) (lf 131403384938639) (lf 131403384938639)) (node (lf 5033746447) (lf 9002947938064399990804) (lf 5033746447) (lf 5033746447)) (lf 1957999)) (node (node (lf 9346855575561) (lf 8855337954478412857360) (lf 9346855575561) (lf 9346855575561)) (node (lf 93694038668630720082395158) (lf 1130511269750145062) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672326) (lf 114360350015526) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 112434676557187077582258228)) (node (node (lf 1515669) (lf 136352864600136) (lf 1515669) (lf 1515669)) (node (lf 4362575917) (lf 1130538762775740532) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818512) (lf 8707908145663846449220) (lf 193520556818512) (lf 193520556818512)) (lf 1153058410180968632)) (node (node (lf 15637733513) (lf 116559910174766) (lf 15637733513) (lf 15637733513)) (node (lf 126458200121478) (lf 9002947933666353479692) (lf 126458200121478) (lf 126458200121478)) (lf 13282196226605860044900) (lf 3440927)))) (node (node (node (node (lf 1161938600137375748) (lf 3506479) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11611234443) (lf 105565330604086) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 8707538820807587446798) (lf 128106595131529) (lf 128106595131529)) (lf 16712016073)) (node (node (lf 1138699) (lf 3342711) (lf 1138699) (lf 1138699)) (node (lf 132503030833297) (lf 140747891376140) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395921) (lf 11812388886) (lf 53331750395921) (lf 53331750395921)) (lf 132507192107241)) (node (node (lf 12013707411) (lf 98967589650476) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058732695604) (lf 1130512370469748792) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 104576584825608356753915930) (lf 13288996934) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9298276040563618513076)) (node (node (lf 1581215) (lf 138555109113976) (lf 1581215) (lf 1581215)) (node (lf 12819292335) (lf 1153022668803866632) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 129756331606096) (lf 1876069) (lf 1876069)) (lf 9335178535360133824700))) (node (node (node (lf 2483200005) (lf 3506497) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577771) (lf 136352327729216) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344237589254090412032012) (lf 140749300678670) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68727060930605)) (node (node (lf 112711552835723) (lf 100065222246416) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864357) (lf 16845537300) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069898653840) (lf 114359276273686) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 141303419314353)) (node (node (lf 47830836371475) (lf 138550143057966) (lf 47830836371475) (lf 47830836371475)) (node (lf 16711622837) (lf 1130531063107223622) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 1071986465498316908) (lf 1810525) (lf 1810525)) (lf 1117028513516142806)) (node (node (lf 15369347237) (lf 109961766567966) (lf 15369347237) (lf 15369347237)) (node (lf 9445602264933595545776) (lf 17180983304) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443547845) (lf 135255768875116) (lf 16443547845) (lf 16443547845)) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 138004682096667) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 1153035863346249742) (lf 121509793800333) (lf 121509793800333)) (lf 139104396091565)) (node (node (lf 3154370575) (lf 95667175669776) (lf 3154370575) (lf 3154370575)) (node (lf 9002839869819446395028) (lf 1130494776941264932) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 135250937036836) (lf 134704470319301) (lf 134704470319301)) (lf 16577880243)) (node (node (lf 100615985488019) (lf 138550679928886) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564851) (lf 16846323828) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 17181376568) (lf 6510338079) (lf 6510338079)) (lf 141303956300009)) (node (node (lf 12282290311) (lf 109962706092076) (lf 12282290311) (lf 12282290311)) (node (lf 1026937276696404100) (lf 1153003977374351372) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15638257863) (lf 3375377))) (node (node (node (lf 40133315338247) (lf 3260777) (lf 40133315338247) (lf 40133315338247)) (node (lf 8781442908838841073806) (lf 1130531058946473992) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920488879407022094) (lf 134150351650836) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 132507192090799)) (node (node (lf 10035389073414974177288) (lf 9298113855443775946768) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135801968418983) (lf 1130531060959739942) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 129753513033766) (lf 135804116164759) (lf 135804116164759)) (lf 139104933028083)) (node (node (lf 221203) (lf 117661435084876) (lf 221203) (lf 221203)) (node (lf 8389107757) (lf 6789032397843495747592) (lf 8389107757) (lf 8389107757)) (node (lf 15101305041) (lf 1153055658179723332) (lf 15101305041) (lf 15101305041)) (lf 2056435)) (node (node (lf 15637880997) (lf 7527091336166825705524) (lf 15637880997) (lf 15637880997)) (node (lf 40136939708425) (lf 134149814779916) (lf 40136939708425) (lf 40136939708425)) (lf 13282196226605860028488) (lf 3178789)))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 1138823) (lf 1138823)) (node (lf 15771984011) (lf 117659958689846) (lf 15771984011) (lf 15771984011)) (node (lf 1044949476249747592) (lf 7305649321597894688782) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16040960235)) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1130493675953225742) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 7305793441184017317910) (lf 62127843385361) (lf 62127843385361)) (lf 141303419363561)) (node (node (lf 7748434236364146507923) (lf 116559775957036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297269) (lf 1130534360702631992) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056413) (lf 1044949474571255888) (lf 2056413) (lf 2056413)) (lf 9298276040562678857908)) (node (node (lf 1843345) (lf 6641611579735509680158) (lf 1843345) (lf 1843345)) (node (lf 1581121) (lf 1153029265873731592) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 17181573200) (lf 7047258149) (lf 7047258149)) (lf 141304224686305))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 131954818023496) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 9076626824669780443150) (lf 114912724082885) (lf 114912724082885)) (lf 110016824881924623630434348)) (node (node (lf 112711552835717) (lf 116557896908816) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 138000521674774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 129752439291926) (lf 14430150867) (lf 14430150867)) (lf 9445818464107210014896)) (node (node (lf 10256777044239291965458) (lf 109963242962996) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2039993) (lf 140754334302278) (lf 2039993) (lf 2039993)) (node (lf 8389369941) (lf 107764488110136) (lf 8389369941) (lf 8389369941)) (lf 1112522164304265398)) (node (node (lf 125906229502117) (lf 9150539910550412492830) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565910847266820) (lf 1153051256106614792) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1892455) (lf 17181868148) (lf 1892455) (lf 1892455)) (lf 3318163))) (node (node (node (lf 4764917767) (lf 3375457) (lf 4764917767) (lf 4764917767)) (node (lf 97318524477583) (lf 698136016694919176) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 135249460641806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 130307497500845)) (node (node (lf 96217938911367) (lf 9297969740255699828752) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772796967) (lf 16845668388) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 936845490657034278) (lf 134704470204565) (lf 134704470204565)) (lf 66528306159669)) (node (node (lf 118209782210711) (lf 116561118134336) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 2097403) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 114362363281476) (lf 15101321431) (lf 15101321431)) (lf 141303956283577)) (node (node (lf 1035927981531652230) (lf 9150395804158429397038) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6912925767) (lf 11812306956) (lf 6912925767) (lf 6912925767)) (lf 16040911015) (lf 3358995))) (node (node (node (lf 1188989884648439812) (lf 3244397) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879702701) (lf 140747891343368) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 7305649325995941199894) (lf 7583965261) (lf 7583965261)) (lf 1080995317913796782)) (node (node (lf 79724190736521) (lf 136349106503696) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 1130538757541249062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 17181229094) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139104664576181)) (node (node (lf 1269899) (lf 1671244) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 8707502788712033533960) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 8707800060372300988486) (lf 843877) (lf 843877)) (lf 14020088513050675216444)) (node (node (lf 15637815433) (lf 9298023803242437673012) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874309) (lf 9003083041655174840332) (lf 57729796874309) (lf 57729796874309)) (lf 136904835915977) (lf 3309861)))) (node (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 112163071557696) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980235) (lf 7231871352502177021966) (lf 13758980235) (lf 13758980235)) (lf 16040943787)) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 1130504671069667342) (lf 16308936883) (lf 16308936883)) (node (lf 114912724066449) (lf 8707745990788493377558) (lf 114912724066449) (lf 114912724066449)) (lf 132507191877809)) (node (node (lf 12147925139) (lf 138550008840236) (lf 12147925139) (lf 12147925139)) (node (lf 1515703) (lf 1130517868833275972) (lf 1515703) (lf 1515703)) (node (lf 2056415) (lf 140751448440912) (lf 2056415) (lf 2056415)) (lf 113038991888536552793096246)) (node (node (lf 29140078338053) (lf 9150368773764572102686) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223028284) (lf 114358336749576) (lf 175926223028284) (lf 175926223028284)) (node (lf 6778560549) (lf 1153055658985029712) (lf 6778560549) (lf 6778560549)) (lf 141303419248833))) (node (node (node (lf 11074117765) (lf 3457357) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 9150593983432754987092) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 108861181181966) (lf 112713566560397) (lf 112713566560397)) (lf 132507057873069)) (node (node (lf 918828891648401546) (lf 138548129792016) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573461) (lf 1130517865746268182) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 11812503588) (lf 14430134419) (lf 14430134419)) (lf 9445818463007429755056)) (node (node (lf 12282159251) (lf 136351522422836) (lf 12282159251) (lf 12282159251)) (node (lf 516123) (lf 1071971070926241872) (lf 516123) (lf 516123)) (node (lf 16980386013) (lf 114361557975096) (lf 16980386013) (lf 16980386013)) (lf 66528440295481)) (node (node (lf 30239724199943) (lf 9298275992726942973982) (lf 30239724199943) (lf 30239724199943)) (node (lf 112713432342661) (lf 6789041407241773760524) (lf 112713432342661) (lf 112713432342661)) (lf 7047274535) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 1130494775062216712) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449747527) (lf 101165002326036) (lf 7449747527) (lf 7449747527)) (lf 8855504637150434525356)) (node (node (lf 783713206245908618) (lf 7822284257551779889168) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424767508503) (lf 1130537657895387172) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098995421161226388) (lf 8707745999584586399782) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 66528306044981)) (node (node (lf 10134659209) (lf 138551351017536) (lf 10134659209) (lf 10134659209)) (node (lf 2056363) (lf 1130534364192292972) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 127556503011396) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445854497302812360888)) (node (node (lf 15637733541) (lf 109962840309806) (lf 15637733541) (lf 15637733541)) (node (lf 126458200129735) (lf 8560117989505461846028) (lf 126458200129735) (lf 126458200129735)) (lf 9076870068535266164902) (lf 3277079))) (node (node (node (lf 13490004103) (lf 3408241) (lf 13490004103) (lf 13490004103)) (node (lf 12953460911) (lf 1130485979237498892) (lf 12953460911) (lf 12953460911)) (node (lf 5436416017) (lf 792724803948953622) (lf 5436416017) (lf 5436416017)) (lf 1974385)) (node (node (lf 14026940559) (lf 112160789856286) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651826838) (lf 138001058758712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 1062950678941237304) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104933028021)) (node (node (lf 10551960982613777399830) (lf 1736788) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 1153011673687425032) (lf 1564735) (lf 1564735)) (node (lf 1594336947366314084) (lf 134153707094086) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 141304224719037)) (node (node (lf 1044931881714614408) (lf 8265096207105371308084) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912455614661) (lf 6051207674188580175886) (lf 114912455614661) (lf 114912455614661)) (lf 132506789388489) (lf 3260711))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 155653) (lf 155653)) (node (lf 7181017131) (lf 8855301946572114755638) (lf 7181017131) (lf 7181017131)) (node (lf 128106595147913) (lf 7674521152677973508110) (lf 128106595147913) (lf 128106595147913)) (lf 136905372803273)) (node (node (lf 13490069641) (lf 3277173) (lf 13490069641) (lf 13490069641)) (node (lf 12953460909) (lf 1130533258238197772) (lf 12953460909) (lf 12953460909)) (node (lf 62127843418185) (lf 882802294054748182) (lf 62127843418185) (lf 62127843418185)) (lf 1657386792662171728)) (node (node (lf 7674638247921714299016) (lf 138549069316126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 66524816023605) (lf 138004279984232) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007709) (lf 1071964475265761348) (lf 1007709) (lf 1007709)) (lf 139104664461493)) (node (node (lf 14966579343) (lf 136355548954736) (lf 14966579343) (lf 14966579343)) (node (lf 4228243487) (lf 1071953477465128968) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 1153052359779008582) (lf 1990887) (lf 1990887)) (lf 9445872513900345131196))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856010252) (lf 9298122889031309770816) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535388872717) (lf 891809492772634638) (lf 44535388872717) (lf 44535388872717)) (lf 62129722662989)) (node (node (lf 9887797121270128132100) (lf 94567664025616) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 1130538755930636302) (lf 1482805) (lf 1482805)) (node (lf 132506252353681) (lf 8707754997987748134934) (lf 132506252353681) (lf 132506252353681)) (lf 141303419347121)) (node (node (lf 14295670933) (lf 116559910174766) (lf 14295670933) (lf 14295670933)) (node (lf 136902151184565) (lf 1130538759554515012) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056395) (lf 2097328) (lf 2056395) (lf 2056395)) (lf 136905775308983)) (node (node (lf 10773348927599370608644) (lf 9150395795362336374814) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 141300197695665) (lf 127552476479496) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443613413) (lf 135255500439656) (lf 16443613413) (lf 16443613413)) (lf 1157561459784024256))) (node (node (node (lf 1105927) (lf 3457359) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 136355548954736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301325) (lf 8707800029585975410702) (lf 121510062301325) (lf 121510062301325)) (lf 132507057823949)) (node (node (lf 25840603766799) (lf 7527046280379342618640) (lf 25840603766799) (lf 25840603766799)) (node (lf 6936804533563976614036) (lf 1130538756467507222) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879364) (lf 114360215797796) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16443662547)) (node (node (lf 12282159239) (lf 112162400469046) (lf 12282159239) (lf 12282159239)) (node (lf 1548459) (lf 15838961772) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 130854232637496) (lf 1826911) (lf 1826911)) (lf 141303956300021)) (node (node (lf 12282355879) (lf 7896071249239915102252) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276964864197) (lf 7231790286609372577804) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 6912794663) (lf 3293449))) (node (node (node (lf 13355901063) (lf 3342691) (lf 13355901063) (lf 13355901063)) (node (lf 131404458745999) (lf 1130517864806744072) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449665551) (lf 1153035863748902932) (lf 7449665551) (lf 7449665551)) (lf 62129856929839)) (node (node (lf 44531361898509) (lf 8855355968876922372112) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855654) (lf 1130512369261789222) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672278) (lf 8707800042780114944038) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 112434528969722038816768052)) (node (node (lf 1515657) (lf 138551887888456) (lf 1515657) (lf 1515657)) (node (lf 8389140541) (lf 140753864188020) (lf 8389140541) (lf 8389140541)) (node (lf 193520556802128) (lf 1153049061109858372) (lf 193520556802128) (lf 193520556802128)) (lf 2056315)) (node (node (lf 12416589989) (lf 123156980039726) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 1153035863212032012) (lf 1646665) (lf 1646665)) (lf 13282160193960349040712) (lf 3473695)))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 109963377180726) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747652) (lf 8781325797102559870990) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9150666052579048063176)) (node (node (lf 2885787659) (lf 3424633) (lf 2885787659) (lf 2885787659)) (node (lf 16174817457) (lf 140754333827084) (lf 16174817457) (lf 16174817457)) (node (lf 62127843418129) (lf 140749300744214) (lf 62127843418129) (lf 62127843418129)) (lf 141303419363565)) (node (node (lf 14161191059) (lf 100067101294636) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 936849882931986459) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 1071965574777389126) (lf 1827037) (lf 1827037)) (lf 9298276040563618382004)) (node (node (lf 1843359) (lf 2031736) (lf 1843359) (lf 1843359)) (node (lf 12819292319) (lf 7674728314962298044424) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 130855843250256) (lf 7315726437) (lf 7315726437)) (lf 141304224751857))) (node (node (node (lf 4630683653) (lf 3522881) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 138551351017536) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827885064449117683724) (lf 7305739393590442262542) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 62129722466349)) (node (node (lf 95117487743109) (lf 105562780467216) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864341) (lf 1130537656821645332) (lf 64325255864341) (lf 64325255864341)) (node (lf 1080987069898621072) (lf 8560226081394077073430) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 132506789224625)) (node (node (lf 30238650327047) (lf 1425454) (lf 30238650327047) (lf 30238650327047)) (node (lf 1581241) (lf 1130533262130511942) (lf 1581241) (lf 1581241)) (node (lf 6510321749) (lf 140753327489132) (lf 6510321749) (lf 6510321749)) (lf 1117028513516142774)) (node (node (lf 12148056197) (lf 9150503881753393463326) (lf 12148056197) (lf 12148056197)) (node (lf 1613893) (lf 8707908112678497615880) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 17181802604) (lf 16443547813) (lf 16443547813)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 3424599) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 138005084799003) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 127552879132686) (lf 130305886822541) (lf 130305886822541)) (lf 132507057627309)) (node (node (lf 96216999387275) (lf 7084360451406527102992) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857884217955877012) (lf 138000521789476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 17181212708) (lf 117112149942421) (lf 117112149942421)) (lf 16309182643)) (node (node (lf 118208171532435) (lf 1490998) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 16510050422) (lf 1564843) (lf 1564843)) (node (lf 778327) (lf 7674737355146901635140) (lf 778327) (lf 778327)) (lf 141303956299961)) (node (node (lf 15503646887) (lf 131952938975276) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276964839556) (lf 1153011673955860492) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15638257831) (lf 3408145))) (node (node (node (lf 40133315338245) (lf 3309929) (lf 40133315338245) (lf 40133315338245)) (node (lf 8781505959783715651726) (lf 1130533257969762312) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 135249863294996) (lf 1712209) (lf 1712209)) (lf 132507192058031)) (node (node (lf 1225023080250851340) (lf 9150666003643397701648) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 105015642742935) (lf 1130533259983028262) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 130853024677926) (lf 135804653068487) (lf 135804653068487)) (lf 136905641320661)) (node (node (lf 221195) (lf 131955086458956) (lf 221195) (lf 221195)) (node (lf 12953559221) (lf 76974940848136) (lf 12953559221) (lf 12953559221)) (node (lf 17248821469) (lf 1153056757691367492) (lf 17248821469) (lf 17248821469)) (lf 2056427)) (node (node (lf 15637717129) (lf 7822239241346715402292) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874311) (lf 135249326424076) (lf 57729796874311) (lf 57729796874311)) (lf 136905372803303) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 1204359) (lf 1204359)) (node (lf 1053937981860438154) (lf 131953610063926) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1044949476249731208) (lf 90169483231246) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 15906726091)) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 747682759824424974) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192721) (lf 7674728322658879438870) (lf 62128917192721) (lf 62128917192721)) (lf 132507192074449)) (node (node (lf 1220629) (lf 117659287601196) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 1130537659237564472) (lf 12953526455) (lf 12953526455)) (node (lf 1810587) (lf 1062963873080770640) (lf 1810587) (lf 1810587)) (lf 2023543)) (node (node (lf 1843393) (lf 7084333437505344225310) (lf 1843393) (lf 1843393)) (node (lf 1441187619047702584) (lf 7674737322161552801800) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 9003074071839315427408) (lf 7315693605) (lf 7315693605)) (lf 141304224686273))) (node (node (node (lf 11074084997) (lf 3293509) (lf 11074084997) (lf 11074084997)) (node (lf 130304812916909) (lf 136352864600136) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323595) (lf 7305793436785970806798) (lf 130306155323595) (lf 130306155323595)) (lf 110016824881924623227781164)) (node (node (lf 774698310208405636) (lf 123154966773776) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025196665124454420) (lf 1130504671606538262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309199059) (lf 134150485868566) (lf 16309199059) (lf 16309199059)) (lf 8892402629997261095088)) (node (node (lf 10256777044238822162438) (lf 112162266251316) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516157) (lf 13959913552) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 1153029269094957112) (lf 8389369933) (lf 8389369933)) (lf 2039929)) (node (node (lf 125905692565637) (lf 9298113863140357341214) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940565911115702276) (lf 1153052355618258952) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7449944167) (lf 17181884534) (lf 7449944167) (lf 7449944167)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3408225) (lf 4765048839) (lf 4765048839)) (node (lf 131403519221927) (lf 1130481580922486792) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 17181032462) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104127393965)) (node (node (lf 6420178585566483398790) (lf 7822239221555506102288) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34638441930791) (lf 1130531060825522212) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364932) (lf 11812519974) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727329415253)) (node (node (lf 118209782145159) (lf 117660629778496) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 1130533264412213352) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 8560226106682844512324) (lf 15101321375) (lf 15101321375)) (lf 136905641238713)) (node (node (lf 11879637157) (lf 9150404811357684154414) (lf 11879637157) (lf 11879637157)) (node (lf 12027736550504451858438) (lf 140749300662284) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16577781959) (lf 3277077))) (node (node (node (lf 1188989885118226438) (lf 3162479) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 106114751783085) (lf 140754333794312) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436448785) (lf 90170020102166) (lf 5436448785) (lf 5436448785)) (lf 131957436268718)) (node (node (lf 9731956877) (lf 94568603549726) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 140748629696550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 936849889374634040) (lf 999917328870719638) (lf 999917328870719638)) (lf 134706483601589)) (node (node (lf 1302559) (lf 131955623329876) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 9002650693891923230728) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 127556637229126) (lf 876645) (lf 876645)) (lf 14020088513050138345532)) (node (node (lf 15637880969) (lf 8855337974269622157364) (lf 15637880969) (lf 15637880969)) (node (lf 44535120437257) (lf 1153055654421626892) (lf 44535120437257) (lf 44535120437257)) (lf 16712016103) (lf 3326245)))) (node (node (node (node (lf 872488965) (lf 3391803) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 9150539929242110165056) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 7305658328797149446158) (lf 15772246155) (lf 15772246155)) (lf 15772246187)) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 1130512367651176462) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353741) (lf 8781532967083465801750) (lf 132506252353741) (lf 132506252353741)) (lf 141303419347177)) (node (node (lf 14295408787) (lf 1409068) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 13154607172) (lf 16711622839) (lf 16711622839)) (node (lf 1826971) (lf 15570698344) (lf 1826971) (lf 1826971)) (lf 136905775538391)) (node (node (lf 55528894341157) (lf 9297942726354516951070) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028280) (lf 8560226073697495678984) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906709733) (lf 1153056758496673872) (lf 15906709733) (lf 15906709733)) (lf 1157563659344281824))) (node (node (node (lf 13221601413) (lf 3490125) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 9298167936022699835476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 8560181040999756775438) (lf 130305886871693) (lf 130305886871693)) (lf 139104127639757)) (node (node (lf 918828891447050372) (lf 1179664) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996881045) (lf 16845553686) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309182611) (lf 140749300858916) (lf 16309182611) (lf 16309182611)) (lf 1990771)) (node (node (lf 14429642899) (lf 138550545711156) (lf 14429642899) (lf 14429642899)) (node (lf 1007679) (lf 1130534362313244752) (lf 1007679) (lf 1007679)) (node (lf 14832804045) (lf 8707800052675719594040) (lf 14832804045) (lf 14832804045)) (lf 66528306077753)) (node (node (lf 1324087980348203014) (lf 7084360466799689891884) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 125908377215173) (lf 78074720927756) (lf 125908377215173) (lf 125908377215173)) (lf 7449927751) (lf 3383707))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971431) (lf 138000521560072) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436399631) (lf 107762072190996) (lf 5436399631) (lf 5436399631)) (lf 9298240007368015970476)) (node (node (lf 783713206245908614) (lf 105562780467216) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424633258023) (lf 1130538757407031332) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653250196) (lf 7674737338654227218470) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 66528305913909)) (node (node (lf 1237129) (lf 1572928) (lf 1237129) (lf 1237129)) (node (lf 2056347) (lf 1130537662727225452) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 129755526299716) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1153058410315284664)) (node (node (lf 12416589991) (lf 112161863598126) (lf 12416589991) (lf 12416589991)) (node (lf 117661167575174) (lf 107761535320076) (lf 117661167575174) (lf 117661167575174)) (lf 1908841) (lf 3293463))) (node (node (node (lf 9731907717) (lf 3457393) (lf 9731907717) (lf 9731907717)) (node (lf 11879702673) (lf 1130493675819008012) (lf 11879702673) (lf 11879702673)) (node (lf 7584096337) (lf 7305658333195195957270) (lf 7584096337) (lf 7584096337)) (lf 62129856946281)) (node (node (lf 114910844559503) (lf 116558836432926) (lf 114910844559503) (lf 114910844559503)) (node (lf 1515577) (lf 138001998282822) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1071957878195994680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641205973)) (node (node (lf 10551960982613777399822) (lf 131955757547606) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 7305658325498614562824) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 135253218738246) (lf 1892581) (lf 1892581)) (lf 141304224653533)) (node (node (lf 1044936279761125512) (lf 9150593965840568942644) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595147973) (lf 6124994650483552600078) (lf 128106595147973) (lf 128106595147973)) (lf 16175145189) (lf 3309863))))) (node (node (node (node (node (lf 90119) (lf 3522861) (lf 90119) (lf 90119)) (node (lf 7181033515) (lf 9150449851752004452406) (lf 7181033515) (lf 7181033515)) (node (lf 128107132035269) (lf 82472901722126) (lf 128107132035269) (lf 128107132035269)) (lf 16712081641)) (node (node (lf 13490069641) (lf 3342709) (lf 13490069641) (lf 13490069641)) (node (lf 16174686381) (lf 1130537656284774412) (lf 16174686381) (lf 16174686381)) (node (lf 44535388905489) (lf 891809493309505558) (lf 44535388905489) (lf 44535388905489)) (lf 1657386792662138960)) (node (node (lf 1543675923) (lf 1294366) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058262908980) (lf 138004682637422) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 761883) (lf 140750643134532) (lf 761883) (lf 761883)) (lf 139104664330421)) (node (node (lf 8191210140077751713934) (lf 138554572243056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 140749300629512) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 1153055658313941062) (lf 1990891) (lf 1990891)) (lf 9445872513900345000124))) (node (node (node (lf 2483134469) (lf 3440961) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 131954281152576) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 936845489046421518) (lf 59928820162573) (lf 59928820162573)) (lf 62129722662957)) (node (node (lf 95117487743115) (lf 95667175669776) (lf 95117487743115) (lf 95117487743115)) (node (lf 29140480991253) (lf 1130493676355878932) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229187940496) (lf 8781541974282720559126) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 132507057660081)) (node (node (lf 954862087049461892) (lf 131953073193006) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515701) (lf 140754334285892) (lf 1515701) (lf 1515701)) (node (lf 1663131) (lf 1062977067220303976) (lf 1663131) (lf 1663131)) (lf 135805995245751)) (node (node (lf 12148121765) (lf 9297969747952281223198) (lf 12148121765) (lf 12148121765)) (node (lf 17248559289) (lf 129751499767816) (lf 17248559289) (lf 17248559289)) (node (lf 15906676933) (lf 17181769832) (lf 15906676933) (lf 15906676933)) (lf 3162371))) (node (node (node (lf 1006706695) (lf 3539279) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 138554572243056) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 8781587005880947834894) (lf 130306155323533) (lf 130306155323533)) (lf 132507057823917)) (node (node (lf 2080514063) (lf 9150359758868735950864) (lf 2080514063) (lf 2080514063)) (node (lf 9002857885867424759972) (lf 140747891458070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200348022960848916) (lf 130852890460196) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16443662515)) (node (node (lf 14429642887) (lf 116560447045686) (lf 14429642887) (lf 14429642887)) (node (lf 1548443) (lf 16846258284) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 134152767569976) (lf 6510338135) (lf 6510338135)) (lf 136905775554793)) (node (node (lf 11745419399) (lf 9150449846254446313516) (lf 11745419399) (lf 11745419399)) (node (lf 954875284611965060) (lf 7674512144379207122956) (lf 954875284611965060) (lf 954875284611965060)) (lf 16040927463) (lf 3326217))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 7010555477762724118670) (lf 10402988040) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322848423588385046542) (lf 127553281785876) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 7584210991)) (node (node (lf 44531361898505) (lf 112159850332176) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 1130517866820010022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 1153035864956862502) (lf 135804116164807) (lf 135804116164807)) (lf 112434676543674628493180980)) (node (node (lf 101165137297544) (lf 1638472) (lf 101165137297544) (lf 101165137297544)) (node (lf 4094074925) (lf 140754334695542) (lf 4094074925) (lf 4094074925)) (node (lf 15101321425) (lf 9003074065242245660740) (lf 15101321425) (lf 15101321425)) (lf 1024123)) (node (node (lf 11879620745) (lf 136351119769646) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 127552744914956) (lf 44535120453701) (lf 44535120453701)) (lf 13282196222757368004680) (lf 3490079)))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 9150503894947532996662) (lf 11745452171) (lf 11745452171)) (node (lf 936859236700815496) (lf 9076473702282449567758) (lf 936859236700815496) (lf 936859236700815496)) (lf 7449976939)) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 1130484879860072462) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 7305739397988488773654) (lf 62128917192777) (lf 62128917192777)) (lf 132507192107217)) (node (node (lf 14161207443) (lf 109962706092076) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 936849885817864248) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 140750777352262) (lf 1810643) (lf 1810643)) (lf 9150688575524852891828)) (node (node (lf 15101075615) (lf 2064508) (lf 15101075615) (lf 15101075615)) (node (lf 12819226783) (lf 107761266884616) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 134154378182736) (lf 7852597349) (lf 7852597349)) (lf 141304224751841))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 8855355999663247949896) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 7674674275065304383502) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68726792233005)) (node (node (lf 112709673787525) (lf 109960827043856) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987297813) (lf 1130538756333289492) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855446076609772716176) (lf 1153035863883120662) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 141303419117745)) (node (node (lf 47830836371463) (lf 100067638165556) (lf 47830836371463) (lf 47830836371463)) (node (lf 16711688377) (lf 1130534361642156102) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 140753461706862) (lf 6510321741) (lf 6510321741)) (lf 1117028513516011702)) (node (node (lf 15369412773) (lf 9298077834343338311710) (lf 15369412773) (lf 15369412773)) (node (lf 46734412161093) (lf 1153049057083326472) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 17181818990) (lf 15369543845) (lf 15369543845)) (lf 3252619))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 11142112669538808283150) (lf 698134917183275016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132676) (lf 129751902421006) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127590605)) (node (node (lf 96216999387271) (lf 7822230214356251344912) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424645268) (lf 1130504672546062372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 1153055656032239652) (lf 134705007206597) (lf 134705007206597)) (lf 9224480056519836713138)) (node (node (lf 118209782145171) (lf 109964048269376) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564827) (lf 16846340214) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 108864805060676) (lf 6376054815) (lf 6376054815)) (lf 136905775456441)) (node (node (lf 100617059360903) (lf 138550008840236) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 1153012773467504652) (lf 1630279) (lf 1630279)) (lf 16577847527) (lf 3457297))) (node (node (node (lf 1188959098322862084) (lf 3342697) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8781505959783715618958) (lf 1130534357481406472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448841) (lf 17181081620) (lf 5436448841) (lf 5436448841)) (lf 131957436268774)) (node (node (lf 1225023080250851336) (lf 131951059927056) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135802505322663) (lf 1130534359494672422) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 134151559610406) (lf 122609976533143) (lf 122609976533143)) (lf 136905641320629)) (node (node (lf 1302683) (lf 136353133035596) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 792711608869699592) (lf 12953559213) (lf 12953559213)) (node (lf 17248821457) (lf 114362497499206) (lf 17248821457) (lf 17248821457)) (lf 2072701)) (node (node (lf 12416589961) (lf 7822284277342989189172) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453641) (lf 17181016076) (lf 44535120453641) (lf 44535120453641)) (lf 132506789404873) (lf 3227941)))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (node (lf 630859) (lf 792724803412082702) (lf 630859) (lf 630859)) (lf 15906726059)) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 1130494775464869902) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 107762206408726) (lf 123709085556937) (lf 123709085556937)) (lf 141303419363537)) (node (node (lf 1243022085866012676) (lf 131952938975276) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12953526455) (lf 1130538758749208632) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 1071971072335528016) (lf 1827027) (lf 1827027)) (lf 66528440377399)) (node (node (lf 123158188507280) (lf 7379481342685233922078) (lf 123158188507280) (lf 123158188507280)) (node (lf 1441187619047702584) (lf 108860778528776) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 9003083079038570184784) (lf 7852564549) (lf 7852564549)) (lf 141303956250849))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 138551887888456) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 107761669537806) (lf 114912724082829) (lf 114912724082829)) (lf 139104396091627)) (node (node (lf 918813498284261508) (lf 131951059927056) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 1130511268676403222) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 135249997512726) (lf 14295916691) (lf 14295916691)) (lf 9445818464107209818288)) (node (node (lf 10256777044239291965446) (lf 116560312827956) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 499755) (lf 16846028880) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 108863999754296) (lf 15101305045) (lf 15101305045)) (lf 66528440393833)) (node (node (lf 1026919682631049348) (lf 116558836432926) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747322053) (lf 1153055654153191432) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986815079) (lf 1153056760509939822) (lf 7986815079) (lf 7986815079)) (lf 3449251))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (node (lf 105015240155279) (lf 1130485978969063432) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854107422429315212) (lf 1153052356020912142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007368016167116)) (node (node (lf 711647915559436422) (lf 9150404794865009737744) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339772698647) (lf 1130533259848810532) (lf 31339772698647) (lf 31339772698647)) (node (lf 990909030104334484) (lf 140749300875302) (lf 990909030104334484) (lf 990909030104334484)) (lf 68727597867093)) (node (node (lf 7896026205551422750854) (lf 131954281152576) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056371) (lf 1130534363923857512) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 8707800059272789360708) (lf 14967038111) (lf 14967038111)) (lf 141303956185273)) (node (node (lf 12416508069) (lf 100067235512366) (lf 12416508069) (lf 12416508069)) (node (lf 127008023060679) (lf 7674674273965792755724) (lf 127008023060679) (lf 127008023060679)) (lf 16577781927) (lf 3293461))) (node (node (node (lf 1188989885118226436) (lf 3285391) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 97318524526737) (lf 698136016963354636) (lf 97318524526737) (lf 97318524526737)) (node (lf 6510223433) (lf 8707601875600417259542) (lf 6510223433) (lf 6510223433)) (lf 131957436235950)) (node (node (lf 97316511015053) (lf 98966650126366) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653869361651925142) (lf 140754334040102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 12349472824) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139104933028069)) (node (node (lf 10551816850382935736334) (lf 136353669906516) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091053) (lf 6124994647185017716744) (lf 16980091053) (lf 16980091053)) (node (lf 942181) (lf 129755660517446) (lf 942181) (lf 942181)) (lf 114852565098911132447113276)) (node (node (lf 828759099600830600) (lf 9150503893848021368884) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259970569) (lf 7674512145478718750734) (lf 57729259970569) (lf 57729259970569)) (lf 15638257865) (lf 3162407)))) (node (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865973856059428) (lf 9298113881832055013440) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128656552321162) (lf 7674593210272011567118) (lf 128656552321162) (lf 128656552321162)) (lf 9224444023324234301610)) (node (node (lf 24740152582155) (lf 3539325) (lf 24740152582155) (lf 24740152582155)) (node (lf 16308953267) (lf 936833944174329870) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579089) (lf 7674737329858134196246) (lf 132505178579089) (lf 132505178579089)) (lf 132507057856721)) (node (node (lf 117110136283283) (lf 100067235512366) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622839) (lf 16845930564) (lf 16711622839) (lf 16711622839)) (node (lf 1728715) (lf 15839133804) (lf 1728715) (lf 1728715)) (lf 136905775538359)) (node (node (lf 1315079681447600132) (lf 95668115193886) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 175926223011896) (lf 8707800026287440527368) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443580645) (lf 129757942218856) (lf 16443580645) (lf 16443580645)) (lf 1157563659344281792))) (node (node (node (lf 11074183301) (lf 3539277) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 131956428636256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 8707754993589701623822) (lf 121510062301381) (lf 121510062301381)) (lf 139104127639725)) (node (node (lf 918828891648401540) (lf 6641539514444890226704) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702859460773) (lf 1130531059885998102) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089988771796639890) (lf 1153029267752779812) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7986913395)) (node (node (lf 10671546503) (lf 1474612) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558540946620442) (lf 140754334384208) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353237) (lf 9002947957855609290808) (lf 16980353237) (lf 16980353237)) (lf 1693419988264583272)) (node (node (lf 1324114369164197927) (lf 9297969755648862617644) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 117111478853765) (lf 8559928838321111941132) (lf 117111478853765) (lf 117111478853765)) (lf 7449927719) (lf 3178761))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 105015105872015) (lf 1130511267736879112) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449747471) (lf 108861583835156) (lf 7449747471) (lf 7449747471)) (lf 9298226494919463764140)) (node (node (lf 783713206178758790) (lf 7527172381168909221904) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65425170161703) (lf 140748495478820) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761367) (lf 108862791794726) (lf 1761367) (lf 1761367)) (lf 68727329169461)) (node (node (lf 1515671) (lf 112163608428616) (lf 1515671) (lf 1515671)) (node (lf 9224227824150015983770) (lf 1130537662861443182) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818524) (lf 134153572876356) (lf 193520556818524) (lf 193520556818524)) (lf 1121531563521933496)) (node (node (lf 11879637129) (lf 8855392014166615818286) (lf 11879637129) (lf 11879637129)) (node (lf 126457260597382) (lf 108861046964236) (lf 126457260597382) (lf 126457260597382)) (lf 66528037642341) (lf 3359007))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 16174686383) (lf 936833944040112140) (lf 16174686383) (lf 16174686383)) (node (lf 6510223377) (lf 7674593214670058078230) (lf 6510223377) (lf 6510223377)) (lf 62129856946257)) (node (node (lf 11879456909) (lf 117658348077086) (lf 11879456909) (lf 11879456909)) (node (lf 35737953558581) (lf 138002669371472) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 1098979475960266808) (lf 778333) (lf 778333)) (lf 136905641205941)) (node (node (lf 10671546511) (lf 1753174) (lf 10671546511) (lf 10671546511)) (node (lf 4362592303) (lf 936845488643768328) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 17181491270) (lf 1925349) (lf 1925349)) (lf 141304224653501)) (node (node (lf 1044936280432230536) (lf 9298167918430513791028) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 110514274869385) (lf 6789077437138304417806) (lf 110514274869385) (lf 110514274869385)) (lf 136904835899593) (lf 3326247))))) (node (node (node (node (node (lf 155655) (lf 3359023) (lf 155655) (lf 155655)) (node (lf 11745468587) (lf 9298023804341949300790) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 8559964868217642598414) (lf 114912455598217) (lf 114912455598217)) (lf 16175145161)) (node (node (lf 1646729) (lf 3252619) (lf 1646729) (lf 1646729)) (node (lf 132504104607917) (lf 1130538755796418572) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 936845489583292438) (lf 62128917192781) (lf 62128917192781)) (lf 1657386792527921232)) (node (node (lf 82814444134824463330082835) (lf 95669054717996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1405189058732695606) (lf 17181311131) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 778315) (lf 936857585956028486) (lf 778315) (lf 778315)) (lf 9298276040563618513108)) (node (node (lf 1302673) (lf 1966192) (lf 1302673) (lf 1302673)) (node (lf 12953575599) (lf 7674674271766769500168) (lf 12953575599) (lf 12953575599)) (node (lf 133056612319460) (lf 127557308317776) (lf 133056612319460) (lf 133056612319460)) (lf 9445872513899808129212))) (node (node (node (lf 4630618117) (lf 3473729) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 9298276011418640646208) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 11812323342) (lf 59928551661581) (lf 59928551661581)) (lf 68727060930637)) (node (node (lf 112709673787531) (lf 98965710602256) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638464533) (lf 1130504671472320532) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080978823225868432) (lf 9076689879462610255894) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 141303419314385)) (node (node (lf 1237015) (lf 136351119769646) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 16845946950) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956932425629850) (lf 1071984266475061352) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 135805189939383)) (node (node (lf 11611185285) (lf 100066161770526) (lf 11611185285) (lf 11611185285)) (node (lf 17248559281) (lf 134149546344456) (lf 17248559281) (lf 17248559281)) (node (lf 15906676901) (lf 134156257230956) (lf 15906676901) (lf 15906676901)) (lf 3187075))) (node (node (node (lf 1543577607) (lf 3391829) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 137997836312584) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 9002947934765865107470) (lf 130306960629957) (lf 130306960629957)) (lf 139104396091597)) (node (node (lf 3154255887) (lf 9150368766067990708240) (lf 3154255887) (lf 3154255887)) (node (lf 9002857885867424759956) (lf 140754333909014) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509879316) (lf 134151425392676) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16577880275)) (node (node (lf 14429905047) (lf 131953610063926) (lf 14429905047) (lf 14429905047)) (node (lf 2056381) (lf 16846274670) (lf 2056381) (lf 2056381)) (node (lf 794719) (lf 135252279214136) (lf 794719) (lf 794719)) (lf 136905775554745)) (node (node (lf 15503581351) (lf 105564659515436) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878649892996) (lf 82472767504396) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16577798375) (lf 3244301))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715651750) (lf 16845438984) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879407054862) (lf 129752305074196) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 13503521126143666995246)) (node (node (lf 44531361882121) (lf 9150539902853831098384) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617327796375) (lf 16845684774) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 127554489745446) (lf 118211661586583) (lf 118211661586583)) (lf 112434676557187076642734132)) (node (node (lf 253979) (lf 116561923440716) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 792710509358055432) (lf 8389107765) (lf 8389107765)) (node (lf 17248821471) (lf 1153051260133146692) (lf 17248821471) (lf 17248821471)) (lf 2072827)) (node (node (lf 15637815461) (lf 7379517383576880857140) (lf 15637815461) (lf 15637815461)) (node (lf 57729259987013) (lf 129751768203276) (lf 57729259987013) (lf 57729259987013)) (lf 13282196226605860044872) (lf 3522847)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 112162400469046) (lf 15772016811) (lf 15772016811)) (node (lf 1044945627757707400) (lf 1153003977508569102) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7449960491)) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 8855301943827497320592) (lf 1130485979371716622) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750363153) (lf 101165136543766) (lf 53331750363153) (lf 53331750363153)) (lf 132507192107185)) (node (node (lf 14161436819) (lf 112161729380396) (lf 14161436819) (lf 14161436819)) (node (lf 12416639157) (lf 16845832248) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 13960085584) (lf 1810635) (lf 1810635)) (lf 9298262528114529304756)) (node (node (lf 1581201) (lf 7527046288075924013086) (lf 1581201) (lf 1581201)) (node (lf 864796144030826654) (lf 8707745983091911983112) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258181) (lf 135253889826896) (lf 7047258181) (lf 7047258181)) (lf 141304224751809))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 9298239987019668127816) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 101164599672846) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 110016382146554406048989228)) (node (node (lf 112711552868493) (lf 112159850332176) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 1130494776001740822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 127553416003606) (lf 5839167571) (lf 5839167571)) (lf 9445818464107210014928)) (node (node (lf 47832447049751) (lf 105565196386356) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711688377) (lf 1130538759688732742) (lf 16711688377) (lf 16711688377)) (node (lf 8389402717) (lf 140753864360052) (lf 8389402717) (lf 8389402717)) (lf 1117028512710705334)) (node (node (lf 99517413499013) (lf 112160789856286) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940561512800755716) (lf 8781713103371979554824) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003074085041038983332) (lf 135256305746036) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3285391))) (node (node (node (lf 2617434119) (lf 3318163) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 1130480481410842632) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8117504253868195217548) (lf 134149948997646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104127590573)) (node (node (lf 96217938911371) (lf 9150395787665754980368) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 1130512369127571492) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 891809494383247398) (lf 121510330671253) (lf 121510330671253)) (lf 2007157)) (node (node (lf 100615985488007) (lf 112163071557696) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056383) (lf 2097307) (lf 2056383) (lf 2056383)) (node (lf 778271) (lf 1153030369411907652) (lf 778271) (lf 778271)) (lf 141303956283625)) (node (node (lf 127005875364007) (lf 7379508373079091216430) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839069255) (lf 936845488912203788) (lf 5839069255) (lf 5839069255)) (lf 16040911047) (lf 3522833))) (node (node (node (lf 9740205138888510980100) (lf 3195245) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959233624260750) (lf 1130538755527983112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223437) (lf 1153055654958497812) (lf 6510223437) (lf 6510223437)) (lf 1080995317913796782)) (node (node (lf 1225023080250834952) (lf 9298275985030361579536) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135801968320663) (lf 1130537658029604902) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 135251071254566) (lf 135804116066455) (lf 135804116066455)) (lf 139104664576213)) (node (node (lf 1269907) (lf 138552156323916) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 6789041405042750504968) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 8560226107782356140102) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 14020088513050675347548)) (node (node (lf 15637881009) (lf 9150449850652492824628) (lf 15637881009) (lf 15637881009)) (node (lf 57729259986953) (lf 9003056020057410568204) (lf 57729259986953) (lf 57729259986953)) (lf 16175145191) (lf 3260709)))) (node (node (node (node (lf 80273610948740) (lf 3309881) (lf 80273610948740) (lf 80273610948740)) (node (lf 59926403964965) (lf 109964048269376) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 6789149494732342476814) (lf 15772262603) (lf 15772262603)) (lf 16040943819)) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 12148170899) (lf 96767426281486) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 8560172038198548529174) (lf 132505178579145) (lf 132505178579145)) (lf 141303419363505)) (node (node (lf 10182981059645083369476) (lf 136350985551916) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136902151184567) (lf 140754334187576) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827019) (lf 1098992670099800144) (lf 1827019) (lf 1827019)) (lf 66528440148023)) (node (node (lf 1351717) (lf 8855220868584682405918) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 1153030365385375752) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 1153052360450097232) (lf 7852564517) (lf 7852564517)) (lf 141303956250817))) (node (node (node (lf 10000375941) (lf 3391821) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 9298113888429124780108) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 7674737325460087685134) (lf 130305886871749) (lf 130305886871749)) (lf 132507057873101)) (node (node (lf 7527046280383705464964) (lf 136349106503696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322573477) (lf 1130512368188047382) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 17181098006) (lf 16309215443) (lf 16309215443)) (lf 9445818464106941382832)) (node (node (lf 10671546515) (lf 131953475846196) (lf 10671546515) (lf 10671546515)) (node (lf 516139) (lf 1130531063778312272) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 1153030368606601272) (lf 15101305037) (lf 15101305037)) (lf 66528440393785)) (node (node (lf 1368103) (lf 131951999451166) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 792711609138135052) (lf 125907840344261) (lf 125907840344261)) (lf 7047274567) (lf 3482023))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221903) (lf 1130493675550572552) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 7674674278363839266836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298240007368016167084)) (node (node (lf 783705509597364358) (lf 100065222246416) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424767508519) (lf 1130534359360454692) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364884) (lf 107763280150566) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 68727597867061)) (node (node (lf 1237141) (lf 136352327729216) (lf 1237141) (lf 1237141)) (node (lf 1400987) (lf 1130538761970434152) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 1153035866970128452) (lf 1843297) (lf 1843297)) (lf 1153058410315284712)) (node (node (lf 11208532105) (lf 7379562416274619760686) (lf 11208532105) (lf 11208532105)) (node (lf 118210990497927) (lf 101164465455116) (lf 118210990497927) (lf 118210990497927)) (lf 15503777959) (lf 3211543))) (node (node (node (lf 1122439) (lf 3375473) (lf 1122439) (lf 1122439)) (node (lf 132503030849709) (lf 1130484879725854732) (lf 132503030849709) (lf 132503030849709)) (node (lf 7583965257) (lf 8781388851895389683734) (lf 7583965257) (lf 7583965257)) (lf 131407344877742)) (node (node (lf 11879456911) (lf 109961766567966) (lf 11879456911) (lf 11879456911)) (node (lf 9076626847213796245654) (lf 101166881923128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 1044936280431722552) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139104933028053)) (node (node (lf 10551960965571011592206) (lf 138552693194836) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1135012671898681516) (lf 7305586267904576503816) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 942183) (lf 130855172161606) (lf 942183) (lf 942183)) (lf 141304224719085)) (node (node (lf 1044936280432230564) (lf 9298077846437966217268) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729796874249) (lf 81373390077966) (lf 57729796874249) (lf 57729796874249)) (lf 136905372803301) (lf 3211559)))) (node (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 116561118134336) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679437) (lf 91268994875406) (lf 1679437) (lf 1679437)) (lf 1941613)) (node (node (lf 24740152582149) (lf 3383707) (lf 24740152582149) (lf 24740152582149)) (node (lf 16308920467) (lf 1130517865209397262) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353737) (lf 108861718052886) (lf 132506252353737) (lf 132506252353737)) (lf 132507057856689)) (node (node (lf 12147925125) (lf 109962840309806) (lf 12147925125) (lf 12147925125)) (node (lf 12953526453) (lf 1130531062973005892) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 15973351534) (lf 2056403) (lf 2056403)) (lf 136905775440087)) (node (node (lf 1315106069726666756) (lf 7527082316872943042590) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 17248559295) (lf 8781587002582412951560) (lf 17248559295) (lf 17248559295)) (node (lf 15638241477) (lf 130857453863016) (lf 15638241477) (lf 15638241477)) (lf 1157563659344150720))) (node (node (node (lf 13221666949) (lf 3359055) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 9298276029010826690656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 9076689875064563744782) (lf 130306155323589) (lf 130306155323589)) (lf 130307900154029)) (node (node (lf 1171471) (lf 9150296708473952649232) (lf 1171471) (lf 1171471)) (node (lf 134702859460757) (lf 1130534358420930582) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 108862657576996) (lf 1744981) (lf 1744981)) (lf 7852679251)) (node (node (lf 12282224791) (lf 105565330604086) (lf 12282224791) (lf 12282224791)) (node (lf 1564861) (lf 15570526312) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1153035866164822072) (lf 16980353229) (lf 16980353229)) (lf 1693419988264583224)) (node (node (lf 1324114368627269638) (lf 7084369473998944649260) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 125908377247941) (lf 8781289767206029213708) (lf 125908377247941) (lf 125908377247941)) (lf 7986798663) (lf 3211529))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 131404458746023) (lf 1130512367248523272) (lf 131404458746023) (lf 131404458746023)) (node (lf 7449698375) (lf 114359142055956) (lf 7449698375) (lf 7449698375)) (lf 9298240007367613317292)) (node (node (lf 1187857) (lf 7822320286348798918672) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 138000521805862) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1153030367398641702) (lf 65426780905495) (lf 65426780905495)) (lf 112434676557187077582389300)) (node (node (lf 1220745) (lf 131954818023496) (lf 1220745) (lf 1220745)) (node (lf 4362575925) (lf 1130538762373087342) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 17181474884) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1153058410315186360)) (node (node (lf 15637815463) (lf 9150539919346505515054) (lf 15637815463) (lf 15637815463)) (node (lf 1035945575462789254) (lf 114358605185036) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 66528037642313) (lf 3408159))) (node (node (node (lf 13490004101) (lf 3539313) (lf 13490004101) (lf 13490004101)) (node (lf 132504104607919) (lf 16845471756) (lf 132504104607919) (lf 132504104607919)) (node (lf 7583965201) (lf 91269531746326) (lf 7583965201) (lf 7583965201)) (lf 62129856913489)) (node (node (lf 14026940557) (lf 131951999451166) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136309) (lf 1441947) (lf 66524279136309) (lf 66524279136309)) (node (lf 761939) (lf 936856486444400708) (lf 761939) (lf 761939)) (lf 136905641074869)) (node (node (lf 14966579351) (lf 131956428636256) (lf 14966579351) (lf 14966579351)) (node (lf 4362592287) (lf 11812274184) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1153049061244076102) (lf 1990885) (lf 1990885)) (lf 139104664527037)) (node (node (lf 1044936280432214152) (lf 9298276004821570879540) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107132035271) (lf 7231799294908138962958) (lf 128107132035271) (lf 128107132035271)) (lf 16712016101) (lf 3375405))))))
set_option maxRecDepth 524288 in
private def p25853 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32846388c8d0b221ce42f288670f561fac0cf8215043630646514831859e011c024804500862a4c6438c7d1062387a549c2cf15262ffe024804718fd2a4e02380450086175c70f8c8117fe320a443c0e70096221c6b68887152630aa619c041002d30ae024804b19b9308e35284a8982312c42934a93910e0014167806901be012c022804300022a4c0e8857b0b0216c42ea85cb0fe630cc6118c3f1876074c0ed8c111856164439c85e510ce1eac3f5819f042a086c61e8c19887e1a9432c4a93910e25341288843110f001416780e701be01240228043110e387c54987f318392a4e1678e1f01be1fcc60c8a9515260fe41ee83db0af6160427684e719ae149c218841d001a0f1a66bc569087a1292443c887000a039c0248cd719c138762d284470785386e1fd87c69b9f169422383ca99af037c0248045183e0b3c021817d01aa028c6f9800d002a055427684e719ae0fe41ee857b078e10f4686cae70a4d221e0738045110e31041288d0e90e7223c43948878bae00144438251186b011402183dd07f230d2652cc7910cd32061fc83dc981f16b402083c6910f010c2eb83dd07f23402419c84f1065001600282cf00d2011c024804b0086221c6408c8518f607442ea85d10b96074c0ed8ca7194a32846388c0f191932061678005110e011c02480431c3e31fa443c0df110e1fcc4a64c7991221faa607c7390f59253602580451871221e0218e1f01be01240228c1f0fe705f406c43ff87fe1f1e2e483dc8f6704241ae47ad8b66163c00088870bca0284436819f02eb1ecc3f9409982e20262002c0df000a1f1c0ba818b095209f43d647c781ce012402580451a1e1f1c4a68c3704a2336a4a6c04307ba175c67047c78756039c02480670826077c6704175800a05d43e38045008e037c13e84a90ada303c023804904a232023e3c175000a037c0ab815d0f8e15b42b48565129a09f4253494d87560124025804500ce25342078c7903be306a63cc0490096094466f4c15883a149a4a6c0430092037c167894d008a307c034804504e22a5c5fbc0a112352a5e0e98c2f17ee38e4609494d9be6094406a80a3002a05542738af50a4d1f1e06f827d095105d606f8175008e1f1c0ca856d19151f1e167804b1c7a15b42b485651a1a037c024804500861eec0aa83e1002a175c06a8c148f77010c06f8a9709ce2c042938c270147025406a40058756039c0238049009601140338043000a1f1c051883102fa05043dd83db186d20c6601825118f91eee0be81410f763072051c0a3190d1f1e0c580df008e0124025804500861f1c255827d014638ca3e3c3ab008e012403380430f5a1f1c63f838d02da09440c285550f751f1e1d58049008a019c021817d0282307c3ddc1c703be0f8420747ad808e011470e40a382fa05046118e23182900160ba83ab01ce01a406f809b008a010c0028e3b0a6e028c227841901aa3102051c495129a0d846e74005883e0eac073806901be026c024804500ce010c00280011c7a028c3e387ad10620ebc2c787bb18f2386c24a8413083203540ef8c1c98f309c448647bb8a6e0eac02280431a1e2a5c3dd8c790ada15944868e41040e10cc71f8de09c83012402580431a1a0f741ed85d709ce2b7c2934e3f8096010c19f8d0d07ba173c2eb82669c7b05d471dc0df032931e602380490096010c6878c8518f238c442183ff1a3538e61538e00952f37cc54b4e37856e16ac362870e9c5f069c00b4e2d802a05523eece2d0fb9383670787e29c0f38343ee4843809634223b7c7650edd05d60c48e0701ce05d23ddce1b092a38ba3dbc7dd0f7621442b04175808a011c0c9890502ce05d43ee87e30f761edc4288843009601144c0854708ca14042af4e358c2219b25ffc25117fd38ce6428c791c63175c1ee4e2f984a106406a4e2d913e2142715c11b0242005a714c53b09a9389e2e983e09c4b382c2af4e238bae0f82710c1891209387e2eb81d09c3b32240be8c269c3714dc24a844e910f16cc6fa483f913e20fa3e9c8750fa521c644388709c331b043834e178a6e113a70ac53906e6384e3b387869c2322444174849913e2122707c7b71085200644b88009c1b1eec428855e9c172254429484b8f6a212a704c2790751381e1c0837b1c0b2414701c18912b538060008599075e37fe0d08833109e1fc26fec27906da37826fdc609082537e61038dd49bef0cb4304875e9beb00042c783af0bca20bc44888669be705b40b880d49be31b5c1b387709bdf081c1334ded8b8e182a6f5c2070ca206a411e4de98af61caa6f3c5830b0a19b26f2c57b0afa19b243dc7b710f5378e1a8826e9bc3081c1204ddf8832149a6eec34304cd376e3b383750ca61e226ecc7b70f9a03aa6ebcdc7072937560d283710475374e411880d912e20326e8c4af09c5373e4568dcb11ed373614a8dc89b9703142a78dbe9b93081c1b8835c9b8f22544114dc58b520f2242fc7e90ceb223c3fa46738ce6160433a40d981b2004406d482b90420e523dcc7b91055202e3dc880a8f4f1e9c42f8578900f227c4034dc38962135a43cc1ab03f51a0e341877310f2225644b88949b83015406a4dbf82ce0dfc1cc817b1b7b20846ddc89f0fb91f9642d87e49b730dc411e4db788f60e762a3855e87370e74199839a8ac7059c2a4837f02f115862b184fd0ac1) (q (ReplayFast.packedGroup 6 0x3a2e01d8e8a826704140994e8d809201c2417c82f11221efc0384e8b88960f1a744c4490872149a740c59f1d013a1e27285269d0b0ba4176835c9d071374167872c9113207c4444861912221842bc4227811a03d406b40fd806e03f404782270165337e02480758b82337a039c073000201d2740c3fb0c1539fe01083b08ce318443384e7d8d821ddc3834e7b841e0d7273cc5c105be070273bc5c3038139d606b8e73830e0372738c03f02c921b643687fc9cb30b5439d82ab0fea3962737c58b0bc939b641a886489f3195c2c2870689ef13dc28a84f89c6301947184e6b896213d2734c6c10b52161a001c0470266000c0384e6785be3962436c81f10da17822dfc5bf09be0f4a732ce570096398e4358e6180e21f0e42787c29cbf174c17cc05907bd0bde17b834905f1397616b81c1193e179a72dc1bf199e01c272cc5b9009e07024dec10505aa070409988758ff21f6643a87d8859b017c1ee42c9859a0d0416449bb8282155427a47118e2227c41b489ba8e230d8c1af836113791c2e1bf8549187d197e388857f0e15196e32f857d0cb5200e43e8802943b1b5c36d8a1c900b20b44024e578b6e179272ac201049d394e2d681b49ca3132c2934e4f811a02ca726c6c10e11392e36085a90e11392633b86b29c8f0e241784e459c72361a721c47f018e19946224e419b16361c33d8d889c7f207c4364e3d97d21cec5f24e3b804a086c0cf4e399b1a1cec69c4d13811a034a397c7670f3d1cb639685830e5d34466898d150cf63442719c5d503a110be1c3842e911b14d429b83ca901f22344074e278e561ca417784f29c03023405a4df582e202d268fc4b30d99220644888809a1b023406a4cf58412005a66fc2d7038133766d7873b1a8d1b9602983d28347165c0d186e50fde220e43a888299b70a541ae4cd78e6e3502669c5d10b0d333e33a87bc994f0d142934ca380aa31da474c8e911a21b5446648e98dae1b6c47447eb8fd622443df4c9f8cea21923ddc0130f75326e103826495572c4c1538aaa8d071d943414c958b0e1da4363852691170cf4410889f10311ed63da888a8edf14bc3b74bc3804a00b45e14835911e20d2646c5c50c15320e3b48c82990b163c1f883ae99071b0c2934c81854e164401481a098ff013c16a81bf0feb0c143fa888f102131de103809301a531d6382878498e310542968428817b05042aa8184817302e400680bc987f2ffc2ae4c2382ce0e0c064817a9837180c24b86b8952f0df454b4c0b8e021bbc2c34c0986d218b43b94c0786c614bc2a28c058abe2ffe1cc8bf990b2216c414442f840e09cc135442b88561404217484b8ece14f437b878889c7138c42587e08f0f14fc3c348158ece1e143c386c10b46161a3eac03f07891ec625c80130f5f13d427987ad8ba60f723d5c0150026155406a47a98f7e00243d587a8860f185c20e4255812210d405b425380c613bc71340db8b3e0f0a034c591033d001612a8047000a012c64f400584aa039c02380051951010e3d887d4800b09545ff800504aa011c0228c1b04a6010c1838c0a8087306c12a800500860114023825301be035c04a809301b6060c0c085d707ba0fe46f981db03a6387c034806702ca0c1c55f8c771846326a183c6990ce5094e12882531815001612a8047183600143998cb7074e15b435687a2800b306c60281db03a6077c12a800500d2037c023804500021eb46038bf917fa16cc2c885e510ce21a43d587af0fd620540cf8307042a086c1c8828f0d4a30223d6c043180a037c06d85d707ba0fe460d81d303be095402387ad195d308e00a800d0086175c1f081db0312062c61b82e909ca0d742938c23024614ec29e84a9050a0dda611c015001a049415183731c02107c2a047ad84aa01a4023818b192a16cc06f8df50f5a107c2138c2318e930de17a84f5052a12c40924c0598360954023804504a2301260dc255008e3222421c2c10249095607380df0092012c022804304aa210c61b8d0719b605f461f484384aa012402580451086306c66780df02fa337c1d3856d0329133626484cd0a4d25362ab8194908709544a6804301be05f44218c3f84a2036a421c25510851eee00a80d484ab1eec073804904aa338261ec29d06b91fce29d845284ab1eec024804504aa307a1ffc6ff0eb9095606f804302fa03540068c3d0fe609541ff815d0f76012403381fb04f209c461f8c71028e0f842bd85d3036a31f614a82f298e3037c021817d01aa00546f980a302aa13b42738d0c987f15a40ca4c3d8f7601246694a9786c60e623ddc7bb0bae2a5a61dcd391b0e1ce46c74c2b98f2204a3ddcc2b0f76039c02280431c3e09446204c3586e60dd40da4c2b8f76039c6874a9780862a4e0a383e08f771eec2eb8a9701be2a4c61a4a978bae010c54b83e0983325b40508916952f037c3dd8a9300862a5c0a38e1e952f00140348045028e09c40ed8157152e3006050890a952709443f947bb808a309c2eb804307ba0fe43dd8d00910f0e440ca483190ea20523ddc0430bae0f8406f87f304c205f427784ed00860ffc034804502ba1eec2b48d1b1a3e037c2d98cf51a421ce46fa841f084e12a468e86a11a45001616780e700d2011c024804b008a010c0008005110e20c464e8c011922321463d825103a215ec2c085b10baa172c0e981db194e) (ReplayFast.packedGroup 6 0x4ce02381329f6b0dfc1cb484f8a7a0dcc4274fb3838a071c1f04fb183863ebe18c81fc9f5b048c19281649f5718dc32185869f531554391815109e93e9e0e385d885c30dec1708397101f203c4124fa58ed6185c2934fa3892e0ee42094fa1896213527cfc2c11f0d3e76106826a9f37190431a85869f331bc438185869f2f160c2bd870c9f2b031423e87b702f53e4e2b080eb0f9f1f3c42e4f918bda3e3e1ea840a9f1b147428b84f49adf05ec111c7dd0ab9087e1118335043d354e6a98b9b07d235ba7c5c61308393d3e1a1833f038a3d3a7c4c5db0eb93e1e2d581b49f0b07140fa426d863207240fa426984da0d2c1344509895e14227c1c1c305ed3e060e18ebf04cd3dfe2ed873c900f201c1264f7d8a5e20e27bdc4b902213de61b78e1299fb143427a4cf999f21ddc67e480b86d2258a127c24f1016119a7bbc5330ee53dd612787e510113dce14982ff055d3dc6403824e90b314cc42c4f6f882a10b27b6c78d1ed71be43c24f69839a391a7b3c6450c72161a7b2c3670dba1dc27a0c3751e813d7e0558f5e9ec706941614f618b96182a7afc0a5002d3d7606681549eb7145c2294f598b4a0f227abc51d08a53d5609184d68fc3203c3f04f418a723d027a9c5a9078d3d4625a81109e9f03341324f418f223d027a6ce0b0edd3d2e3bb823c9e9306941624f47896213ca7a2c41508cd3d0e02e80169e8319247094f3f8c963cf605782409e77174c1ec4f3986a208f279bc4b109a53cd61a5823c9e6714c436a87709e630e1c135480b90162112797c5d31d6d207640e889a9e5b00fc66b4f2b8b461c242c2865498f7070c1324b7b80c60f6a5bbc7cd0fc52dd663d8b7700a601445ba4b7798f62dec0278b7698f7011c024804b18f51f4e78582a90fa53ca62e181be9e4f04241504ecb80ba3b2a002c00500e13c9604680f301ad3c8e02f8eb28fff20643ff82209e4320841cc42518b5a094278fc6c505413c7641883049e3700ec1e24f1989da0f8278bc5ad00820f2a78ac01f00e13c4e2c2857d0e190016002807284a301041e44117822e0682113c251044d10162cf84051d813a4601f8e909d8300ec7604f018b3e3c02788c0f31c9d386e0328e1a9e170aa47854f0f8b3a1d3c3054f0d80c61f1a1d7c599075d3c2e2cb81a09e13048c1634f07882e1872615c29505e91f4e6158304822f1f4c08b4f058b7a0124072824b00de3c0e66781be9e030fec1e34eff80560a9c0d04e8f809e3a3a652c02d07ce06846528e569dfb142c27a4efb8af60f7277cc3711bc13bde0918dc29deb04ec0884ec58b8a3b12201c05908053bce63c81a08fa71f4c3f74ef18ada12aa777c257044d115e2dc81be88a3114428784569ddb192c3594ecb84c217440e84c739d9631ca775c0170292034a774c38b05e93b9e39884bb0d920442772c6e90b0d3b8e14a82c29dc3083c2c345af8e861a2c2d74edf89a20f2a76ec5810ca9023e04782129db71d2465d4c858842321276cc5390f013b5e2e783e085df013c1774ec9810e3b2276ac53509a93b4e08e81109da3163439d85e49d9f00d4766c59f078d3b2e26f8cc89d9339f46098cc308b632fa763c09101693b16348860a9cbb171c72e4ea9853604422f4c3c7078a16a426b45e78bd215c42f34e9189a2371273ec05907b5302639c8c089ccb057c26b4e5d8d821d143944e5b88320262713c58f0bc537c62cd860a9bd71d84360875e99af16941e34c8d9bca323263ac51509ad0f7e2eb83de98e317547134c098b72397244fc0491cb5225e1f78e64911f16e4754488980921fd243ec04f1d21218e029888890b71cd466b48598eca3022427c76718e921362378c7082f7059c0bd47758eca1dd20bcc16702f105de0b38176907709c46f548398eca37c23b8c7650ee11dce3b28772905b1d0c73e47e7905a1f9a3e7c82d0f9d20de42d8858903b216c41d47db909e1f6a40dc87d10711f3643e87cc8f4b225c3d247d1912e20da284c89f0a11041e44f81068013223c004457990c615e2284c84d0a110cf640e833c8f4b206c19e41078fa2041a004c7a5001113e63bb85a309f13b0e2e783d89cef014c73b4d1f8ed2347a71dc5931c752f0e0148bc2817b05b405e47878ece1e1a611c54f184504460b781108d9b1da4366461d8ed618723c2c7670f091e0e3b387828f031d9c3c0418582da06123c4c7670f113a6e2e98e9a9c3f019470f4ddb8a7e376a760c441078d3afe1a8834b05e53af625884f09d7704dc00b4eb98f461bdc3d042458b723a9c0e0423f847e0d0c12243fd87fa0f7275bc05907b93ad602c8eb38b9e0f72745c6110ca937362d28e8a903f0e246e647fd903e1ff2758c41908a53abe2e687289d5b327c2f14eab87220c22754c73900ea3a9e64f85e49d4b130c751c853108f225c4234ea1804201c225ecc830a4e043425e410b8216149a728c4cf1ca13a7e12581be85df16e4747406180c20bbc7194e7d8b4639f274ec0f701b138fe02f83e09c47019471147c59c7e1f12743c4eb1d0d3a6e03184ef07bd26f602789bc912314ec26b486f912221ba3fac2d70fea01d240cc89f10320cf2740c5c91d013a66360872891130b5473b44038b92100c1ee47198e3222243fe44db8e460bda26cc4d90a1a136a74bc50b09e13a5639184f69d27147428b84f09d2315c4747c2d50381))) (q (q (ReplayFast.packedGroup 6 0x44162d0859d0591440e2588e29876a38a2880c5a30cad43fe135826700ba343287ec0551a1943ee2d38656a1f3071c1344e7b8ed639ea0a7c4b10a760ed42694149829e052400b4c1187024112438c76910e12f3e01b803905912db629d8c1096cf2d9c5b680e101ca2f3a87bc6c11bd21c1a87ac4b90a4d43ce1b08398a1e30b0c2d582c6897b05fc25e5035852a40d27bac2011ee943be109835ca1db019c07650eb8a7e191c3c450a3823e428a874c5cb03a1439e2aa8184a1cb180c3b050e38c0a1d82870c421075d437e29d844ca1bb177c34350db8aaa05440c250d98ba61caa7bac6651ee91ea63d48070a1af181435c50d58a3e144426a4b6f81ce2dba869c473018e03aa868c4af09c7153427150cf840e09c411e405780aa015c13250cd82863da279acf350751305e1e58f17007608ea5fdcc1705b22fea865c4b70e361bb48324c8b8e9e1e6a5dbc15b19152e4e1f38b92970b0a5417846318c622e125b6cb6d176e039c6124b6796da2d9c0718b7ca19317bc2c34c7798ee344c12050c783120362862c5c70e55430e2ef8684856b0ad41ae50c197a22dfc0708c26a17f07fc0fb90bd80ae38ca85dc1cb05e50b2e14882caa033191480c4b778a9e2dda85cc3630ee118ce324878b1e5118c65e980e1185115ce31985730c61420e3249082a03f407c0b250b78dfe42d609182c8a167173439850b1850a08fa857c603082142b637e81ad059142ae325823e8fc711fc3f150a980b601540b247e3a08a03143f150a78a3a13ca852c54d1b7d428e0d582c8a1431c14811509f823e0b0a84ec6470f0d426e1bf9044a13305141eb84f6a12f094484ac50d0a3a1152849c6050d61422e0918297211542462858f5aa11f192c700508d8ed6082c1ae41b186e206c437e82c49d770d8c7904dd98c061d7209ec13d1d751f8e6ec87e2a11704dc7a850898726421e6de8178a10b06940fb5083850a4002840c38302f541be0b782971b9140f6068906e903b216440e903ca073030c1c19038a0ff017406b507d835e3802403c37d152e08044038820a0f71c1c16350478a76411a81fc60704fa40fa790cdbb1e41401614a81c3200941e61da8450a0ef36f40bd503d8a6618b481e5075824e0592839c37106a20ad411d507186a20d0c162506f819e005a836c1ad010e07fa835c411087e103a834c0d1038a09ba833c6090ec1419614c86cca0c718243ae50618ee6227681b889ca0bf06941644fff86e23ffa82ec297002d416e6e482990b0d416629d83b52056134a7bacc2307063dd282bc3e10821084e20b841904254156106826ea0a73b841ae50518072393a438c29906b91fb643887eca09f06c411f504d8412035a825c03b079541263638586a08f0ed42265045818a153c0bd5043835e08fa820c6610d0940fe0e1808703f940f60508f6f88e63dba810c62d204140ee1058f06a07315340bd50378f720e6281ac38b06b940ce14281a520020b0a818c20b0c394076303901ca05f0bec1cd502d825e15340bc502b8a3a11327bbc6271eed40a609184d89e730a1479c502784fa400c3585025852a04fc17a5023876a1362390c71d0e42161a810c0a10441407e03380ee9dd30a54774501d850a021c80dc1a503fd40661b8827703624026103823ca00719a433585868b5f1d242d74ca78a7e329a7e9c6a31fa529462dc8a509f2b151c7ca4ca58b3232927f6c277201137462a28dd09e9316347f64a758b3e29d2136c07704d93cfe1448f3e82d30dc47a4410782d2041a794c3732005089e02e8226875f00b41d7405380a63ca27a7c27b1e9d3d962988f648b7f173c78c405180a216fa66eccdd0e6a1ce46a24ff98b4e3fe2084c2b902113b7e2d48ede9d9f102476743df80ca0f7a729c0411ca5329e3b3843f0862329c70950178a5a121c2af5015981e373411d501386e6048c38282c6a023070c723500f8a6e126c2b7500d8dfe135a805d0090b0e1da414c8dc8a013071c3358dee89c7138c0bc4b7782f62ddc0764ddd9bba0ea263dc38918f5401e28585151eab1bfc7aa5005827e0e2c17850038df21e0a800c35106823ffe0d2823c9e87099c135808d1e853ce61b88327034a3ce47a44ffd86c63cca7fdc34b067e0a143258240967b194c3c3472f8e5e2cf2126c37b04020e4c19e82d104993fe601c823903693fde21b84470a4d3fd62d18fc28213042478f44578092115a76fc03f1dbd3fce016859907613fc63088fef8b9e19b27f6c5b50e6a17927f5c00b07b93fa61da84129d5b3ab40df4ea79d4e06fa7f3c2d504893f9637b87849fc7016c0aa4fe182b613d27efc02d0b32067a730ceff1cc21fc27eec0f31a193f6e32a80b10cad3bfe2cc8efe9fb30fe47ea4fd79c4a1dca7eac43f181d3f4e3bb8fd187461e727e7c3cd081d210e2688842822f165c1568116953b07c457f4a7d82de05c4032801694eb0fec7624a6180761132528c58b0bc5037602e80dc9007200c4134a4d94a2293407080e314c1293652680e514f929465288a7501ce2a72415cdbb10553ef62e189bc880f169401a84071f793f3618e81470e460bd27e5c16f02e200d400b4fc9864a07d27e3c6e90d993e7e0a38164807b00f47cf4fc58b0a1972002c01b00093f0e3088cd29f8305bc7dfc171002d3ef621f83c69f77160432e4fb9808e01b27dbc5491add) (ReplayFast.packedGroup 6 0x5ac045881881f312fc00d87490e8a36c437287331b8631b415580f90ae215dc371888502ea48ea07cc0491d1e06fc123801b196e1efc03680e101f2314a3dfc01b0f7e48f663c923b9e16332c0f38d22a47336c41f183c7181e00646658f0b0fe21f0c00c804900da037c2534fe38e922ea207cc0f902fa3f8a91bc1df1a4548d65d48d7d07da3642637c2a7055231ba919cba907d2357a918cdc307b11d3600f806e8dcb1d243a68d488b87170c372522f8dc615dc74745bb8b761e9a916ccc31a7a315e1568c56a4570cfc1a08e9b07be0bc2914c4ab1b21489e28e850f09a548962a88f46a44714d426992218a2a15ba516ca2d11c212044714a2d891e1224516521f8a76134a46ec48d092623726ccccc31b320aa469f4f3586da3cd290ec36f0f05486e29a8dc2a4330cbc3cb90e49e130a541878f08a42f1be48f452158c8e482a909c36f0f264272908d1991051460e3c79182a41f0c0c8f2520d8b920f62905c78b224d482631d8f06a2770d7c89d52078a8a1572902c33120cd41a61c69068a143048c850503f863240fa7e9c7511fa5446e18c911aa1470c948515155853e45522dfc0630b7d480e00f8cc2849b20241264eeb80b63baa7ebc52f1fad04d60b78134a4030df41bd89d4a3b347648d891ff971a0fc45d151fd858a3a4416151fb86d21dc28fcc1471d2947de2e98730a16f0ca485b51f58022002c05d4ef582323bd28f9c5a907954676061919ca103030c84051f18022002c05951ef8bae161a825c44b209547b6108861ca3b747645c691db174547ae28e850f09ad47a61b98788a3cf0d2419f82c4a3cb15845fc839aa0fb0dc411e907d04812f3e5e78e00a3c714bc4b151e18912123c4ae4ed3896a3b4a8dbc299236d477e1fa8d50a06b05b481a51dd8c92442a8ecd1d91ab20fa46b951db87ce2e528ecc3ef07ea35328ebc25108a13bd625c8ef4a3ab051c5c251d3981e0f0c3ea85a9059147468d786b2a39f16742d082c4a39b167c1e451cb9b7a43ca8e4c361122d471e7058770a38b0e141c38e1ea38714b42958966a383374c4a551bf86e63e643c451bd8a7e11327e2c57f1f8946ee3208647079502b605680169da70a5c7694ef5852e3bd27ddc57b1f7546e6297852d12dd46de3798d1ea36b003400580d2a36714bc2958976a36335b46c383ef173146be2d283c2a097169482551ad86c20d8c48c42238a92088c0bc48f9814223e283bc37f20ed46ae0be8164a35316a438351a7852e046408851a5828213ca8d1c05b00ba2e124d6c52f0a5a26b28d0d05d06b9421619290849f93160c2bd8706913b0d8c44e90b89baf06947e44d1d9ffa0d8c6eb4bd19a3a2f4410d8cb8a33f15241bf87dd8abe1f740bd482b905605ea8cec3831f6d35be2a4837f1add466e16386c120f743c483d5199906e1582270c54509c1004e009800b02491b8637586e0a1bb120c86e51278a7a449a0a1c143039a0bda8cbc4b9231528ee1b18dbe93fb16ac38449f993f228ec4fe49f98dae27e2730c0211cc146562d381b4a327394c0da85a708993f8e8c78fe2a15b0c9c8565125801a44928c8c00d001603528c7c0150026034a824d0490a4d463619281ab00fa07d28c5c6c905410b96149838105c9446e09c911aa3131bfc7844ee5870e09cc772518782c61d7a8c2c5551cd527e636a89f8862f0e1418b4fe586de0e147f2518386de28f28c0c24b19a945fe14d8b3ca2fb0d8c3b9517b896e149a8bcc71b096e13c28bbc71b0e3e3d9a8bac5d3192945ce25783ad098545c62f9875e967b0c6c80842b18fbe203415845058a0a1dca407c37516790b8e149837b220e203c171515d834e45728b7cdbd220d45b61ba835ca2d706a411f5169835207da864c5fb2191459e198860503f91cfe38b873ea2cb025420e51639c96135a51dc6db147545863628708a2bf168c22a515d816208ea8adc6cb09720a828acc29d05e5455e13881c3071237ba8aac4bb0d990b8614982fd05c1454e15086c90eb94546198875e826b1da414f835c8263005400780b4800f04d40038130a29f04fc29f816d0aaa12c473587270a4e105c605514d8dee376a157c29305fa0aba8a5c1a700fa07fa8a4c1a90e1d451e391875ea28b19cc696514383ca05927f2c78f062f0c5c1d44a3d8a7a3f924f1ca3d13c545060d380b1047d44fe01780b4a27b0a6c17a513b86060e5a89cc6470f0144de0438164a26b3fdc26946d98a7e1b6288ac1f7222a07f2899c6f70eb544c6360872aa25f0e1c13c832b075144b61c382791dcb0cb41d446d98c9a1bd43c046d18a7e1e1c3c2863b0c9a3b922bcc6d10db215e2895c5c90b0d28f63328a3c9fd3181c7f451298dee1d82893c6f70f01449600580d6a1b70e2c86d51238d823e5c39551218c1207f288ed11d18f5447e1338319223b0d44808511b8536404288cc257051d445e05f8c7aa22b00cc7c3511385ce0992888c29b06b941e624b9078a21f00cc0b2502d8df61d826e9c38120591f862bd870885cb04bc2a682e50fc205e21c9c27f070e0ea2157c3931ba60aba5eac59d0e111b9e1c3827307511b8637d85868aeb1b9c2ba86e0970f2f545c380e1185908761b0821ca00b0c94802510d98822f7c0708b98806300c40fa509f8356427a885c3730e0a14f43c450558b9a415400b510987aa1042883c37b0725)) (q (ReplayFast.packedGroup 6 0x176c0fe85ad0ed6148c1ad85190a2245d45a28231016e394c35182a3162e2bd44448b64800b2c3c56e85db03fa00145938a9d0a3216b4288876b0a460d6c8ba858b0b622d34573873910da337a002c679016e0eac408867b1689000e5878a110006079c5a040039422000c0028ae700a21ce42da846319be19d44328af9016e2d12028c7390b6a118c33c828500a2179c2f083f707ea0fbc2c582d910c62c643568b2490c7218c72942d995ca2b845718fd915d5014639c886510d221ac33a88310f86337c557804705b20c1407d82a31ca62b82002c0031422118c002805115da1a5c57a405180a2012460483f513a9218e1518888800b014405b88630b16001457548638e7216d42f088650cea218c66f8a7915d9218e5738049111d014639c85b50cf202dc0028aeb155e2bb42c58a790bca219441a805110c529e61f7886390c62b8a05bc76b0ece02da002c04900ea19d443287fb0f861ce42da8889054629e44478071000a39bc2c48019036a08c41178a8294f3012403a87fb0f8603ec4eac3ef1021218e3b58fee90232c9c58e8b470b9e2a72231cadd14cd05d63b587670cf219ec53580b7846243ea001ca1103ce0d541a782f115ba000c5338ae7016e174c5a640fb87ea3a8205bc0490ed61da454e85870b1216ac05b8b4102ea03ec398417595862d8439d8fe681f701243b485190a3e13d439587331fce2aea05bcb4107ea2c72001ca1103ce0d541a782f115ba02dc54e8b6316ea1da40ba800314d229645378a5d05aa1cac2c787330489000e0ba800301f505d63b48abd15862adc55a85b70e621cac26e873307a639b4408400385aa000c43182ef1651000e3b487f90ff61f643e1800300e213740108731164503ee3b48ae915c62bc4570872b0b1e00843998896816f2b9c2d88add16ea28440f380b70b9a2d5c5378ac3165e0fbc17787fb0cea1f0c432800500e23b44543801d16c208bc01e8aac816f16c456e8b751422079c1aa834f05e217644ea82d514aa2af455b8abf07de118c5478a8b0e5a2b04432886b0cea1f0c02984590cca2ae407d8175156a01040028a79011a08bc22080b682eb0fbc0ba4a8b8a32147c27949d58a32147c27985b1038219d443287f9106215ec0f38add0ed61d9c3968733164e2754123827104fa195c5638a8b14d229b45358af98b1619ec2f04ac78b622b745638a691cde29aa563c57b0b62227c563830493ab1cb439985b1038219d443287fb0f861fe4418857b03ce2b744ea8679050a2ac457c4a8b95ba0fbc1828a8b0546394a57ccadd0bce29a41828071158f0a8c00c81b49583295455e83ef1da22b1c3a18ac093ab27545098665168d2ac65a083ef14cd284656e85190a3e07f42d08b4f1796172427d8b4d069e0d541788af915f62ac455782d914212ac655882d71423137c5084bcb95ba07f45e4c5a101f12ace16b82df15652ede58a8af105aa2b0a5b1ca67164e0fa458e4b4f8ed61da42e38586963f2c741f88b34962f2c5c39c8b64960f2c9c1f38b1c95e71ce45874add83ca2c02562cb050cfe2bf254ec76b0ed216b42c345b78b6e16e45714a8b96522c7c1f48a689513094424a8f1694e3217c7ef48858946126c05c86990d2a2f4a440c5a9243521f63cb83230725204e24386271fad20462c783e71cad1efe2dc85e48ecb1d14726462f8cfa183410d862e8dc716e475646bf86a2444a2bbc49d0c961ad22bac37f0a9230122b8c0c91ee910f61b486291fad10162a4852f0fb90c26062847d233d0b4e1b985391ed90b46180910682eb00842db8e631c4d041e0f08cf081171d24045810703be33c2083c7491a45022e39987490e8a1b9404583e31abe36c40b59233175235f40108e9b196e0b5469187d303ce332a045c7490116041c67881e11c3648d2083c7490116041c91a816b83e2348a083c749169e1d243a281071b6205ac1f18e9b196e1b942ff85c70e66332c1288c0f097e0b441558c6d07b21c6c27581750b0d0b4616a830510220b4433a887c82d71b943a483e31d3632dc16a85ff0e660aa42cb816b079212fc18282d1902620444408675245d06ee1a9834d05e105d620b8e5082d700643e941078e922d42045c5ff0b8e022c07cc7690ed6161a045c10701160f8c74d86e50e8a1d2439980f916c62b1470d8af302d62a74538416b85aa006c3e98b0703ce2b7207cc3e3011603e404583e30b8e3faa083c08b080a1d240838e1b1799041e20287490dca0f8c0458e9b17922a243a28bf315161ccc16a80f9003201043e98bca81f303e42ff87450b8e0f241e3843d0862394491840f989d63cea045c4050e92022c0f88bd3011607c43a4923719aa022c0f581f10e9203e40128cba81f3022c0f887490e8a1b9407c8d2f0e661f4c16a8bb681f307ac0f88eda81171d243a286e5080a36c47f18bed0036022c91e87f681173f8c3a4840517da1ccc3a285ff0dca181491b8cf1009203e404582cf1cee07040dd85bd048e19cc6c140f9803633c40248db107c60f241288ccb1e161f4c3f882d50f8601b406f80e101f2091c0298d7c81f332dc629817d2369022e7f18749080a2fb439987450bfe1b94302923719e248e421e8db1097e03e4089801b0092348c0f38ccb0552165c78587d30fd21fbc16882d305aa20c444183090aea1b8c3b283630d7e0e6441081070012) (ReplayFast.packedGroup 6 0xe8c2dc867f0b22222422c886710ca297c7088c790cea21cc3378a53004a026c04680f50dc6000402781a100d2295410a8e9b14de06e40de8a0b048e0a3c3518a6b21c23bac01d8a5c83730d940dc82dd0526199c307860d0ffd1b8e0018a570b7222244338c79004a03d402f88650cea164437181c1048e0b3c0568d1314de399c0be8a54815b1d2c0f140258006295c3b585230a221d9c52780251c7601a453582150d4602b432b466f8496013437140f79d423ab47508b0316a20e8c3b380f706621e7207bcea116062cdc5a88a9f04ae2d540018ad315d216d400f8f05154203dc29185110d462d4c142866f1502114c07384250436230a337c5230a22393c53080b88b6b3a84755425796021d9c1d186970f3a1ccc3a8874b02c6095c2da458d800616442c68ad88b6b16d41e98673048e1d344478a5f14c6116c52945b580061dac2e7866f048e3aac3a6888f14de295c5298a590b6a16440268ea6911f29a42c8801f152a2194447867508ae2b9254ac7bf0bca16d4578488f90ca21ac33a87c308ae223c54a4a6980062b2456c8adb08ae327c7a4474d80062b4c59b8ae916ae2a842e0804d14d203943a64eab9d562d02756c16314d13aae0b18a6707ee2cd254fc1db16012a6e5508a9f07d62a6a2f4c5110a3e17a23a6cf030e993a860f78b0088c7118c4ec4e8f8b8e1ca207fc0ff01713a0e3b490c49cff15ec394439d88fa0e72737c493180938be120823d011a38ba736c2070712389e57f835c903f2bfc40f4e1b86a20d0c16140ad8cb6169422740a7814e02b2704c5a71f85108e2118e0917be10845ed4e09884a109c6a844239b122f9c2118d5a8aeb0d7c2ba4dd189be35f26e3c38b027e0c3c6154d218926479266fc7131ba133563c5909c96cb14bc5b24cbb8926158264dc20704ea09aa5adc72316b532263c7880e98ab30a48c08d2c98130e1c1398dee97e71e3c7944beb874e0e940ff4bd39c4a20e25e6c3871c112f261ac8bc8975b2e445d68b9697970dfc8794bad87ce2eb25e4c00304792f1e1b98f6a972709cc5514b7586c63dda5b2c363187d2d8e17e835f22de374a5adc31b1f052cc62978b30945b12a46c848dd945a121c46e4b5987de2e2a5a7c81b10ad2cc61b18574872f2fe41cb4b2f86fa0e62595c46f0abd2ca61c59024964b1bfc8144b238d5612aa58cc53d0f2619247bc4b178c92402257dc793109d2be66e38fb486170dac1854af58df20dcc1634af389be32ca570c53d09a90c2e14a830b058d2b7630186b8864f0c9c82f4ac7817e05da561c853112a3d92560c4890abd2af60648c5495731c3c3b04a119422342255ac55109e52ab608084aa95470e1c64d4a9d8a722a2e2a8856e950f2fac26f8bc6950b16f4747488387ce34023f7d19911351b7e68083e91a11165e00f8f0b0b2e0aa43f788830dbd2a0e13e86b090bf217c7854a7f87ea2e4a53cc30f23a929de13b8ef890fb0dac43e422f845e2d42539c5552349284e26083b29423348426f8c8893ab184430a826a912f15ec2c0865880db0384036488f808a03941fb806e911316442f1486d8e0a3c22431c3690c5214bc3b9484389aa3d4c26b43b1805a0ec2417c5d31cd120461ea84f08f832bcc5a647bd89e61cb22f0c6ad0bc1095e12b86728bcf0e9c3ce45e18ece0e942b687a08bb30e9c3d044638cca28c21e9cb2714ce0fb459a40038006074c580435b8ed61da48f742d98ed2175439441e38ed24362001c00303c62c02118c05f01ad01c61928e528007000c5a08071161e0d3c1aa81e7179217cc2f785c70bea0bcc1188347069e0b641d48a3314160c0450b42d98ece1e6c0c9879c8463168400e8afb07da2d443b3879b045f15b459a417599be1fec3e18e8c80e3000c56e8a6903ce296a00ec76b0ed244aa001c46300062c7403883f50b1e00743e1886b0f7e2b9a00ec01d15cd01c60018b0f0ed21d9c399873b169216ac38389fd0582435200ec04901f500164178e7e80072b742ed81fd161e0014231801d0006016e39d8b4880072c3c56e85db03fa0014231801d07de2b9c001801b00b6162c2c68b5b00e23a3202dc01b112d007600e84d102e9000e56e85db03fa000c54e87670b1616345428b5b045e112c7dd4003961e2b742ed81fd000a118c00e8ae707de012c1e68a9d0b62000c44782450f7e0b3c432886b0cea20d43e181bf07a601cc12380c709ba037c02d872d0ec208c41178a7e84631efc43488311ca608c415182d880b717645438aa300b63bba118ce53079a176c56e86ad082202de0918250803b007457340718f8602dc43586790bcd00761f7804b153a16c411887330e722aa45a6801d00e21ef433a88351cee3a0c1e9423187de012c54e85b106b6225c038889f0b161f0c123886b0bce19e4332867304610d6e00e8aa8846302dc5ac417587de012c1e68a9d0b6216b402085db15ba1da43b383cb04a21c1c3878411092e1ccc15181a50582110421f849902ea08c4038889f0f82091c41882d99d560a3a118caeb0b16225a0bac01b003a29da028c0411085001654e85ad15ba176c0fe8b0f0ed6148c1ad8519069e14441aa800514b2297c8ba85cf05e629bc536873905ae05d45398a13153a16c456e82850d46394c53582a315f23c74434400595ba176c0fe800500a22cac05b86a3166101460028b0f15ba)))) (q (q (ReplayFast.packedGroup 6 0x64c1aa836b00060b143b383870752170c3cd8c8b0dfa000c3b5876903ee071c2c345c3870e0dac1d487970b85176681e826a8b870dac1aa800305860b1400087690ece048c38391cf20d916e60018359179208ec3458f428b6f004400580b48b6b2c9460790b68b230a547b4458f8246486a2c6c295061e0b1a214c37f1e424202107c20f241103a620a84730f9a206c70780e90852119403383ab1f9d162e6de8c228a23167470c45058f9e03b2263c5450405052e25c814b09e911662a4908088af0d8c83043fd8246417a1e9c4af0ab63a8c26343af840e0eba1d8c207193609d41d7c2651bc2382411d43a39b76308a1cac22d046e0d7216ec07f00f2005a07dc58f009203ec3e287be85b71c146e142578c7a161a124c5cd1c26184440a42459fea1844377865c845f017c1ed406d8c22173c2c3401b808a006c03642058c061d5a101c52b0ab9078e2a88ebc838300ec82583cb037316a43c441758c26024420e40ad87ba160420e406980b20ff2023c0371e21009601a83c4803f09e413e87a0800301a40ba8025008e00040018ad1161e16440dc8b2703c6395c4338c7919022aa47488b491e16007c0568a6680d305d4012804700022d4458e8e3100062b4401685910ed21d9c59381e3194a395c151806910ce384463c83b1075e3f7c25f870f0b462d14642862b0c5a2c040e08b3483c71da428c851f0e6631c43e041c18d5a28ba0dcce31004905d602380251c622c9c2ed8ab1015b07745804025808e176c0008003004a07ea02dc05b161d0096023800116a2000c2918511004a05d435186ad050a0a340dc81c103c6114c0568a7b19862b54212895c815b2d440128175050a0a340e08001008e06e40af81e315ce16e433c85911112219c63c85110a461ab4351845300fa144428f800306aa0d1c161834f0ece17a40ad8bc305e225040d08ab3015a01bc5db41e3805e393a0e0cb510002011c012817503721a5c35686a30cf22b9c00181c115ae2b54548858b0cdd07062dc888910ce219463c867503822a6464082ef151a056454741c18b72222443286750b22013433781c116222cec16b82d508b62d7c55f8e9b165906e63568b1f006a0a3414286a30a4614440dc815f0bd2393c22941b9869e1464356815b051a0a2c13e818503721e540ca41b995ce176c28c834f06aa147c178804b0f8213d45a68e7d15662a6c46a80c713a505d600080470006176c0fb404b8a32147c0254025808e176c0008003004a07da025c1e30f790096023800116a2012c0ad802480df1d0c32f8e4b09a90096037876b0ece2c3c5738abb05de1fdc7088c7919022aa47488b1d005a3f7c10a9101168a32140128b3480df000c568404b82b600040238b510096176c02c8767074e1e743d6875c809700041a7835505e2011c2c685db16a21da428c85110ece147c27983a70f3a1e84399875d0e6215ec2e6806f00962c1a037c5b70bca219433a8ae700de08bc22c8b4680df2c241778ab6808f2d0458081f1008d01a658782a91691012e01a8e650791011e533800315a22d045808b510002077c00f81b90406011c025806900de2c541028af080df007c023804b00d20d541a782f300060d1c1628b0f15ce0aa416b89e680d32c4c577817516c1012e1a783551d360bc403440478d52011c0018355068e0b1400f8b0f16922c9c59a82a91e16012c4f987f10f8611fc03742059e161fac746420396822c045a886a90ece1d3c2f341b996022d443b381b916822c045a886a90ece179c2e4876b0ed206f62ff8586837300941e940f783261e6a07ac74f17a902b600180ad159a2b641558aa4815b2aac15482ad154d01a63a48e82808f1d9c012c6ad0ada1762000cb0116a217845a8800301ee00042c8858b0b1a2b2c7e98ad4800300045a88a9f1d42095c2da80f7004a011c02482cf000601a407a886510d620d43e180ad1e2a2b6a056c04900061d2c056872d09ba170c78a8ace81eb16e43b385e30f7e19e4399879d07462b12034c0f716a22a7c75082570b6a000401280470b72058c001876700d2219c2f187bf0cf21ccc3ce83a303f101a607a80f716a22a7c75082570b6a000401280470b7201a443040f596a22a7c75082570b6a03dc0008025008e0b6c16e85b905f61d8c3b386bd0e2a17945198a3510ca1d44196867514962d7450b845704920d8c445839480d32d4454f8ea104ae16d407b8001004a011c16d82dd02c60bec00187630ece28d40fc83a3142e0d8c1ca88211046225403489c904e20a144ec8a31040a198c524881880d3080c31085051031011e167800315922b945768adf0b2219fc07a85b31112012c4338ae3015a2bc402388610c1a2bac3518a30808f1af438a8aef0ea228ca012c00101ee16d45a88ea1153e095c0018767004a2c1456b8aed074616442dc8049048a070439986750f3a219433c8888804b000407b85b516a2000c3b385b3008e012403481c1004a19d45658cc315b621941d1867f0e9629443ce86a315a9011e07b80010b6a2a7c57280f5008e057455740f580062b2400f85b30cfe398c44440698b66000c02481c10cea21947a480251596330c56c867f1fa6294456a40258b66070433a88650ece164444482450cf219fc3998fd115f900060b180f70b6a2d447508a9f04ae000c3b18a5b14c629645368a57148e) (q (ReplayFast.packedGroup 6 0x141e23e8560885b376c33385ab040e05b41c688891fda1b14801821f9462161a0cdc6250336087a19bc3611b9508861b084930a5a02843158337202e141c216883d0f722014110433786c2214c42e88010f720886110833721e50886050862b0441188e3328e5484af193c12b45dd8bba188c3434b518baa1cc25a4c1c500ee459a55bc3310c0a1d7c55b87611bd6452485f4ac188b236ec42885490a5a2b025a3c5b71a192d061e084d89677468c8264b378a5e157c7058858965b0a148b44b0f8a92381c22c4a778f2a435a3acc6050eb1125624a90588ed31da461e400980121fa2143c287165928ce1b68b0e93e708044f945d9871a05b43258371040e09dc80c8a7710e228cc058900320de176259ac56d1abd2cc63259078849f1994127462986d218a201bc273006d204e1b38812959b2b343b84b2d8c96306a593c0871f61179e2a785e6956f181455b875e8bcf19940648c231c1a179a58fc48d21852c562978b1486473ccc7058202806f0c8c01b4b1da00609aa202c38308f603242024b1790a21f1258ac8591c162caa1c9c37f2396308a190c79306420e4a589c87d03292c461398321006d2c3e1438797062d2c262d483c28bf317e435c4b07853a3f1a582d0cb1e521be41948f9b0e3e1d6a581ca4f0c8218d4580c71f0e36161a0a4c20d02912bf625b906495f3184c7094af18c9e1e22577c077002d08261058209182928fe1da8a3e95db1d9c25886f7226a212a3ffc52f0ffe20e2575c4170b0d2ba68f883da95cf15447354ae59c56005c1e084d495c71c146ed4adf8076371256dc3d907b615ec00583c695b30f1c4364ad78a6a1e442b785150dee482c9118f2d09ad2b562e982cc95a70f141e1800b1df52b462be841c959f0ef47d04acd8d9e1dcc30f9058876309d41d84acb86c63ed2564c08302c9138e38b8381025e138a562c5551e8d2afe1b58cda932f031c0628996866b174c034424f818e0df423e8547049e30141ce83351ee2214255ed03d03092aee55d8d6307d235fa55dc3f507de353a525ca4b11e91ede06287b702ed2ade14281a5217d2ace29d86f7244e134c86f8ab189662abe31d8586947f180c24b8412947314e43c449fba3ce2e124fcc9f913f628e436e8a3e955709c463d4aa984c2023483f48eb818a23aa553c69d1bd91666016859886270e2413c83131f012a963258dfc95470df46024aa18692378a54fc47b16612a6e2e387490c152a662d186130b0d16667f985991bfd013e0278e78952b14fc89c4a918aa20f82547c52f0a8e11d45e94a8d86fe115a341c3730e19162e2c58a968c5318a43414a8b88f61994064824f233d2a063328abc8d0711ec297868294ff154441a4a7b97f20e72537c549087929b6062854f0c1d29a610d8cc294cf14bc1ce443d892610f2531c52f1c4a3d92530c38d1111297e0d490ce8da31e3c1b786d094bb14fc3c44a5b8d6e184435c4a598f1a3b6252bc1af20b9295606880cf002e05248bf42eb8c0a09f4019c1fd006607da173c2eb05ce0d72529c29b1ef50bd638e829d05e929462b7816118e9293e29e86f70f16482c32086350f0a1d5c1a085eb1a3e161a3f6c5ff20590c1e0488435060d022e3ad808b0ec118be13b8de08b2716742cd8780800b00840024425884a164c71d87ed0c5d292e4818f6511f50ec61c4820704ca07343b3837507623d7c0b7911087630dd43b38389040e2bfc61e83b094930c0c1cb4a4786522bd2171c35f05c50abe1af82ae840b1e54102439580060e523a6c7910e990b6e29e82da942700ac5094a3b87e229fa35fc3490d7d15de144857691170a244454a358a6a2a2a371c53d0dc5052e2aa814a8dcf0db4373486d8a6a3cda3b2c37310d910ee2ce876482eb10ec0ba4a33868e2f22518c63f207510062008eb4945f4064805424d9052093250bc767229d282e2ea905485c70bf417142af86f60aba170c35f05c127ce1b4902093cf0ca48c449d3863a451a4e4c325213d238614e86cc91ab0c0c307424f86fa13f42808467049e211419a9036872f0e5c2ae48c387462142447c3750ca63cf2445c0af215522263b3916c8a6714cc8be466786ea199a439c0ef0f9a215c2b0486b86be39ba433c16109a9136e18e84da90cb33f42b7486184861a9411d40f3861a03ca41ac795201d206e297836306062be441c47ff9c16481a3e7c52f21711f16297855c8497092c66847c186fe484487947bf904243ca3dec3690c5212347eb47478a6a12c46e1874709e91eb617e839a8ec703142a78a3a8ea30c6c831474d8a72403c24d86471eb51c566398cbe89b7051c26d46e38dee370a337c2711cd9199e13b8b168cc70f7427b46218f46384a307d077073517a619f82f085cb0bf4172450f8a1e18722f3c4711e89179603e81a703e9170e3828ef686a711d423d88e081e7070c63e403781e60dac1a980371ec503ce2e183871b9240041c3836b075200dc6fc82390592081c43885a30b8617842f280f303123f722f2c08d04720b242d18777040e18443458fdb215246822f0c26b1f86099215cc6530f3503de1c08a1481e710bc02e8c08806f081c2e1836b070e00dc8398e26806f081c7ff80370b36057c80d4037870e170c57f8dc90572081c1b58871006e41bc7a183a90d16184482d8cd30b9a171455180f31c02194c3ae80f68b87) (ReplayFast.packedGroup 6 0x4564c483011291010e2aa885d0f7211f400382a3042a155c254872f102a0e3483787a302822af46568019035e047c6618c63020a045402187f1033920562ab847d09521cbc003837107360bec40a89d1a06a0e2c59d90da902b2744127881493a3260c1808946923b155c0ca800723860e7442b87cd08fa24743198927238625461ce885d0f72119248ec39d10ae1f3423e8007123a249e1c68ef50652050405e903d017e047c8768164923b24ac474c24f130d22762ab87a3101e119241cc98b0602252a40ac92706022472234c90508b224aa232c92b152e263220ac53f237d08c636a889c8367151c20a846f08c9001e45d895b0aae06542aa816d000e155c49e8469096220e43b383750a7a149c0a08a731376174c40a87a30c9206cc1188788902b2be440a4839907221d6297898c90730e744298895131a204641c898a8ae71eb44a54469800e25e4295839d10ba1ee42b9839a82973d944c6400788fa155c0ca800708d214a4296852b02960dd42aa816d12f22bb44b8414b8a5215540b691b3237212c40a78c1b029620443704469800e24f42a3839d10a2217441f87b90f5a21d44a587230716436c0a88fa91d2a02fc7c68c3d096e0f341ea8fcd15e211a412b858706a2198430e4875931a0e7442e87b90f5a214c44a8f6512f212c47d4894a90df11d44564007800e22ea3ebcf7d0f63382c533474b8a5e25622d7c52b12a1001e2ab819508fa001a231c14b2309001e00384b108c615540b680010aae1f5c2d781410fb626ec56290db0ba63cbc3cf83dd2262004400587b10e9516be2318007096215540b681410fb626ec562871f1e5e0f74008800b0b5e1d2e2ab84a5016a1d2a3ebc16d0c9214f41ba8d4b0f1205040d982308f6314ec90f85271d1210c4070474b850a2d9a2d7c53b1836052e38f8bd2800f11f44ad800708c606cc0a5457393160c0c49e41b386ea0e3421686670c5e336c05e414b829623a2003c14b0cbe155c00389ed0f3e36c2003c14b028246cc231867902e6085426e85570b5e129420f864b03661e7c2b08dab196e214c42e88950f72277c16780070fae21bc2b989d1152e27822d7c14b0aae1e7c6c8414b88fa052a177c78b101d052e2318557029612944ad82ef0b5d06ce0a0864b0aaa0e3413b80bd0fb61ec40d980b1157916be1428d2285df0504325855500021ab42d782ef036516be0a08555137613cc38f874b1e5e10d61ee801302c90bbe04d84350162110c64f81250ac2215c42e87cd0f7240bc80f41b3a12e08fa0a5c95b1b2206cc1c590db1f9a052c8fc41b388c605042aa82ef0fb612dc25c8875071a09dc55e8b611ac645dc3a486b32282400c0d989eb0b5d21d63ed84b9017e050489281250ac221743dc902f02ca019c28242ef92ca05040b980bd071a0bbc27b874b0e861d246548d87236234e46c6815f217a322c62f42ef89ba38c43028561195233846c3885d0f7240bc69c8c7505de21d400344638aae11f423184ab15ab1e8c6c847db828215544dd8ad509e51d5e2d0860a88c711f42ab84ab08c62eb46c8446388fa155c2558d9108c611f42ab84ab02e61d5c0a086730fb61c6c3a4871f04ae39044c347db995213746c784f718e638c40038ce10fb61fec0274a61840e29823abc1410aaa05b4103838d017a22240a58d6323f2465c279414b9c62136c16685830e3e052c150446388fa155c25587a1028235fc2aa875709ee45e4279871f0ca2143428e84b9089a114c0588abd1b8a118c045816324691d5e2ab87a102821d5c0098059066205926bfc5570f4233423abc3dd0f8e160c2bd871f0e1e1d5a6b1c17d09ed354e14285fb0d65336e01c8e0091d3141c42e87b9127a24ac66d898a91cf23a447349dfa402277c4e8893b227626224f5cf1b047d27461b18a971e663d944e849df92ee42e454b89eb13bd352e324920a9a3f0d8c4c64cfd877a103a5f1c03519ad2eb60a087a106ea2eb2473cbe311cd336e1be913a99a3155c5cd4c9f82de43d264dc4b70ca12bc61ba86f515e1322e72c8ce0990b095c3c44bc3978602a400b4c8188f611bc4714aa386be2a8a63ec325203931d667082d51a7131ce65484f71b1e0b7c7188ce0973f0dfc89d4b9b895a23746c847dd8a921f72513ce1f03f519ee5cd8b9f0cf62e7250ece41132e310250dc29f1ef527c66888997184926c630b91649347268c4d8415382a6053400b49ef834a0a146dc499b818a266a4f5c83906c61b5416889ea93db27b44f78a270dba286a4f6ca1d13e21b544f64c7185fa0e5a426c09b109931268fc8e3109b530f62868efc97c723bc36e88ce8ca3194431f858697872f0c00b4b59840e09c411d4a3b8df2376a282c5050ac1118e33984631b2d0ad600182b48bfb354c51d8b591a9517c62f885fd0b0d2af61c68abc976f12dc27a42318ece15542589185158a1bbc29385d30e56302c86d841b04612eb68c28bb710952e86056852695772aec5d640e1974231240708be298373e945184bd389621b845808bc9877e487a5e1ccf51cb52ede327863d16012d867188f231bdd1b3625b86cc96bf0c9413881a500ee3e125aac14516a918be324862e96bb10742c285810e552d5e258853b1ea9268e36e86d513452d5609d8016969f017c00b483d9c363d2c164480583860c648ac46b5a0061ad2312cb4f0855))) (q (q (ReplayFast.packedGroup 6 0xc1c003842f04e62bfc5888387040e00dc1b685570f3622246f382a102620eba41ec1cf0ba106ce4d6839d10a220fc0d989ae83a309cc103836d03a11dee3bd863d18290ae632582b88eaf1b6c4d9470f89622b82362c3d50b8e13da331c4b71fed17962bf8de88ba31c9c17b44ad896e1caa221c5d322610c1e183846b000e062422144698e4a161a143c4b7050d018603084f2888711a42b0443f834a20f21d4ce311e5e0bda18bc50d0a1630f479784f2829b05345294307800e0a0c14fc47d1a1d0a1e39288e0848307f43ab81f4835307f40fa85a11d8901be03784d6806f001c1b680371dca06a20e8cdfd19b608f20d4c037000e0db42ab81a9062e0744407829f07520d2c21f8649048216dc30289230ebe129471980872241074621f8605006e001c1b681a9053e0ea41a5843f062e1d7c8bb871f04820c1c14385b703a2021c8b34307800e155c0d4803706da0a7c0c4843f0ebe1d848bb8f350b561ae435883a906960904183846b06f20d3c1a68317094a3b042218e87156e12c426a815f0959169e06280c7133912b655d91e3095a1f744d444ad818e276221fc037000e06a42ab829f087e0db40c480d90ce60c5c6fb8609165a021c51884a916ce07f42db8e32887f11f42ab84ab035200dc68c432d81a61d8214fc32f000d08ae1ae8a3b231613d2069c40b01a610420d4c283000d034e01a91f2816b3c342784037800e034c0d480b5006e0e1c139820706da0cb4304883b010e2fac0fe800304c2071c02e8a311be6161c580835d0d8a1d7205ac0370c1208ac043800317d500de1c38273040e1e5c1b6842f1726174419680371bce19b41d7876b016202a45aa81c5010e05943d98bc2806f2e4c21785d1065a0e1c1398037040e1e3c3cb836d053e379c6f2866d0bc21dac11e81d918f602d217ac549120906a606980070aae062406c82830c120cb404381ff035207f480d914b0f1e1e5c1b68673087e0f5c70f91c50e46051c7e6875105ea059414d870f09a22f0c2548dfa887f103c20884a9088228c421f8b01048213dc84c813b19e9069e2bd8edc81a700040038797065a0a0c0698387034e062411584ad016202a43dd8b55040e3d0c00b8b61155201dc27b874903f912b61b6883b03120e1c1038283065a37f457f8b590c7e0d7458087bb006e31241508f1f1bce1d740ec8c0884570e1c01b820705060cb43c7879706da08ac2db8e01001e452c2f28e2f0bfe070c32a8aff0b0a0a8473d422b870e081c141836d1bfa2bfc5ac85a70caa0d742c2861122ae30241508f2703ae04ec0b241a7870e081c141832d00020db42178b930ba2071411581a7016202a45e18b550f6604d40b2865103ae433a0d3c20716b20ebc72d81a7026a005a115c20715562e4c1c3803705060cb4000878f0f2e0db414f80b50bfe076411590ce816b452c6fa80b506ba005478f9152853f0e1c103836d1bfa169c115c9d50ca9034e0038283065a00041b684ad04560a7c02a8189231e328c63b80d31a26169c6ea823b0c7e05c40f581d71602136c3ae8f1f073e0d7214fc22b095a01f403b8bc302760a7c3a485f30cc50a7e14f822b00fa12b403b8bc3027612e4003818905060cb43cb855702be044414d8bd303ee08e433984ab08fa27c214fc22b02be08ac03e84ad00ee2f0c09d84b9000e0624141832d0f1e1e5c1b684dd0aae04441a8829f053609042d38bd30c3e18fc3288b010b621d7427a8673095611f43678543190e26f443a855f1e9a24a24decc2d17ea26f460e4929932e390c4cd422b800e431c256800705060cb43cb855704561d3c3a485ff0be62a5c05880a916aa059461e8f8d09562d5400381890f1e1e5c4f58e6b0a8619cc23e8c630a5e24a4721898498c7157c234c8511b7611a24f5c3c9089a19448659155024908ae141832d00020db480d81ff03fa452c0d48c63015208ac5aa8165073e1ecc5e18125039201947a384f70a3627aa3d9c16f0f65318e1418797152d306e69c88dd8fa63632256c0070aae1e5c256828311ba343a5e9ce1f1c6613da5d6c32d22e12cee35b8a5b0ced2ae66f58ab8965b0cb46fb90670c1242fc2d58b0095f312ac23e80e08b4f09042d3823a95db0ccc1594a9789562d9a539c1350ca128ee28f915b06b927ae580918b211927861b3895893bf18141988b2c93a303243ee49bb8aaa050455e4007800e256a074c39d01d2215a461c8c31b6d170e29e85c2932703140638992934f14348154951915e0eb445649278246440a491c28521ad247620d8e8691db151c61f489d86e240ca41cc46f11c920562e985c70821001e00388ba8e5f23b433288c880c712c427880631cd5010e258872e800f155c0ca80430962001c397c14113762b14232cfad010e3cba0d7c37b134d06762e484f68087155c0ca8043000e1cbc2ec8465035e1d9c4bc852b073a21743dc819c88cb1764232472f8086155c39787a3101e46cc1ce8853112a262c4c68ffd12f11cbe003872f008611f451d91b3073a215c3e689268e5f010c2a3872f102a080c42e87b9113920564b9824f12451cbe021800708cb28ec0d7d1b312a1010e2ab8195123a470c1ce8853112a001c1b8816d008606bc103838d203209dc438900304d641f430f864922fa26320d7d1c3073a247442e87b9000e11943b3819d87360dc417d89d11071) (ReplayFast.packedGroup 6 0x4284875861f06a612ac2b091e5051e345c42b83010e7621ec343894696530dcc8e48b2f105220dc53d8705214243ac1a9856094f747245338a7b165d299e295897491c322ec1be88e1107615145b248e186fa46b41cc8829106e141a319ca6713190e2e45d88e1071624ac127893d0c66261a470c8bb11c2093c49548e1917624ac1c5893d11c225f45948529178e1e2c4c34b298a8a0df4594891506c230fa594c5450df20ca41be8c570f1643948f08c0513e70d8448d48e191c2261a1c5c9f3125506c61b8832902da0e2c14a8b290362423439049f393e620ec2a2837d16cb2d944c649f3917627cc49e4c63a35a46cc61f49f398c646b459788231002263448d89f312e1318e1be8c6312fa263423e8c0698c746b45978829106e2d5c8d9839c87a715144be4169834a0dc4161816902261b3c1e94c578f16309629f8bc6983b3eac3f94c158942104a572c53b15c9302609c913c8c4703243114aeb863a05923f9c4510fe60efc5754c01801e002c0aa4bf59e4e0ddc1ae4beba3fe2e625e6c03f078d2f260b0916310cd02ae0559042972717342c34b6186960d4418c82f0958b1cb489885d315891c4629e86ef0e21185e30b8cd296bf032c7ce45e9868217a214dc29b02363d42582cb050b0d2d6e24c905896931edc605462186e6485c3104b4188a2114c1e08419002d2bf63788afc966f1c045e44b2da39605e2401c64d082908761008467100608722f0c34905330d4414c85e096570a0404086051f612aee1878295028e40424d4c0171c5626a2188c78b06210e5618e920b157644ca193c28d0102459a13ac6f916be09d41ca8326960f3bd413a4395802a152a13ac275040e0e522a5c119023e005a1cacb5f072914262a58508960b0e240e1831b0e424562581c53509ad2b1e56383d895db46bc06d86b88fcb3e6c709424d984603243f2824c95c309d46f04add84f631ea567c3c7001a002c056464f86ea193c52f4ac7845e173c55fce3104d11ede20985c9081908b61168e1a85d70dc4175475988fa1eda188c6f91e520c4432086350e421d62186c30d170908961128e1a895b11bc2564a5586a20d0c16342eb834a2d620a4c31b04fa070c1758a5518f6052488e4a4fa416293c55dc6410c6a1c8255bc6050ebd2aae1bd8a0e921f0d844874aa98f1e2f1a553c4a50d6d2a961bd8c0482a305445ad4a97835607fa52bc5a50b524872529c489166d0c7e18f8bcc947709f433590f88d7f070c0fd42f383863e0c1798127158e1afa518cc01115126f633589bc945f032c066801694272f2c4844809906e2022314c6650c511fbe24987ef10c527c62a389eb86d20c8a4f0c0a111e52766322904e93ab07fc6078aba849734541258c248c37186c20e406180c213c24e8cc23120926f62f686b693673e648324907914a028448349ad97ee22ea30dc61b06b926a629e8ace8b4f151c4d4429f8b4e0a7a4d4c52d16551d1e2a8874687a715141e9435388fa0d4a4ccc6451aa50aee23e8c80856b0aec15a480587122012494c27d1691248e0908b4091c31e2c58248458f2a43921c2c385157d21062cd8aa6907f0d7c4f041af86fe06ba317c3750c5d20ee003897c8e3b1c7458347e7840e2aaa288c7450a2103ce1c480f28f771654509424d86c209321e9c52b07a51dbe1bf90888ed309f451742458b46091208bc029022d1c461ba86490f1117f60648fb68b73026400b454386c625ba280c47d107112b61c189d088cf0df4879442f8142434a1d7cb0324150e962508adc872b3d7c6ea4333883647b2183d1ad13c21c4207dc3f501f50ae65aa805f09e50ace0eb8164853f232406488c0800f001c45d42918b9213c2141ccdd1b4108f606488c683a300d41e54037984e03945bf4007800e0a0c01b8d228353392c7d0417b895a13da098c0c7018a266207bc3850ed102c604c8a57048501761548c56806f001c183820704e60e1c0c480f700ba2a9487f80f7000e0c1c02e8aa504e6081c2ab8037016206241c382610d22343402b832b03f901762ab8007006e0c1c07b80b1031204c4604805d1a1a0ae46fe41318aae001c01b830701ee02c405f8b1103120e1c139820706da1984130879b05721d9c6ed8dfd047a1b3c2d5915d065602a40cb8b551bce3434386807700be12c40d484f321520ed4206851b0a86044c235835d052204c42808905127a119c4208845101a1f9c159833302f504c62af8853101a241449e8aed0fb902c61c3836d085e2e4c0e88aa50162081c41d81c50262400a0e8c42f17262c44139820706da1e6c6f282b91bce376c6fe823d0e1a457419581c50152075c71581b396aa0592098c135178503de0038307070e09cc103803706da155c57f80f7062a051c3b4883d0262074412b8f670f3504c618380f7000e09cc1038c7a81ef001c1b6830704e62bfc5888207070e28ec0c48037074a04c405f81d1053e1e4c34586450d361a848dc8c0900ba2d1c8c887bb014608ec2dc839503ae3fb48b0918b075e11f42088e45079a06cc07b87dc875f46e430f820723c240541ee85fd1d2e149c2a1855f10a622544b1876f12c21b5c498429f800e0c1c09881d1074a09cc57f8b1103120e1c103803706da155c3cd88890eee2d1c254847d0f7608ec1508de718120764722898a8263001c1838273085e04c434a829e8263)) (q (ReplayFast.packedGroup 6 0x1664691827d13b102f643a8c2280ff03442a386cf2366308c2ae4043864a0e342aa8141017a3bd402189bb21ee3f2408f807d035601fc16684fb0a1a147425b87070b4616a4882845503f6089c0ff407f80fe0592068c76706e6034414a813f061e433481a8e47041a073c2a5896881a322ec1e684150df2034415d91e10f164812068c3cd0172105437c87030652155c2dc84a9023203442da45b98f161bc46c841198ac221743dc83cd0172105437c90a30e060ca40c48557095203448e98803112e38d42dc811902be40f488645b98df2428c52390ad06a20a5c32c9069207a184c2dc48038172108c50c890f15560e62068c0870c121044886875d0ba603441f043cd917611f41b984150df2297485183cd2116401c85b8b252142238455e844b1faa056c88643cd8ac221444248373082a1be452e863b100643ac61290a30e0625f41948557079a12ac7ac8d511a1e26f43ae8d871e7635b4516c3e712c926f61c681e7137a17cc0ef9071207a322a1e6c0870c121d748358713079a1384257897891ff12946c84703865215540a08ef5157a047c88782c8882b1054219c47d1175105645d85570866328c396841501721bc413e8d0e8de309f419283730ece1294043860711fe430220ac27d06e62cbc87588030c8e1c0c3789003092e1a9c1078ac71f4e105243cc38d0aaa050405e8ef5157a047c03e91aa8f0f14ac26384af1d491e0e23791e1115d1ab635686a50f0510ce0c485570f46328c21984bd8aae0aec516443386e614fc3c286f110061e1c31d8587038e0c944278767071a05b42ab8433097a0d4c04389cd10f207ec16082b7195b0d74106813d02c912f63968d9b19ca34fc16b894a88671bc4401863b0b0e071c29f83250ece12ac2198087139a12f40fd82c102c9328e2aa81411dea2af408f832500fa05924d9c12719bd01ee0fe81c515fe01ec0fe801720ba46840e38e7b1dc212ec4d948038af615f440148e191c240f2645ce3504dd32060e385f303f931d61f68d728d6b1bb415e86b4806f00dc6874a978a1a3d5a03dc07b152d318e5a8875e98af374465b49bd8e9217cc8aa85868d6b38dc82945f9892e26f47d585f90d69308e4938852966332a426f8d6c961f071c7d583a28e070dcc32390eb0a7e1c0c3789003041e1acc2f791be95c702cc22a4a8b86a636424ecc55707c611d491449cd8bea18042c344bd82da12f2018c1ab0062386a4b4c38d02da39ec7cc82c6924f22544c691fb123523fe06880cf071a05b40ff81fd04b206ac8d0417b82f613ca18fc36b063d23f61068e5a8f9f1f3c4ad48e388f6261a2bbc0af166102ae4be892b015614b42568c76815702ac0c78577125631dc05589712426152445d9081118736ec42886328bfb22e42fe88b08aef02ac0c785768c53263448d87bd12c915de63b892b0aee18a48dc85c3238518a68ce88c311c515de4958c770aae18a42bb8b57124e1e6c451c353245115de00385768c5331dc49585c3178e25ea2fec8a313d622da2bbd1b3233a18a2217c383178e3eda1d1cf070b0d093633289b6841723fc3f788a08157082c49581690156093447e40ab841602ac4b4424f86521bfc2da81230c06020c2508ac91bb213bc208424d8a5a12b2105cc77125602ac105824c80c3387c030424da37225ea105c5c3238625ea055c0ab12f904762478b0e8157256c08e90cb0746315c63b892b1dea2d5c055858b07262732055c3711076192c79f80af051202ac4ec8cf5093a082c0a2824f160231d208ec5fd18ee0e8c49581690aae04743cf842f049a051c1878a8b024605940408194885f0dc441d849d0c963cfc144842f0aed093657181670a0614bc4a4824d12312b8e8d6870a95170e0c2a48c62823b155c08e8bc7019235ba50fc3610e1517f663b892b15160e0c2ab811d143e14ac2fe4a8b8e9625ee1c185fc849f093c41d41b3810606ca4b9c46f12d510162498b0e87470e8c4bd892b18ee0e8c5458952874724ac63b8973080a2a2c2a4898507462c5a202c955125610144ac497398ee24ac6408c8712e603244b5852d1add25ce61180c91b7635bc410852b08ce25cc5718914990f2a2c4954c8192aa31dc49585c30b5e230a63bc169120931d67c68c3d09ee114c1ea865097ff0dfc5ff4c7382d225325fccbf91795301618781470e4e0bdc2eb84f696cb0d84295870a965f0dcc84e4b298a7e2aa23f0c5830fc10a8636582a094f7357c6d28ccb194a35f2522c3cf1ad900ce0fb8033232918a645c88a30c5222d22fcc4970bf105a60b48e0292db31d465448e182fa3b4a445c8b51172218c45145238a4643ba0b4c18702d1188618089e8849f02bc32591d7111504761b9824e821b3b4c08e810d112117160d2888a885f1ae410585c50ced0ff66d98d490e7236921e9c53f0ca618821c5c6651489093e382884f21d61e8a0b4c92b127a22ec1e9883b11c20e2c21783fd12da11f48f282fb0602093c14a816912f1093e127894692db093c4c1442f88fa47748f282fb085e25e21fec70508fa479417d83fc885f420c0b443d391c20e2c59483d316ca1d9423e91e50ac20c0442b894312161f3421743d386fa472423e896d14f630142e183d292db14b44b64b2991c20e2c5948b2f16cb2d945e3c52b12f12d961be854713e630fa597c3730722155c3b287052216) (ReplayFast.packedGroup 6 0x2442061c18f0185032e06580f3844604bc4a540c3803e24ac45d80c3085d033600f897b1255032e27f852b14ce138c4a2407b8a4a148a00fc01f120a03cc091801f0aae15240bb807b06521bfc85b82bb02b606b413d80cb024e3204066817f0ac636ec4288183022a055408691b90b6a157c304846b20ad060e37f818f0b862d5c12785b50f4248120bfc18302ed033613d832902461bfc52a80cd038a3d3c132834913cd04568858af506920a5c7ae829880f705dc06580f302ee01ec113891b06c2152415d81270ac61dbc6dd8b17022901ee0bb817f01e6170c03d42bb81023eb2113c0f302ee063c09183250102032c49f81d10702170c0b2874b024e088a03dc0cb01020c94140876706e6213c88590130d161a6c320872d06922d7c03d41d192ae24fc05e895282ff03cc0bb818f0246155c192808103a20aec065817f06fe089c0b281272396158a113c37f044e41d42b140cb84f60c9414a81c3223643348c680170196083456e417f8e961524184855d10a2214c0bf8dbb112a0c2c4318a031ba62882185ca23025e281a184c9c5137e02f44e142bb831e1e8c42741d182ee020419280f30246170c55d8165024e07441bf85631b761efc113cebb123107460bb818f01e6170c0bf85490e9615720bfc54910a236ec2b18179070224fa0bbc177003e155c58980f302ee05fc09186ff0ac2073e15d902306a505fe00f8557110e214c44a80f302ee1bfc0e7812303a20c2c0bf89c683a3073c2ab801f01e605dc0e8897d10a236ec6e98853044e27020e8c32902462d5c2da8609010e06541ff816510fa13bc254841082ef007c2ab8887039e21d40bb85490ab905de48d81d104fa152442888531b762254184897d1ba605dc49f81cf10ea0c7a0bbc32502ed0c7e0e780f306d626348fd86cf1e12252a184c91b039e21d407984b110a622540e78123131a21648fd86cf112225c20bbc2950712070c88d90cd05e2463400b8127041a445c0bb4227912a2524431894683a3089c0e7c0f3003e155c0e78afb0329073e07981d1039e15820e8c0f30b8625f44288dbb1ba61d944a541cf839e42841a941cf857615820bfca2510c628aa079c91b039e25e40798b6502fe256c1b9832081e703cc5b289788307063c4ad40f392b6063c1c389871176124c2b08851109236ec079897d030630444a5417f9236007c482817f23660c241b481d1031e1c2c4ad41d1a36615240bf81d106120da42fe887d0e1622aa184c8b9031e287c4ac41d1a36615242ae885d0f72214c44a817f03a2222c0c78bcb12b107468d985490aba214c44a817f06d2218c445818f0e1625520bfc91b039e46cc0bf830910fa0742184c98d0fde261a113c01f0aae1e6c18f819483a30c244ad41af835e0e620e7c01f120905fe4c5817f0a9246cc2ae8853131a249c36a89788307070c53c40f3864a374c4a580f312f105fe00f88f3120623ec4f8890081e70a5407989b32021015602a8fdc823314bc48c41118a9217f2068c9e111f2263a05ec381025e138c27f822280871b3c8e3401f830e401419280d1008606241c6816d0aae0444043815f0002046400f85b5215a0b2452a854103d6075c0f287610eba099413387a1030619ac4d886692091007e0c480d1008604440ad808700fa02f408c807707b625f42ab84a5071a05b437e86ff03a21e0c6c886ff0dda1bf439980010aae0a8c00f87a10e861d3c80186b31f761ad438a8d871aa232946b641198aae12943cf85011b21044619280430aae044408c817f0ec24814227417fa14602f419280d103120e340b68557003e1e848b389290c0a3ecc0ff841501720e348d58a5502ca09ac09e8695013210448f591d3079904660c490a3017a034408c4111864a010c06885570222089c37686ff02fe073c27d8609089f18145cd41cf864a073a0bfc6ff0dfa0e340b6801f0e9e32040ff80030d69044606880430312155c3cf84bd04fa348a021c043065203440c4838d0aae044438190a302fe056c0af82c903d6075c0f287610eba1e8452a826704ca19ac773903c82ff0ca42ab817f240a1d8430288a282ff428c3818329071a05b42ab801f0f42459c49486051f661d740ff8b5100061b1c0bf8415856a08342a5417f8aae1e841c6816d02ca46ac0bf813d1f3a23f434a8e89215e0f368ec80371159073e0d58414822306241518043044e25f437f86ed0dfa0ca439980d10aae0f340ad8077010e057c03e83db000237140888e1b089e32dc6be8a7b09be073a227c01f0f421d3c0fb9003161d044637f86fd0e660e340b6824705460af471b86b503ae0d7473d85b1041a02cc00b81110a1a147484a844f21f61a846a48cb718fe33c21e6c1890086089c37f86ed065203442ab83cd082a13ec302874f0c12228a27dc1ff03f6007c6314415871a05b400182bd1c6e0b0465643cd844e25f437f86ed0dfa1b3c194838d0aae047c0d58e1b235601fc3d089d91a922ea46658c6d18a601147308d5f0f0e0ee401d8af911bd089e1948878839f39746d9404381a2062402190a3017a046639683250aae1e7c4c58db11b661cdc6a440bd9dea26ea03fc27d1639010e03f80d100861cb40c4897d0d9e155c3cf8db30232238405e815b010e39f462b40bd81a206242ab879f18a62ea405e856101ca22ea08cc4bf054606ac1e08ccb1abe))))) (q (q (q (ReplayFast.packedGroup 6 0x121c312901680570dfc2a48a48801300ac0048efe82932b0c263413982720a6a064c0610aae06544ad80c90286052408ac52d12e103260a18151022a05e42a4801f043a0714064421d8a92007c10e80c9925624f44c580c911a9087690a81ad925625944c6852f043905460bc8115093a05440418fe882a305444b28143044206b423a8560835b0dfc0d6885c8443007c48484750f8106b63dc913b1796245a0a8c179022a050c24e921502a221d42a4801f0aba21743dc81ad189208843d68bcb121508865fc8908835b2f2c48941518502137456381ad02a2478a0d6c28109ba2b1c2a4855d10ba1ee40a88bcb1219054623a8a44822b04544ad40e182e2038208ac151003e050c0d6852d1266088c08a8560835b05240a1415182f2007c0a1837f029214bc0a88915126e26145fc856108d611d44af8083076a06b43db84131306176c181913b104a1ed43a086cf16b6487c3268ab082a308840a8822386be2ffa110c01f142620a441b815188f615820a4c5490aba21743dc814902a108761c180c908ea1f720bcc17912b508061c18db71012188a0cccb2b129505e648d897916ca050a0a8c37f003e43cc484414986be1c2a0a1c0611209042e092816f0215050618e81430712302400b413d978a0ab45f0413798be0ab46c64109983222da070c53b0a4e1064572406183120384084897d02a2080400f8137033215540a08e6b096213cc0b687670a7a3a1c03090db05361f6c02f8095135101862aa81411cd612c4279853d158a135c26981210236394c19a8abd1e0201840b081fa826f03841008199030e04244be814102a215541d786e30242046c55e813681c306240a88109027a14ec00f897d0aaa050425884f31cd6038486d829b0fb6017c1da8e29029e2b940238a171c9a10648af40e182a204240c3897d0aaa050473584b109e604f429d820102da155c562804b029e224490f8e870fb611f4797812102363a2421890e716ce2af4070833f051e43ac3cf413d92fa14ec0b68555028212c42798e6b08c61dac20b8e868213042423e8187029220e4084c91b0312042400f893d027a256a084c189029204242a28151003e24f41008179131a080e529897082f30d942a2878b072a25c44ad894b0a5a2a92021c52f0a8a022c021855882930624100847d0212054400f893d12b604f490a898d180e0dec0bc81491295042608481730402381448d8987044225c2100c1871175073e4d688e48333246c4b8881d1319061648d8987087a2632084c189030e05cc00f88bb08fa04dc0848e05127a04f6907898a821305440c38109129604fc14d801f0e6622ec23e854502e6155c702893d1236261c21e898d0dee248c55e8515166e487c0da83b50956330c0cc88dd1a41042608482cf09ba1cb42ab81890f46262c38b8db2821306240c38109026f24ac4ad88e9117504260a881d103120b3c26e801f0aae073c3d08377027a1bac37d8201026e0cc40c485570f420e340c3815102122af40c2811b096a080c8d541098312155c3d0838d059e061c0a8816d003e14540848165040738a45568a8a8213146428b83770a7604242688bf51cf6083432b8ae2826f3e1c375838d02da04dc0ae815b1e3e39ec37085f309f508060a886fb0dd60e3429d818702da007c2ab800d001e002c09083c11e3e2b9486a8e7b0a3a414c32b9095089a00bc25585f119fa174c8a8413d82a2061c00f8923027a08040a8853b030e007c2ab889109a6058472983b509560d4c6cc41cf82a2061c0e8801f0dee248c09e81cf0403145425a8abc839f054437b8923030e074429d801f0aae2cdc44884d3036a05841da84ab06a6330c1008d38827b248c0be815d02ae04f447e84d9039e394c2208cc300ba34f4100c2a91b19074600f893c838b020c51f41ad8dee020c5ad83b509321edc3268ab283070c640b241198db604620bfc37b1cdd05464bc8e0302a205e40b4835f0a5623b20bcc37d125505460b981511c0905de18c8f8282a3007c0c3852b02f225f449e817711760e7442e87b907360c0c0a8898a82ef05cc702801f0a8e05dc4148837040505e60b98e051236007c0c3852b0312131c428885d0f7205e449e813f10ae1f3442484af048e22ec23e90f30632070c7c1839b06720cec38983030a1213844c5846107a20f3c22f814901d614144b2809f00ce227c8908ceb2232307a0bcc93d0ae6256a0bbc5731279046617f873e822b11ec4b9410d912e37c2066cc0123ea38b405d40c39dc2187205ec03b2121007e151801f18ee02f443a80cc817b02f406180cd0a56246c151801f12560e0c055854512f20aec09381791b762084233895a81870a8c00f8c73017b0a8c05e8329003e02ac26e8aa90a262ca43c78bf30df21d9c3ad87610bfe181444b86590b0a18541c28730817b0a8c00f8169120a033406180bd003e24ac3a583930231030e00f892b031e0e0c7ca88ba817b045415180c3021a442c30f87650e0a0dcc00f892b0706059c09180ab09ba140c0e880bd0402119c1b0821d104220640cb82ca817b242c05e8916822b0a8c061810d0eca007c4958383015615142ae822310ba04bc3dc811508ce24fa08ac0c30eca242a086c18f0546030c57d801f125602ac45d90391b7621442b08493130d030e151801f02d2241400f892b0186033429585af0726) (q (ReplayFast.packedGroup 6 0x25c2015c35f030e00ac48240ab830e001406589050156081c09680f30a5a14bc08e82070512223c33381a5126503ce00280cb030e2414055812d01e62c1c49e40f3800a032c1448187120a0dfc055812d12fa000400280f3103e24f2096c2070512206c096852d12e2223c4c6412d86fe0c0c1af812c8157061c4828129015504b62a3839681570dfc06580051042214489d893d0156481c29685c512e104a66dd89d11255047649d896f06e23cfa089c005030e151c08880cb031e256c4c68965120a14bc23a855f10a6217444a87b9217245f456586cf0c3e3ce40cc82fd12790446065800505121924177878b074a020419383310c0a38c44ea89648197063c4ad8987019603ac0888875019603ac08880050a5a155c4b88ddb101e3ae45e3411188f615d2065c0cb130d043e2c5892a819703ac065810f0a92405c429889516ea2632087c0cb01d6043c54f893a821f032c0758c87000a0dc42a4847b131a25c41b18fd7015e187c57040cb81d6043c06585e71255032e075810f127a00142968487233e02fc1d8837f0aae04443d1884f01960014583897c822309d4002410f800a25c41ba80af0ca62b8464340eb830e2412070c0e115c903a629d8b408193485456b40c18a6a2942058c16d14c102ae15180aa8143043c150409f8ece1dea045c351016101861298464808f0dc421f40458a6208c2002c91b0286030402380050a92080c2a48b15115d00160308045000a125c02383690a5e2b3444d88370182050c2a484330abd011e023808b131902764b88ac11255022e02280050192018429e87931ef218d41b787850e021bbc2c385ed0182050c45d854912e214b405080c501d1011e00280c924262632002c143000a03044c38a6f117500164c6801f00c212fc0a1804507c603040238549117624f44c38971202e214c42b88010f9a0012023c06101920dbc02283b5018214f40458143003e22ec4c5893d130e238c1b28571125602744be84b12206053c433811302ae1b3c04f894b107a302c31d84171c2611541d380472239027e17f82930562304204ec143018a01141f185490eb204b409485051f26027c04e87a8811703240309183008a050c0a8808b24321b3c37587970a9226342978a5323f6224c6dd8459125625c413f85f88117050c0a880c900c2460c0cd40458182007c075808b115a24c402287d712c1011604580c900c203ac0a18549018222b4529895d0a5e011400f832f0f2e0a2c302875f1bd61d8488a87ed0d9e17548fd8fab1126409c6dd8459123d022e075852f0182050c2a4801f011604444298895102224f2045c0eb0a5e011406081430a920324197879701161b3c8fd889b106e04462af848f10dd03ae022898d01920a2c19580c100c2007c2ab836f0f26484c29e87851ef21bbc7cd85ef222a091455340458182050c2a4804501d601143b680c1028615243de8185116901164b280c90182050c030811103a2262c02289850a9218a2022c987065612342b088550f6a215c43d88511b76177c29e836f097e22ec0228459163e1a1c4b8892b0cc2187c1c38279041e1e2460586cf038e1cf43a082670e260bfc75f894a822303240308143018215248c18185117103ae4af843d1159018648d897901d604740888061043a1ec47b2406180c2007c111836911ea152419189388447007c49d4111823a03ac0884167880613da075c0eb02ce032490c811d0d9e14ac060821d06d21dc444d88370c6622ea10ec11d1319082e126899c82cf04740b38151033715240c2416781820474030820a823b047406081670336032490980b90f2614ac8ce821d0f2609fc691421d97da241c490419b82ce030408e80c924261e4c1b7852b115e12b489788a482cf030408e819b00c2032490980b90f2623e45f6411d930e007c0758151127a14ac24981430a9210142af885110a6215441b8dbb101a1ed408e86db125603241c3854902ce0d941b7832b010e44bc13c820112960e0417f82931ee62bdc67c8217067908067d8821d05e5047608e898a8337030403088a0823b030408e81430402066c295919d12490806064852b080a1e3c1b7912d125504760648061023a22820cdc0c90f1e0dbc896411d8f1e0dbc29588b5225a080445240eb81d6018408e819b12c2202c47b85490646258a0cdc19b01d6047424782230a92089c531898c844f007c49d89eb1271088e030801f1206240454788f48417082c481419b823a03ac088c0c100c20444450411d92ca03240608557023a1e4c909819b0446123c47f42238192484c3c9855712a222bc24084a51aad066e909879314ae0f0a08ec1510a5603ac0648061003e24142a4811d127a123c295855910aa1ed442b887b1316261c49586db0bbe1d04342873d05fe198438983131295054606088ba81d703ac06487970516348a0a5ca31128503ae295806103a203ac17a855d10a622540a540eb83a20304064878f1a4603243c78cd10da20cbc6a48733003e03ac5d685f31996175415381fb02be31b207dcd311a8a130462c40eb9ca6074c0f281e71abe33c45d480fb1b4903060c780c8808b12242b0885710f6214c3e880a10c5610ac7c988730bba4374060400589120284315815101de03ac0cd80450009030606080048443168c384421d8e263dfa0e2c6db22e505e63018c1482a3) (ReplayFast.packedGroup 6 0x6446e588ce82ff051c392829d1cd605fa185c2df17f909ae19f826a84ef025c1ae4265841a3e7404c82651bca379c30b4275a36209d413b8b94861307fc7b081f484e709cc1f883eb19210c064c486db12ed0bfe2bf8e7e85fb1f8474c42f59a4a19f469342f38a72007a150c2a112b90bbe1428e52840b1e5424f860308161d7c6f591f681a7180c24f85cf0b9a034c10242d981b64742165c48505732fdc5ef42b3855a2b62158c5bd1d3d0ab6436803f24350a4e1498c5c85432fdc4564293852631920dcc3c3235e06e214dcbe517b60f9c5ee42999a36220c684429387ce316a146c9f505fa2832145c64d155d0a2601a8e7085071f541e2803502c90a066988d3907e23502002c6790f4200148a2427f8aa205b213dcfc907b909de1f58ba284eb0fdc63a426784ce25aa139ccab19420f9464b42678cca276a127c30f1f3d08261ab8208849b3d641e28dc514b909160c888b484631e3451e42278dbe2dfa111cb7f1a120fbc68d421d89d22d74293413d827a0272107c9ad12e1080e0b7851b0a4205c415c801684030d5400182c2806300c4108801683a3181c14681fc839b45dc5db8f66838b0ca40a382b309b506c620480350791001600289e2835b00144fc419b800a22ca0ccc00512fd063e0028a40831315b420941858eba1e720bfc65f0d9905e6322916a81e30234078913e82ef400c770826a82db14e43c6856e8297037c0a54169850a27bc8478dd4829300140c8898082870ed4823877709a505060b18760827b04f44d086d5134904f636b8756825b0e644108dbb2135046614186cf10b633746d1411588823c6a065cbeb0196361c1f98d5881970fdc8ef40b1859a2afa04ec9a31371015e13e83310c0a010c88a8deb18c5010e19890e2807309f40fb402b8386447a00fc0051301001e2a68428800b00e40b6809d071a001400f8007040e176413b802b06e221c480c900304d641f431c8768800f015c05883630a5e001400f809d040e00ac0038039071a010c0b485451176252c0bf89868163001400f809d1622256a02bc005003e0274103802b000e00e41c6804302d2151458883710aae26344ad894b11c602c41e981150abe21743dc839b05f60c040d282710c9e262c6dc823b0df22f3c2f0404386e206c481a813f061e371c16c8b8480730014015801f013a2c444a64005927a00ac065800502d215144a5898d0a5e1574428885d1b761ee408c40058086032c01c809d000a0c5437381690a8a09cc10381390712263429783670ffe15744c58853146622540bc87730ee2187c3678dfd124602a40a080170e92073402b81fc8087032c4c6809d071200140b485450ffe1f144c58853063a22543e786cf0086070c8ab8fed13be19a45824043931a20fc2ab87a111c6010c8338964819700e445d81690a0e214442e80cb1b761ee44a581198f5a374c70240cb819600141ba88bb0a7a1db442b887b0232262c0a18a4f0dee212c18e8af10a02261c30f863d0d0e1c847c44119813a0c0c69089870c9e455c3889002819702741c481690a8a00141ba80070ece256c8c18b19062a09cc4718e050ac221446dd82f30cde1b241c482f31d5e455a01cc03912f226340a481688073032c01c816906be2f1c2a2894b06f631c201cc12d1176032c01c80051bb6203c1ba8bc70a8a157442e87b9013a04642168cd5120a2e7c4c541198a8a0e445e3809d0aae06643d189050e8604fc0bb40cb8072032c0b48bc70a8a252c2ae885110aa36ec3da8dd312b60014644898b023206244da40cb807205a404e84dd12b60dbc0028c891bb6194c7cb8a5f1d3220143864039827a00e44be818f131900e68e1809d000a05a42a2855d10ba1ee40c2895b0f5a252c065862f0cce00e470087e68197155c254819b035a25940b4854512f225c425780ca835b001404e82710c122c9a0cdc5570952140456a419986fe21ac4c341859c42001404e8273070e470c0b485450aba21543da8853108e21446dd8dd312f225c44a583151fca262c0e2896502d2151404e89790db6021c1004169800a00ac41d409d813a24aa0a8c7c70d65027604e81890056001441d8545013a05a40a8852f12b6061423e8aa2831f05244bc4179805604f44be854512e2204c4c3415182f202740b48005005605440c7898d013a05a48a6898b0866483a0c7c35f06fa20ec2a28bc7187d05e604e81690056001441d817902a1061601588ba82f30d7c1be8545022a30fa0a8ce03013b00ac482892b117602744618458813b05442ab809d242606520a8c9051256261c45d84591b76214465d4143800a26348a6898a813b027445d413d800e0012096c83b0009031e063899a823b304484d8a0882270c74390875e82230a2c849410f8896396a079c2771bdd03ae09790d0819714ac24083ad0ab6214c42384c509860ab46618f171aa102ae09e8cc281070e041bf8a048057063c4ad8005019602ac015852d12e215dc5e3402b819602ac25080830056061c0028289131624140bc8603075603ac0798971015e3bb40818261064d03ce23785a7233e214c05f87d1109a040a075c02b131604444c68187021e2412055c02b01d6262c0898111035900ae0c7895b0056032c055800518fa24f2015c0cb015612840418547030e0014144835f060600ac296890506fe20ac05f8103015e))) (q (q (ReplayFast.packedGroup 6 0x33e27384ed1fed023604684cb0302000c020805f019e046c04aca7d00ca005c517809503360b2c29340cf80ca000c0208a7d0302023426584d103aa076473a85d700ca0f8404a85271d0e0b2c3ae8119031d02360ea85d700d20594001804114fa175c0c0806502fa023406b80ce811b07540208e310bae01940468e1f145e04ec1f04181808238c402f81d50bae019429a84cf0336060451783e102762b220c0c1d50bae38c4267805f0a6a066c70f808d9592051c71f405f8006010471883f903aa16b42eb806903a6037c02f8b67011a06041e5421f846e0b9a0c0ca7d0bae019406b818102ca38ac04a8e510596007a0c0c15702fa033c092c535003d033e26b8f19019d035e2588e3e819f028c266408d800616b40208a7d0bae01a471883f903a6017c5b380df00ca0234729801f111a0b2c067852707c2105c20c80a30b0e005c06b818102fa286c12c82b4819f000c0208e3107f216b42eb806903a6017c00f888d05962d9c28e80cf193e38fa067c08d1ca601042eb80691c620fe40e9805f16ce07540328017024a06040be80cf07c2387c2728c2a824b010453e85d700d238c41fc81d300be2d9c03280170126023472981d501be049415a825d01b106165be8b810cfe2e0a092cb6702ca139c71f408d8006010453e8e31076a16b42eb806907f207540e9805f16ce07640d2821f002a024c04a8125011a143428a8a970c9618fc32882370ca645d436186cb06ba471400f818501a102361fc8b6701be175c032808d05ba13b40b242dd9fee149c717853706da46ac0ca421f8bae01a41fc8b6701be019410280d4811b0fe471f8b6680bf037c0208a7d0bae01942d6800305ba023400b82e520a2017c74487ab07c1017e25c84bb00be087a172c0df1c010b7671883f90bae01a40e9803685a7344433f86811a510b2e2eb806515210a6e359819907c2154464f414b970e052c5b78bb8852712c47498526847b04c411e88be85031b147c740cb8196104c4b2427f8906259213accf719e619fc67d42738006303c128843116d9054675981508493190c7d580f922f5091e3318faa840b062c00f414b81ca038c5b44141882209d209fc3ad12c904be04a8b4e82270e7c1d0835c81ff15442588a35194e1c3a075c5510f22403a069cdb11b4a1cd46d940bd87860f2405e900e81a3143491040c98aa2219202bc33100ad01b64538bf71265015e302801f02261e2c89487610ebe1bd402b849b078601b474d815b064501b63c580c9003e1d7c3b086f5022644a402b849b078615947a080ff0e26064c0c8818b05a601b44be8f3b003e3d044b280d10536034c0e7814b070203aa069c111126a234c17288d881a3034414d406d8226007c29c878b05a601b4580871f0c6a384c1a1861d0a3a13cc75b843481a3034445040578192007c3c587610dea1d7c6f59129022606440c58f4105a601b413f80d30d6e2d4479d83c3027e015c12380d912ca09cc09781e523b504be14080b912fa07ec0af8ec905260a9c496812f117a0b2c4cf413f9802056c7c381fa80af1e2c03686b7003e1d847a08057007a450a02bc78b0226032400f87610dea44a406983c30ebe09fc79d8deb16a206440c9897d03163d0416981fb02be015c06c8ec9027e25044ca89d716c6273a09fc293050209cc153892d025e2642089c0c9003e1e2c036849f0c0609fc06986af0c6a0cc489487610ebe0cb4417820482232fdc4b340d380da1e2c32380d30d5d032606486350c821e2c089801f0a7203243c5869d0bd63e6c910871c81930444036878b003e128c52c86af0ea60322088c78b049201b408886d9213a0d0419f83431e0e05042c341118f16044409f86f50c0a044a0a0c721063a42ea09fc06d0f1618143578a59063a4394252411180da1e2c30286af0282044435687810686143a088c06d05ba14e428683330b021e2c30286af224e0c44088813e85bb01b419985810f16181435791270622384c7bc83430c3a147418d813f894a0c9c0ca815f027e3aa416e4327894a0c9c1958195027e2baa195c01313a60f82193c40f23e6065418e813f05110c6e036878b1c2615f430286af0282449c24f83c306362adc391922b05320c8e8ed896485330cfc1a081dd02b60bc2124c6e90e3a14343c041418f1601b484940d38bd617dc036878b152a42743748343074503263a28ab680db007c191868f0c8e190414c827f00da032476183c305420c8c302878b01a61dfc0a040d38c0a1e2c29c8249230d01b6191864700da0c9c37b86e901a63e6a193c163108901b619186410c0a0a643c5827f0822104c76b806d00161ba46f580c123750c8e30282990f1614e42b7827f14b2384c3748341067e0c8c1988087215e1d7c71185bf05e242ca191c78b0a72384c19f834114b21ba430282990d7209fc76183310ebe42cc191815b04e90c8e17881dd04eb09d44b242a1844e2592139c2731956324c1f38c9c85331a3400f849b09463d0424f888505421e2c89383230dea0f0c79486930d320a647188eb30802002c7c381f886471a3452c801e864309448fe4177879646dc0bb431f878e22041e243139b8a16a473484cd082e0f1a015c389005505de51d8176853b1e4454e405f80be3b5a0d6c09d12ea1b744c4409d813a064c0d6409d835a0a740c5809c853b27fc4f68363035a) (ReplayFast.packedGroup 6 0x30f47978ab483a714d442140af8aa202bc7a341d187c6178a0e1c3f512c901ae0358964836711e44b241b188ee25920ccc46d12c9065e2488964831f0fcc4b2418787e225920c2c3ef12c906061f6896482f30fac4b2417787d225920aac3e512c9054e1fb8964826b177c4b2406580ca35ca089c1ed0531043e1ac8208810b02140e84103809a0ac207bc28502f103761a3820081af167c0d840cd85e647a204fc653013d022e1a0808a817739f490680ca816b167c5e640af8a6a154457384b12436174c26a83dd00160c4a053c965044e036c11140a59cd612c405a4095812a029460682d51861029616b830a812b2fec610408d9c261a0c3c0407f8962018c735813b01c101a638d8bb680cb32bc26f8da280bf14dc11f8a8908a5005630d8526800b01042d680650bae074c718806907f2001400a8e1f00be040c03f83cb011a04e47af408d802a387c72985ad008201fc1e585d700be019454982ba80ff000c0208a7d1c620fe40e980050bae01a402f810300ca076405780a708961124729808d00fe12e41f0407f9d1216fc8d3405f8bae16b402081d914fa074c0018e3107f2017c04a80a500ca00140cd888d0596005470f80a1079601fc309858707c210741438725012e1bcc7c6821f036901fe03f8526814b1acc06a88b4814322341f080a10b0e105c64f80170422043c19940a1850e1c946418f8d0832054a04ac5d7012a005433b4095812a017c0cd82cb0b5a0104446800314fa38c41fc856f002a387c00281d50bae01a40e9806503b206dc20b86110c323e941f084b921b63a1c2738bc31ca60e140b28673007a1e4453b8119118e23bc514823d100e231204ac05f03360b2c2d68041111a29f400a85d700ca0f2c33b8fa500ff12c41f04015800a017c00180411c620fe42d685d700d2074c0e1801500fe025430880a103362234165856f0d163fc2050c5ad00820f2c0c381031ff208e415d81230cba0b6c06640958b5a010400181d31c620fe402f8005002a01fc1e581d50bae01a404a81031ff208e42f080a107f2175c0348103030e0f2c0e180cd1f5902861fc810314fa05d405d8b5f067e028472884cd058d02862768fac812b000c02081d31c620fe402f8005002a01fc04a82390171025602f85ad0082000c71883f903a6001400a807f0796070c0ea85d700d201940db8095041a026430983e10b0e028403091b68143083479880410b5a066c1e580a102ae037457340a1814a059204ac05f03360b2c2d68041111a000c53e8e3107f2074c002801500fe0f2c0328017096a024e7c5852680ff175c0348065089610dc223810311fa066c0498016802b01fc33c80030b5a01040ec81d31c62075402f8005012a097c12d85d700d200540da80a1111a0b2c06b816501ee3c5c08584170cd903de2eb806902ca097c0328e2b099603dc13240d78b5a01040ec81d31c62017c0e1809504b6097c00a81b50142064c0c881b7014b049c45388ab05c222a2050c00500be000c0208e3107f207542eb806903a601940cd8103014a3d7c1f082350f6606ca00ac0030b5a010453e85d700d20754718805f00fe19e40ec81d3000a070c04a825f04b6406c15a81650292097c032819b002a3b5c1328b54802b062c03280b301ee0054273815480ff035c00185ad0082076453e81d31c62075402f809504be096c2eb806900ca01fc15a8165003e03dc27383e080ff097c12d81c3000a017c001804114fa01942d681b5046a0d7405080f7033606647af813500fd03de53e888d059606447448ec70a4d035e00185ad0082076453e81d31c62075402f80050386025412f825b07f2175c0348065036e065c081819b116a2234165819300fe0f8425b852701ee055c06b8253079605dc8f586cf114e236c15788d681ef12dc0b284f5056a037638988a711520b8c46d40d7808238c41da85ad03b2074c02f8005012a097c12d83f90bae01a403281031cb6066c45a80170e9a01fc53b8253026a455415e865e812b0fe435980d5048a0662046c0d508720a6a002c05f008238c41fc81d303b20014130808d0d6603540cc88b5145e019402f81910129035668882d305e9025600a819b03160352046c5d71c7e023478b8447000a096412e805f0006010453e81d50b5a175c03480cf01ae145404a80dd036a08dc53940dd852e0ad47bd40d7888e10dc0018527096e194472982b502c9024e1f082cb193d00160468f1700be0754001804114fa38c40e985d703b216b470f80d70226060421b818f1d0e00142aa8ee90a4e326c0da40058006010453e8e31031e023478b8181086e16b40ec81d303aa017c06b81131c3e175c06c80dd012600140d2888f046e194432580f7096e0a1c293865f05961e8455c40058006010453e8e311e2e074c21b8e871c3e017c1fc83e303aa175c03481d91ca60a8c1c28185000a175c7d582491676432c165879e800b175c3388004830b2bf41454005800a01ce0c88198800b387c1678005059615bc3ce82750e660c1440b87c300e606120c7c5d71c7d060600185ad0082076453e81d31c62017c0468f1701ae044c1fc85d71c7e387c2eb80651e4a05f654b909108a613d420b84688227387c1fc85d700ca14dc223853f033638fc61e872505d21c8c2c3817d0ce6186435c81130f3d05f61998e7281af387c2eb80651525)) (q (ReplayFast.packedGroup 6 0x167471887c70b920bdc009860b0e4a082428841d58aa2075471887c705ee004c70a851083ab167427b84f30e4a1444286808c83971544624814703aa15bc0b183a909ee489439281cb046e164c420808c846f072c0a38163075213dc3938725244a075462482370516384c0468341067e16a4178826583ba099211bc1cb028e058c1d484f70e4e1c9491281910aa207542b78c49094e08247cd816b1e260d0411b41cb828e058c1d484f70e4e1c94912815f18923864288865f0afa168c14a81cb20f608de8088236849f03146294241915e246c31688b8846f19dc08986b084130dcc0b541cb828e0c3c1d484f70e4a09d40c88c050aa215bc62484a703960a2c70a41cb828e13dc187815f244a0a548cd833f14f2077469141c9861e057c2c682c9067e075c53c41c5861e0a540df8c050aa2051c127858d1dc643c42b681c503ae2e1417b8e4706961c948cd882d0b0e0a7433983a9214e18720dfc551061e051c0918f470752093a0dbc7270e4a1c8c1878295028e27240db830d069a0d3c04281bf024602ba0dfc16b23360c840af82db0ada06263548298810b051c186834f069a15440c5830f04c244dc3038087010a048c0c481fb028207f406c8f170b5a0f5c34b80a0836f1c94393816b0e460c3c14a8147036e098489b8607010e048c0c48141000a46a416241b79dea0a544e481c9002e05c417687250e4e05ac2a88723061e000413a8e8504ee084425884e52192466c190815f064505ae3c8816a833f0dfc596419b91b60b4446b418d8f2a181413e849b02ef296c10441319c6205ea02bcf4100ae0422063c0c7026105ae29c87e4820f064c00f410185de07ea06fcfab039600ca03ac0211d89005613b801480e714dc758406b9b12356c0aa8d74809b065c239896a8093314439b8c4e804301cc2cf8601004201340ef81e11c620122026c5a100e60084661832b0b3e166c2ce85fb0c0215ec0268d3b1aaa364c671802d1e161fa433a8075059a310c6f2806a80eb01cc010859b009a167c30082f500a707c4687404d8bf637942d080730042330c195859f0b3a18042bd8589009a3adc16683dd1e1a0a6c0a4805319c201ac6168c45150a300a035c1031b15014e3fb8c79033e08540d08e3b1a720aa48f88be0809b01cc2cf86011a1e07c41964049862233fa010c04902d60082024c049009a15b40cd404d8202008630080211c62077c2cf82a080430cac2fd86010bfe15ec1208149164615b42fd857b065617fc300824102922c8c2cf833b0b3a0cac300859f1e1a01242d08d5f175235246d88ccb196e008478587eb1f7101262cf85fb0c020124197804d01be12ac6788e31067501361978107009317ec30080df095615b40db85fb0c02037c255832b0bfe32340268049031a09e41c38ddc809315ec300804d059a17fc2fd8c8d01be12ac2cd859d1db2129c20f832b0b42167c2c4804900d601d415d8b8917662e445bc8b970c1a00b478587e90fe219d42dd8833046e014a03ac1f1063501ae69781f117690126033806b057601246b481771b0901260248589037e34cc65e8d4f1e161fa433a80751cee35ac16785e4837f01240bb8d831a6e33042de860d1e161fa43f886750f4e20cc0df823787661b4c1c5404d8bfe18042fd8c8d0b36167419585a10b3e162419e823718a616842cf859d06a201ac6d8804d0b4235246658f0b05521f4c3f487f5059e19d42f281031b690d465c48bb3176a2e445bc8103005a217a11bcc5306a22ecc5da8bb117222de4016823686a301ac6d88ccb1b5a08dc6d5433d991a166c2ce85a10b3e16240f88cb9036e09a46148d2b1a0a34bc62a8d2d005a08dc4f240c7818e264c68e80c511f50cee5d48b3502ee35f219ccd0d01461152197c5fb0c02037c77842238b82088a196cd51173205dc6b642f585ea3552195c1ef065601cc687432b83de348c193c56d003d0c6e3ce8d2286232df40bb8d0685eb35c40bb8b9c80e718042fd82f500e60c2e0d988b480e717ec17a80728603063c5d242e78cfa0b9a17ac60103610b9e68181551a150b965e68e5105c715ec170c28300220f7216ecb3302a62cfa16dc56d01950b5e16b8ba485630dfc15842d7830235d2169c78d224d0ac64f982b08597333c00d42bd860224ea15dcbb11b0205dc6b342b59ab6070c6ce42b1a10e06ba13bc2770a4d0abe0c78d5a8537330c901802d17150a0e2be83bf0839065614d850d0a6a0a0c0ca429b81b60a5e6af8d91031e2ea2141c7db21b509d628681470a16007c27a8537061e14d414184f305e615a413a80cb0a220a5c00f8535028e15a429b830f050609d414ccd011a1e063c5bf4297828e0c3c71881e713f509d600f814703a906160a0856d175235f40c28da484cb346c6808a2d1a11098624f801e84bf13348d441a98a6a06a490d425d9662363a12dc2a718c109666208c3902f2312a122cbdb145a2f7211cce3d17ad04be29a84b11e8e04bc29342378b7a040c30687f70ffa15e477942358aa22db2113c0d1156906360c680d88447013c16f8718843f002c1e442139c6207d2106cc8f1a6a137c6a34201840235e2047c213011e114a104c7610ebe082435b4143850e0a2a09ac3691235038613f81351b0d01e61da876702860384269841700f22d22104c6c1172508065798dae83db00d418f41d58a1a) (ReplayFast.packedGroup 6 0x186030801e82d705ac00f418d831a007a188c495003d015e02b801e80e701cc00f430d9c2a007a169c2d3003d07b60f6801e844f089c00f4305956a007a0e9c1d3003d0bde76a801e846b08d400f41a98352007a057c0af003d017e02f801e85eb29fc00f40eb81d6007a178ce17003d0bbe581801e81a3034400f40bd817a007a156c2ad003d0bb618f801e853b0a7400f42b38566007a064c0c9003d08c6118801e82db05b400f42e9966a007a16ec845003d0b6e51c801e85a32b9c00f40c18182007a162c835003d0b0651a801e857f1d1c00f42bb8b1e007a0f1c1e3003d0aae3a6801e854721b400f429b910a007a14cd21b003d0a1e807801e85073d0400f4279911a007a13bc551003d09d62a9801e84ab1e6400f42438936007a11cc78d003d082e2b7801e83a315a400f41c98ace007a0ddc537003d06de68081c316fd02de00f856d016d065600f8551146a1d2405240b18b9202c208bc01f1696057c635815b196a058c6a38b4d006a021c1e383c9097e2b9c08b8daf1cfa35ec0bc8d8f0aca10c42664117820a045c72c8cc903ae33ba0c9c57b0791064630284a6828701340a188ae8317103c1914185830a007a097c01f0aa204ba010c0210c15042e5bf81811a1104060058ecc810b09c487c407b89722ad2030c7910326005604e903f0029016e303809c802b02840c1879f013a09840a38607010e442416d8289002a021408081fc802b051c04e80a103061e7c303808705b60a242b58261028244dc0028a7d0216005472582bf036d00560a3809d0142060c3cf8261226e181c04382db0ad60a240a0800514fa042c17482ed03fe1a5c14281910aa2062c1678015068e0d6c0db83b7077602e40ca81ad00b606ea00ac60704c2021c0a084e503fe0a14743806106ee01ec00a40618c0e0984043814103fe0a1414483d7226e19e415180610a96106404883cb0b1206540dd81c90b66083c0e88869106208e406c823d060a30ba0e4c0d90392042411e8bbe83931cec6a141bb841e03645ec8bbd1c7a08f20cac20f17d1042e2a88f8d15ce13d428f84b70972042c12f91e7186d060e3ca801e814302740a38183003e062c2a8819503261e748fc872307aa0f5c339875109ea44dc30480870a3e148416d819105123b7c2d480d90141065618a831d0f39060e0a4801f031619cc06c8c531b5a1cbc062820a828709fc07fc04d116903865e8891a816b13e40a1409d803e02742b680b4813b052404e801f016a0384624814715ce4894156886d0e4e38c407f83dd037600440b58431000208d20b5c86d24360ab42a8800102d5027605a80e1050e31240a3801f0aa2060c0b181c902be0ea427b87270486403c07a8db118da35246d282ab0e76065404e4243894e090c122cdb1035a0af436b893c830702d40a38183063209140c2833b05124732122ce310ba20f720c1c0b50316038462481470016060c0b080130b2215a412280b7030a2a2471889fa848b000406c91cd067638c417b81bb13f603d474381e7034a1a4c12a8c550c6223220c1c1470305090e7cd8ed8832b0a2c76c40b797522cd40e18da4816b051c05a8107003e154451a80c9044e15bc3938f2f032214dc13a83dd032a002c009831f019502d605b8147016a08de912801e816f31240a380b509ee02dc0a080f50d361aa403a800101c20a1c11b8161219200ac00f8551156a15ac28e861d068606dc0858289053108de0a380b70305044e3c8801e816f051c05a84f701c20a1c6248163010201f403b801f244a2ad40e4815f0972005c05b80f5022606c60d8830a83bb35040bc8d34837f06cc46741139c8a363469c8c5f0556280205bc791016e044c72281ad1b19044e08981791b4206cc47341139a6a31746bc8d7305561cec04e40b780ea1a6c19990c8816b051c05a8163075102d60a38e31022638c439383dd016a02da0b5c7d5078e0a0c72840b79f5e312400f856b03260644065872701c20a1c0a3816b050a0c640fd8165016e394a0b5c79d02d60dd4642416b851e0c640fd85911ca502d6272872707ba13ac7188c4901ea02d400f40f5804237b205ac56b00020384354869b016a002c8e68298816b051c26b886d02c202d42cf81bb1d1205f2070c14702d6000400f85510ada038457381bf1e8e1c943938f2f07ba002c0ea8f0f0f2203d20eac0cb0626071616e8a6481c3051c07084f71c62044e18c82f681c305ac0898779003e1e442b687271e1e038479783dd0196002c12640e182d6007c08987910e4e3c3c39287790eee15b40a4818b1892051c55a81410a3a057c0e581c5237a3c4c386866d0b56075405c8b4704b2455c11e80e1009a2872070c8b501c222ba0eac14103aa08fc12181dd16c107561078236822705ac00f856d032631240a3865f1f920a54187879d03aa057c75b81c509ee386441685110afa044a11bc24517c9082621188ae8227044c8088e4883ab312432f830f02d6007c2b6814702ca3a4406582090a2213da0e5c035049905ae00f8c49028e15440e581d50a6a064451a8e6b1e8e1c943938e3107ba002c07f8165024617a40b589fd17aa07ea0b5ce1302d60a2c25340ff896215440a38e6b0a6a0c3c5e4816101fe074a0eac319039631240a381651d2207541918e3105ee1c9c1ee8013058207ea0eac1d5041213dc42082268413)))) (q (q (ReplayFast.packedGroup 6 0x28407a8f0d024e056c04f819f018a06c4024832d23223d620cfc91b019f153c0cf88da813f153c041c2b112ad016613b812d0376082c0f4877d013e033c0e58313013e070413b812d0376082c0f4877d019e072c0ad809d018e039c022800f040a041c0a480591d6e3cbc71881db02320bc404d8fdd142a025447580830fc623c2067c09f03d21d9c096800f0282032c0e28f59019e0a2204fc1e90ece04b404381410196027c1eb83b91f82033a0f4c12d020e09dc0dd820b01ce01143ce41db825a09dc28e84371d263f842e480ca8093012461741cd837605c46ef41c184ee04b40dd820b01ce011408387770f3904b6083812d12b506e60dc88af08fe25aa0dcc47308e222d2096c0c70c3e024c0dc812d21361f7c44a8533131904b61bf8543025906e64b880e7131609dc179820b0eee024c022800f0c3e06e44c3848b1c721a1a0dcc093018e0dfc43b8dbb208906a60dd827709e2103440a843708960ee407c8527040629320c3c2771e5e3f820bbc30502b6050209ac277004203d414840e781ce09dc0b6898c81cf031c04981070ec6256a063c2051209024e0a488ba808b052445d809301ce003c351869f008a1d8414e815b04ee1b3c10582870192089c2e981cd0a52187c09a896f17ee031c3e587d11edd04d609a877511321f344b880c780ce2fdc23980ee808b09dc07386a3041614a4049815b01920a1c0f2869f02be031c0ba829d001e081408381490c3e061c1648177008a24e472281b9035223d20dcc47313ed06a6546892e808b233c46688bd11a2232c1bf804482ef024c0af80e703ca003c14e80c702ea056c35180c9030e0b240a4817711ce06a20bbc29d0126057c07381e5001e031c0ba815b0d4603240c382c904ee0a1c34f8087022206b436d8e450dae11cc51b40e78126056c073869b0806089a073c093001e05dc04380e6835335146378ccc830f168c70c417783061d842d1817682eb12c417b40e781ce024c0ad8277013a3adc0bd40e7818e024c0ad829d001e08140a482771f22039c7358f8d019213dc0c1869b063e175c7e48111035a42147dd82f100aa28ec11e8c26822336346d081871ab9039e0638f910ba6171c18940c78126056c01a8097010e3d6204bc237066a0b42049c00f04ee025c06380e7028207140888125096200047fb809319ad04468d78f590512000406740e784ee1a6c34f82c1050e2bb2063c607012e003c0a080c70d4600160fe800503fd024e13b800d0512139c04940c78282025c00782770582082c143832b1e2e05940a380ab83f607fc13e8e1e812f032c34d8607052d003e00780970c0e058c0ae809701ce003c13b80cb028216941eb80f901563e8c7e0824681570c940b180cb0b4a025c198815d01ce003c14e8161040a052413b831901563d9c14284b709ea06a482581b9079502ae06585a5053a3f1411082990796464414e8fc501721cac06486a30339025e007815d02c2058c13b809d012e032c05582c5057e46ba055c1c50282032c14e82770156049416884b105320b04025806f0ba61bcc54c84cc8157032c0e2814104ee09448d78e1d050e10dc35182490bae07e204bc00f02c609dc34d869f0d120b0414382d9052d01b66c68ba7031e3572007c1491176003c0dd815d02c608140a48277066201b43b3863b012e02ac0f78aff0142039c4e6817b096e0f5c29380a302ea2d9a055c16104ee003c0dd820b00da1ddc14c877d02ba058c10281490196112c04f824d232244340cb830a813f0504065876704ee039c1dc83d705163f04331409782c209dc00781bb041601b43bb82990ca60cc40ae8163013a039c05a406d820e0cc413b800f03761e74105400f82ba058417d8205020e052413b800f02da0afc18e83291176256c1cd8823112a292c1cd88211b760472007c15d02c2058c102814904ee003c179820b0eee1df414c80c7012e07042d283cb001a039c0f4806d04ae08a425b84f303b63fc48c8809f069a293413788af116a1cbc2388b3880db0524102816302c2003c04b81e904ee0bcc105877d0eee0a642d283cb1e2e07040f78659064a18448c888bb015601b41078bef17c219fc5f8406d8456044408486db00d908ae5b58bbb01ca2f7a0f4c27705e6082c3be8777053216941e581c1037346440cecb671175039e3629108812f058c0ae800f04ee0bcc105877d02c21ddc14c80c70ece052406582810b360c940f481ef15fe039c293861302ea107432c80970475039e13b82f304161ddc25b8257017222ec07380ab92d624dc5fb84730155039e23f8d0e818f0bcc0dc80cb0143008407a819c801f0c940b1832f0196169432a86151d16196c0b0820502923cac14c83cb2322003c138826b182d003e1028163065e052406585a502c23cac14c83cb2322003c8258f170caa185474581a701f2050432d815d05f6041c30f80a11c3e07e411980c7115e22d447388a508e219946ca40c784ee29341158379018e039c4f6813d0676115c15e433b89fa183a073cbc1188e039c5b9432f834e0574083859b0caa0c642c2879d0e560322195c03f1b9d0c8e13b84cc8643367c6c581791aed0c7e2e98fc902310c6e69a8d3902aa34c218acd091a1e05546804313862635446a681791ab10c4e1898d6d145a361a189c155030e35ca03dccc302aa32fa00fc07b003d) (q (ReplayFast.packedGroup 6 0x1882028c1111a8a31a465981eb03c2331c67682a705aa27a2023c049001e057c043807d05da05d40b18149115e011c0a1829d084602e444e865f11ce35742108da6808f057c0ba80471aa101260a4805100a6012445a405380a2057c043807d05da05d4022804912d50146043807d02be0bb40ba897100a6014202dc277024a12c4160810702be3f84001900d00dd014e043800f083e09fc3138025008e3552028c27702da011404088b88093021c13b81830416056c18b404781020114043813f116101162398053010e01dc022841f004a3acc1894045810e107c012800f008a03c42114045810e11cc20f8025010201146618d51008e38c41894047883e362c2118ce1188202e4081821514e101160438473083e00940eb81e50d6609a412580d513ba04fc67f40318062172400180451fd64732022c0470062172401080450d520a5a022c04700621724010809d001e01144f78dd7040e387a022c149008e00c4022801d001e09dc02481ab00a202e405989a70399014600780310b92011c0a48451059a2d9c1044049864a084a023c40300610116022816302be4412022c59f00621724010809d0bca011c0ae8044808f44142cf8157008b0624064403184ee011402880310af644140ae817a806301440228ef50006003c13b80790062171c741913101ea05ec066832500b500c603c8205029201440228003001e09dc27b84f11d26049c0ae815b028a034425b8031008e0894068879d019a1484138838f0ce6036444490310116273456f89a702860cb2023c1df0f3a03343bc828f03ce386c16183490106011c02489cb136e0cdc51240498bb611fc820861d04de27348c891cd0659011e43b887f1b761ee408e80491c0900c6007807904ee13c4068879d019a1de425b85210a3e143427b814502b605740938e93040a052402880451dea000c023803100d617d44e68ee10c3a01fc0fa8ecb006e020e48d80cf118101fe15b835d04c63424687845b184d00c61c790e903ea0adc1ae8031139a023c053406b804201d418485cb04d2094419c806b065a0b9c07f405b810e051402d840c80f30a7402880451dea000c13b807900fe171c741851102f605740ad81450592016c0f382a080ff0a74028800304ee13dc278815d02b6034425b86a90e0e0b2412882a080f30a7477a800f04ee17b40bd80f902ba056c0a2840d00b613c4749852101a212dc12f86910b0e295430e405b84ee13a428882c91e2e07346194051808a09dc0ab84f70b8e05ea022cef50006003c13b809d028e0c3c6028295060a089c27b850d0a3a147c290804502be047c206859f192a0f2c0be805b0f3a4044066877900a201e413681f50a960844742407981fa19cc7834045861e051c89b4003808a0a74001807900fe0a6404182770b920fec04e9131014901fe0018045053a01e416086910d52081413b814902be055c0918e6b046e174c1fd809d059a02c401b88a7107e01fc0cd88f080ff04a4410407984ee05d41518157024610ec7354003800605d40af80ca800701e42588177008a0a7403f800302b6025a03fc27702ba39ac2e99131061e392a001c0790b5213442588177008a049413b8165028a04ec0a384ef013e000c619804100fe05c40e9852707aa106c2c386f300b1028e09281d3038a00345d0409f896201e42688165028e0114055817680f312c40bb8045001e0a8c14c82bb055a05840af807906220efc04e805880f30a640af84b102ee01e471583d7038a05aa03cc29902ae12c40bb82771cd6174c0af8161055a0aec1518045053a0494008817107ba0eec07c8e870836161c0bf8059815606d4002c28500090116258812504ee011402c815f02ae048473582370ba601e40008135038a075474380cb05c20aca03cc05902ae08dc13b8e6b0ba6048408d812302be058402282c1024a052400783d71c5605c403c80cb1dbe0eec07c812f1d0e1e7420d80910eda0b6c2c3866d186a0dd435d809f0296028c4b58bf71c7a290a051c1b90cf6391466181090b2e2f8204fc8b5115e11c472288b680f305c42e981251e020a8c21d8767123a302a02cc04509620a6417b8059077a01e4780808383c608dc2e38147226101e625882f700b20ef414c85a904ee05dc1ea83d701f201e44178fc1099a106c00b814d226101e614c84b105ee16a402c817707aa03e41de827705a22d540b884cd0836302c3ce82c080b312c417b8299008a09dc000813503da074c0bb81c5001a002c05684cc808b12c413b804522060a6417b8001026a0f0403f81770ba63adc0ea4045858212c4092827702be055c091811b1cd601140a783b500f210ec065404582ae08dc13b8e6b0ba604840af8161058212c4007809d000204d40ea81c51c620b340658235077e105c2c38de70f3a0b6c19f8343186a09bc513400f84ee0114073812d0382003c258814f243e0a6400081351fee057c0e2400f829222ec04f8059025a07a432982770376082c06380e7008a0814083800f0d8a02d408e8dbb1042256c024c9f3035d003e063854f018a027c02c812d03d2194c0e080e7001e08140838149024e05140a380a3033e0124041419f82b6027c09681e90c9a13a412981a8814718ec3b381bb04ee028c8c882030a4e12dc4e6409f80b204b40f486530382031c0738045001e08140838149013a) (ReplayFast.packedGroup 6 0xce6618033126e379400fc01f064100ce019922c8043299459f81c316350076332892a8037006c00e80210302362200dc01b003a0b5c6b840218036007416b8b9c8037006c00e83011b1100761938daa8037006c6ce8021009e006c00e8b430b9248343e38f0d0016473411a843100d20b0474082550005008600d8d610b923c3464c920d09ba38c466c804f037600745a180910486008439980691d0e36a411186bd1aca1d3c6b3406984ee01a420b81bc8123027c048404f803600740488b43009e358404b809f855e355204bc149094e1a9c6b3404f95b609dc02782ed001a002c1ee80ad0af60f0c26682b2803b2d4c590859f0039024600d8b8f1756167c2e480911fd60f1a048c1bb0b92167c5358b43241a1f1c166827700162dc41e4823508622e74105819514ea11745d7401b80362e92047c5a916120f1c006800b15b602b4191408b8ba63cec02783dd00160bb200dc01b0115013e17287d48037054c6c4801b07be33a45bd8f3b15b608bc6588da90882313402782cb17cd006e0a98d89168a2d0c13b801b024a12c4293843105c62b3a00dcad31c6233a408a8be704ee13745a28b43037610c42938e8709ce36a465882df009e1fe43fd87d90f8604cc00d8c67189a00fc0c982cc811b0f6c1ec857b043d022e2ed82b480fb01f45ef408983ba34e2043c18300fd020e0858d0e80ff36445d481811af901ee09281bb1e3501e66618c1308ba3312035ce311d6e07e2013c1b71a350066193800f00d601fc34d8327003201d40a481431b160c9c035807f003201e4026869b0042069c6e6810d181e1df45ac802704cd0066035832700f2013466b80191e5a303c03f869b0e661d543a781490286330c0b2820518020b3c60d407980d601fc2cd80790d360c9c0a4814312fa056c12e406b864e01ec0358081801239f2035c06b019501ee193800f2419009e193814900fe166c34d810d00f2050c01082151b1e2f7c0d3876d0eee363435e8027009a2e6460791af1e5a480c66184bf026e068a013cecf03e607ac6a8831b00f6009c09f82a9034501fe193831317c6061203ecbdd02f22f9203cc69b153501ae03581010f8d01ae0358adb000212c413b8125038a149c17183c7179a002c051406b81b60f0c01283c50af63fac0a0405f83660664457405d840a015202bc04d00a707c418a405182b62842026c32d009a2e340aa8b94809b0cb40c0818f1a99011e4cb88b4808b161c80180c28067017412d402d847e038200fce410cfe19f46ce400982b6057c0438009083e011400f8033064e011c27b804d009207ac3a286e51b620ba42ca8ccb18de00b40d087f110661eec636404d8142012617480531af9011e03b807d010e007c0198047002e0024193846b02be05d402281bb013a058c10281070292019c2018f2f07ba1d7c2c1857b00920234407844507fa23c4691828f11fa02fc07687c91b760474480404988063cbc3af83dd063e262a00fc08700ee01f40ad801f1e5e0f741688192803f01dc03e8087003e011c004844104ee3f2c1398407064e10c40dd815b02c6057c1028107029208dc06b8dc50f0201245e1805f04e20362024c76105920c1c6d8813d13da372c473401f80ee01140048087013a01f40ad816302be0814083814900ce09dc0078049046e13dc182801f01ae0f241288dc5152e005c164809b015217946f2816d060e01340d789551156065c720404d829222ec41387cd036603ba024c087000201dc7e5807d02b6057c1ee80af032501160048087013a01dc03e815b04ee03ac162824300b600cc1e4857b008900ce0078009010e056c13b89a7030e13ca004c08700fa056c0b1815f05da0024193803300921d7c79784dd04ca0132023c15b008d0136174804d1a8232bc6328d731f7a339a026ca2d1af901260198009010e05240c84033810e027403b815b04ee00cc05085ef008b0f740bd4033808a00240e8832702be021c03e82ed02ea027403b815b02c608140a480510ece01e4026803300920f747cb811880670a0c13b84f702f6448c2ea87810d4a00ca026c283017209dc02b829b009a01ac13e8033038e04c203cc0870292129c004405182be021c03e82ed02ea011432f8009064e0912024c1d1010e01dc03e804900a23efc743406b894e1ac4142827d0172042402640518a3a061a024c4b9030d011e25c8187003d0116004832702be021c03e82ed02ea01dc0ad8163040a052477a80170092011c186804500a20ba40b880dd03a20c9c6d5842717da02440298d7d1d0e0ff2029ca2d1b4901461768175064e0c3402284a7113a02e4084829b1506013606c823d1775011e0248009010e05242538009064e057c043807d013a01dc0ad816302921a74352804701722fb45fb81ce809300241938087013a08140a488af141e26bc23580670702093c05f8b76808f191411681a506e205a484282c30bc22f4a022c1eb059214440b3400982be021c03e82ed02ea027403b815b02c608140838049008e011402680511dea00c400b80891aa234e462f8ca90626041402989ab141a25b409581d70012330a029ce45088630ea028cd39129e014c146404d810e011c026829d02be01f41768175008a0124007809d00ee056c0b1810700a200c4189827b059207940a840518cbe01440d689ed00a603ec4b340538606))) (q (q (ReplayFast.packedGroup 6 0x8e0e484cc802f0054008800f028201dc00680030e5a04e40748437006a005c10281490046048c85a8e1b1d3202642ea803901b1008e00a800f028201dc00680030e5a04e407482ab05fa008c35180d102be0bba011c015001e050403b800d00061cb409c80e90c96037c0af805a802b00440078141006a00840a4800d078e16a407b810900be3912007c011029200342cf80150d521a7c13e80bd040a049474e820b2122017c00740158bde00440068003005609446078c1d004608547298123002a46da011c00d002200ac607820503b2008c0a4802921220a1c03a891b1ff603cc06c819c80570034016802300531a6c03f40238022000c4be81f101ae056c0af801514210086006802300fa07ac0f081f10041008e5ef8bdd03022daa010c011000625f400681f503ee035c0ad815f002a2a1c5ee4011800602ec02b8312801f0084620400d802200bc0018149001a008c1898205005643f44be800f02b6058c01880b9078e303c2bf85a91d9242d44cc8eaf04ba00a41004031802200340078023062601ec6e6802b0292081487e843900ee0c4c1df8fcb02be09640a4800312fa08140198037047a09f401886b90392320a01bc16302b6096418981490006022401b8e9900ca1ce408b403794760a7a019c25902920bbc259829f006328ec022402b8292000c0068023062625f4008802f001e37141e482510afe15ec394815b02be058c12e82010e2a0b24014c119041a0aa40df4023802200bc01191cd001a014a011c011001e000c011815f0029008e008815b001a00440f88003142225f2010c149053d005602d8e8e802300340a080110d52020a008c00d00fd003e0068087003e1814189400d800600340a48ae8801b000c00681490b6e0f6a006c64b00063b0c9068009850a1aca001c277002a008c008800d04860a1c12a800900060944010800f007647341e481850af60a14035400f8042004400a800d0486008c13b828704aa000c128800f216100860088015001a090c0118277050e09540018251001206ec007809d00423ac454b8029001600ac0ae80310f8e02aa018c015001a090c0078023002209dc004828704aa000c0108a9704a205dc35480e0805709dc3d74029813a09dc1e48b550bca13d2010c149007647c48e683c91df60612006c011002a0034010402588e60ae2006c149004a00341078149004a003405c8bec804b008c12a83270005003609282c10962004400a8c0f004602740a48277021e003417782b302ae15ec2798e6b00960f7404585b7068a2182006c2770962049408782c1181e3a442d481d31d8200344308345068e023c149821d015d00861e1857b078a002c1ee80150022036c0128184802300540108009016e0042010c01100271aac3538d2280230044011801502920a740108009009a1f1c78685c9059a041c018865f002601b40b288e703de00da010c0090195004609284b109a6008c00a809d04ee004405286c12189004609284b109a605d40118015013a09dc014801100121d9c010852702ae110c7c6402982ea08dc0ac818a802305d40918023024a12c426987e1002a027413b8eb707ba00840658011028a018c121804b1c9a2b44743402781c603945b540238306005401180090c0a05743af82530309008e004833102ca060c00a809d00861814748802703160a1401e80aa802b041c4ad8205002a024c48282fb14d90056303800904c20504065801502ca051c011802b00520104055402b84c2050406585ad015500a613b8261020e09e41e5820b0306000a011c261001205042739109019609dc7d183b716aa03e40e6401584c200240a083d72212032c1028149053a003c13b810702ae00a400180150a3a147c29080d1096e1394030825f0232008c1db8a97008a3f7470f823d012a2852011c2610046032a014c2f51dbe0b7200ac00904c2032c01f815702820f5c884800f04ee00540dd83b701f2073400b854b02de3a240be8058802b002413080cb020e000c01f91091e2e0f2c2be8029002a1afc33b401584c2041c14e800f002a1aba014c00904c2032c083800300473c5c0558140803f020400f8183006a058c01180d71b8a1d82011c163009e020400f83bf02920b1413a8605031a036414f8258803f05240d8815b001225f4027802302be058c0dd82050b0215ec0a4801f1b82017406c8eb11a1e364413882390cad007e03b820504ba00d42bd83c90b02007c2258029096a00ac1774029802e2f0c72d8657068608c200fcc4100ee317c12e85d50b9a171c0a480671b12007c45a804704d22a8404281e51ea2246c66190b71416086c10b8219126e0de407782a7054a1f2c5858b0d0f49008e4be825d02be058c011803300b600a2019c03504a2035c6e283c9059200ca014c04f12fa0974398815f02c6008c62f8205006a0efc3f981390b0e01540148077178500a60a4897d00aa0b3c12e80b304220ccc3398c7b03ca330c014802b8e863642014c0290e66306a011c04f12fa097401a8f590896169471a805b05161cc42c380230272185472d8aee80470b3c62f804f08962f7c01180351eb206ec10281490e66036459e802b052a079466180690992306a034c25d00de364202dc4b30d820bba027c149006a00945f18ecd181e0f1c2da82d30af61bec02d82f902be058c3b081830286) (ReplayFast.packedGroup 4 0x1d7c79d8184800b058c0c1800104861d8400280351ea5001600080031cfa060c0244001800600040c18005003e058c00483131cbe1d7a004c60500010016000818300060014906807e800b00040c1800302823cec8a8400180060034000816302ba001490680cb00120f6c1ec8ec315b6002c35782ab1eb2004406040098002058c001800d020e001490680cb040a003c004801500e20f7c0fc4009a41a192c7618008802b000c0068107000208140b18161000a48340078113019605743518a97011a0f6417780119f5a1f82007c0cb12fa0064607801b001e00441428025123600545348bde802b009c50c89f3214a26ba008c0190036044c0a482850481003e0658c0f00590016000816300fe00040b181410d52058c04140018022000400183df07b60f649068e7d16f6002c2bd800503f605941e481231ca50006001897d0042003c0a080150002008c00b815b0642000c0a4897d001a008c102814100ca09740bc802900e61acc6ba8dc103ca109403c40298d462842011c14102b6019412e81791af9005e000800f0282000c4be869700a10006008800f028200d400182ff07920054007814100ee0034001872d027203a43258637002210dc01a83bf03763f2c000801703ae07948c98123052a016c2c385cd0d6e008c163815b0bd1)) (q (ReplayFast.packedGroup 3 0x1c0058a8112550016004800f0a9e00141bf8dbf123600441af809b05d624f2000c00f02e6001c0058001064e3112002c33701250006000800480231f8c049400f818a024a006c47f0125002e0008672801300044c3400782920362002c01d130d00060008003820e256a000c00101260a0c102891b066e2412000cd1f018e0dfc001809300020e640038821125636ec81f91c08007000c4be4001800a004c00040058006000412180051cfa2b6c05b4005800625f40008005064e0122002c185000a000c0008243006a303c1e385a905fe0c9c0ad815f02c6034c38a8201059208341548938800b000c0c180050662) (ReplayFast.packedGroup 0 0x8144828009001a05cc00180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25853 : (runProg 6 (evenMask 217) (s25853,get4 s25853 0) p25853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h63 h64 h76 h78 h80 h84 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4185 u14 14) u63 63) u78 78) u127 127)
  have u81 := (R (R (R (R Z4186 u14 14) u63 63) u78 78) u127 127)
  have u33 := (R (R (R (R Z4187 u14 14) u63 63) u78 78) u127 127)
  have u97 := (R (R (R (R Z4188 u14 14) u63 63) u78 78) u127 127)
  have u39 := (R (R (R (R (R Z5171 u14 14) u63 63) u78 78) u103 103) u127 127)
  have good : Claims4 f s25853 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),(R (R Z5651 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,Z7059,Z1851,Z1851⟩,(R u84 Z2670 84)⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3843,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1237,Z6080,Z1237,Z1237⟩,⟨Z2041,(R Z7331 u64 64),Z2041,Z2041⟩,Z2852⟩,⟨⟨(R u80 Z397 80),(R (R Z5070 u14 14) u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1420,(R (R (R Z6468 u24 24) u44 44) u108 108),Z1420,Z1420⟩,⟨(R u45 Z2299 45),(R (R (R Z7645 u24 24) u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2989⟩,⟨⟨(R u80 Z758 80),(R (R (R (R Z5186 u14 14) u63 63) u78 78) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1565 29),(R Z6823 u24 24),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R Z7790 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3205⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),Z5739,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1936,Z7105,Z1936,Z1936⟩,Z2743⟩,⟨⟨Z263,(R (R Z4751 u14 14) u78 78),Z263,Z263⟩,⟨(R Z1304 u81 81),Z6148,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2075,Z7364,Z2075,Z2075⟩,Z2880⟩,⟨⟨(R u76 Z500 76),(R (R Z5106 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1451 76),Z6552,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2324 109),(R (R (R Z7671 u24 24) u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3034⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5240,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u80 Z1648 80),(R Z6862 u64 64),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2552 113),(R (R Z7820 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1145,(R (R Z5867 u63 63) u127 127),Z1145,Z1145⟩,⟨Z1963,(R (R Z7145 u44 44) u108 108),Z1963,Z1963⟩,Z2771⟩,⟨⟨Z305,(R (R Z4783 u63 63) u127 127),Z305,Z305⟩,⟨Z1353,Z6284,Z1353,Z1353⟩,⟨Z2156,(R Z7538 u64 64),Z2156,Z2156⟩,(R u113 Z2921 113)⟩,⟨⟨(R u76 Z545 76),(R (R Z5128 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1485 93),(R (R Z6632 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2381 u78 78),(R (R Z7712 u44 44) u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5453 u63 63) u127 127),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1756,Z6898,Z1756,Z1756⟩,(R u49 Z2590 49),Z3355⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1193,Z5998,Z1193,Z1193⟩,⟨(R u39 Z1990 39),Z7269,(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2787⟩,⟨⟨Z354,Z4864,Z354,Z354⟩,⟨Z1381,Z6412,Z1381,Z1381⟩,⟨(R Z2210 u44 44),(R (R Z7605 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2969⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5154 u14 14) u78 78),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1502 29),Z6704,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7754,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,(R Z3104 u108 108)⟩,⟨⟨(R u84 Z1025 84),(R (R Z5571 u63 63) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7013,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2650 u20 20),Z3463⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3542,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1076 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z7063,Z1860,Z1860⟩,(R u84 Z2674 84)⟩,⟨⟨Z194,Z3857,Z194,Z194⟩,⟨Z1243,(R Z6098 u64 64),Z1243,Z1243⟩,⟨Z2045,(R (R (R Z7336 u24 24) u44 44) u108 108),Z2045,Z2045⟩,Z2867⟩,⟨⟨(R u65 Z440 65),(R (R Z5089 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1439 u12 12) u20 20),Z6500,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2312 45),(R (R (R Z7653 u24 24) u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2994⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5190 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1590 93),(R Z6838 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,(R (R Z7798 u44 44) u108 108),Z2522,Z2522⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1125,(R (R Z5751 u63 63) u127 127),Z1125,Z1125⟩,⟨Z1946,(R (R Z7117 u24 24) u64 64),Z1946,Z1946⟩,Z2749⟩,⟨⟨Z283,(R (R Z4756 u14 14) u78 78),Z283,Z283⟩,⟨Z1322,(R (R Z6208 u44 44) u108 108),Z1322,Z1322⟩,⟨(R Z2080 u103 103),(R (R Z7370 u44 44) u108 108),(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z2884⟩,⟨⟨Z525,(R (R Z5113 u14 14) u78 78),Z525,Z525⟩,⟨(R u76 Z1455 76),Z6580,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2329,(R Z7678 u24 24),Z2329,Z2329⟩,(R Z3046 u127 127)⟩,⟨⟨(R u84 Z922 84),(R (R Z5276 u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1654,(R (R (R Z6868 u44 44) u64 64) u108 108),Z1654,Z1654⟩,⟨(R u113 Z2556 113),(R (R Z7825 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,Z5938,Z1161,Z1161⟩,⟨Z1968,(R Z7151 u64 64),Z1968,Z1968⟩,Z2775⟩,⟨⟨(R u39 Z320 39),(R (R Z4825 u63 63) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1357,Z6352,Z1357,Z1357⟩,⟨Z2170,(R (R Z7550 u44 44) u108 108),Z2170,Z2170⟩,(R u113 Z2934 113)⟩,⟨⟨Z550,(R (R Z5136 u14 14) u78 78),Z550,Z550⟩,⟨(R u93 Z1489 93),(R (R Z6644 u44 44) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3083⟩,⟨⟨(R u84 Z970 84),(R (R Z5472 u63 63) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1762 u97 97),(R Z6931 u64 64),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2604 113),Z3392⟩⟩,⟨⟨⟨Z148,Z3797,Z148,Z148⟩,⟨Z1197,Z6008,Z1197,Z1197⟩,⟨(R u39 Z2002 39),(R (R Z7275 u44 44) u108 108),(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2817⟩,⟨⟨(R Z375 u16 16),Z4887,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1401,Z6428,Z1401,Z1401⟩,⟨Z2231,(R (R Z7613 u44 44) u108 108),Z2231,Z2231⟩,Z2973⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5159 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1509 29),Z6720,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2476 80),(R Z7767 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u84 Z1030 84),Z5589,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1822,(R (R Z7019 u44 44) u108 108),Z1822,Z1822⟩,(R Z2654 u20 20),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1869 u108 108),Z7086,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,Z6116,Z1254,Z1254⟩,⟨Z2049,Z7353,Z2049,Z2049⟩,Z2871⟩,⟨⟨Z455,(R (R Z5095 u14 14) u78 78),Z455,Z455⟩,⟨Z1443,Z6520,Z1443,Z1443⟩,⟨(R u109 Z2316 109),(R Z7661 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2998⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5222,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1606,(R Z6847 u64 64),Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,(R (R Z5785 u63 63) u127 127),Z1134,Z1134⟩,⟨Z1951,Z7126,Z1951,Z1951⟩,Z2758⟩,⟨⟨Z292,(R (R Z4761 u14 14) u78 78),Z292,Z292⟩,⟨Z1330,(R Z6248 u24 24),Z1330,Z1330⟩,⟨(R u109 Z2110 109),(R (R Z7378 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2888⟩,⟨⟨(R Z535 u12 12),(R (R Z5117 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z6600 u64 64),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u45 Z2335 45),(R (R Z7690 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3051 u127 127)⟩,⟨⟨Z927,Z5295,Z927,Z927⟩,⟨(R Z1736 u33 33),(R Z6877 u64 64),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2575,(R (R (R Z7831 u44 44) u64 64) u108 108),Z2575,Z2575⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1180,Z5958,Z1180,Z1180⟩,⟨Z1973,(R (R Z7156 u44 44) u108 108),Z1973,Z1973⟩,Z2779⟩,⟨⟨Z343,Z4836,Z343,Z343⟩,⟨Z1362,(R (R Z6376 u44 44) u108 108),Z1362,Z1362⟩,⟨Z2182,(R Z7570 u24 24),Z2182,Z2182⟩,Z2950⟩,⟨⟨Z557,(R (R Z5141 u14 14) u78 78),Z557,Z557⟩,⟨(R u93 Z1493 93),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R (R Z7741 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3091⟩,⟨⟨(R Z988 u81 81),Z5518,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u39 Z1782 39),(R (R (R Z6975 u24 24) u44 44) u108 108),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u113 Z2614 113),Z3401⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3813,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1228 84),(R Z6026 u64 64),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z2033 39),Z7311,(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R Z2836 u103 103)⟩,⟨⟨Z380,(R (R Z4902 u63 63) u127 127),Z380,Z380⟩,⟨Z1407,Z6444,Z1407,Z1407⟩,⟨(R Z2236 u108 108),(R (R (R Z7617 u44 44) u64 64) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2979⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R Z5164 u14 14) u63 63) u78 78) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z6743,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z7771,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u84 Z1034 84),Z5606,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1830,Z7031,Z1830,Z1830⟩,Z2662,Z3495⟩⟩⟩,⟨⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨Z1113,(R (R Z5724 u63 63) u127 127),Z1113,Z1113⟩,⟨(R u109 Z1906 109),Z7097,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z244,Z3877,Z244,Z244⟩,⟨(R u93 Z1287 93),Z6128,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2069,Z7357,Z2069,Z2069⟩,Z2876⟩,⟨⟨(R u76 Z488 76),(R (R Z5100 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z6540,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2320 109),(R (R Z7666 u24 24) u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3023⟩,⟨⟨Z900,Z5232,Z900,Z900⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6856 u44 44) u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R Z7816 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,Z5844,Z1140,Z1140⟩,⟨Z1957,(R (R Z7138 u44 44) u108 108),Z1957,Z1957⟩,Z2764⟩,⟨⟨(R Z297 u78 78),(R (R Z4766 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1343,Z6264,Z1343,Z1343⟩,⟨(R u109 Z2122 109),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2892⟩,⟨⟨(R u76 Z541 76),(R (R Z5124 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1475 29),Z6614,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2358 109),(R (R Z7705 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3061⟩,⟨⟨Z953,Z5310,Z953,Z953⟩,⟨Z1751,Z6890,Z1751,Z1751⟩,(R u49 Z2579 49),Z3339⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1186,Z5980,Z1186,Z1186⟩,⟨(R u39 Z1983 39),(R (R Z7241 u44 44) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2783⟩,⟨⟨(R Z350 u103 103),Z4852,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1370,Z6392,Z1370,Z1370⟩,⟨(R Z2186 u108 108),Z7592,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2961⟩,⟨⟨(R u76 Z593 76),(R (R Z5146 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1497 93),Z6676,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7748 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3100⟩,⟨⟨(R u84 Z1019 84),(R (R Z5550 u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6986,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2626,Z3427⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3827,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u84 Z1232 84),Z6040,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u39 Z2037 39),(R Z7320 u24 24),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z2840⟩,⟨⟨(R u80 Z388 80),(R (R Z5064 u14 14) u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1411,(R Z6452 u24 24),Z1411,Z1411⟩,⟨(R Z2240 u108 108),(R Z7638 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z2985⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z5177 u14 14) u63 63) u78 78) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,(R Z6805 u64 64),Z1553,Z1553⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7779 u44 44) u108 108),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3197⟩,⟨⟨(R u84 Z1038 84),Z5633,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1845,Z7054,Z1845,Z1845⟩,Z2666,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1051 29),Z5659,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1854,Z7060,Z1854,Z1854⟩,Z2671⟩,⟨⟨(R u76 Z185 76),Z3847,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u84 Z1238 84),Z6084,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2042,(R Z7333 u24 24),Z2042,Z2042⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z402,(R (R Z5071 u14 14) u78 78),Z402,Z402⟩,⟨Z1426,(R Z6472 u24 24),Z1426,Z1426⟩,⟨(R u45 Z2300 45),(R Z7648 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2990⟩,⟨⟨(R u80 Z759 80),(R (R Z5187 u14 14) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1567 29),(R Z6825 u24 24),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R Z7793 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1121 u24 24),Z5741,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1937,(R Z7109 u24 24),Z1937,Z1937⟩,Z2746⟩,⟨⟨(R Z272 u14 14),(R (R Z4753 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1307,Z6164,Z1307,Z1307⟩,⟨Z2076,Z7365,Z2076,Z2076⟩,Z2881⟩,⟨⟨(R u76 Z501 76),(R (R Z5108 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1452,Z6564,Z1452,Z1452⟩,⟨(R u109 Z2325 109),(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3035⟩,⟨⟨(R Z908 u17 17),Z5244,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1650,(R (R Z6863 u44 44) u108 108),Z1650,Z1650⟩,⟨(R u113 Z2553 113),(R (R Z7821 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3315 u127 127)⟩⟩,⟨⟨⟨Z88,Z3684,Z88,Z88⟩,⟨Z1146,(R (R Z5870 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1965,Z7147,Z1965,Z1965⟩,Z2772⟩,⟨⟨Z308,Z4804,Z308,Z308⟩,⟨Z1354,Z6288,Z1354,Z1354⟩,⟨(R Z2157 u44 44),(R (R Z7539 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u76 Z546 76),(R (R Z5129 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1486 93),(R (R Z6634 u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R (R Z7714 u44 44) u108 108),Z2382,Z2382⟩,Z3079⟩,⟨⟨(R u84 Z967 84),Z5458,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1759 u97 97),Z6907,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2591 49),Z3357⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1194,Z6000,Z1194,Z1194⟩,⟨(R u39 Z1996 39),(R Z7271 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2791⟩,⟨⟨Z357,Z4872,Z357,Z357⟩,⟨Z1382,Z6416,Z1382,Z1382⟩,⟨(R Z2212 u44 44),Z7607,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2970⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5155 u14 14) u78 78),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1504 29),(R Z6706 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7758 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3105⟩,⟨⟨(R u84 Z1026 84),(R (R Z5580 u63 63) u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1818,(R Z7015 u64 64),Z1818,Z1818⟩,(R Z2651 u20 20),Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1865 u108 108),Z7064,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2675⟩,⟨⟨(R u1 Z200 1),Z3860,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1245 84),(R Z6100 u64 64),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2046,(R (R Z7342 u24 24) u64 64),Z2046,Z2046⟩,Z2868⟩,⟨⟨(R u65 Z441 65),(R (R Z5090 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,Z6501,Z1440,Z1440⟩,⟨(R u109 Z2313 109),(R Z7656 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2995⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R (R Z5191 u14 14) u63 63) u78 78) u127 127),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1591 93),Z6840,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),(R (R Z7799 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,(R (R Z5752 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1947,Z7119,Z1947,Z1947⟩,Z2750⟩,⟨⟨Z285,(R (R Z4757 u14 14) u78 78),Z285,Z285⟩,⟨Z1323,Z6224,Z1323,Z1323⟩,⟨(R Z2081 u103 103),Z7371,(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z2885⟩,⟨⟨Z529,(R (R (R (R Z5114 u14 14) u63 63) u78 78) u127 127),Z529,Z529⟩,⟨(R u84 (R u76 Z1456 76) 84),Z6584,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u45 Z2330 45),(R (R Z7681 u24 24) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3047 u127 127)⟩,⟨⟨(R u84 Z923 84),Z5282,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1712,Z6869,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z5942,Z1167,Z1167⟩,⟨Z1969,(R (R Z7152 u44 44) u108 108),Z1969,Z1969⟩,Z2776⟩,⟨⟨Z329,Z4827,Z329,Z329⟩,⟨Z1358,(R Z6356 u24 24),Z1358,Z1358⟩,⟨Z2171,(R (R (R Z7551 u44 44) u64 64) u108 108),Z2171,Z2171⟩,(R u113 Z2939 113)⟩,⟨⟨Z551,(R (R (R (R Z5137 u14 14) u63 63) u78 78) u127 127),Z551,Z551⟩,⟨(R u93 Z1490 93),(R (R Z6646 u44 44) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7733,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3085⟩,⟨⟨(R u84 Z971 84),(R (R Z5505 u63 63) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1763 u97 97),(R Z6958 u64 64),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2605 113),Z3393⟩⟩,⟨⟨⟨Z154,Z3799,Z154,Z154⟩,⟨Z1198,Z6012,Z1198,Z1198⟩,⟨Z2030,(R (R Z7276 u44 44) u108 108),Z2030,Z2030⟩,Z2820⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4898,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1403,Z6432,Z1403,Z1403⟩,⟨Z2232,(R (R Z7614 u44 44) u108 108),Z2232,Z2232⟩,Z2975⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5161 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1527 93),(R (R Z6724 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2477 80),(R Z7768 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u84 Z1031 84),Z5591,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1824,(R (R Z7020 u44 44) u108 108),Z1824,Z1824⟩,Z2659,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1091 u81 81),(R (R Z5704 u63 63) u127 127),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1870 u108 108),(R (R Z7088 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z232 65),Z3873,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),Z6118,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2050,Z7354,Z2050,Z2050⟩,Z2872⟩,⟨⟨Z459,(R (R Z5096 u14 14) u78 78),Z459,Z459⟩,⟨(R u84 Z1444 84),Z6524,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2317 109),(R Z7662 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2999⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5224,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6848,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2529 49),Z7809,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1136,(R (R Z5787 u63 63) u127 127),Z1136,Z1136⟩,⟨Z1953,Z7128,Z1953,Z1953⟩,Z2760⟩,⟨⟨(R Z294 u78 78),(R (R Z4763 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1332,Z6252,Z1332,Z1332⟩,⟨(R u109 Z2115 109),(R (R Z7380 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2889⟩,⟨⟨(R Z536 u12 12),(R (R Z5118 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z6602 u44 44) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),(R Z7696 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3052⟩,⟨⟨Z928,Z5296,Z928,Z928⟩,⟨(R Z1737 u33 33),(R Z6880 u64 64),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2576 49),(R (R (R Z7832 u44 44) u64 64) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,Z5960,Z1181,Z1181⟩,⟨Z1974,(R (R (R Z7157 u44 44) u64 64) u108 108),Z1974,Z1974⟩,Z2780⟩,⟨⟨Z347,Z4842,Z347,Z347⟩,⟨Z1365,Z6380,Z1365,Z1365⟩,⟨(R Z2183 u108 108),(R (R (R Z7571 u24 24) u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2952⟩,⟨⟨Z558,(R (R Z5142 u14 14) u78 78),Z558,Z558⟩,⟨(R u93 Z1494 93),Z6656,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z7742,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3093⟩,⟨⟨(R u84 Z1016 84),Z5529,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1789 u33 33),(R (R Z6981 u24 24) u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2615 113),Z3417⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3818,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1229,(R Z6028 u64 64),Z1229,Z1229⟩,⟨(R u39 Z2034 39),(R (R Z7313 u44 44) u108 108),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨(R u80 Z381 80),(R (R Z5058 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1408,(R Z6446 u64 64),Z1408,Z1408⟩,⟨(R Z2237 u108 108),(R Z7635 u24 24),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z2982⟩,⟨⟨Z724,(R (R Z5174 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1533 93),Z6745,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),(R (R Z7776 u44 44) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u84 Z1035 84),Z5613,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1831,(R Z7035 u64 64),Z1831,Z1831⟩,(R u84 Z2663 84),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3591,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z5735,Z1114,Z1114⟩,⟨(R u109 Z1917 109),Z7098,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2726 113)⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R u93 Z1292 93),Z6136,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2070,Z7358,Z2070,Z2070⟩,Z2877⟩,⟨⟨(R u76 Z489 76),(R (R (R (R Z5101 u14 14) u63 63) u78 78) u127 127),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u84 Z1448 84),(R (R Z6542 u44 44) u108 108),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2321 109),(R (R (R Z7667 u24 24) u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3028⟩,⟨⟨Z901,Z5233,Z901,Z901⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6857,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2549 113),(R Z7817 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1142,Z5845,Z1142,Z1142⟩,⟨Z1960,Z7139,Z1960,Z1960⟩,Z2768⟩,⟨⟨(R Z298 u78 78),(R (R (R (R Z4767 u14 14) u63 63) u78 78) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1350,(R (R Z6268 u44 44) u108 108),Z1350,Z1350⟩,⟨(R u109 Z2128 109),(R (R Z7511 u24 24) u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2893⟩,⟨⟨(R u76 Z542 76),(R (R Z5125 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1476 29),Z6616,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2360 109),Z7707,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3067⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z5432,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1752,(R (R Z6894 u44 44) u108 108),Z1752,Z1752⟩,(R u49 Z2587 49),Z3341⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1187,(R Z5984 u24 24),Z1187,Z1187⟩,⟨(R u39 Z1984 39),(R (R Z7250 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2784⟩,⟨⟨(R Z351 u103 103),(R (R Z4858 u63 63) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1375,Z6396,Z1375,Z1375⟩,⟨(R Z2188 u108 108),Z7597,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2962⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R (R (R Z5147 u14 14) u63 63) u78 78) u127 127),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1498 93),Z6680,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7749 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u84 Z1020 84),(R (R Z5558 u63 63) u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6994 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2628,Z3428⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3829,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1233 84),Z6048,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u39 Z2038 39),Z7323,(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2841⟩,⟨⟨Z389,(R (R Z5066 u14 14) u78 78),Z389,Z389⟩,⟨Z1413,(R Z6460 u24 24),Z1413,Z1413⟩,⟨Z2241,(R Z7639 u24 24),Z2241,Z2241⟩,Z2986⟩,⟨⟨(R Z748 u16 16),(R (R Z5179 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),Z6809,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R (R Z7780 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3198⟩,⟨⟨(R u84 Z1039 84),Z5644,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1847,Z7055,Z1847,Z1847⟩,(R u84 Z2667 84),Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3534,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u29 Z1057 29),Z5660,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1856,(R (R Z7061 u44 44) u108 108),Z1856,Z1856⟩,(R u84 Z2672 84)⟩,⟨⟨(R u84 Z186 84),Z3849,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1240 84),Z6092,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2043,(R Z7334 u24 24),Z2043,Z2043⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5072 u14 14) u63 63) u78 78) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z6480 u24 24),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2301 45),(R (R Z7651 u24 24) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2991⟩,⟨⟨Z776,(R (R Z5188 u14 14) u78 78),Z776,Z776⟩,⟨(R u93 Z1580 93),(R (R Z6828 u24 24) u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R Z7795 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1122,(R (R Z5749 u63 63) u127 127),Z1122,Z1122⟩,⟨Z1940,(R Z7110 u24 24),Z1940,Z1940⟩,Z2747⟩,⟨⟨Z276,(R (R Z4754 u14 14) u78 78),Z276,Z276⟩,⟨Z1315,Z6180,Z1315,Z1315⟩,⟨(R Z2078 u103 103),Z7366,(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z2882⟩,⟨⟨(R Z510 u78 78),(R (R Z5111 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R Z6568 u64 64),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2326 109),(R Z7673 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3041⟩,⟨⟨(R u84 Z920 84),Z5245,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u80 Z1651 80),(R (R Z6864 u44 44) u108 108),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2554 113),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1147,(R (R Z5871 u63 63) u127 127),Z1147,Z1147⟩,⟨Z1966,Z7148,Z1966,Z1966⟩,Z2773⟩,⟨⟨(R u39 Z309 39),Z4810,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1355,(R Z6290 u64 64),Z1355,Z1355⟩,⟨(R Z2158 u44 44),(R (R Z7548 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u76 Z547 76),(R (R Z5131 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1487 93),(R (R Z6636 u44 44) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R (R Z7715 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3080⟩,⟨⟨(R u84 Z968 84),Z5461,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1760 u97 97),Z6909,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2602 113),Z3359⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1195,(R (R Z6002 u44 44) u108 108),Z1195,Z1195⟩,⟨(R u39 Z1999 39),(R (R Z7272 u44 44) u108 108),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u39 Z2797 39)⟩,⟨⟨Z360,(R (R Z4875 u63 63) u127 127),Z360,Z360⟩,⟨Z1383,Z6420,Z1383,Z1383⟩,⟨Z2229,(R Z7611 u64 64),Z2229,Z2229⟩,Z2971⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R (R Z5156 u14 14) u63 63) u78 78) u127 127),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1505 29),(R Z6712 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2470 80),Z7760,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u84 Z1027 84),(R (R Z5585 u63 63) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1819,(R (R Z7016 u44 44) u108 108),Z1819,Z1819⟩,(R Z2652 u20 20),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),Z5677,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1866 u108 108),Z7066,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1246 84),Z6104,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2047,Z7344,Z2047,Z2047⟩,Z2869⟩,⟨⟨(R u65 Z447 65),(R (R Z5092 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1441 84),Z6503,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2314 109),(R (R Z7659 u24 24) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2996⟩,⟨⟨(R u80 Z813 80),(R (R (R (R Z5192 u14 14) u63 63) u78 78) u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1593 93),(R (R Z6841 u44 44) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),(R (R Z7800 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,Z5757,Z1128,Z1128⟩,⟨Z1948,Z7120,Z1948,Z1948⟩,Z2754⟩,⟨⟨Z286,(R (R Z4758 u14 14) u78 78),Z286,Z286⟩,⟨Z1327,Z6228,Z1327,Z1327⟩,⟨Z2082,(R Z7376 u64 64),Z2082,Z2082⟩,Z2886⟩,⟨⟨Z530,(R (R Z5115 u14 14) u78 78),Z530,Z530⟩,⟨(R u84 Z1457 84),Z6588,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2331 45),(R (R Z7684 u24 24) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3048 u127 127)⟩,⟨⟨(R u84 Z924 84),Z5283,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1723,(R Z6873 u64 64),Z1723,Z1723⟩,⟨(R u113 Z2558 113),(R (R (R Z7829 u44 44) u64 64) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1169 u24 24),Z5954,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1971,(R (R Z7153 u44 44) u108 108),Z1971,Z1971⟩,Z2777⟩,⟨⟨Z332,Z4831,Z332,Z332⟩,⟨Z1359,Z6360,Z1359,Z1359⟩,⟨Z2179,(R Z7565 u64 64),Z2179,Z2179⟩,Z2942⟩,⟨⟨Z554,(R (R Z5138 u14 14) u78 78),Z554,Z554⟩,⟨(R u93 Z1491 93),(R (R Z6648 u44 44) u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R (R Z7734 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3087⟩,⟨⟨Z979,(R (R Z5508 u63 63) u127 127),Z979,Z979⟩,⟨Z1765,(R Z6970 u64 64),Z1765,Z1765⟩,(R u113 Z2612 113),Z3395⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3800,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1199,Z6016,Z1199,Z1199⟩,⟨(R u39 Z2031 39),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4900 u63 63) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1404,Z6436,Z1404,Z1404⟩,⟨Z2233,(R (R Z7615 u44 44) u108 108),Z2233,Z2233⟩,Z2976⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5162 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),(R Z6736 u24 24),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2481 80),(R (R Z7769 u44 44) u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3158⟩,⟨⟨(R u84 Z1032 84),Z5601,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1825,(R (R (R Z7021 u44 44) u64 64) u108 108),Z1825,Z1825⟩,Z2660,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R (R Z5706 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7095 u24 24),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z6120,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,(R (R Z7355 u44 44) u108 108),Z2067,Z2067⟩,Z2874⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z5098 u14 14) u78 78),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u76 Z1445 76),Z6528,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2318 109),(R Z7663 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3003⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5225,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6849 u44 44) u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2530 49),Z7812,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,(R (R Z5788 u63 63) u127 127),Z1138,Z1138⟩,⟨Z1954,(R (R Z7130 u44 44) u108 108),Z1954,Z1954⟩,Z2762⟩,⟨⟨(R Z295 u78 78),(R (R Z4764 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1341,Z6256,Z1341,Z1341⟩,⟨(R u109 Z2116 109),(R (R Z7381 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2890⟩,⟨⟨(R Z537 u12 12),(R (R Z5120 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1470 29),(R (R Z6604 u44 44) u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2356 109),(R (R Z7698 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3054⟩,⟨⟨(R Z934 u81 81),(R (R Z5297 u63 63) u127 127),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1749,(R Z6882 u64 64),Z1749,Z1749⟩,⟨(R u49 Z2577 49),(R Z7851 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1182,Z5968,Z1182,Z1182⟩,⟨Z1975,(R Z7169 u64 64),Z1975,Z1975⟩,Z2781⟩,⟨⟨(R Z348 u103 103),Z4846,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1368,Z6384,Z1368,Z1368⟩,⟨(R Z2184 u108 108),(R (R Z7577 u24 24) u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2958⟩,⟨⟨Z564,(R (R Z5144 u14 14) u78 78),Z564,Z564⟩,⟨(R u93 Z1495 93),Z6660,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),Z7743,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3096⟩,⟨⟨(R u84 Z1017 84),(R (R Z5531 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1799,Z6984,Z1799,Z1799⟩,(R u113 Z2616 113),Z3418⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3823,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1230,Z6030,Z1230,Z1230⟩,⟨(R u39 Z2035 39),Z7315,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨Z382,(R (R Z5060 u14 14) u78 78),Z382,Z382⟩,⟨Z1409,(R Z6448 u64 64),Z1409,Z1409⟩,⟨(R Z2238 u108 108),(R (R (R Z7636 u24 24) u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z2983⟩,⟨⟨(R Z745 u16 16),(R (R Z5175 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1535 93),Z6766,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2492 49),(R (R Z7777 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3183⟩,⟨⟨(R u84 Z1036 84),Z5622,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1834,Z7045,Z1834,Z1834⟩,(R u84 Z2664 84),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1117 u24 24),Z5736,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z1920 u97 97) u103 103),Z7099,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2731⟩,⟨⟨Z250,Z3879,Z250,Z250⟩,⟨(R u93 Z1293 93),Z6138,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2072,Z7362,Z2072,Z2072⟩,Z2878⟩,⟨⟨Z495,(R (R Z5103 u14 14) u78 78),Z495,Z495⟩,⟨(R u76 Z1449 76),(R (R Z6544 u44 44) u108 108),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2322 109),(R (R (R Z7668 u24 24) u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3029⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5234 u63 63) u127 127),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6858,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7818 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1143,(R (R Z5865 u63 63) u127 127),Z1143,Z1143⟩,⟨Z1961,Z7140,Z1961,Z1961⟩,Z2769⟩,⟨⟨(R Z299 u78 78),Z4771,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1351,Z6272,Z1351,Z1351⟩,⟨(R Z2133 u97 97),(R Z7530 u64 64),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u76 Z543 76),(R (R (R (R Z5126 u14 14) u63 63) u78 78) u127 127),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1483 29),(R Z6628 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2361 109),Z7709,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z5441,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1753,Z6895,Z1753,Z1753⟩,(R u49 Z2588 49),Z3351⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1191,Z5992,Z1191,Z1191⟩,⟨(R u39 Z1987 39),(R (R Z7258 u44 44) u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2785⟩,⟨⟨(R Z352 u103 103),Z4859,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1378,(R Z6398 u64 64),Z1378,Z1378⟩,⟨Z2189,(R (R Z7598 u44 44) u108 108),Z2189,Z2189⟩,Z2965⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5148 u14 14) u78 78),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1499 93),Z6692,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7751 u44 44) u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u84 Z1021 84),Z5568,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7002 u44 44) u108 108),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2639,Z3460⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3830,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1234 84),Z6070,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u39 Z2039 39),Z7324,(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z2843⟩,⟨⟨(R u80 Z393 80),(R (R Z5067 u14 14) u78 78),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1414,(R Z6464 u24 24),Z1414,Z1414⟩,⟨(R u45 Z2297 45),(R Z7640 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2987⟩,⟨⟨(R u80 Z755 80),(R (R (R (R Z5182 u14 14) u63 63) u78 78) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1555 29),(R Z6821 u24 24),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3199⟩,⟨⟨(R u84 Z1040 84),Z5645,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1848,Z7057,Z1848,Z1848⟩,Z2668,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1070 93),Z5661,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,Z7062,Z1857,Z1857⟩,(R u84 Z2673 84)⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3854,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1242,Z6096,Z1242,Z1242⟩,⟨Z2044,(R Z7335 u24 24),Z2044,Z2044⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z429,(R (R Z5088 u14 14) u78 78),Z429,Z429⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z6490 u24 24) u64 64),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2303 45),(R Z7652 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2993⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R (R (R Z5189 u14 14) u63 63) u78 78) u127 127),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1581 93),Z6831,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7797 u44 44) u108 108),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1124,Z5750,Z1124,Z1124⟩,⟨Z1943,(R (R (R Z7111 u24 24) u44 44) u108 108),Z1943,Z1943⟩,Z2748⟩,⟨⟨Z277,(R (R Z4755 u14 14) u78 78),Z277,Z277⟩,⟨Z1321,Z6192,Z1321,Z1321⟩,⟨(R Z2079 u103 103),Z7368,(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z2883⟩,⟨⟨Z512,(R (R Z5112 u14 14) u78 78),Z512,Z512⟩,⟨(R u84 Z1454 84),(R (R Z6576 u44 44) u108 108),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2328 109),(R Z7674 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3045⟩,⟨⟨(R u84 Z921 84),(R (R Z5257 u63 63) u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u80 Z1652 80),(R (R Z6866 u44 44) u108 108),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2555 113),(R (R Z7824 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,Z5874,Z1148,Z1148⟩,⟨Z1967,Z7149,Z1967,Z1967⟩,Z2774⟩,⟨⟨(R u39 Z310 39),Z4823,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1356,(R Z6292 u64 64),Z1356,Z1356⟩,⟨(R Z2159 u44 44),(R (R Z7549 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u76 Z548 76),(R (R Z5134 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1488 93),(R (R Z6640 u44 44) u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7716 u44 44) u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3082⟩,⟨⟨(R u84 Z969 84),(R (R Z5463 u63 63) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1761 u97 97),(R (R Z6925 u44 44) u108 108),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2603 113),Z3375⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z1196,(R (R Z6004 u44 44) u108 108),Z1196,Z1196⟩,⟨(R u39 Z2001 39),(R (R Z7273 u44 44) u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R Z2809 u63 63)⟩,⟨⟨Z366,Z4886,Z366,Z366⟩,⟨Z1400,(R (R Z6424 u44 44) u108 108),Z1400,Z1400⟩,⟨Z2230,(R (R Z7612 u44 44) u108 108),Z2230,Z2230⟩,Z2972⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5158 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),(R Z6719 u24 24),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2471 80),(R Z7762 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u84 Z1028 84),Z5588,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1821,(R (R Z7017 u44 44) u108 108),Z1821,Z1821⟩,(R Z2653 u20 20),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1868 u108 108),(R Z7067 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u49 Z2694 49)⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1251,Z6108,Z1251,Z1251⟩,⟨Z2048,(R (R Z7346 u44 44) u108 108),Z2048,Z2048⟩,Z2870⟩,⟨⟨(R u65 Z452 65),(R (R Z5093 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1442 76),(R (R Z6508 u44 44) u108 108),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2315 109),(R (R (R Z7660 u24 24) u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2997⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5213,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1604 u127 127),Z6843,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2525 49),(R (R Z7801 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,Z5784,Z1133,Z1133⟩,⟨Z1950,(R (R Z7121 u44 44) u108 108),Z1950,Z1950⟩,Z2757⟩,⟨⟨Z289,(R (R Z4759 u14 14) u78 78),Z289,Z289⟩,⟨Z1329,Z6244,Z1329,Z1329⟩,⟨(R u45 Z2084 45),(R (R Z7377 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2887⟩,⟨⟨Z531,(R (R Z5116 u14 14) u78 78),Z531,Z531⟩,⟨(R u76 Z1458 76),Z6596,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 Z2332 45),(R (R Z7686 u24 24) u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3050 u127 127)⟩,⟨⟨Z926,(R (R Z5284 u63 63) u127 127),Z926,Z926⟩,⟨(R Z1735 u33 33),Z6874,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2574,(R (R Z7830 u44 44) u108 108),Z2574,Z2574⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),Z5956,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1972,(R (R Z7155 u44 44) u108 108),Z1972,Z1972⟩,Z2778⟩,⟨⟨Z340,Z4835,Z340,Z340⟩,⟨Z1360,Z6368,Z1360,Z1360⟩,⟨Z2180,(R Z7569 u24 24),Z2180,Z2180⟩,Z2946⟩,⟨⟨Z555,(R (R Z5139 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1492 93),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7740 u64 64),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3089⟩,⟨⟨Z980,Z5511,Z980,Z980⟩,⟨(R u39 Z1770 39),(R Z6974 u24 24),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2613 113),Z3399⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3811,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1200,Z6024,Z1200,Z1200⟩,⟨(R u39 Z2032 39),(R Z7291 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R Z2835 u127 127)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4901,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1406,Z6440,Z1406,Z1406⟩,⟨Z2235,(R (R Z7616 u44 44) u108 108),Z2235,Z2235⟩,Z2978⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5163 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z6737,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2482 u108 108),Z7770,(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z1033 84),Z5605,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1828,Z7024,Z1828,Z1828⟩,(R u84 Z2661 84),Z3493⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3586,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1102,(R (R Z5716 u63 63) u127 127),Z1102,Z1102⟩,⟨(R u109 Z1905 109),Z7096,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1286 93),(R Z6122 u24 24),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2068,Z7356,Z2068,Z2068⟩,Z2875⟩,⟨⟨(R Z483 u12 12),(R (R Z5099 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1446,(R Z6532 u64 64),Z1446,Z1446⟩,⟨(R u109 Z2319 109),(R Z7664 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3009⟩,⟨⟨Z883,Z5231,Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6855 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R Z7814 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,Z5800,Z1139,Z1139⟩,⟨Z1956,Z7137,Z1956,Z1956⟩,Z2763⟩,⟨⟨Z296,(R (R Z4765 u14 14) u78 78),Z296,Z296⟩,⟨Z1342,Z6260,Z1342,Z1342⟩,⟨(R u109 Z2121 109),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2891⟩,⟨⟨(R u76 Z539 76),(R (R Z5123 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1474 29),Z6608,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),(R Z7704 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3056⟩,⟨⟨Z936,(R (R Z5309 u63 63) u127 127),Z936,Z936⟩,⟨Z1750,(R Z6889 u24 24),Z1750,Z1750⟩,(R u49 Z2578 49),Z3335⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1184,Z5976,Z1184,Z1184⟩,⟨Z1976,Z7240,Z1976,Z1976⟩,Z2782⟩,⟨⟨(R Z349 u103 103),(R (R Z4848 u63 63) u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1369,Z6388,Z1369,Z1369⟩,⟨(R Z2185 u108 108),(R (R Z7590 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2959⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5145 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1496 93),Z6668,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,(R Z7747 u64 64),Z2435,Z2435⟩,(R Z3099 u108 108)⟩,⟨⟨(R u84 Z1018 84),Z5532,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1800,(R (R Z6985 u44 44) u108 108),Z1800,Z1800⟩,(R u113 Z2617 113),Z3424⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3826,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1231,Z6036,Z1231,Z1231⟩,⟨(R u39 Z2036 39),Z7316,(R u39 Z2036 39),(R u39 Z2036 39)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u80 Z387 80),(R (R Z5063 u14 14) u78 78),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1410,(R Z6451 u24 24),Z1410,Z1410⟩,⟨(R Z2239 u108 108),(R Z7637 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z2984⟩,⟨⟨(R Z746 u16 16),(R (R Z5176 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1552 u78 78),Z6770,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2496 49),(R (R Z7778 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3195⟩,⟨⟨(R u84 Z1037 84),Z5623,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1837,(R (R Z7046 u44 44) u108 108),Z1837,Z1837⟩,Z2665,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1118 u24 24),(R (R Z5737 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1924,(R (R Z7100 u44 44) u108 108),Z1924,Z1924⟩,Z2734⟩,⟨⟨Z259,Z3881,Z259,Z259⟩,⟨(R u93 Z1299 93),Z6140,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2073,(R (R Z7363 u44 44) u108 108),Z2073,Z2073⟩,Z2879⟩,⟨⟨(R u76 Z499 76),(R (R Z5105 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u84 Z1450 84),Z6548,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2323 109),(R (R (R Z7669 u24 24) u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3033⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5238,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u80 Z1642 80),Z6859,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2551 113),(R (R Z7819 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1144,Z5866,Z1144,Z1144⟩,⟨Z1962,Z7143,Z1962,Z1962⟩,Z2770⟩,⟨⟨Z300,Z4781,Z300,Z300⟩,⟨Z1352,Z6280,Z1352,Z1352⟩,⟨Z2136,(R (R Z7532 u44 44) u108 108),Z2136,Z2136⟩,(R u49 Z2901 49)⟩,⟨⟨(R u76 Z544 76),(R (R Z5127 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1484 93),(R (R Z6630 u44 44) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),(R Z7711 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5443,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1755,Z6897,Z1755,Z1755⟩,(R u49 Z2589 49),Z3352⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1192,Z5996,Z1192,Z1192⟩,⟨(R u39 Z1989 39),(R (R Z7265 u44 44) u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2786⟩,⟨⟨Z353,Z4861,Z353,Z353⟩,⟨Z1380,(R Z6404 u24 24),Z1380,Z1380⟩,⟨Z2209,(R Z7604 u64 64),Z2209,Z2209⟩,Z2968⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5153 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1501 29),Z6696,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7753 u44 44) u64 64) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u84 Z1022 84),Z5569,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1815 u97 97),(R (R Z7009 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2645,Z3462⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3832,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1236,(R (R Z6076 u44 44) u108 108),Z1236,Z1236⟩,⟨(R u39 Z2040 39),(R (R Z7325 u44 44) u108 108),(R u39 Z2040 39),(R u39 Z2040 39)⟩,Z2846⟩,⟨⟨(R u80 Z394 80),(R (R Z5069 u14 14) u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1417,(R (R (R Z6466 u24 24) u44 44) u108 108),Z1417,Z1417⟩,⟨(R u45 Z2298 45),(R Z7644 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2988⟩,⟨⟨(R u80 Z757 80),(R (R Z5183 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z6822 u24 24) u44 44) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R Z7786 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3202⟩,⟨⟨(R u84 Z1041 84),Z5650,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1850,Z7058,Z1850,Z1850⟩,(R u84 Z2669 84),Z3527⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25853 ok25853)
