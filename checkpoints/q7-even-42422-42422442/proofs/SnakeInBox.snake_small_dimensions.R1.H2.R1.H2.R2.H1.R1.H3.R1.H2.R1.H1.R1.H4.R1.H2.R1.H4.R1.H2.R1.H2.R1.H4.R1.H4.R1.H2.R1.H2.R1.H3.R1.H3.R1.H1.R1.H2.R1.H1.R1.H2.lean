import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s38872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056427) (lf 138001863278660) (lf 57349)) (node (lf 819750800901554310) (lf 16912769148) (lf 8560262105793049591822) (lf 819750800901554310)) (node (lf 12953575599) (lf 10603839518) (lf 12953575599) (lf 12953575599)) (node (lf 6510321749) (lf 9298077857433082495048) (lf 6510321749) (lf 6510321749))) (node (node (lf 1122313) (lf 3277077) (lf 6789032397843495747592) (lf 1122313)) (node (lf 8707709976289488437388) (lf 1080971124496269356) (lf 9002758795676143108132) (lf 8707709976289488437388)) (node (lf 44535120453641) (lf 131954818023496) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990851) (lf 1130511267736879112) (lf 1990851) (lf 1990851))) (node (node (lf 783713206178758790) (lf 3440973) (lf 9002839845076273135624) (lf 783713206178758790)) (node (lf 1482805) (lf 1008918473160097859) (lf 828753598283710502) (lf 1482805)) (node (lf 100948774286038799349235726) (lf 9371729702649489375262) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623630630956) (lf 137998239645710) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 963870385950048390) (lf 548880) (lf 7969822179145682452492) (lf 963870385950048390)) (node (lf 4362543157) (lf 1134993975837704208) (lf 8560262128882793775160) (lf 4362543157)) (node (lf 65426915254295) (lf 8855301942174068244526) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 1130538757407031332) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1335435) (lf 140204511576254) (lf 1044943973456347206) (lf 1335435)) (node (lf 3288637449) (lf 918841536836894748) (lf 7305739396888977145876) (lf 3288637449)) (node (lf 12953559217) (lf 131952938975276) (lf 12953559217) (lf 12953559217)) (node (lf 14832803997) (lf 8265096220299510841420) (lf 14832803997) (lf 14832803997))) (node (node (lf 2885804043) (lf 3162407) (lf 6493920521460625080328) (lf 2885804043)) (node (lf 96218744414351) (lf 1135002771931029550) (lf 8560118002699601379364) (lf 96218744414351)) (node (lf 128106595147973) (lf 117661971955796) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 1130538755527983112) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035244958226898321416) (lf 3359063) (lf 1044909887320621064) (lf 10035244958226898321416)) (node (lf 134702322573477) (lf 131948912164931) (lf 7231952435987167510576) (lf 134702322573477)) (node (lf 62127843418129) (lf 1144001175227056158) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307497500845) (lf 1044920335634071572) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 85837127663780156267462668) (lf 5235040272) (lf 6051207674188580175886) (lf 85837127663780156267462668)) (node (lf 1564861) (lf 1144009971319816208) (lf 8560262135479863541828) (lf 1564861)) (node (lf 122609976533143) (lf 8855392014166615818286) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513980596) (lf 1130533259983028262) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 10000343173) (lf 8389533761) (lf 138005084799056) (lf 10000343173)) (node (lf 15772016811) (lf 900806791725080606) (lf 738672807629848598) (lf 15772016811)) (node (lf 97926681115941660810297348) (lf 109963242962996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114603743) (lf 1144037459110920270) (lf 17114603743) (lf 17114603743))) (node (node (lf 81000834017446539126980612) (lf 3375413) (lf 7969732104954111623176) (lf 81000834017446539126980612)) (node (lf 35737416622097) (lf 105558351306816) (lf 8707755005684329529380) (lf 35737416622097)) (node (lf 15772262603) (lf 7526983236581629083676) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 1130512367516958732) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 3514795) (lf 6789041407241773760524) (lf 1220629)) (node (lf 31339772796967) (lf 1144031961552699459) (lf 8707755012281399296048) (lf 31339772796967)) (node (lf 14295916691) (lf 8265006130714777223212) (lf 14295916691) (lf 14295916691)) (node (lf 110620845065368920025317422) (lf 972862741730230294) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8191210140077751713934) (lf 13087522846) (lf 9002749776382260445198) (lf 8191210140077751713934)) (node (lf 1548349) (lf 1080976068271767568) (lf 9076861042636729712710) (lf 1548349)) (node (lf 12691792317210438565960) (lf 9298167918430513791028) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310192311) (lf 1130522265537675312) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2617368583) (lf 3178761) (lf 1130538761970434152) (lf 2617368583)) (node (lf 95119232770189) (lf 1144001175226966046) (lf 7969822184643240591382) (lf 95119232770189)) (node (lf 127008023060679) (lf 138550679928886) (lf 127008023060679) (lf 127008023060679)) (node (lf 827427) (lf 10402881646) (lf 827427) (lf 827427))) (node (node (lf 17043571204107) (lf 3547567) (lf 7231916385199915925512) (lf 17043571204107)) (node (lf 132504104607917) (lf 109964249645128) (lf 9076843009546522525732) (lf 132504104607917)) (node (lf 130306960629957) (lf 9371900838335818137628) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080992019110461640) (lf 1130494775464869902) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 47832446984211) (lf 3309943) (lf 6494001588452941152268) (lf 47832446984211)) (node (lf 135802102669463) (lf 11543085072) (lf 7305793459875714990136) (lf 135802102669463)) (node (lf 134704738771155) (lf 8855401020266358947884) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129722499121) (lf 891802896575283236) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1351717) (lf 13690830915) (lf 7305739393590442262542) (lf 1351717)) (node (lf 16980091061) (lf 105563585773596) (lf 1108015258624966764) (lf 16980091061)) (node (lf 1827037) (lf 963875879145553984) (lf 1827037) (lf 1827037)) (node (lf 7986683961) (lf 101165472284728) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 155659) (lf 139104664527037) (lf 1130531062973005892) (lf 155659)) (node (lf 8486322024707295297670) (lf 17046683715) (lf 6125057704176870785044) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 131951999451166) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 1080973869248528456) (lf 6241820749) (lf 6241820749))) (node (node (lf 4899086345) (lf 3375389) (lf 8707493781512778776584) (lf 4899086345)) (node (lf 61026184060943) (lf 864786790463569966) (lf 7305703376888051138596) (lf 61026184060943)) (node (lf 48933703852101) (lf 116561923440716) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876069) (lf 137997836746760) (lf 1876069) (lf 1876069))) (node (node (lf 95668115988614) (lf 3359055) (lf 7969876220142187741192) (lf 95668115988614)) (node (lf 64324987412517) (lf 1080976073842098252) (lf 8707745999584586399782) (lf 64324987412517)) (node (lf 62127843434573) (lf 9297969747952281223198) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873069) (lf 738675560972320788) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 237595) (lf 94568939094032) (lf 9002839847275296391180) (lf 237595)) (node (lf 105565532897460) (lf 900814488306286608) (lf 9076861034940148318264) (lf 105565532897460)) (node (lf 103367511432038939215151126) (lf 9371846805035894243374) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 1130504672680280102) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 8523849825) (lf 108862053924934) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 963856087936163868) (lf 891794095449096212) (lf 7046733833)) (node (lf 581699) (lf 100067235512366) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 9371909871923351961676) (lf 1826911) (lf 1826911))) (node (node (lf 11476787339) (lf 3326247) (lf 8559955857719852957704) (lf 11476787339)) (node (lf 792729753094504590) (lf 107214463942708) (lf 9076626836764408348708) (lf 792729753094504590)) (node (lf 128106595147913) (lf 139652204838996) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 1130493675819008012) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035389090457605734408) (lf 3277145) (lf 1107960283043332104) (lf 10035389090457605734408)) (node (lf 134702859493557) (lf 139651063988302) (lf 8707691961886615994416) (lf 134702859493557)) (node (lf 101553901350691461298487368) (lf 9298167906335885885470) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8855504637150434525356) (lf 85222084165652) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14832345229) (lf 123156241842192) (lf 675618014800035854) (lf 14832345229)) (node (lf 2056381) (lf 1144014369366392848) (lf 9076843027138708570180) (lf 2056381)) (node (lf 9076798002144061571222) (lf 9298167915131978907694) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 1107976778201088038) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074117765) (lf 794689) (lf 1062968269717995608) (lf 11074117765)) (node (lf 59926672416805) (lf 86866653634590) (lf 9002749780780306956310) (lf 59926672416805)) (node (lf 117111478853765) (lf 123157382692916) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587295) (lf 9371909876321398472788) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552835723) (lf 3424567) (lf 9002749773083725561864) (lf 112711552835723)) (node (lf 3288702993) (lf 1080969474624847936) (lf 972867685371740196) (lf 3288702993)) (node (lf 59928820162629) (lf 8264916049926136627228) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 1130531059214909452) (lf 16577781927) (lf 16577781927))) (node (node (lf 10182981059645083369476) (lf 3178861) (lf 6051207673089068548108) (lf 10182981059645083369476)) (node (lf 34638307581975) (lf 1144037461594194016) (lf 1062946276331094064) (lf 34638307581975)) (node (lf 8929188018558074372242) (lf 7527172396562072010796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946257) (lf 85222218383382) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15101075613) (lf 11678277678) (lf 7305658328797149446158) (lf 15101075613)) (node (lf 4094074925) (lf 131948912164880) (lf 1062977062656868432) (lf 4094074925)) (node (lf 123709622493385) (lf 1080963973643878454) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050111280234678) (lf 1130533260654116912) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4765048839) (lf 3326217) (lf 1130537662727225452) (lf 4765048839)) (node (lf 97318390243469) (lf 810742501865848876) (lf 9076626829067826954262) (lf 97318390243469)) (node (lf 1035945575462789314) (lf 12885540928) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892581) (lf 1130481580922486792) (lf 1892581) (lf 1892581))) (node (node (lf 43432789811215) (lf 3260741) (lf 8560081958509419560968) (lf 43432789811215)) (node (lf 131954281685166) (lf 1080973874818842696) (lf 7305703377987562766374) (lf 131954281685166)) (node (lf 1062970472097464516) (lf 9372080982320913285148) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449976939) (lf 1130504671069667342) (lf 7449976939) (lf 7449976939))) (node (node (lf 10256777044238822162438) (lf 3219847) (lf 747674511339733004) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 12885426192) (lf 891813886658396216) (lf 7010591510958326464662)) (node (lf 119311307415701) (lf 9371954890327439704108) (lf 119311307415701) (lf 119311307415701)) (node (lf 7583965233) (lf 90170356006948) (lf 7583965233) (lf 7583965233))) (node (node (lf 810742502000967812) (lf 14228414548) (lf 8707691943194918322190) (lf 810742502000967812)) (node (lf 1564735) (lf 117658213859356) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 1144019866924728384) (lf 1810587) (lf 1810587)) (node (lf 7852597337) (lf 1044936279022436408) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1204357) (lf 1139548160517701820) (lf 138001863524420) (lf 1204357)) (node (lf 7046750245) (lf 878296495806578716) (lf 7305649324896429572116) (lf 7046750245)) (node (lf 17114325151) (lf 98967589650476) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 8855392028460266979400) (lf 6241755165) (lf 6241755165))) (node (node (lf 109960357789828) (lf 3490077) (lf 6493893499862860808200) (lf 109960357789828)) (node (lf 91276186993368266130636814) (lf 95668451000366) (lf 8707655926492527198244) (lf 91276186993368266130636814)) (node (lf 48933166948361) (lf 138552156323916) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693637) (lf 1130531058946473992) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898509) (lf 3211601) (lf 9002893888271801679880) (lf 44531361898509)) (node (lf 64324987297813) (lf 1144026463994478659) (lf 972868784883367974) (lf 64324987297813)) (node (lf 44535523123217) (lf 7896071241543333707806) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091621) (lf 792718756500865044) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269907) (lf 98966985670672) (lf 1044912086343876620) (lf 1269907)) (node (lf 516157) (lf 864786790262095888) (lf 8560181070686570725444) (lf 516157)) (node (lf 122610110881991) (lf 8855355985369596788782) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852433461) (lf 1130512369261789222) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483101701) (lf 1040449) (lf 1130538759688732742) (lf 2483101701)) (node (lf 7046897673) (lf 1134996726765027356) (lf 1062930883168305172) (lf 7046897673)) (node (lf 1630403) (lf 116559910174766) (lf 1630403) (lf 1630403)) (node (lf 6510338079) (lf 9372026965513663807564) (lf 6510338079) (lf 6510338079))) (node (node (lf 1155085) (lf 3457325) (lf 7969669054559328321544) (lf 1155085)) (node (lf 1450033) (lf 1144013269854871604) (lf 8560172045895129923620) (lf 1450033)) (node (lf 128107668906121) (lf 139652339056726) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274567) (lf 792718755963994124) (lf 7047274567) (lf 7047274567))) (node (node (lf 5570207763) (lf 3473755) (lf 1044909887723470856) (lf 5570207763)) (node (lf 134702322458773) (lf 1080980466318344259) (lf 882802289357127728) (lf 134702322458773)) (node (lf 101553901350691461298454544) (lf 7084333445201925619756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826572574799) (lf 1130493676490096662) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10551960965571011592206) (lf 138546787147792) (lf 6789140487533087719438) (lf 10551960965571011592206)) (node (lf 2056383) (lf 1135012667535654928) (lf 1062958370958999622) (lf 2056383)) (node (lf 1777753) (lf 9298023803242437673012) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 882802294390292528) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221798021) (lf 3195139) (lf 1130537661385048152) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 963857187447791646) (lf 6789194535126662774806) (lf 90673421238059478307651620)) (node (lf 8412670170696942895236) (lf 105565330604086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 8855446079352376918102) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552966797) (lf 3473723) (lf 7305658325498614562824) (lf 112711552966797)) (node (lf 62125695672337) (lf 1135012667535679552) (lf 1098968476817162276) (lf 62125695672337)) (node (lf 100344827939109294114947140) (lf 7527172387765978988572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 860261) (lf 137998105427980) (lf 860261) (lf 860261))) (node (node (lf 117110136348821) (lf 3162479) (lf 7231862344203410636812) (lf 117110136348821)) (node (lf 101717107957927) (lf 1144046257687216240) (lf 9076770958549554233392) (lf 101717107957927)) (node (lf 48933972254741) (lf 7822338316140471222316) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913457) (lf 1130494776941264932) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 123158188507292) (lf 12080144436) (lf 6789194530728616263694) (lf 123158188507292)) (node (lf 8389107757) (lf 1080981565829988368) (lf 129749754937424) (lf 8389107757)) (node (lf 123159866671304) (lf 9298167919530025418806) (lf 123159866671304) (lf 123159866671304)) (node (lf 974965) (lf 1130537658700693552) (lf 974965) (lf 974965)))) (node (node (node (lf 13355786375) (lf 3162383) (lf 138005084799086) (lf 13355786375)) (node (lf 130304007577741) (lf 918828892922937388) (lf 6789149506826970382372) (lf 130304007577741)) (node (lf 1035945575395639430) (lf 131954281152576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876131) (lf 1130493675550572552) (lf 1876131) (lf 1876131))) (node (node (lf 43433863536651) (lf 3211591) (lf 9076590792574226530312) (lf 43433863536651)) (node (lf 92487031301390908245950482) (lf 112161125417036) (lf 8707655927592038826022) (lf 92487031301390908245950482)) (node (lf 8707854107422429315212) (lf 9371720695450234617886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1126029664986939562) (lf 1130512367651176462) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 118209782145171) (lf 3473789) (lf 7969786150348663422988) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 14227767312) (lf 891813888671662136) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 7379517380278345973806) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506990739632) (lf 1044925283906158628) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 8412526040113556504708) (lf 14362001475) (lf 7305793436785970806798) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 139648446742556) (lf 8523358271) (lf 8523358271)) (node (lf 1826971) (lf 8855446067257749012544) (lf 1826971) (lf 1826971)) (node (lf 729145) (lf 101165472530488) (lf 729145) (lf 729145))))) (node (node (node (node (lf 1204359) (lf 115457101795695841518534718) (lf 138001997496390) (lf 1204359)) (node (lf 3825524745) (lf 900805692213452828) (lf 8707601874500905631764) (lf 3825524745)) (node (lf 12953575609) (lf 11543363628) (lf 12953575609) (lf 12953575609)) (node (lf 16980386013) (lf 963882476215320652) (lf 16980386013) (lf 16980386013))) (node (node (lf 1138699) (lf 3440927) (lf 639585919246123016) (lf 1138699)) (node (lf 97318524510351) (lf 1008901980485607470) (lf 7231952429390097743908) (lf 97318524510351)) (node (lf 57729796874249) (lf 15033172046) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 137997836992520) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175837705) (lf 3391829) (lf 8560181037701221892104) (lf 26939175837705)) (node (lf 93091568025198314593222676) (lf 117653516173347) (lf 8707908129171172032550) (lf 93091568025198314593222676)) (node (lf 53331750395977) (lf 963857187447881758) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091565) (lf 891797948303196180) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 51129237020685) (lf 112155286855696) (lf 8707908114877520871436) (lf 51129237020685)) (node (lf 516139) (lf 963865983540641808) (lf 1044942872669454404) (lf 516139)) (node (lf 119311441649815) (lf 1080959575597367342) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 1130522264866586662) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630618117) (lf 1024113) (lf 129752774836304) (lf 4630618117)) (node (lf 11745468587) (lf 774708756708950046) (lf 6493992586751244533782) (lf 11745468587)) (node (lf 46734412161093) (lf 138550143057966) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 1008923970718318670) (lf 8523604047) (lf 8523604047))) (node (node (lf 42333143965709) (lf 3506479) (lf 6789140484234552836104) (lf 42333143965709)) (node (lf 62125695688749) (lf 1135007172595253302) (lf 9076680879959936892964) (lf 62125695688749)) (node (lf 8560262138234951729288) (lf 138554572243056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 1130504670935449612) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161191059) (lf 3375457) (lf 9076861008551869251592) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1008923970718318659) (lf 882802291370393648) (lf 9002839869819446395028)) (node (lf 7718215763) (lf 7895990184446622285868) (lf 7718215763) (lf 7718215763)) (node (lf 69826438291535) (lf 882790749182656534) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671546511) (lf 10940022812) (lf 7969732108252646506510) (lf 10671546511)) (node (lf 1400987) (lf 1080973869248479248) (lf 9076770970644182138950) (lf 1400987)) (node (lf 5973401673) (lf 1008905279020580916) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421687) (lf 96767425773616) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 127553751597160) (lf 1543577607)) (node (lf 90673421238059478307602444) (lf 1080971123556745246) (lf 9076590800270807924758) (lf 90673421238059478307602444)) (node (lf 98531217821735768226848834) (lf 116560447045686) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 843877) (lf 9372026976508780085344) (lf 843877) (lf 843877))) (node (node (lf 918828892453707914) (lf 3408193) (lf 8707610875103090622472) (lf 918828892453707914)) (node (lf 91882494649641645491191824) (lf 918844280247222307) (lf 972867686848200740) (lf 91882494649641645491191824)) (node (lf 100344827939109294114897932) (lf 8265060165114212745244) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 860233) (lf 675618017685717006) (lf 860233) (lf 860233))) (node (node (lf 954862087049461892) (lf 3309935) (lf 8560027917512914272268) (lf 954862087049461892)) (node (lf 105015777091735) (lf 1144052852273938499) (lf 1062946276465541168) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 954857684640317484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194665) (lf 1130504672546062372) (lf 7584194665) (lf 7584194665))) (node (node (lf 1351843) (lf 12886237248) (lf 792711607125147662) (lf 1351843)) (node (lf 12953559197) (lf 94568469331996) (lf 9076861052532334362712) (lf 12953559197)) (node (lf 1007709) (lf 7896125303430559924288) (lf 1007709) (lf 1007709)) (node (lf 974937) (lf 1130511270958104632) (lf 974937) (lf 974937)))) (node (node (node (lf 11208417415) (lf 3375377) (lf 5239505895649074839560) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 954870334929666092) (lf 7969741127546529169444) (lf 8707709976289488486564)) (node (lf 57729259987013) (lf 13422411848) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 1130500272620437512) (lf 1892515) (lf 1892515))) (node (node (lf 81605370723237347941498886) (lf 3342663) (lf 7969822176946659196936) (lf 81605370723237347941498886)) (node (lf 12282388627) (lf 954875276826345539) (lf 828753596270444582) (lf 12282388627)) (node (lf 44535523106831) (lf 7895990176750040891422) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722466349) (lf 1044920335231418382) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782145159) (lf 3408255) (lf 9076590794773249785868) (lf 118209782145159)) (node (lf 3825655861) (lf 16912449552) (lf 1062950674377605176) (lf 3825655861)) (node (lf 1761367) (lf 864786791201767470) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 90170356252708) (lf 1990771) (lf 1990771))) (node (node (lf 100617059360903) (lf 15033983072) (lf 1044913185855504398) (lf 100617059360903)) (node (lf 4228243487) (lf 100066161770526) (lf 4228243487) (lf 4228243487)) (node (lf 2056395) (lf 9372026958916594040896) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 1130538758749208632) (lf 1040507) (lf 1040507)))))) (node (node (node (node (node (lf 90117) (lf 2072701) (lf 972885279906660420) (lf 90117)) (node (lf 1035927981531652258) (lf 16912449603) (lf 8707908115977032499214) (lf 1035927981531652258)) (node (lf 12953575583) (lf 116558836432926) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 9371864833728054919240) (lf 6510321741) (lf 6510321741))) (node (node (lf 1140924423) (lf 3162391) (lf 630578719991365640) (lf 1140924423)) (node (lf 1433647) (lf 1135001675037114412) (lf 9076545771971115532324) (lf 1433647)) (node (lf 57730333745223) (lf 138551887888456) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990819) (lf 891797947497889800) (lf 1990819) (lf 1990819))) (node (node (lf 86871016292486) (lf 3457357) (lf 9076626821371245559816) (lf 86871016292486)) (node (lf 31339638579237) (lf 1008918479804039244) (lf 9002839861568947552294) (lf 31339638579237)) (node (lf 100949364644900102929465358) (lf 7084360459103108497438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016382146554406048989228) (lf 1130537656418992142) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963870386419851398) (lf 1597456) (lf 8560117989505461846028) (lf 963870386419851398)) (node (lf 466997) (lf 1144001175226662928) (lf 9076770962947600744504) (lf 466997)) (node (lf 65426780905495) (lf 900815588220796974) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 792724804284579878) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1597579) (lf 1148555360443547838) (lf 1130531063107223622) (lf 1597579)) (node (lf 7046832165) (lf 89620667285532) (lf 828743700665794580) (lf 7046832165)) (node (lf 12953526449) (lf 138550008840236) (lf 12953526449) (lf 12953526449)) (node (lf 16980353229) (lf 9298113888429124780108) (lf 16980353229) (lf 16980353229))) (node (node (lf 9597722763) (lf 3211559) (lf 6789068426640514777096) (lf 9597722763)) (node (lf 105015105872015) (lf 1135014320159031342) (lf 8707691955289546227748) (lf 105015105872015)) (node (lf 110514274869385) (lf 123159530176596) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 698136016963354636) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389073414974177288) (lf 3408215) (lf 1062924286098538504) (lf 10035389073414974177288)) (node (lf 134702322573461) (lf 138546787237955) (lf 7305739412282139934768) (lf 134702322573461)) (node (lf 53331750363153) (lf 9298113863140357341214) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127393965) (lf 1130531059751780372) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10537312397) (lf 13086867472) (lf 6124994650483552600078) (lf 10537312397)) (node (lf 1548467) (lf 954862082686615568) (lf 8707836088069808390212) (lf 1548467)) (node (lf 135804116066455) (lf 9371900848231422787630) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513849524) (lf 91269867880486) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 11074084997) (lf 8389402689) (lf 135250333057104) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 900827138461597726) (lf 7969732112650693017622) (lf 8633859947400709554314)) (node (lf 117111747322053) (lf 112162266251316) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321375) (lf 1144046255204073550) (lf 15101321375) (lf 15101321375))) (node (node (lf 81000834017453136398098436) (lf 3424565) (lf 8560027915313891016712) (lf 81000834017453136398098436)) (node (lf 62126769446959) (lf 954868679756505152) (lf 891802893555384356) (lf 62126769446959)) (node (lf 13758980235) (lf 9297870667660967264284) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 85221547048972) (lf 15638257863) (lf 15638257863))) (node (node (lf 46731190509587) (lf 3162467) (lf 639588118269378572) (lf 46731190509587)) (node (lf 31339772698647) (lf 1080987063388209219) (lf 9076689893756261417008) (lf 31339772698647)) (node (lf 16309215443) (lf 8855301941074556616748) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 1044920335768289302) (lf 1974385) (lf 1974385))) (node (node (lf 12953313437) (lf 11544059948) (lf 9076536752677232869390) (lf 12953313437)) (node (lf 4362575925) (lf 1135019264605519888) (lf 1044953867785797712) (lf 4362575925)) (node (lf 123709622509781) (lf 9372080995515052818484) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805189939383) (lf 1044931880975925296) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4764852231) (lf 3211529) (lf 129752774852716) (lf 4764852231)) (node (lf 130303739125925) (lf 1144021518340046878) (lf 8560117995003019984918) (lf 130303739125925)) (node (lf 118210990497927) (lf 139650191573046) (lf 118210990497927) (lf 118210990497927)) (node (lf 843811) (lf 698134917183275016) (lf 843811) (lf 843811))) (node (node (lf 25839664226315) (lf 3178821) (lf 7305703361494888349704) (lf 25839664226315)) (node (lf 105564995961004) (lf 954873077803057219) (lf 9076861023945032040484) (lf 105564995961004)) (node (lf 121509793800333) (lf 8855401011470265925660) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108541542600) (lf 792718756098211854) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47832447049751) (lf 3424633) (lf 6789149493632830849036) (lf 47832447049751)) (node (lf 135801968418983) (lf 11677319184) (lf 882806687403638840) (lf 135801968418983)) (node (lf 134705007239381) (lf 9371909854331165917228) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584161873) (lf 891802894427799588) (lf 7584161873) (lf 7584161873))) (node (node (lf 3557138469) (lf 639011) (lf 828740402130911246) (lf 3557138469)) (node (lf 12684992669) (lf 109961632350236) (lf 9076897092324469669996) (lf 12684992669)) (node (lf 1810643) (lf 1008911876090347584) (lf 1810643) (lf 1810643)) (node (lf 958569) (lf 138001057972280) (lf 958569) (lf 958569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1139548161054703836) (lf 1062957274601717828) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 17047249022) (lf 6493992585651732906004) (lf 3288653861)) (node (lf 17114325175) (lf 138549069316126) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 1135017065582280776) (lf 8389369941) (lf 8389369941))) (node (node (lf 9740205138888510980100) (lf 3391773) (lf 5534662808028219293704) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 900827139535339566) (lf 792723699739787300) (lf 25841409253391)) (node (lf 57729796874309) (lf 117661435084876) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 972862740790706184) (lf 7315726437) (lf 7315726437))) (node (node (lf 783713206178758790) (lf 3457359) (lf 8560172030501967134728) (lf 783713206178758790)) (node (lf 31339638464533) (lf 1135019264605519939) (lf 891803991053746214) (lf 31339638464533)) (node (lf 44535523155985) (lf 7896026205547059920926) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127639757) (lf 1130493676355878932) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 253979) (lf 107213926793232) (lf 9076626823570268815372) (lf 253979)) (node (lf 12416630964) (lf 918828887084204048) (lf 1107986671322644536) (lf 12416630964)) (node (lf 103367511432038389123694614) (lf 918829986730311726) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566579) (lf 882796796832153638) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 1089541) (lf 8523849793) (lf 138001997742150) (lf 1089541)) (node (lf 3825606665) (lf 1008892084880957468) (lf 8560181044298291658772) (lf 3825606665)) (node (lf 614467) (lf 105564793733166) (lf 614467) (lf 614467)) (node (lf 6510338135) (lf 8855446073854818779212) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624270987) (lf 3457321) (lf 8707529810309797806088) (lf 13624270987)) (node (lf 855780697969082510) (lf 954870335466537012) (lf 7305793448880598712356) (lf 855780697969082510)) (node (lf 128107668906181) (lf 123159664394326) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 747682759690207244) (lf 15369543845) (lf 15369543845))) (node (node (lf 1204243) (lf 3359067) (lf 8560262102494514708488) (lf 1204243)) (node (lf 101716973625493) (lf 963886874261880899) (lf 828759095841849392) (lf 101716973625493)) (node (lf 101553310987325458780586000) (lf 9371954882630858309662) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9298240007368015970476) (lf 137998642298900) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 8117414155484147122316) (lf 131952334995472) (lf 7969669057857863204878) (lf 8117414155484147122316)) (node (lf 1564851) (lf 918839882200645648) (lf 9076861041537218084932) (lf 1564851)) (node (lf 9076770979996205891734) (lf 9371954891426951331886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986896983) (lf 1130538757541249062) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 13221601413) (lf 7584096321) (lf 1130533263338471512) (lf 13221601413)) (node (lf 59926672416781) (lf 107212987547678) (lf 9076536757075279380502) (lf 59926672416781)) (node (lf 8412670172896167502018) (lf 131953475846196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 9298167936022699835476) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3522871) (lf 6494001586253917896712) (lf 95118293049477)) (node (lf 7583703085) (lf 1080969471201927232) (lf 1044925280483409956) (lf 7583703085)) (node (lf 44535388872717) (lf 864776895597117468) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 1062934733606715404) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339626131) (lf 3195245) (lf 6125057699778824273932) (lf 99516339626131)) (node (lf 65424633159703) (lf 1144037459110920259) (lf 96764405874736) (lf 65424633159703)) (node (lf 1744981) (lf 900814488709169196) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 137998776516630) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12886196380) (lf 11677491246) (lf 747675608838094862) (lf 12886196380)) (node (lf 4094074909) (lf 138546787237904) (lf 127550731649104) (lf 4094074909)) (node (lf 123159866687700) (lf 8265105215404137693238) (lf 123159866687700) (lf 123159866687700)) (node (lf 1112522164304265398) (lf 96767426019376) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9597689991) (lf 3178765) (lf 1108015261108060268) (lf 9597689991)) (node (lf 130304007577765) (lf 864785697394393132) (lf 8707908120375079010326) (lf 130304007577765)) (node (lf 963880284776317062) (lf 116561118134336) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925349) (lf 698139315229851656) (lf 1925349) (lf 1925349))) (node (node (lf 43433863553039) (lf 3293509) (lf 8707655911099364409352) (lf 43433863553039)) (node (lf 131954281685164) (lf 1135017065582231619) (lf 792724799251415078) (lf 131954281685164)) (node (lf 990904631520952460) (lf 7527046288075924013086) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726091) (lf 882790748645785614) (lf 15906726091) (lf 15906726091))) (node (node (lf 10256777044239291965446) (lf 3375485) (lf 6789194529629104635916) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 13422362640) (lf 7969885253729721565240) (lf 9076653869361651925158)) (node (lf 134704738771093) (lf 9372026947921477763116) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507057856689) (lf 90168208523300) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1026919682631049378) (lf 14227767363) (lf 828740404144177166) (lf 1026919682631049378)) (node (lf 4362592311) (lf 123155772080156) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 8855392024062220468288) (lf 1827027) (lf 1827027)) (node (lf 7852597305) (lf 1130531062167699512) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1335429) (lf 9335178535360133824700) (lf 1130537660042870852) (lf 1335429)) (node (lf 3825606695) (lf 783715955829489692) (lf 738671708118220820) (lf 3825606695)) (node (lf 1581121) (lf 100067101294636) (lf 1581121) (lf 1581121)) (node (lf 8389369885) (lf 8855446071655795523656) (lf 8389369885) (lf 8389369885))) (node (node (lf 109960357789828) (lf 3522845) (lf 6789041405042750504968) (lf 109960357789828)) (node (lf 91277957943850287122169870) (lf 107214061289518) (lf 792723701753053220) (lf 91277957943850287122169870)) (node (lf 57729259970569) (lf 139651667968076) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 1062934733338279944) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854089) (lf 3244369) (lf 9076680864566774104072) (lf 26939175854089)) (node (lf 93091568025198314593337380) (lf 1144026468625399884) (lf 1044926379995037734) (lf 93091568025198314593337380)) (node (lf 62128917192783) (lf 8855337962174994251806) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823949) (lf 1130500273425743892) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269899) (lf 105564055535632) (lf 1062926485121794060) (lf 1269899)) (node (lf 499763) (lf 900815587817930768) (lf 8707755023276515573828) (lf 499763)) (node (lf 135804653084887) (lf 954858784151945262) (lf 135804653084887) (lf 135804653084887)) (node (lf 68727329169461) (lf 91269867634726) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630585349) (lf 8523751521) (lf 138003205521488) (lf 4630585349)) (node (lf 10920940896786177097736) (lf 1134992876326379548) (lf 8707908119275567382548) (lf 10920940896786177097736)) (node (lf 1663171) (lf 117659421818926) (lf 1663171) (lf 1663171)) (node (lf 6376054863) (lf 963886874261880910) (lf 6376054863) (lf 6376054863))) (node (node (lf 24740957888523) (lf 3506477) (lf 8559964864919107715080) (lf 24740957888523)) (node (lf 3288719405) (lf 864791188510081078) (lf 8707745998485074772004) (lf 3288719405)) (node (lf 1044953874296258756) (lf 131956428636256) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7047274535) (lf 792710508485935116) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422740499) (lf 3490139) (lf 9003056017858387312648) (lf 3422740499)) (node (lf 6936804533563976614036) (lf 1135023662652096579) (lf 7969876242132420296752) (lf 6936804533563976614036)) (node (lf 101553901350691461164236816) (lf 7379481350381815316524) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 69826572574767) (lf 747682760361295894) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10551960982613777399830) (lf 139648916504592) (lf 7231862345302922264590) (lf 10551960982613777399830)) (node (lf 1466539) (lf 1144019866924613648) (lf 1098987168514834502) (lf 1466539)) (node (lf 53332287348821) (lf 7527172400960118521908) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 1130511270421233712) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 1130538760896692312) (lf 7231862348606289805445)) (node (lf 90673421184014633310388236) (lf 963877533244899358) (lf 7305703369191469744150) (lf 90673421184014633310388236)) (node (lf 8412670172895966150788) (lf 109963377180726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321433) (lf 9371954913417183887446) (lf 15101321433) (lf 15101321433))) (node (node (lf 774704907278172292) (lf 3506491) (lf 747672310303211528) (lf 774704907278172292)) (node (lf 4362477585) (lf 1144019869408149568) (lf 1107975676206120996) (lf 4362477585)) (node (lf 100344237589254090412032012) (lf 918820091125661724) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584161865) (lf 1130537656284774412) (lf 7584161865) (lf 7584161865))) (node (node (lf 810733704834072708) (lf 3211631) (lf 7305649320498383061004) (lf 810733704834072708)) (node (lf 101717107957911) (lf 1144046255204073539) (lf 8707908134668730171440) (lf 101717107957911)) (node (lf 64327403610133) (lf 7896125292435443646508) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211025) (lf 792723704772952100) (lf 7584211025) (lf 7584211025))) (node (node (lf 15033958558) (lf 12215148598) (lf 792711605111881742) (lf 15033958558)) (node (lf 8389107741) (lf 1144046255204073488) (lf 1099008059235991632) (lf 8389107741)) (node (lf 778333) (lf 9371954895824997842998) (lf 778333) (lf 778333)) (node (lf 7986913385) (lf 1107982275759226928) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 10134610055) (lf 3211535) (lf 135250333057134) (lf 10134610055)) (node (lf 103915460010125) (lf 918841537910636588) (lf 7231871364596804927524) (lf 103915460010125)) (node (lf 1646665) (lf 138551351017536) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 747682759421771784) (lf 1925351) (lf 1925351))) (node (node (lf 43433863667727) (lf 3227975) (lf 7231952413996934955016) (lf 43433863667727)) (node (lf 12282405043) (lf 112155421147203) (lf 792724801264680998) (lf 12282405043)) (node (lf 1062970472097415308) (lf 7084333437505344225310) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1941613) (lf 85221681266702) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488007) (lf 3539325) (lf 8560081960708442816524) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 14362001424) (lf 9076689898154307928120) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 819750794927980590) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175169712) (lf 1130531060825522212) (lf 16175169712) (lf 16175169712))) (node (node (lf 1368103) (lf 15033172003) (lf 882783597659455502) (lf 1368103)) (node (lf 4228309039) (lf 94568603549726) (lf 4228309039) (lf 4228309039)) (node (lf 1728715) (lf 9298167925027583557696) (lf 1728715) (lf 1728715)) (node (lf 7047159865) (lf 138001058218040) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1335431) (lf 140204511772894) (lf 972886381565771846) (lf 1335431)) (node (lf 7046897703) (lf 900827138327379996) (lf 6494001592850987663380) (lf 7046897703)) (node (lf 12953575601) (lf 116559775957036) (lf 12953575601) (lf 12953575601)) (node (lf 15101304989) (lf 1008918473160114252) (lf 15101304989) (lf 15101304989))) (node (node (lf 1006739467) (lf 3473695) (lf 8559928836122088685576) (lf 1006739467)) (node (lf 105015240155303) (lf 1080959579020197934) (lf 7305739405685070168100) (lf 105015240155303)) (node (lf 57730333745161) (lf 16107044942) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 1098963530357309448) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361882121) (lf 3424597) (lf 8707754990291166740488) (lf 44531361882121)) (node (lf 101716973740197) (lf 117653516173379) (lf 9003056034351061729318) (lf 101716973740197)) (node (lf 44535388905489) (lf 1008893184392675358) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057627309) (lf 1130512368053829652) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10478020865789331144716) (lf 112163272884240) (lf 9076861010750892507148) (lf 10478020865789331144716)) (node (lf 1007679) (lf 1008901980485435408) (lf 1062957271447371844) (lf 1007679)) (node (lf 135804250415255) (lf 1135002771931119662) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 1044926383417786406) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630683653) (lf 1024097) (lf 138004547862608) (lf 4630683653)) (node (lf 11611234443) (lf 878296495940796446) (lf 6789140491931134230550) (lf 11611234443)) (node (lf 97926681115943860034904130) (lf 139649654702126) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6375989279) (lf 1080981565829988430) (lf 6375989279) (lf 6375989279))) (node (node (lf 42334217707533) (lf 3522863) (lf 7231862342004387381256) (lf 42334217707533)) (node (lf 4362477615) (lf 900825483422752832) (lf 891802891542118436) (lf 4362477615)) (node (lf 1044953874296258696) (lf 139654083887216) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986798663) (lf 882790748511567884) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013723795) (lf 3408225) (lf 5534662810227242549260) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 1080981565829988419) (lf 891809488611885104) (lf 9002857884217955877012)) (node (lf 5704933395) (lf 8264925065921484406828) (lf 5704933395) (lf 5704933395)) (node (lf 69826438094895) (lf 891797948437413910) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14966579351) (lf 10469531676) (lf 8560027918612425900046) (lf 14966579351)) (node (lf 2056363) (lf 112155421147152) (lf 8707908146763358076998) (lf 2056363)) (node (lf 6510288981) (lf 8265096207105371308084) (lf 6510288981) (lf 6510288981)) (node (lf 135805995245751) (lf 138000521101360) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 138004279443560) (lf 2617319431)) (node (lf 97318390292645) (lf 1134996726899245086) (lf 7231952421693516349462) (lf 97318390292645)) (node (lf 98530627489893313900199942) (lf 117659958689846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876645) (lf 9372081019704308629600) (lf 876645) (lf 876645))) (node (node (lf 7527046286980775231620) (lf 3473729) (lf 747672312316477448) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 918844280247222339) (lf 8707908128071660404772) (lf 106114751783085)) (node (lf 130305886871749) (lf 1080949679992717340) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789404873) (lf 738675560569667598) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 954862087519248516) (lf 3342703) (lf 738667312084975628) (lf 954862087519248516)) (node (lf 135802505339063) (lf 1144052856904466556) (lf 9003074054247129382960) (lf 135802505339063)) (node (lf 102762089264516544363790356) (lf 1008900880974069804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 882795697320525860) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1368227) (lf 12885450816) (lf 9002803819577788989454) (lf 1368227)) (node (lf 16980123837) (lf 95667980976156) (lf 1062977062791118952) (lf 16980123837)) (node (lf 778315) (lf 8265060184905422045248) (lf 778315) (lf 778315)) (node (lf 974905) (lf 891813891691561016) (lf 974905) (lf 974905)))) (node (node (node (lf 13355901063) (lf 3408145) (lf 6051162634893771505672) (lf 13355901063)) (node (lf 8707655931444491223180) (lf 963864884029186092) (lf 8560036937906308562980) (lf 8707655931444491223180)) (node (lf 40136939708425) (lf 116561655005256) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 828747552714588168) (lf 1990891) (lf 1990891))) (node (node (lf 81605370723245044590043142) (lf 3457353) (lf 8560117987306438590472) (lf 81605370723245044590043142)) (node (lf 16308953267) (lf 954875284275494988) (lf 7969822193439333613606) (lf 16308953267)) (node (lf 52232238784527) (lf 8264925058224903012382) (lf 52232238784527) (lf 52232238784527)) (node (lf 59930162339885) (lf 1130531059349127182) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 819742003734659206) (lf 3473791) (lf 7231952416195958210572) (lf 819742003734659206)) (node (lf 3825655861) (lf 17046683664) (lf 101162452385848) (lf 3825655861)) (node (lf 48934106587207) (lf 7822284274044454305838) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986913395) (lf 137999716040740) (lf 7986913395) (lf 7986913395))) (node (node (lf 127005875364007) (lf 16107462768) (lf 1062927584633421838) (lf 127005875364007)) (node (lf 8523341871) (lf 105563719991326) (lf 8523341871) (lf 8523341871)) (node (lf 1663131) (lf 9372081002112122585152) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 891820488761327684) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 155653) (lf 8389566573) (lf 1130522266879852612) (lf 155653)) (node (lf 1035923583015338118) (lf 16913031292) (lf 9076861011850404134926) (lf 1035923583015338118)) (node (lf 17114341567) (lf 117658348077086) (lf 17114341567) (lf 17114341567)) (node (lf 8389402717) (lf 963880277192065096) (lf 8389402717) (lf 8389402717))) (node (node (lf 1140924421) (lf 3211543) (lf 7969624018563054534664) (lf 1140924421)) (node (lf 26941189316623) (lf 1144008874291871788) (lf 6789194542823244169252) (lf 26941189316623)) (node (lf 48933166964745) (lf 139651399532616) (lf 48933166964745) (lf 48933166964745)) (node (lf 1597603) (lf 1130512367248523272) (lf 1597603) (lf 1597603))) (node (node (lf 95667109314694) (lf 3490125) (lf 7305793433487435923464) (lf 95667109314694)) (node (lf 31339638579221) (lf 1080976071694614604) (lf 7305793449980110340134) (lf 31339638579221)) (node (lf 44535523156041) (lf 7822230222052832739358) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091627) (lf 1130538755930636302) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7896026205551422750854) (lf 85766403489808) (lf 8707691942095406694412) (lf 7896026205551422750854)) (node (lf 532537) (lf 783720896249823248) (lf 8707908139066776682552) (lf 532537)) (node (lf 103367511432038939215151174) (lf 7822320302841473335342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 1130500274633703462) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335443) (lf 1040509) (lf 1062958374113345606) (lf 1335443)) (node (lf 3825508361) (lf 85767142006812) (lf 8560117993903508357140) (lf 3825508361)) (node (lf 869299194305118384) (lf 139649520484396) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832738461) (lf 8265105227498765598796) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476770955) (lf 3260711) (lf 7305577260705321746440) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 1144009973803499566) (lf 828752498772082724) (lf 7010555477762724118670)) (node (lf 128107668906183) (lf 131955623329876) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676901) (lf 1130484879725854732) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389090457605750796) (lf 3424599) (lf 74774173319176) (lf 10035389090457605750796)) (node (lf 103916265447589) (lf 138551552344142) (lf 828759093828583472) (lf 103916265447589)) (node (lf 62127843385361) (lf 8855401012569777553438) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007368016167116) (lf 1062934734143586324) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14832345237) (lf 117653516083216) (lf 6493929531958414721038) (lf 14832345237)) (node (lf 1548459) (lf 1135006070465789968) (lf 8707908145663846449220) (lf 1548459)) (node (lf 9076798002144061571270) (lf 8855401021365870575662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1103514964915290292) (lf 137999850258470) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221568645) (lf 925793) (lf 138005219033168) (lf 13221568645)) (node (lf 1417261) (lf 918821190502998046) (lf 8560027923010472411158) (lf 1417261)) (node (lf 125907840344261) (lf 12080234548) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587351) (lf 1144052852273938510) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049483) (lf 3473717) (lf 8707601867903835865096) (lf 95118293049483)) (node (lf 62125695688721) (lf 963875879145463872) (lf 9002902910864219226148) (lf 62125695688721)) (node (lf 1053954476615417994) (lf 9371657643955939688476) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257831) (lf 137998105182220) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801187861) (lf 3195235) (lf 6051198665889813790732) (lf 46732801187861)) (node (lf 65424767508503) (lf 1135030262339436640) (lf 972874282441506864) (lf 65424767508503)) (node (lf 14430134419) (lf 9298023798844391161900) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 1130531059885998102) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15100797085) (lf 11543273516) (lf 6494001589552452780046) (lf 15100797085)) (node (lf 4362575917) (lf 1144026463994478608) (lf 1062968266563715152) (lf 4362575917)) (node (lf 119311441764553) (lf 7896071254737473241142) (lf 119311441764553) (lf 119311441764553)) (node (lf 1144050111280365782) (lf 1130531061630828592) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 2617434119) (lf 3227913) (lf 138004547879020) (lf 2617434119)) (node (lf 130303739125901) (lf 783720904101576748) (lf 8707691947592964833302) (lf 130303739125901)) (node (lf 127007083520135) (lf 109964048269376) (lf 127007083520135) (lf 127007083520135)) (node (lf 942187) (lf 1130480481410842632) (lf 942187) (lf 942187))) (node (node (lf 43431850270731) (lf 3195205) (lf 792708306576998408) (lf 43431850270731)) (node (lf 1080969475564880044) (lf 963880277192015939) (lf 6789194543922755797030) (lf 1080969475564880044)) (node (lf 130305886822541) (lf 9371909845535072895004) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957033582792) (lf 1130500273023090702) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 10256632915856606773254) (lf 3449251) (lf 747674509326467084) (lf 10256632915856606773254)) (node (lf 135802505322663) (lf 12080021520) (lf 8560172056890246201400) (lf 135802505322663)) (node (lf 121510599237781) (lf 8855446056262632734764) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584161841) (lf 1130512369127571492) (lf 7584161841) (lf 7584161841))) (node (node (lf 99517413499013) (lf 639043) (lf 7969822180245194080270) (lf 99517413499013)) (node (lf 16980091053) (lf 112160655638556) (lf 16980091053) (lf 16980091053)) (node (lf 1810635) (lf 1080969471202017344) (lf 1810635) (lf 1810635)) (node (lf 958553) (lf 972878684984377400) (lf 958553) (lf 958553))))) (node (node (node (node (lf 1106053) (lf 1139548161054703804) (lf 1130533261996294212) (lf 1106053)) (node (lf 3825524773) (lf 711654507528044572) (lf 6789140490831622602772) (lf 3825524773)) (node (lf 12819226783) (lf 139648580960286) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 1144024264971239496) (lf 6241820701) (lf 6241820701))) (node (node (lf 9195012228) (lf 3440925) (lf 6051171642093026263048) (lf 9195012228)) (node (lf 34637770711055) (lf 918829992434565166) (lf 7969786163542802956324) (lf 34637770711055)) (node (lf 44535120437257) (lf 123158993305676) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 1130522262853320712) (lf 7047258181) (lf 7047258181))) (node (node (lf 9346855575561) (lf 3539279) (lf 8707745983091911983112) (lf 9346855575561)) (node (lf 64325255864357) (lf 1135019269370642508) (lf 8560181054193896308774) (lf 64325255864357)) (node (lf 53331750412361) (lf 8264961087021922041886) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639725) (lf 747682760227078164) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1286299) (lf 95668450738192) (lf 8707754992490189996044) (lf 1286299)) (node (lf 12886417590) (lf 94563234840592) (lf 891820483728162884) (lf 12886417590)) (node (lf 119311441748167) (lf 7822338317239982850094) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566549) (lf 1130511269750145062) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 872488965) (lf 1040497) (lf 1098987171132375110) (lf 872488965)) (node (lf 7046897713) (lf 1080953531236483100) (lf 8707754996888236507156) (lf 7046897713)) (node (lf 680003) (lf 112161863598126) (lf 680003) (lf 680003)) (node (lf 6510338127) (lf 9298167931624653324364) (lf 6510338127) (lf 6510338127))) (node (node (lf 13624500363) (lf 3375405) (lf 6789077433839769534472) (lf 13624500363)) (node (lf 855780697969049742) (lf 1080962874132160564) (lf 882795692287361060) (lf 855780697969049742)) (node (lf 119310502109321) (lf 131955757547606) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892455) (lf 1130494775330652172) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3391835) (lf 8707836055084459556872) (lf 1543675923)) (node (lf 134702591025317) (lf 963886881576763476) (lf 9076626843361478115376) (lf 134702591025317)) (node (lf 101553901283135817486237712) (lf 9372026940224896368670) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9298226494919463764140) (lf 1130537656821645332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302559) (lf 131954482479120) (lf 6125057700878335901710) (lf 1302559)) (node (lf 1564843) (lf 954868679756480528) (lf 972886377069412422) (lf 1564843)) (node (lf 9076798002144061472918) (lf 9372026949020989390894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 828759098861748272) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 11074183301) (lf 3162371) (lf 118757658574936) (lf 11074183301)) (node (lf 59926403915789) (lf 954849988058832926) (lf 6789149499130388987926) (lf 59926403915789)) (node (lf 7822338331541218279556) (lf 138550545711156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510321745) (lf 9298239993616737894484) (lf 6510321745) (lf 6510321745))) (node (node (lf 112710479093893) (lf 3359035) (lf 6789149491433807593480) (lf 112710479093893)) (node (lf 35737416605713) (lf 1080971125838446656) (lf 1062939679261327396) (lf 35737416605713)) (node (lf 59928820162573) (lf 7822284264148849655836) (lf 59928820162573) (lf 59928820162573)) (node (lf 1108013067185733798) (lf 1130533258238197772) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 99516339626117) (lf 3244397) (lf 6493992581253686394892) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 1135039058432458864) (lf 1107982273275887664) (lf 93696104730989123407855654)) (node (lf 46734814781461) (lf 8855337969871575646252) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211049) (lf 1098963531296833558) (lf 7584211049) (lf 7584211049))) (node (node (lf 15033680028) (lf 13087653934) (lf 8560036925811680657422) (lf 15033680028)) (node (lf 8389107765) (lf 139646433083408) (lf 1099005860212703312) (lf 8389107765)) (node (lf 119311374647496) (lf 8855401025763917086774) (lf 119311374647496) (lf 119311374647496)) (node (lf 1144050110474928310) (lf 138000521347120) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 10134560903) (lf 3195149) (lf 1130538762238869612) (lf 10134560903)) (node (lf 103915728511117) (lf 900814494413422636) (lf 9076861016248450646038) (lf 103915728511117)) (node (lf 1035937878814244998) (lf 117660629778496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990885) (lf 698140414741495816) (lf 1990885) (lf 1990885))) (node (node (lf 25840603750411) (lf 3342661) (lf 792708308590264328) (lf 25840603750411)) (node (lf 1466419) (lf 1144024264971190339) (lf 7969786164642314584102) (lf 1466419)) (node (lf 1062962225558880396) (lf 8264916051025648255006) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726059) (lf 1130511268139532302) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488019) (lf 3391869) (lf 7305703363693911605260) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 13690830864) (lf 8560181064089500958776) (lf 9076653869361651925142)) (node (lf 134705007206549) (lf 9372080991117006307372) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175169768) (lf 137999715794980) (lf 16175169768) (lf 16175169768))) (node (node (lf 1026915284114751620) (lf 14228676692) (lf 9002839848374808018958) (lf 1026915284114751620)) (node (lf 4362592303) (lf 131951865233436) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 9298113881832055013440) (lf 1827019) (lf 1827019)) (node (lf 860249) (lf 1062950677531951160) (lf 860249) (lf 860249))))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 1130538759554515012) (lf 1597573)) (node (lf 3288653833) (lf 810737553593761820) (lf 7969732111551181389844) (lf 3288653833)) (node (lf 4362543153) (lf 105564659515436) (lf 4362543153) (lf 4362543153)) (node (lf 15101305045) (lf 9372026963314640552008) (lf 15101305045) (lf 15101305045))) (node (node (lf 13422895238) (lf 3359007) (lf 7231763262812585050120) (lf 13422895238)) (node (lf 91277957943850287122137102) (lf 954858784151855150) (lf 9002803831672416895012) (lf 91277957943850287122137102)) (node (lf 57730333810761) (lf 14227767374) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564549) (lf 1130533257969762312) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898505) (lf 3342673) (lf 891787498379329544) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 116553870327875) (lf 91266847735846) (lf 93091568025198314593337364)) (node (lf 53331750412305) (lf 918821190637289502) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057823917) (lf 828747553519894548) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1286173) (lf 105557613084688) (lf 76973196574732) (lf 1286173)) (node (lf 499755) (lf 918829986595848208) (lf 9002902928456405270596) (lf 499755)) (node (lf 122610110881943) (lf 963865983540903982) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576213) (lf 137999850012710) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1409392645) (lf 8523751489) (lf 127553751547984) (lf 1409392645)) (node (lf 1400875) (lf 1144003926019784732) (lf 9076861015148939018260) (lf 1400875)) (node (lf 1728707) (lf 123156980039726) (lf 1728707) (lf 1728707)) (node (lf 8523604055) (lf 1080980466318344270) (lf 8523604055) (lf 8523604055))) (node (node (lf 42333143932939) (lf 3359023) (lf 6125057697579801018376) (lf 42333143932939)) (node (lf 35737416622125) (lf 1008906378532118582) (lf 882795694300626980) (lf 35737416622125)) (node (lf 972888033719779464) (lf 138553498501216) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986864231) (lf 1130500272888872972) (lf 7986864231) (lf 7986864231))) (node (node (lf 10134659219) (lf 3539291) (lf 9076842994153359736840) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 1135023667417153620) (lf 8560172052492199690288) (lf 9002857885867424759972)) (node (lf 1728595) (lf 7527055302971760164908) (lf 1728595) (lf 1728595)) (node (lf 62129856700463) (lf 792718756635082774) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10551960982613777399822) (lf 139646432993296) (lf 7305649321597894688782) (lf 10551960982613777399822)) (node (lf 1466523) (lf 918844280247222288) (lf 8560262136579375169606) (lf 1466523)) (node (lf 5973401685) (lf 918833285265195060) (lf 5973401685) (lf 5973401685)) (node (lf 113039213249465437307715638) (lf 891809493645049904) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 1105927) (lf 3260675) (lf 1062977065811017832) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 1008913529518686238) (lf 7969786155846221561878) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 112162400469046) (lf 1630279) (lf 1630279)) (node (lf 15101305049) (lf 9372026971011221946454) (lf 15101305049) (lf 15101305049))) (node (node (lf 918820095354028164) (lf 3350935) (lf 7969741112153366380552) (lf 918820095354028164)) (node (lf 7583703057) (lf 1144019866924638272) (lf 8560262117887677497380) (lf 7583703057)) (node (lf 100344827885064449117683724) (lf 7822338307344378200092) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 925801) (lf 1130538755796418572) (lf 925801) (lf 925801))) (node (node (lf 954848892909928580) (lf 3244399) (lf 738667310071709708) (lf 954848892909928580)) (node (lf 135802102669491) (lf 1144046259834699888) (lf 1044931877956026416) (lf 135802102669491)) (node (lf 51132995510293) (lf 8265060173910305767468) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584210993) (lf 1130500274499485732) (lf 7584210993) (lf 7584210993))) (node (node (lf 15033958556) (lf 12214362166) (lf 8560081961807954444302) (lf 15033958556)) (node (lf 12953559221) (lf 1144052852273938448) (lf 1108015258624950352) (lf 12953559221)) (node (lf 761939) (lf 9372026953419035902006) (lf 761939) (lf 761939)) (node (lf 7986913369) (lf 1130538758212337712) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 11208351879) (lf 3244303) (lf 138005219033198) (lf 11208351879)) (node (lf 130303739076749) (lf 94568939372588) (lf 7305658340891777351716) (lf 130303739076749)) (node (lf 44535120453701) (lf 139650862661696) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 1130494775062216712) (lf 1990887) (lf 1990887))) (node (node (lf 81604190059559036492267526) (lf 3260743) (lf 7305739390291907379208) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 112163272900684) (lf 9002803832771928522790) (lf 12148170899)) (node (lf 44535523139599) (lf 7379481342685233922078) (lf 44535523139599) (lf 44535523139599)) (node (lf 68726792478765) (lf 137998239399950) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118208171532423) (lf 3359103) (lf 792710507613519884) (lf 118208171532423)) (node (lf 1515577) (lf 15033171984) (lf 972878680488017976) (lf 1515577)) (node (lf 9003002018649834406036) (lf 7896026214343152943150) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175136944) (lf 1062939682415673380) (lf 16175136944) (lf 16175136944))) (node (node (lf 3691372583) (lf 15033720928) (lf 891790796914212878) (lf 3691372583)) (node (lf 4228309023) (lf 95668115193886) (lf 4228309023) (lf 4228309023)) (node (lf 2056403) (lf 9371954901322555981888) (lf 2056403) (lf 2056403)) (node (lf 13872483031964266987576) (lf 1130537659237564472) (lf 13872483031964266987576) (lf 13872483031964266987576))))) (node (node (node (node (lf 1597575) (lf 140204511772862) (lf 1130522267014070342) (lf 1597575)) (node (lf 7046750217) (lf 918823944650850332) (lf 6789194534027151147028) (lf 7046750217)) (node (lf 106115557171377) (lf 117659287601196) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832804045) (lf 1080976068271784012) (lf 14832804045) (lf 14832804045))) (node (node (lf 2885787659) (lf 3490079) (lf 8707502788712033533960) (lf 2885787659)) (node (lf 97318524477583) (lf 1080971124630487086) (lf 828752496758816804) (lf 97318524477583)) (node (lf 99135754527527676485877828) (lf 16912449614) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241477) (lf 1130537656016338952) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398541) (lf 3473749) (lf 9002902895471056437256) (lf 44533509398541)) (node (lf 101716973740181) (lf 117660831105102) (lf 9076843010646034153510) (lf 101716973740181)) (node (lf 62128917192781) (lf 1080950779504345118) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 137998642053140) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164998020038606868) (lf 5234778128) (lf 6051198666989325418510) (lf 10478164998020038606868)) (node (lf 417835) (lf 1080959575597105168) (lf 1098986069003206724) (lf 417835)) (node (lf 135804116164807) (lf 1144009971320078382) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664330421) (lf 1130531060959739942) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630814725) (lf 1024065) (lf 10402775120) (lf 4630814725)) (node (lf 15772000427) (lf 783715955963707422) (lf 7231862349700968775702) (lf 15772000427)) (node (lf 97926090784102505085681668) (lf 100067638165556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523603999) (lf 1144031961552699470) (lf 8523603999) (lf 8523603999))) (node (node (lf 42334217805837) (lf 3244337) (lf 7305649318299359805448) (lf 42334217805837)) (node (lf 3288719377) (lf 918839888039215168) (lf 7969885242734605287460) (lf 3288719377)) (node (lf 1044953874296242312) (lf 139654889193596) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986798631) (lf 1130511268005314572) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161207443) (lf 3473761) (lf 6051171644292049518604) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 1080981571400237142) (lf 7969885249331675054128) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 9371729710346070769708) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332567834702) (lf 1130512368188047382) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12819095695) (lf 10940039198) (lf 8707601871202370748430) (lf 12819095695)) (node (lf 2056347) (lf 954875276826345488) (lf 9003056051943247773766) (lf 2056347)) (node (lf 5973385289) (lf 8265105214304626065460) (lf 5973385289) (lf 5973385289)) (node (lf 140204310323415) (lf 972874286937866288) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 1130537662458789992) (lf 4764803079)) (node (lf 97318390292621) (lf 1134993975838007326) (lf 7305739397988488773654) (lf 97318390292621)) (node (lf 98531217785703672605851654) (lf 123157516910646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942181) (lf 9372081028500401651824) (lf 942181) (lf 942181))) (node (node (lf 918828892453707908) (lf 3506497) (lf 9002758780282980319240) (lf 918828892453707908)) (node (lf 132503030849709) (lf 918844288233209928) (lf 1044925280886259748) (lf 132503030849709)) (node (lf 112713566560397) (lf 1144000075715428380) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 1130493675953225742) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1237015) (lf 3482023) (lf 9002749775282748817420) (lf 1237015)) (node (lf 101717107859607) (lf 10469212176) (lf 9076861030542101807152) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 9298113870836938735660) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 1130511269615927332) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1400995) (lf 13422362691) (lf 9076590795872761413646) (lf 1400995)) (node (lf 12685058221) (lf 98966515908636) (lf 9076861061328427384936) (lf 12685058221)) (node (lf 1007711) (lf 9298077853035035983936) (lf 1007711) (lf 1007711)) (node (lf 7986815065) (lf 891813889544077368) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 13356032135) (lf 3457297) (lf 6124949611188743929864) (lf 13356032135)) (node (lf 8707709976289488486540) (lf 1008900880973979692) (lf 8707610890496253411364) (lf 8707709976289488486540)) (node (lf 48933703852103) (lf 117661166649416) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925315) (lf 1130504670667014152) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911371) (lf 3375437) (lf 8707691939896383438856) (lf 96217938911371)) (node (lf 16308920467) (lf 963882476215304259) (lf 8560118003799113007142) (lf 16308920467)) (node (lf 61028331806735) (lf 8855220868584682405918) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792233005) (lf 1062934733740933134) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963857191810515078) (lf 3506559) (lf 7305739392490930634764) (lf 963857191810515078)) (node (lf 4362543159) (lf 85767141687312) (lf 1098979471933440056) (lf 4362543159)) (node (lf 65426915254343) (lf 7896071250339426730030) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 1130537657895387172) (lf 16577896691) (lf 16577896691))) (node (node (lf 127005338427527) (lf 16107044931) (lf 78072708202510) (lf 127005338427527)) (node (lf 8523341855) (lf 109961766567966) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956932425629850) (lf 918844280381472840) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 1130512371275055172) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 90119) (lf 114852565098911132447113276) (lf 1044942876092203076) (lf 90119)) (node (lf 1035927981061849222) (lf 17046986878) (lf 6051207677487115059220) (lf 1035927981061849222)) (node (lf 12819292335) (lf 123155906297886) (lf 12819292335) (lf 12819292335)) (node (lf 6510321693) (lf 1008916274136858696) (lf 6510321693) (lf 6510321693))) (node (node (lf 4899020805) (lf 3277079) (lf 8559919828922833928200) (lf 4899020805)) (node (lf 61026184060967) (lf 1144008871808360492) (lf 7231916400593078714404) (lf 61026184060967)) (node (lf 57729259986953) (lf 13690847308) (lf 57729259986953) (lf 57729259986953)) (node (lf 8929278100447367282850) (lf 85221278613512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95668115988618) (lf 3539277) (lf 882780299124572168) (lf 95668115988618)) (node (lf 29140480991253) (lf 1080976068271767619) (lf 8560172046994641551398) (lf 29140480991253)) (node (lf 53331750412365) (lf 8264952079822667284510) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873101) (lf 698140415546802196) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1269787) (lf 89620801110032) (lf 828739304632549388) (lf 1269787)) (node (lf 106115288719541) (lf 864785690750451728) (lf 1044936276002537528) (lf 106115288719541)) (node (lf 103366625961301253300994070) (lf 8855337970971087274030) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9224480056519836713138) (lf 828753601303609382) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597587) (lf 8523849841) (lf 1130533262130511942) (lf 1597587)) (node (lf 7046897701) (lf 954848888547205148) (lf 9002839851673342902292) (lf 7046897701)) (node (lf 565315) (lf 98967723868206) (lf 565315) (lf 565315)) (node (lf 16980353181) (lf 8855401037858544992332) (lf 16980353181) (lf 16980353181))) (node (node (lf 13624254603) (lf 3309863) (lf 666607517010395144) (lf 13624254603)) (node (lf 855780697969082534) (lf 918833285130903604) (lf 9002839860469435924516) (lf 855780697969082534)) (node (lf 119310502125705) (lf 138552693194836) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547845) (lf 738675560435449868) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389090457605750792) (lf 3539287) (lf 1098953083654373384) (lf 10035389090457605750792)) (node (lf 103916265447573) (lf 139646433083459) (lf 8560118009296671146032) (lf 103916265447573)) (node (lf 62128917192721) (lf 9371909846634584522782) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368016167084) (lf 1130533258775068692) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12684861581) (lf 117660831105040) (lf 6789077437138304417806) (lf 12684861581)) (node (lf 1548443) (lf 963870381587218448) (lf 1044942873072304196) (lf 1548443)) (node (lf 8191327264458147414166) (lf 8855446057362144362542) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041811574325428) (lf 1130537658029604902) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 10000375941) (lf 925761) (lf 1130531064315183192) (lf 10000375941)) (node (lf 26941055082509) (lf 89620801503262) (lf 8707601875600417259542) (lf 26941055082509)) (node (lf 112713432342661) (lf 117659824472116) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038111) (lf 8855401042256591503444) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093899) (lf 3408183) (lf 738665113061720072) (lf 112710479093899)) (node (lf 4362477613) (lf 1008911876090257472) (lf 9076689887159191650340) (lf 4362477613)) (node (lf 1679437) (lf 7895981168451274506268) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 1044920335097200652) (lf 16577781959) (lf 16577781959))) (node (node (lf 10182981046450943836164) (lf 3309923) (lf 6789068428839538032652) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 1135030259721961539) (lf 1044931877553176624) (lf 30239992635415)) (node (lf 16309182611) (lf 9371810775139363586092) (lf 16309182611) (lf 16309182611)) (node (lf 7584211053) (lf 1062934734277804054) (lf 7584211053) (lf 7584211053))) (node (node (lf 15101075615) (lf 11677319203) (lf 6789149494732342476814) (lf 15101075615)) (node (lf 4362575901) (lf 117653516173328) (lf 1108004263508508752) (lf 4362575901)) (node (lf 123709622509769) (lf 9371810780636921724982) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050111280365750) (lf 1062946279485440048) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4764917767) (lf 3293449) (lf 1099008061853302892) (lf 4764917767)) (node (lf 103915728511141) (lf 878297596391964716) (lf 828744802190688278) (lf 103915728511141)) (node (lf 127008023044231) (lf 112163071557696) (lf 127008023044231) (lf 127008023044231)) (node (lf 106994141370981130044981282) (lf 698136016694919176) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25840603766799) (lf 3227973) (lf 7969786148149640167432) (lf 25840603766799)) (node (lf 131953275027628) (lf 1080973869248479299) (lf 7231916401692590342182) (lf 131953275027628)) (node (lf 130306960629901) (lf 9298167905236374257692) (lf 130306960629901) (lf 130306960629901)) (node (lf 131957033566408) (lf 828747553117241358) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 10256777031044682629126) (lf 3187075) (lf 8560036924712169029644) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 12214255632) (lf 9076680890955053170744) (lf 135801968320663)) (node (lf 134704738771141) (lf 9298167914032467279916) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129454063665) (lf 90165322481691) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 125906229502117) (lf 1597518) (lf 8560117990604973473806) (lf 125906229502117)) (node (lf 16980091037) (lf 10469621788) (lf 16980091037) (lf 16980091037)) (node (lf 2056413) (lf 1135012667535769664) (lf 2056413) (lf 2056413)) (node (lf 958521) (lf 1130522266074546232) (lf 958521) (lf 958521))))) (node (node (node (node (lf 1138821) (lf 1139548161054572732) (lf 107762542297156) (lf 1138821)) (node (lf 2617548809) (lf 774708756574732316) (lf 7231862348601457147924) (lf 2617548809)) (node (lf 17114325167) (lf 95669054717996) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 7896161336625625464904) (lf 8389369933) (lf 8389369933))) (node (node (lf 109960357789828) (lf 3473693) (lf 6124958618387998687240) (lf 109960357789828)) (node (lf 61026049777679) (lf 918841538044854318) (lf 8560081973902582349860) (lf 61026049777679)) (node (lf 57730333745221) (lf 131955086458956) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852630117) (lf 1044920334828765192) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175854093) (lf 3178833) (lf 882780301137838088) (lf 26939175854093)) (node (lf 64325255864341) (lf 1144026466477916236) (lf 891803993067012134) (lf 64325255864341)) (node (lf 62127843434569) (lf 864777995108745246) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307900154029) (lf 1130494775867523092) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1302683) (lf 107214061027344) (lf 972854491232206860) (lf 1302683)) (node (lf 12886417588) (lf 819750793317302288) (lf 7969885260326791331908) (lf 12886417588)) (node (lf 119311441748119) (lf 8265060175009817395246) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 891803996086911014) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1409359877) (lf 1040481) (lf 1130537660177088582) (lf 1409359877)) (node (lf 7046832137) (lf 1080971123422527516) (lf 1044916484390387732) (lf 7046832137)) (node (lf 1614019) (lf 11677581358) (lf 1614019) (lf 1614019)) (node (lf 8523620447) (lf 9371954907919625748556) (lf 8523620447) (lf 8523620447))) (node (node (lf 7453250302387237781643) (lf 3391789) (lf 7231799291609604079624) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 1144013272338382900) (lf 7969876235535350530084) (lf 855780147877691534)) (node (lf 128106595131529) (lf 138552827412566) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 792710503452598284) (lf 7449944167) (lf 7449944167))) (node (node (lf 3422724115) (lf 3440987) (lf 8707908112678497615880) (lf 3422724115)) (node (lf 134702591025301) (lf 1008922871206674499) (lf 7305793455477668479024) (lf 134702591025301)) (node (lf 101553901350691461298487312) (lf 9372080983420424912926) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9298240007367613317292) (lf 738675561106538518) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10551816850382935736334) (lf 138549404860432) (lf 6493992582353198022670) (lf 10551816850382935736334)) (node (lf 1564827) (lf 1008911876090232848) (lf 1044943972181082182) (lf 1564827)) (node (lf 9076798001593970114710) (lf 7822284277342989189172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800631) (lf 1130504673351368752) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 138003205701720) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 954870333990141982) (lf 8560036930209727168534) (lf 90671650296583557193433100)) (node (lf 8412634141899923931268) (lf 139650057355316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510288977) (lf 9372081013107238862932) (lf 6510288977) (lf 6510288977))) (node (node (lf 112711552835717) (lf 3391803) (lf 7231871349203642138632) (lf 112711552835717)) (node (lf 62126769446957) (lf 1135012670153392192) (lf 90167336108068) (lf 62126769446957)) (node (lf 59928551661581) (lf 9298023790048298139676) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 85221547294732) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670533) (lf 3309933) (lf 6789140486433576091660) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 1135039055815114819) (lf 8560262124484747264048) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 918828887218683948) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856913489) (lf 747687708499165220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 123158188507292) (lf 12080930868) (lf 747675610851360782) (lf 123158188507292)) (node (lf 4094009373) (lf 1135023662652096528) (lf 1108013059601662032) (lf 4094009373)) (node (lf 123159866687688) (lf 8855446061760190873654) (lf 123159866687688) (lf 123159866687688)) (node (lf 9372058511608756486326) (lf 1098975076504469552) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11208302727) (lf 3244301) (lf 134150821412974) (lf 11208302727)) (node (lf 130304812916909) (lf 900827139401121836) (lf 6494001601647080685604) (lf 130304812916909)) (node (lf 8486466154191170060422) (lf 123158187999296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 738675560167014408) (lf 1876163) (lf 1876163))) (node (node (lf 43432789794827) (lf 3162439) (lf 9002803816279254106120) (lf 43432789794827)) (node (lf 3691421747) (lf 112155421147171) (lf 8560081975002093977638) (lf 3691421747)) (node (lf 1062970472097464460) (lf 9297933719155262193694) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15772246187) (lf 891797947900542990) (lf 15772246187) (lf 15772246187))) (node (node (lf 118208171532435) (lf 3416479) (lf 792710505600253964) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 638992) (lf 8707755016679445807160) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 7379508373079091216430) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506990739632) (lf 972867689868099620) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1026919682161262724) (lf 14362001443) (lf 9076626824669780443150) (lf 1026919682161262724)) (node (lf 4362592287) (lf 138548935098396) (lf 4362592287) (lf 4362592287)) (node (lf 2056415) (lf 9371909865326282195008) (lf 2056415) (lf 2056415)) (node (lf 860217) (lf 1130533261190987832) (lf 860217) (lf 860217))))) (node (node (node (node (lf 1138823) (lf 8523800687) (lf 108862053679174) (lf 1138823)) (node (lf 7046832167) (lf 864776894858919964) (lf 8560027921910960783380) (lf 7046832167)) (node (lf 11806208975238779568176) (lf 112161729380396) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305037) (lf 9372081006510169096264) (lf 15101305037) (lf 15101305037))) (node (node (lf 13422895236) (lf 3408159) (lf 7305550239107557474312) (lf 13422895236)) (node (lf 97318524510375) (lf 954870335063883822) (lf 9076590807967389319204) (lf 97318524510375)) (node (lf 48933703852041) (lf 14362001486) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 85221278859272) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398543) (lf 3375445) (lf 7969885227341442498568) (lf 44533509398543)) (node (lf 93091568007182266614972436) (lf 116561319460942) (lf 8560262118987189125158) (lf 93091568007182266614972436)) (node (lf 62127843434513) (lf 8265060166213724373022) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091597) (lf 1130504671472320532) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 33537050976269) (lf 109964249595920) (lf 1107962482066587660) (lf 33537050976269)) (node (lf 516147) (lf 95662746484752) (lf 972885277557784644) (lf 516147)) (node (lf 135804250415303) (lf 1008901980485697582) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 972868789379727398) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483134469) (lf 8523620417) (lf 138004279394384) (lf 2483134469)) (node (lf 3154485291) (lf 1144000075715338268) (lf 6125057705276382412822) (lf 3154485291)) (node (lf 1613893) (lf 131953073193006) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 1135023662652096590) (lf 6376054815) (lf 6376054815))) (node (node (lf 24740957921293) (lf 3457327) (lf 6493992579054663139336) (lf 24740957921293)) (node (lf 26941189365777) (lf 1080963973643788342) (lf 9002893903664964468772) (lf 26941189365777)) (node (lf 1044945627757707400) (lf 139653010145376) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927751) (lf 828747552983023628) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013707411) (lf 3318163) (lf 9003074032256896827400) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1144030862041055299) (lf 8707746005082144538672) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 783720898397323308) (lf 5839167571) (lf 5839167571)) (node (lf 61030076637231) (lf 828747553654112278) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 86441664369572064459407374) (lf 139651063988240) (lf 738668409583337486) (lf 86441664369572064459407374)) (node (lf 2056371) (lf 109956397858832) (lf 8707836089169320017990) (lf 2056371)) (node (lf 6510288983) (lf 963869282075787316) (lf 6510288983) (lf 6510288983)) (node (lf 140204310421719) (lf 1130512369932877872) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1006706695) (lf 3293443) (lf 1130533264412213352) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 1080950779504255006) (lf 9002803823975835500566) (lf 90673421238057828838834188)) (node (lf 47834058006599) (lf 12214452278) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709958095064) (lf 9298240000213807661152) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 918828891447050372) (lf 3375425) (lf 8560036922513145774088) (lf 918828891447050372)) (node (lf 62126769446929) (lf 1144021520621748288) (lf 8707836070477622345764) (lf 62126769446929)) (node (lf 100344827939109294114947084) (lf 7896125283639350624284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161865) (lf 698140415144149006) (lf 7584161865) (lf 7584161865))) (node (node (lf 954862087519248530) (lf 3285391) (lf 7969732107153134878732) (lf 954862087519248530)) (node (lf 105015777091751) (lf 1144052854756982908) (lf 9003056039848619868208) (lf 105015777091751)) (node (lf 64327135043605) (lf 9371864818334892130348) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856716849) (lf 828752501791981604) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 319523) (lf 13087719478) (lf 8707655914397899292686) (lf 319523)) (node (lf 12953559213) (lf 86871887822876) (lf 135247849963600) (lf 12953559213)) (node (lf 761931) (lf 8855337980866691924032) (lf 761931) (lf 761931)) (node (lf 974953) (lf 882806692436803640) (lf 974953) (lf 974953)))) (node (node (node (lf 13355835527) (lf 3326223) (lf 1130538762775740532) (lf 13355835527)) (node (lf 6936768500368374268044) (lf 107213927071788) (lf 747687703466000420) (lf 6936768500368374268044)) (node (lf 48933166964805) (lf 112163608428616) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 792718755695558664) (lf 1892547) (lf 1892547))) (node (node (lf 81605370651179753903570950) (lf 3293511) (lf 828737103596027912) (lf 81605370651179753903570950)) (node (lf 16308936883) (lf 954875276826345507) (lf 7305739406784581795878) (lf 16308936883)) (node (lf 61028331806791) (lf 783713201815928862) (lf 61028331806791) (lf 61028331806791)) (node (lf 59930564993069) (lf 972862741193359374) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 118209782210711) (lf 3383707) (lf 9002803818478277361676) (lf 118209782210711)) (node (lf 35737953558581) (lf 16107044880) (lf 1044936275599687736) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 8264961095818015064110) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506990739632) (lf 1130533259848810532) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 88859811120685952352403462) (lf 15033172035) (lf 972855590743834638) (lf 88859811120685952352403462)) (node (lf 8523341879) (lf 98966650126366) (lf 8523341879) (lf 8523341879)) (node (lf 1728667) (lf 9298239982621621616704) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 1107986673805738040) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204363) (lf 1148555360443547838) (lf 1044943975603830854) (lf 1204363)) (node (lf 3825606693) (lf 918820090991370268) (lf 7231952420594004721684) (lf 3825606693)) (node (lf 12953559225) (lf 123156845821996) (lf 12953559225) (lf 12953559225)) (node (lf 16980353237) (lf 1144026463994495052) (lf 16980353237) (lf 16980353237))) (node (node (lf 5033271307) (lf 3522847) (lf 9002650693891923230728) (lf 5033271307)) (node (lf 105015240155279) (lf 1135002774548742190) (lf 7969822192339821985828) (lf 105015240155279)) (node (lf 119310502125765) (lf 17046683726) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 1107970729612066824) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398537) (lf 3539285) (lf 972852292208951304) (lf 44533509398537)) (node (lf 134702591025331) (lf 131948912164899) (lf 9076861025044543668262) (lf 134702591025331)) (node (lf 53331750395921) (lf 1134993975838097438) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590573) (lf 972862741596012564) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10478164998020038606860) (lf 10939383824) (lf 6789068429939049660430) (lf 10478164998020038606860)) (node (lf 94905178124558540946620442) (lf 1135002771930857488) (lf 1107993268392165444) (lf 94905178124558540946620442)) (node (lf 118211661586583) (lf 8265096203806836424750) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980628) (lf 1062940781927301158) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 9463472261) (lf 8389533793) (lf 16845226064) (lf 9463472261)) (node (lf 11745452171) (lf 864777994370547742) (lf 7305649325995941199894) (lf 11745452171)) (node (lf 97926681079912863791333380) (lf 105565196386356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321431) (lf 1080987063388209230) (lf 15101321431) (lf 15101321431))) (node (node (lf 81000833945388945089052676) (lf 3162419) (lf 738665111048454152) (lf 81000833945388945089052676)) (node (lf 7583703087) (lf 918839882200670272) (lf 8560181053094384680996) (lf 7583703087)) (node (lf 5302231115) (lf 6346391615862070296604) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 891797947766325260) (lf 6912794663) (lf 6912794663))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 6493893502061884063756) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1135024762163740739) (lf 8560181059691454447664) (lf 1499191)) (node (lf 16309199059) (lf 7896071249239915102252) (lf 16309199059) (lf 16309199059)) (node (lf 110621361578709332567834670) (lf 85222218137622) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14966579343) (lf 10603749406) (lf 738668411596603406) (lf 14966579343)) (node (lf 9224227824150015983770) (lf 963882476215304208) (lf 9003074066341757288518) (lf 9224227824150015983770)) (node (lf 6510288969) (lf 9371909858729212428340) (lf 6510288969) (lf 6510288969)) (node (lf 140204310323383) (lf 972874284790382640) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1108013062084804712) (lf 1543626759)) (node (lf 130304007577771) (lf 1144003926154002462) (lf 828744800177422358) (lf 130304007577771)) (node (lf 98531217821732469624815622) (lf 131953610063926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827459) (lf 108862054031430) (lf 827459) (lf 827459))) (node (node (lf 1171471) (lf 3522881) (lf 6789194527430081380360) (lf 1171471)) (node (lf 132504104607919) (lf 109962102161480) (lf 9003056033251550101540) (lf 132504104607919)) (node (lf 130305886871693) (lf 8265096193911231774748) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957033582820) (lf 747682759824424974) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 47830836371475) (lf 3252619) (lf 9076536751577721241612) (lf 47830836371475)) (node (lf 135802102669479) (lf 10603446288) (lf 1107982273276133424) (lf 135802102669479)) (node (lf 119311307530437) (lf 8265105209906579554348) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584194641) (lf 891802890870751259) (lf 7584194641) (lf 7584194641))) (node (node (lf 1466531) (lf 13423370312) (lf 7231952417295469838350) (lf 1466531)) (node (lf 12685058205) (lf 100066027552796) (lf 1108013059601711208) (lf 12685058205)) (node (lf 104576584825608356753915930) (lf 9371864829330008408128) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986815033) (lf 1130512370469748792) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 7305658333200028598407) (lf 3195157) (lf 6493884492663606050824) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 1080958476085649452) (lf 747687705479266340) (lf 8707709974640019669132)) (node (lf 57729796874311) (lf 123158724870216) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925283) (lf 882790748243132424) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911367) (lf 3391821) (lf 828737105609293832) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 963882483530252364) (lf 8707691956389057855526) (lf 8929043885775664726162)) (node (lf 61028197523471) (lf 9297942726354516951070) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016824881924623630630988) (lf 85221681512462) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 963870386419851410) (lf 1335312) (lf 828739302619283468) (lf 963870386419851410)) (node (lf 466999) (lf 864777994168942608) (lf 1107986671322398776) (lf 466999)) (node (lf 48934106488855) (lf 8265006131814288850990) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 1107975678689460260) (lf 16443662547) (lf 16443662547))) (node (node (lf 127005875298439) (lf 16107724912) (lf 1107963581578215438) (lf 127005875298439)) (node (lf 12953575607) (lf 112160789856286) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 8855355999663247949896) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 107762542051396) (lf 2056435) (lf 2056435)))))))
set_option maxRecDepth 524288 in
private def p38872 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12cc035806d001a005c0d486530382072c0d383bf04ba1db417541a983aa074c0d481a703820efc2f6825d09d2035aaacc27101ae131c27292ad006610faaabc00d002e1a2c966868d04e24ab427280d6aaab16542c785fcaaa713fc967555186c24b4aaa7c67b0f3d553621386950a9e1102a6bd4f9236d16b621884a329ad16ae2d585eb0b59552e03e9452aa9314f42d455478efa1a9c34355458aa21102a9bd5332a6e05a2aa1c6a70ace5362450c42f114155060d194fcaa7f108c0e5553d8fe61fa494e832f25a154ee018802d22a954e6214845f02ce54dea9388f4aa6b15fc63e55338d76160c22f43718d8e01c4237436f86de0eac1b855318d361b8aa97c05f0136002aa96c95f10e954ae008800d02f554a6006817c88d310c4234552792ae221aa92c4b1012d0cf603b846c86730cf41d18338a85b01f4a1655238b2e11a240fc5e70bc2102c40f4183807e023400b80d682ff060c00c817ea2eb076402481e88f4f0e1461f47a3a2e645bc3a791748e5f1e9c33687a28e571cbc335872aaa430ea41d08820aa3f25c4458c95d116137b63c787911bd9547611b8292aa371aac0f855198146034aa8bc77d0f4154561ad8355077d544e05d9192aa23101c1b4550f826a05f2a86c5172a1948063f79200aa1b03ac39a91fc9c37145c29385211c35336605d8cd8a6171ac4359930aaa1704d40ac55098146035aa83d411077e1e1417f47cd8efa1e923e4c7c90cea1f32a82d34926961d149a344d988021362a81c1050476028c13f48c992ca2322a80c7b10f5a318aa7fc279050208ec06a54fd81460352a7dc193031a0352a7cc0a3020553de0ee823b005153d600d8686a9e71afca78c42908b953be214806908bd53b617983bea9d7013c0aa54e980b601749864bcf827a163c2a44ba5850a2e5a5d1cbcf174a1e345d14bcf8f1e1e445e754e792d2218a45ec95f11795396a68890ea9c723bc4b38860a9170064a4554e18fa64112a6fc49908fe3a12a6ec2390549536e27c8bb69e5b3fd41858f2c9237259448d54d9885e12b4a6bc04508a1535634387ff0f0617f25e8ce5117a2145471d496386fa318242cc85912c5534e213843e88b310a422c54d192ce23baa67c5e90bf613aaa66c06d011d532e5b98b6702c62d7a3bfc7ff0efd5326213868d091610faa63c25f077d1dfe3bf85fca98b1e7440754c3826a055206ec6490822208206cc0d9001e0372a60c51f024952fe30e844309d51f063fe86450f82207aa5ec81d06be0ab23ccc18b07f203cc0da47958f321e5434354bb8c8252e226cc23905b60aaa26ac4d50bae1362a5cc7fd296f101441054b58b12509ea138898a96352c44128e58a96732cc65a94b1904e32daa57ccb3196a210463754ad8c4620420adc7fb101e20443be86a10d0d055e0ab801102b500260048005099602faa55c1d900861aa419681ee812f025c0068094a95301b404a54a7809e1132429c00b10a62142238c07b0862168c3638470a94b103c41154a38d3a112aa50c1db06ba081aa4fc40b103952760ed86cb0409526e2b585caa933205c39f54978b2e11baa4ac1db040d524e32581d0a923076c3628204a91f1a6c36f548d82fa522e00f8102a913074c30d81caa90f0bec1df548585e60daaa41c04f02b15206a40937526ee1f749bf5481a9024f0c3f093cea9031fcc3ef93c6a8ff1664238547d83b60812411c7fd104551ee21781d900a200a2a3cc53d0bf951de2509468a8eb25a443f495192ce254277fcf011dfe17f2a39c6ab00a2113aa38c93711d551be0ed8200a8db06e4083546b8efa1f2aa34c6c328c1519e026833102b151660dc9458815f064c057546585360a5c1df492992ae24a2a31c0ab020511ae218846aa8c310c4236545f8d960a9aa29c43128a535b641d8d6ca89b10042124895a89a2252a2ec50128b7216c44d54598206007c0bd54578c8a51563fe8820a8a71b2c23654518d92081a104c1db0411513e5fd81c517c151364bb8938a89708e415554498c3a15caa23c6c7288b10c42385443838e07245eb544188621b2c238543f83b61b2c1045423a8463032437c95f10dd24264bb8908a87b255c440543b887e50ac37f494d92be2532a1cc77d0f3d50de30b84eaa86b1864a19c3e128631fec408542f92d22392a16c6cb040d50ae4a6895f11cd50a649c892192ee2482485c88b1275216e42d890a915f25bc457542790b22492a12cc0d18ea508e0e18bf0a8430f5ca07541f9186259444648918cce2244471481d8ffa2072a0ec18f0326040aa0dc6d526a9506636a81e3251d505e11c82a68dcf19a43e346e58dca19a4373541586e6504e1d982aea82307740ef83bea81f08e413e540d898617f2a05c7fb07ca1c8c4095409801e040aa03c0730205501642d887d0249500e46c888b92de222aa00c433086a17f29ffc77d0f454ff618d93f8a7f70bcc9fcc23907ba0efa6b8c1890c2606724a1c3ed07d635c246fc2ef069d228635384508213259c4504107820e005c084485f90be237a45dc85f1175213e42789430ccd4fde149897b92f622de4ae88b6916b25dc45a53f5826a00a29f9c53d0ae925b64b7896ca7e301ac08153ef91ae4fb64bb8894913b250444e497592ee25d2448c9671285217642e8890a7d7062405b819f27d304949f3c88b12de21ea9f2c4c109d1) (ReplayFast.packedGroup 6 0x46dcac4c29d29210d4e361843125920d4cac455a58cee19e4014559783721aec02e948d8852117c2bc948caa8310a4a999241037253e2a63c4e5089d52de27184dd0bf9525e02392128f6b10bc34e84ab0096113c22884e309ba157c2fe85930ca6173a1a9c033084e04648aa843f0882131c2a8835324251cde21886c1094a525a395d583259e1adca784353808e044caa091b685cb4b2c39b86892b2e49dc10a928b05ca1b0cadb86df255a1dac34892cc85cb52dc969959724ee08549458219253a016c32c92bb2b4a19943b586750cf219cca6392cf042a4a2c10c929d2b4a1dac37292d300b655ec25592ad102e06a434a92d10cc2197432c8f6d1ed20cfc3da924106a60d6417281f7114622a44b488d511ca23e439594f1077e13fc8db95bd853256f2172cf6d1ed20a0c14791b72b7a0efc137841d05c956f612f80a90485569696986891eda4b34347869125a24ab4ad286752b6256eaad9c33f035156c621784ab0ace1e94a51879f07c252b2ad2c6e3095656eaa5bd59724ee086494e86890cb23db436095870dc64b34347869125a24ab43be84ab09424b2495d95a528d61f1c32294b70719565e34486590cb6076c3628205040e1b7c3718283067e1d0cad892d32b2e4a74a50924100b256cc9568033259e205c39f89550116257c43255b38956128496494d72575565e11595b325164b243b584a52b2e4b32ad8c6c503b6081cac3835f259a4a7434895972b6e4ab2ad7c69525a1566602e930a90131e041df436586c60d941df472b8d12197c40487a10f3e0f742a5872b098e10f239bc737259555be02c95aea9af1aecacc4737a9ae1a64ac392d30e6e1b0c37184a52b751cdea6b958725a64aec02e86bb0cca1b1493b8219042a4a74945876b0e6e531e964930b11ee24dc45381a903ae0cfc0fb828308460ba239bc2152516086494e81a9067e1cda4b0c969128a199a433c7250e522024a6347b58d7610a4a99858311ee1ed449b89608e6f55ec0eb92cf25a61aec02e956f011621a443388d5126e23e445394f30e6e07da332d58725a61aec02e84290d321b7c3a1876b259e4a2c40b822b042a4a7493b94a103b6081c1029241067e0a0ca99858311ee24dc4ac89610e7e19943da55878d321b0436f876b251608ac10a929d24ee0d7ca4a54d7a9ae561cad892d32b771f6496455b1ab6e4ab401992c92b6249dc02d8219253a56b43e655b990c6022aad8c6c303b656c410355b78d861284adac69d0dc556ce3f092d2ab630d7cad555af80665534ad6d4e7011556ae94e95a98fe24b22ac3d58729ad542e027950aab2b1ba4aca55a791ee1d0449b8958a9af4aec966959729ae4a72acdc56f065e1e92ab7d2d30d7e075c02e84292af6022c431886912d223544a288f90cce1eac22f54d7ab3649dc10a928b0d7e55bc96495a503511cf640a8f6d0e864b3c37480dd0e7a13fca6b55a5867e566492083612b471f64969559980ba10a42bf959908bd55beab792ccab43028c08248118c322042a1dc6df0dc61d0c25592cf255a201437484cf287555f602381a3014a0974069556faaf6566c93b86bf00ba10a4045886310d2219c430896911aa24dc4b3894511ca214447c88a7110653cc22f957d03511de63bc956f0ccd55f60eb833f03ee0a0cabe924106c24b4c96786e90f56199aabec5792afa04ac09692132afe173425592ad087e133cacfd155008e56760d18154ab37017421481db0d8a52841039241067e0d7c96995330b06566647788f512ce255c4308887011600140b45597a57601742148219045649dc94581db0d8a0814ac18283259e1ba435b845d2b2b23dc49b89590e8e1d02ac9c6990dbd56461438740ab1f0d7c1035579885e55e23e6c42700661104aa685510f9a4b441979212ab1b222c44b558b84820efaac4d2ad094211b2a73d4e711c91f3601984412a9a152c968869b0f99561e3618431094a11b2ac2c5790f89560e14e92cf09fe46daabcc04f2af1560636294a0aaff152c2b48441255955f60b2800b035a0264077810b236d55ee0158033005e484c9568569085e1a74abcc4ab08a155be37492ceaa7b068c02394c2a61710a435d857d08bd05860b080552ade42fc038806d00de01ac95d924124ee4c2c8db953d2aef11cc04b553d83ae10a410d8217253a4a2c2118097095a4b242bf845f11ee23d449b8957114e221c1c6838f067e54f40fb921301ce04b40b25575895a025aab7cf6d1ed208c4117821d2ade4a72ab9c4c10de155c60d1800d003215a40aa55618fc64b420b0c1612ac24a7485f8f6d1ed208bc10e956fa51649dc2118075236e04341c6915503f20d5c1a882e32adb09b412e83beaad750bc4785561846242fa0b0d2ad02c200ec01c92132ac24552ab4c8d511f1559e00680192acb15acab1c32f02b15586037927703ae01c495d847900d646dc985842700aa003400c8017034603540aa84c70a9610ec47588e3126e259c45388ef29e203ac0fb821b042e0cfc94e928b0353108c1c64161a55a01c495d847900d646dc037927700da490498592cd00aa086c10b929d251605840d49154aabf24dc453555d8bda13a20b0c1d7084e026c267843f11d6238c49b8967114e2134477800b29e2117c0b080eb03ed06a636784231eda3da41c7838d05e606a41ad955b8fae4b4a0d4c071012e)) (q (ReplayFast.packedGroup 6 0x4a2c8aa948d025a01d48db86c50852015400d8f6d1ed21ed495692cf062e23c447a896912ae214443f88872a82271c101829b0b264b4418785570291164e362877d0f961f1c2c98820938f015419f81f902ca271caafc0e10015550602a801b0506039c101833f02c90c5e35b84ff29e108ce909812d00ea46dc362842900aa218c434896911aa239447c953325a60c5c25592ad2a6e15e4119854b08821964aa994f0aa6f21844b3888310d2235447c886312d22144214845f02ce116c33180ef00150c5e3629531062d523696982978b060d14a9b4233a42608cc96886950aae1102119c69b0efa1e943cf87cb05e60f84199413381ce05aa05ac69d0d364ab4ab792d0812b4b2c14b90bf2b7608cc14b90bf25964aec21495412a4a025404692c9095e00440158041007e4ab490991550aa202d4ac0813324ee01a435f948d08be4a2c478896911ca10f422084cf0d124b343b586df0d82568a05ac297217e4b2caa08095095e4ab4a9280b4aa83550494e548d8d7e01a40eb800f002200fc8aa810f236e06e4080817b291a0a0c19f955f11ed5506aa0809484670a5c85f92cb046656ee21886c3095211b2abec1db285955462b585d0918b010404748ab87ae09da18bd213253a4b4419c830f188108ce9658297217e55f495d8095096212bc96492ad016a02340088041242615445b8813316e614f42b9861f0c2a2de441d8b74826715e42be9551030102d69648297217e4aec214924100ce15fc09981d70d7e117c478896911ca214443f808d0056010401f921322aa04b42a8800b028e02d421e4133a5764b24920857f00ce4b2c14b8375085249dc0ed86c5040e0cfc1af92d30b5654cc47a82330faa255c45592d1110e25740b488c5026604b418b9213065e311aab4c6bf03ae0cfc1b081f725a622a4ab4930a88a310bc22855afa9e2565e07c952d11e5557eaaf81f6ab0f1b0436f558580820232ac1c03f011955f694e8b6b2a8312c4ad45503895e56d232fc03b0aa204b4220816911c60b964b38882852f4b2c172865f0d860a5c34486e32b6e129495692c90d224b34ac395a2a98f086493b495b885e012ca6349458ad215acad792ac90230cbc332c56b0f49197e332927704324a7495d88112516017414b86610cb2196c4a292c911222044945842300ba0a5c32f86592b0e4b3434792d1129e49042bf845f11ea255c443838d067e05a40969213065e0e3a4a7c3610719251610c929d2576017434486610cb2196c44886c12b0e1b8c96684ab0d224ab2448c423071a0cfc1c78f6d1ed24b4c39f8283080e07dc9fd88a905d623543a1895b29324b3a332d2bb10224a2c02e86649023017411582150226046494e9277236e45540ed86c52942081c920835f2a824b4a35ec4232afa068c0e5838f071a102421fc327063a0efa1a9d1b7021a455214bc083010a0a5c8aa81192b7e4a2c93b81d704324a7421183530d8656dcac192ad2592109c1c6833f128a4b4c35e8811050607dc96788a3112225a436f88e50ed610fc26792cc9023109c174876b259a133c21f942b1021251610c929d03ae561c3e692cd11d6133c49b894f114e204414181f70d724b3a408c2e905c61d0c12292cf0ef31ba43814353852e455408c928b2b7e49dc10c929d0846075c08691b701064aec21486bf071a0cfc1a992d30e7e0a0c0fb88a911aa23e4a99959724811cfe96984231eda0ba4171876b259e527c40b838f18ea0f7441e8849197a204465b435384324a74ac3835b259a0d4c96786e905061b0435f84290846075c7b68f69067e07dc45188a912d223544a288f912b61de422f85790f8a205439f838f0e864fec175435388460b8ca8183dd071d0a5e1a982972b092246213869b0d324b44966877b2a9a1ba444855838d86560aac2d2d30d86560cadd47378346035214bc3532b6e4ab421386c3052e49dc10a928b04324a740418f6d1ed2561c39b92cd25921f344758937128e229c4ac9585236e108caca82eb071a57161aa835b2ad956560eb8743259e1ae414786e90ef207dc39f833f102a1f1aac2c1d70846568414192cf0d7207dcab9c33f07190d4e14b8083257649dc10a928b04324a7421186bf03ae3db47b4838f071a0bcc19f835325a655cc1ac956d05c60bac14187430ed607dc96692cf1152205c37488d512b61cfaab9d2d3067e10a492083730b0654cc20488f50396255c0d1888724261cf6096816886a7086494e838d067e0e3c17986bf0852085494581d71eda3da4360958706b64b34ab682e305d60a0c0fb88a3115225a446a894511f2256c3bc845f0e7a5612194c301064e0ca490992d10aae04b40a44297810a020c36283532516199421895b7255a560c96495a3084e4b3c36281db040a0a5c1038f6d1ed2561c1b292cd04da10840d386e905d603643a184c7087e23ac49b894f0dfe2014968869b0efa55cc3435583894a1cdca989497a5a61f449684665a59e1b140ed820505064aec33295830e561adcaca92cc86a71b140ed8207067e081420380831eda3da411582d302264a748db94a106be0d4405182a124824b4c1df841f2a824aec21895c525920d4c2c088e312ce220c0b4812b025a525c01455c5894a3192aa0c6c503b6081c19f95410b0623d44ab888702d606b4a7c55c38346072aae0c1b9020556fe08c810d2516) (q (ReplayFast.packedGroup 6 0x23bc4b3886111e225a4472821d24ee04b4045829b02c3003403a816106a50a6e04a92bb0d6210a485f8487027615e422f88f512ae221c0b4833f2a7223bc4b38861011623c44b48851043a49dc0ed835b2516080414e92cf236e13fc07089e3001504ee04a90bf2576121c10e927703b608c494e835b25160c741ae807904020a7439592cf236e23cc27f895f10ea0d6c9458095217e087493b807903b608c494e835d04020a748db829b05063db47b4817f030206b400f8011027603eca32810d22aa55b40d380d2863b025485f92bb090e1b3c920831d2b9115961af838c863b02549208565242642fc118929d2abe559c9688019043a49dc1ad928b1eda3da4aab856929060c7419394652b9e1f4c96955cf83b60d7c3648202aaaf42fc04a92412576121c36784b718fa555c2c192d2ab935724964420783b6081c102835128c9557e85f809504624a7410e9277163351fcabf92d28acb4aec58c85652aae4b4a2b2c095217e087493b8075236e003424384292a66160c478856512d20434472816122a9555e04a90bf043a49dc0ed8231253a0d6c9458f6d1ed2555a58cd0bf025a00bc04a92bb090e1ac4214821d24ee076c118929d06b64a2ca3f92d32a66160c47888ef11ea54e44b4896712ae21444308887011605a419f8201053a4b3c8db84ff1632557aa3fc1db28fd548e3639522ab9b24ec48cc96f12315516213868d2a89572e19f957ca807500c20b55c9897654d2ac7c4292b1d571e364835f28d557063bf85fd027a1522adfc27105d556f614e92cf236e13fc63c55b18aae11062138440ab53166caad559b8dda56f2aacc3e1077d555e1af86c90f96080c3c29465083a0e320b0c35b251642fc04a80172aae55640b05595843649daab7c1db2add563e2bf845e86b70d6c85f557980b655e40ed9276924b16142ef892512ca24baabfc7d7012955ee24f9460aaf3016c02c9277248255be1ae942caad31fbc04a554180ee5112a9bc77d0d4e566aa3fc6c92b1d4b2e21886cb28fd224613283be88db01f4a20435b845e0256965835b0d8610c404a8473112211b485f4891a5960d6c3618431012a11cca9895b725a24ab42488891259125562188954a92f10c403d85a308dd4b3630e857488db01c4236495588e611b24a5c41303950d6e1ad90bf2aee02521add2bb012a4b2c242847b25924ab41ad86c524ee25544a549c7835a05f2438c96710e12556965809508e61b943b58f6d0d3a1b8c33a86c12b62525a4a9c95f12a9252e10a928a84671a74119435ba5764b2c04a847b255a1a741ad47cd837205f2380c00f2b810d6e23986e2846715a4abc40b592ee23341cf4095a5960254119870100ee46dc03890bf00f6490403e92770d86015400e894b2592085494595b7255a271c23195a3084e02d43b592cd0d221f3447588e512d224dc4518953128e565205acf6d1ed21b7c33680b50f9604341aa835b22aa55b4a6bc42305d5271ea9887e525a1252e36184a52a624b44448d5230fa24b4a380c07d24ee01c485f8219253908ce04a805525964aec21482330e0201b4037806b248249dc8db86bf11225494964857f08be23dc49b88a703ae108c1c6833f03ee0a3c967489180de49dc03591b725160a1402a806d24821afc0eb8429001a005ca9292c90afe117c47888f712d224dc472887f114e07dc19f834b07164b4c18086c12a064ab43da9213065e4b44aa6854f0d2a00e421d91551043131c39b47b5825a154401d81488e034b2c38080948e7f19cc36f47018e0201cc8db92bb104249dc85f823300aa1cfc96482152516108c1c6894f129655a239fd2bb0d7e075c7b68f692af61ed404581132516108c1c7838d129e0d6439f93fb11220bac3b592cf0dd24b32380c82100fe490495d92770d7e08cc21480550e024b242bf845f11ee23d449b8957114e221ca6b928b03ae108c1c6833f03ee271c0b554d7842a42faa1dc1d7067e57141c381f705060b8a380d2412576208493b86bf03ae42fc119842900aa1c049699533069623dc10a89372516229c21181f7071a252e141873e8e03015495d8233217e208493b924100fe1afc2148f6d1ed250ec22f88f111ea25a44ab894b110e08549458423071e0e3419f835b06aa05a4a9b812d05c60ba490982450e861dacab392cf259a4b44374868f100a1c02a1dc233217e208493b957b00fe3db47b48579042a4a2c211838f071a0d6c1aa953705d21dac9668f691eda08cc1c682e32b8a45541aa838f0d824aec214810729ae0374ab387c525a21a3c336943aaa6f03fc14c81cb07be0efaa6bc6c105c6041c1ee80dd067652363be87c4938f0a0c4a2c1ad020d208685f80792482271c9648075236e08cc36292bb00aa006c4a28821000652341018283259e531e27f9597062d523619f835f29ae4b4a4e3c2332af601d48db92bb00aa20844a2c1132516108c1c681f906be1cfa2b2c02f025a54dc045423384664a74a9295a884674aec85f95ab253a08cc03c94c684674a7410c927700ea46dc362924100aa006c0068019002e3da41198945022604349459155034655c40a9815501aa034c2b2856b04da09c419a84e907560bcc2f6820303820b6c0e54945aaf6208604587b590d2235447c8317259d164e4a2957e846701d48db929d2af610a402a9213025a08cc0458113021a) (ReplayFast.packedGroup 6 0x6340d541f183b207c20f7c1d903dd07ae0ec81ea83db07640f6444d885e1132229c42f08a51bc640086f0901f1fec407480d8ff62032405c7fb101511be218846e85ff077c17f4549886a15220f4c1d903d107060c781c090271fec409444f885e113a225c42f08950a6e03c829a92671b1ca4b48eb80f25602466c1dd2b35230603a95888f83102c3e040dd8ffa0372441c07d287d220621794728e03188ca05420580c601a48d640ef87660eb41b540a187160f541c64095805219dc1024005812a4aec0778005014201b403191b70e0202322b6c53d0b4906960d2856d298521d643888e2812b02549ff4371835a03ea1a4c65b0e81025600284a72592028404a87f30fba1fa494e92d325a2168c363828186c251aa0b5c54b2ac5028604a8349253a001405092410502017c8db806725761b2c0b5806f03b60a74102428186923db213dc27b074a0a021a4c005014201bc1a492c910ea0dc40774875800a0d2496480a100de490403392bb06e31b2c25394608693028400288852b45051e251946081430014920927710ea0284909804100ca03bc076c0710119028603280ef000a0dc425192ad084e11cc7b492c906ea025435981d71ed63d9c0968551259e00ec47588e311d224dc4b38957114e2134441888100161ed40a38933236e02841a481f701da05921a4c3cb068e0d241cf88cd12ee23043f4831292670194077800506e2128c9568427025a00ec0eb80951ed24b2423992cf11c6259c426800b0132220c4758937114e01c4359893303ee059414181ad020124ce03280ef000a0dc425192ad1ed24b2404a8473259e23a44ab88810f6a0c0419f8933042e4a2a499c423071122962ef839f114a24ca1b8c00500ca03bc038837106964b4c32fc6c728c10dc60328f69259203bc1b8800500e2025446280932426011495684270d1a123c32f4f69800a01947b453ff812e00121b8c43106e200129fdc071011d21d643a927686e315e42c0837125a53db67b695aaa59f00ecaa251558346054c85fc01f01a53db60028f6981de2c66253809693c701c4a29495baad653c24aac08d008a12ca4a2c6a312b523be17493f905d5239617482eb1153101c9fd48a59282234a077c09501de1fb4964488580de51fa077c0ef012a55a494e957f25a62214ab0488791aa22a2442c005008215ac197877d2aca055c9ff8811004e00941f386270cd219ac0ad487f881a074a43ac09504364a72428c4c309dd1cae020836688bb0d441df40ef812a1fb4077436780da02321a9c045011903be002957701dd0806035808e81df0804964835324ee484c04a92bb06ce4904ab08095042e4a2cad980052a864ab401d812d03ae025435884290e5607dc45188a9114a25a446a895710a223e4443800b08ba059404c81ad01de4fc48db472b800a0a0c967828f236e16560358593811a003c0824367a59202542c980952b520d9a2c9c3612ab50d9e194800486b7011425694cc865301b41944353800a08040378b1886530604008808c863b01bc046420184024a7404a9595012a001495d8479255a0114239829780de024a100d29d012a56540028201248201b414d829725a50a6e0ed836728a10a5e94e87df0129080694e921325760014096829725a60c7493b806f0536080218ec21b01290a6e95d8429000a076c3648205053a1cac8db92cf11e213fc4f18969011a2144015803f2a5e455214bc429052d080694e809502d708b49454161a812023209dc85311e1001604a90bf04624a74002805d2af24aea002c095217e087493b8231253a001403e947f25a604ec3ee92c882770d6c9458095217e087493b800500fa1b2c118929d1ed23db4103841d02760c9c1c7413b812a42fc10e9277000a01f4365921312aa42fc04a8231253a087493b80052ade49041ad928b03b601f43658205053a46dc7b48f6d040e1074a16833f02c225a409d957b25590586096802f10c622140458165021a06b40e581a722a904ee04a90bf005e08c494e835b25163da47b6821d24ee01f43658207083a55bc920887f06520e3a002c005012a4aec3588429217e121c09d857908be23cc4af887511de259c43088f112d2239410e927704624a740b5807900ea05842d591b70116573c00182832aa603e20b5c0950d9e12ec85f92bb090e087493b81db04624a741ad928b28fe16ac1ae95bd0401001604a90bf0276087493b81db04624a741ad928b06a60c74909809525761ac421490bf090e04ec2bc845f11de259c43088f112d223940028161011600cca9d95712559001604a92bb0d6210a485f8487027615e422f88f512ae221c479895f10ea087493b81db06b64a2c0b58003000a02140b4833f04020a0c14e92cf236e13fc07c416ba17e025418e921325761ac42148487027615e422f88f512ae221c477896710c223c44b488e5043a49dc1ad928b0b260a6c045812b02d646dc086959e82d715e40ed829d04020cfc4a2816a863b025495d86b1085242fc243813b0af2117c477896710c223c44b488e5043a49dc118929d005e0c74964808b02c251fc3ee92d282c3025485f821d02c249da18ed0bf012a04ec10e927703b608c494e835b25160c741a9d2410b2a166c1ae807925a6080414e94a5259e46dc95d84ff102e327a18ed0bf005e025495d86b10852121c09d857908be)))) (q (q (ReplayFast.packedGroup 6 0x108cab980f124221af48a981112812057c07a40f18d66109c03081d7025a00eca0491532b1253244718109109a03c40fb5569aabe11ccacd84a71ec23d9491f87ef2536108cab995e124221af4ab49152abc31acc213806103ae04b401d940922a65624a6488e311ce0424426891303ee1b54071852cab37490c95e80712b06455cab4c1112b35002693b80090222455c253915290d701840eb809708e600143f692bf00e2128c96e9583011a4ac48ac886b0056010404d84cb248a55a490b5599a4f6578493c5565ab324b1e26494c8a58b532448ad4590a59002600488a7a4ea129c93c4009aabe109c21b806d03ae0184af184a7257e454c48a809b0072271ca0488a70256086c0048181253601041b09565258e1f4c96255e380c2075c96a91572af2271aaafd5e3094e557aaf1d2bd09464abaaf0c7f324e105ae01c84cb2a9a10f40b591c0abbf49dc1b3913d00560104265919d0aa210f447194d122aa46daaeed1b729ca14aaaedc06d24ee0d9c8a58011005604440be81ad033157660d1815501a6152c138843b0d224b5aaebc11101ed5756a1f8bc6aba7481c01d8551087a131c264818304e2491aae8c0f722b54b268a492c9240d57262a8843cab83025c25784b1255e001427c95452af648f2aa2c06d24ee0d9c8a88011013655140be55bd8afe1cf2a1ec69b2b0d23a60968551007601840eb9569087a038447188e905ca50f40b287b5067e0c041c455b38c2e195aad5c40b077d56a626486910876534c2a5803b2b3a485a07bc09b0072132c07b80bf0a5606b40ca95a38c960732acfc03b240d03d604d92cf0072132c47188e710e221bc07a80c105060914171559b80c221d40af9408ab3348f492394c904e2131c0c15595a59e00d49075589898e13240c1827125815026213806103ae502243ac09b10ea4b3aac0c57f192d55fe30c880a914f01840eb81ad01e605f40bf812b067e215c45381f682670d0c5b9813303ed55ee2bf8bc6a8e7560c8a581110c9e49cc8a593eb28e5057e0af8b72aaf313f496c54c3865e15c2435c86b22b1271e213809b259e00e44e388e290d7132c01c809b0222109cab389c70a9615444359217017e01040ca94c2aacf109c088809b0996271cab3557184e24a8aab4c427025a1544426956791c610f24e3c871109a03dc09589c6aac71fc49425561835a0cfca65555f895a4aaaaadc5b716e5555e0d18156aaa7185c274527f89fa49faaa3c4c70992035c13892d6aa8b06b407b52dd89fa4b72a04c09b00725022a4bd2a1229e525c94c553ba51e4a1ca4b914ca59f00e496755398d2a1102a9ac56908a154ce9468581252d54be1d083728a5f14bc07c551b808a53ce34e844ea99b13e45b749158d661afc95f48778d821b8a297c52f10ee24529fdc04527f5492634e869b247a492401d954ca497490c2be924aa98b48dc9228217247152f617a813e9ae736540b18d72a95b17ac32b54a78d825232a51c2f9027d25de4bb92a124e2085c9425409a8124b3aa50c65929a5525e01c92cf0d62256aa41d149248a48fc91e86b109f2018c01c895b259d51ce01c92cf0a56516648988e6a8a3227c2ef543fa29215fc8ab542d89fa13e496154158ade2282a05c07108d53d8e32481c09ebf190432b44fb898602ba27acf611eca17f2146c40728290a2e26594d28333018c27c914b24e64fac04d80f710e654b4a1788f30263534c32c94f0825f045c088914c801313e427a84fb257e3d7c7b191532556484493a809b084e4b3c0eb806111c6239c426887110de04c4097800901ea06640cb828b051a2292a04c84d11c521d643a80f6a7ff018c94588f32a5a03dc07d809b050a45329f5d14b099649ca63ec5b718f94b4696891b6a5a71ac4a7852d1a9ca14c2967c4cb29914b2601a8551099610f295dc03510a54ab614d91c2a53b45548da84fd2585455627c84f7237d25de4bb928f042649ea4bbc21b045a49ba4b7c33f02fd002ea1e800a88df1b2c23749698d8611ba433c6a110cd259ea0095c092cb019ca9c495f881652f24aec3cf27d5251e023915492831214a9a493f80e6516249bc06b011924d62179546926310a4a99492f8ff65312496d443289d06760c4819c835f062c0d741b5831606d2403c7f7100d067e0c4819e834306240d0419b8312066a21dc427087510f6213843c836f062c0db41b3831606ca0d8c18b036107de0eb81f688bf10a422f48198ff2206222dc42908b5238624792ce91972384465489f91c2227a449c8e1112524164a0893e91ab2504482487791aa21da434c8d510d1215e49b885691ef24dc47b490392ba240a47dc95d11f521f64ae887c9187259446148cf92de233a42ac96f10a923fe4b788fe91a325dc468491392be244a436c96910d90bc64b382f0909b259c4264667928e199a2efc9350bbd24ae49785de91a724c42ef48d19256177a467c92d0bbd0e7e469839e917f23441cf4855919e0e7a178c8bf05e1002e42a800a909b2134005485790ae002a945c6bf00d213e4a78431780c60c5a93bc06d2b0549062429598867b10c419e521383b2546a5e7c435179d46de03494f29edb1904a904f6b8ff652b23ccc63b0f313da621794a69ecf10bca51495780f2528209fc191027d1e1e3ff878684870774121481b8ffa206a101c1db0405131621984c48357) (q (ReplayFast.packedGroup 6 0x25c239812b2472038c258928d0afe13e45e340e3812e11cc22d8005251623e444388f32a5a1afc03184f90012038c08b828501f607dc07095612989038e04b847308b6001494588f9110e23c4a1786bf03ae018c27c842900124a3c09594c504364a14359812f007e560c00b9581251a12b4943868d0daa4ae4263873701aa482c01d812d0882214c2a580e30b9607dc0e495728d67002404b847308b60014945928f00c623cc48988f1285e13e43da928d095a4a1ca9d868d007e560c00b86d5257214c4263864b0e6e172c359920a8f6b002404b847308b6001409594c509f25602095d28b11e2075c03184f9085201b493b812f27fe45340d6809b2a1e05f4905812b2575038607080fa88b7002404b8473000a116c9379275022e12a403884a324fe49ecac192730ece4fac8a5852d0d7b5164967445b8012025c002845b251250b4002811716dd116e23984a7095201c4251958308b64b5410b928c88b704bc0b58217050a018496e92b122b2026c01c84cb01f221cc438886d121e0304165852c82d71fb494740f18e9e4a4a070c1ad12de07da004c09708e6001400491ad08b646d4102816b237212c425691bb236603848aa80f081c3132c070913c82d7025c22d91b50d7e3b7476d8473000a1fc48d88423071e0c0442684af2366577c8d0857f08be23c4a1794750f6a467402086bd011a44f400c816a909b1fb48dd445b894e12a403891b923761f74a2391c281e31a348db87632571038626384c9030609c48de4009812e11cc0028009096212a425780f124ea49e4939842909f2018caed92370afe116c47888f311ea50bc436952d1226549caeb914b007e560c00b801916e6038490481a30e6e055406984c70a9609c421d869124f90386096803b02ce27bc0708852904315fc91b40f1812e002425784a9096211cc002806101e24af4957842909f21afc94588f111e623e4a17886d2a5a244c44395d722ae00fcac19277002e0064921954710422134aec9214909b50bc03081d7025a00ec42994d301c61a440fb92d706861dac13894d7253d208694588f309f2244caee88450a5903c604b84af096211cc002884d09f21afc94588f311ea23e44899527110e03c4088894f12ca21ac020808d002e00644e38743192e16dca1f88210a51271e002928b11f2221c47a952711e250bc35f8061138e2f440d1873701a6055426382710a96187421d84e90d2217ec2fc92470d7a04cc9514bd180c23aa4753914902662f448a749c78b6a15fca1f924b0e6e1b0426386df0d1210ea435c6bf251623c447c888702222594479891309f221ac3a1876b0c9e14a42649219248e15fc07a486b8d7e4a2c478942f11f2221c088896511ea549c030886b138e574c09980f5241a3c2c7848bd188460e34472838e938f044494588f1285e4b2407a914492cb0184036927706ce00440c0833f03ee0a3c8ad494f8d7e01847ae8f5b22a249dc91e857f02664a6421186bd071a483c19f873c81e30184426800509f2025c239928b11e250bc47989132a5a21b425895c101ee253caad95dd098e575401f958301e2005c39b40f1812e12c423980f0929f0184036927706ce00440be81ad01f60a3cae848e98c96149c5e840f1800a03c42988743178e21ae2bf924b240e1b0492486de909b025c25784a908e6001495587f125362134a168b6e909b108c7b28f610222454cac492770d7a48fc474921081eb1afc214806103ae04b401d885301c22592078c5b7178d002604b8473000a002427c806301e23d3c7a8927b0d6253c447888f311ea21b4a9689132a4e03d493c84ad24e61a34aeb914b0ec61fbc3eb92b924e24a0c2638423071a57140c146d1a4121ace2a5803b088103d693d84550b621f743f4959909664a0c9408423071a54dc4a7833f241256f491b40f180c6001427c809708e64a2c47888f3285e21b4a96891301e203d496a84ad2562575c8ac803f2b06005c00c95a925b609c40c180d3098e068c90b803b087a152c2e5864b039214a43a182ea81eb11cc002928b11f2221c478942f0d7e018c27c845501ea1acc211838d071e0cfc0fb86d50da20a0c14782e3109a21ac25989c7007e09c479892b90fae4ada95cc8f3122623c4a17843b0a52152c32585caa56f131c26494fb25c63ddca1d4f319eba3d6ca1d87d72571271e2118063251623e444386bf071a0cfc0fb828f071e23cc489952d11e221b427c89c7065e3cc4aeb87e322b93cc63f192b6938f4a2c47989132a5a23c443681d700c613e445395d722b5229ea1780630852483c8a8812d01365654429486b895a4b62426c47324863cc479784ad247a520c35e959f2ac91ace239928b11e250bc03184f904364a7c2569497253200fcac1868d00321acca64843b0076152cace920c8d67131c2649571030503d694588f9110e23cca9686bf03ae018c27c806d24ee0d9c008804503020cfc0fb821b051e525c1b080f502bf04443eb915e81eb0d9c022927700da55144e3915a81e3025c2398005251623e444388f52a4e1afc03184f908aa16c4259804506ce1fb47b98f71248a15fc09992a108460e345e3833f02221cf48ac86bd242d0026002809708e6002493d9275114e01c4251927f28e50026002809710d6002407892bf094e4b52078d55f00c255a4abc84a71ec23d9491f87ef2536) (ReplayFast.packedGroup 6 0x198c04b48bf8086023a331c0b100be4d7445f86632782128c25493ab27ba4f540cc876709961dc45e04663a7b249b445f84550afe16ac462866327b9231605884af27564f540cc84cb177d198e02f935d045a088c33148bf80be4d7408e93d4914f1b1434f8353a92a51f40f788a903d903ee35581ee80c30ad45b0405faaee018498f93e100de0d4c902805f2782018c18b84ff11e223cca17952d114e466c04d93d5022203e4141949127ba4b3c07d93aa914f018443ad31f09e701bcac143718d5607b202fc061263e01bc21d8061263e4f8402f923506a648149ea84fd0222278c25184a709524eac9ec93dd11c2132c3a7891480c30dc49ec957700be48d41a9920510ea4f74030806d09e64eac01d8551012e12a49ea93c1251623c4a178441087a1a2434b84cb25c6466c021888784d207b2030c87527ba49b403093c1035301c4add406180be48d41b893d92aee0d4c90280610d7e03dc2bf88f52a4e1cf419f834303524e2243ac37127b2086c1088663a7124b8ca5587e927c504ee096809b006a10a409d80f68b27108c1714371aaee0d4c902805f246a025c25684a709624eac9e093d527ba00ec94588f1285e532496784c72336060c134821125c5017e1b893c100e2017c9ec84a711890dc6020831d263e025c02f93d9095a4eac25893dd27aa0d4c90280630d6211cc27c94f111e250bc967919b0082086c9c4821125c609a419581e880bf010402f836724d9017e020831d263e017c9e08071011e12a41b893dc80bf010418e931f0d7e164c04b847301ee23e4443842306a6481402f957303ee0a3c9f045938b62057422a85ab0afe4c7c9c4836f0686316a1a9c06b06a601ac0468593263e025c239802b0086010497192350d2e08449ee84b109524f649e093d50aa2110447194d1236e196e27b93e08b2701ac14e85928a6301ac14d44f3808a12bc048435386a64eaa276c01f02b110eeac1919a86e30844971829b808602320ccc4ed0bca13ca0afc03b2b9104be38d8770801310241b64003801201bc001812f288246d2097c003001201bc04b8473000a0234008802b008a00fc02091b3227a467426591bf22aa1adc09791bb096246e42a8843d11c6534422c80f70afa4ab48d0412f8d6e4b3c47194d129e2019c8d0829b0302470c1ae87df236103de033958e80070024037809708e6001400184b109521b14257947d0506560c07b81112b0a02348a9915122ae04bc8a2802b09f21adc18b855111e223cca178953087a1104290834881ef0024037800508762dba070c57f2475000e004806f012e11cc00280e109f2018c33188852b06000c97091590d760444a7888f32a5a0dc49228583178d000e331800900de560c442800502be001407084f900c6025c23986b129e223cc4a989132a5a23c4436800900de560c45f84ad01ee14c432588752a7606642e5854b09f2018c35894f111e250bc32d915122b6110400186d08cb713e403186b129e223c4a17809b259e1b4495a41998d6213e432d868d03324ad243ac09708e6001407084f900c61ac4a7888f31226002433188f110da54b40378371117e12b407b85310c961154ac19483110a108cac281d3178e26740d68583114e21d48af40f78e9e04bc07b92b4917f01bc22a895490d7099407ac6ed01e921361ff84248f6b00e426581308e6f22c445f41318a5a2444487942f29a204c2368c063062e0a24acb40f18ece03c2331c0e100c6001427c800900de025c2398663095a560ca4b8b6f02221fbc8ac46b385e60cca331c00901c2115404b84b301f7011418e40e38d9251f2070c00900de001421d809701f6129c2d880e32abe0024239800500de560c96191530e9e0444070445b84821a1a21dd441285903ee004806f012e03ec4aa437186ba51bc0bf828306e106661448740826715bc229412f80de560c8ad40fb801201bca2040f5814a090a071c0e3257e12c495e40e3894e12a496a40e1a59e132c48a4009812e002407091ad235e038c0708009235e001407d811d227a49dc8d091ad012e03d48da86bf040a11cc2bf845f11f2221c09791bb057a07dc19f834b23861b04a3587e5238104be07091ad0012085c8d740fb81c246b404b8009235e03ec071d1b90962038a07dc0e1235a001404b800901ea46d48d784730ed2455407d412b8b6e32b207dc64f25a103d68d784a901c7085c8dd40e18012025c239800508b613e403180e124de045c0719279096212b493d92730d621d9c34694f111e223cca17886d2a5a244c07a85310a5a00fcac1864b098e005c2e587370da1038e002800901c249bc08b845b09f2025c071957b246d03d6939811722964fac04d80390a5a030415c80f881c7045c239806d24ee03d425780e324f503d68a5806309f249cc9f58039033206b4a8792090aa2559c21e866312b5038e08b806309f21ac43b394f111e6244c327853081c3116c031800509f2025c23986bf251623cc47c952d110e038c25880f5022e0a1407d81f701c204acab092428257116c04b8473000a4a2c07a88f31226045c27c955b0ed214c207ac09701c612bc258847308b6001494588f9110e23d4a9388f1285e1afc031800902564a3494392390afe1acc09780f5026600fcac1920b250a005c00c81a30e6e054c0aa84c7065e152c94a869508751ace22d8009000a))) (q (ReplayFast.packedGroup 6 0x1cec9fb8818a7d71b2410153e387b650c29f0c07528dd24ce499846f06d54f7632294b8a7b31a940f648bb852622ec281519b8d42466c39442cb859650629eac1f907154eae9d58292a7831a940f54e178ff21fdc70b53ab913a22e29c4c8b505254d7635486a510254c7e11b82b904a94b8e382815aa5bb1bf43078806a5b30f9ca1852d7897e135a964c1f92a21215e42b8666a5871c5495ec7090d0d4aee367876ea573190495bc40b28a948fe1f2923ea56b17b427752af8d461142956c5f309dd4aae30c880e836f0fd431b81630f6206dc1a788c99192226291fc619247d4a0e03a82aaa4ff25844785273841e4bba936c893123d492e13b92498d4a07ba923c53d0b4d490e25f8502a47f1c64a18523da8b6140a91bc6c708d148d61d682788bb7176c26b5219923615622b0c5610bf90c261848256a42f48442695215828a0682486c6c5040522ee45d890ca423240c447520f898a17f2904c04d03d1481e42d8500a40b1a7c0f551c380f611aa8e0c0bb01ce0adc0da94c1237f21f444d51bd96de2d8c0798b5ea3731a7c4e351b580e64fd28d9c7a50f3e0bccaac51a18822192441151578a2e14848ab519d8aae54e28cdc67b0f49457e35481eaa2b71aac02881eca2b301240f65157a9a655ac8db4f658d563d92438c04d10e145461df87818f020bfa1a9c6ab00a20d4a8a5d47d115252528a4cc9b0a0e32ca8a2c9230b0944f6025844ca273127ca9a506d8d560144229506b809a0cc44ce4f69865a07ba7b2c05108a116462c8858d0bf93d7614e95a09e6315a47b44f09809e50525e8c4d7178f240c46949ef834654624a7c1690af25112438c69f0dc30cac0f7459380f651a2297c69729a50a2e34b828a8883130437842078d861b820afc2f306d902660dc807329f1017e9f0805f22720264015820727ba14bc0af919b0096012402393ab25c648d410782210d2e4c7c9ae86c51182481402b93d5022a022c20e8863278250bc220894f0aae4f649f184a52a61057e10393dd0056003402f91390b264d7410a822b0442046498f938925c623ac028804d24da4eac91a80590116218ca1793d500be44e443a815f2781164e10393dd0056003402f91390b264c7c10792e300a201349d5923510e227bc9e0487180be44e4438811b27a921c602f913900b621c404549e38d86229e25286e290e3218ca17815fa8d24f5425284cb02be4f622c9c05f22722304a4892050506015c04d810d011621844388f08840f00ac006800f00be44e410e822f04524c7c9ae92e300a2013402493ab246a466c24982072782017c89c89e3240a0a7408242078d1a017c89c849304524b8c117935d04624e2410e931f20da41ac5e386cb240a081c02b810d04ce0c9404581eb10c61aa4a1795b127c502669f0805f227241b483580992336229c2c992e30a5e4f7410e8231045e121c98f938926ba3cc49e04bc18d8a1b8a297c05f22722f0429793c08b27017c89c84730452083c9ee931f0b264f0403e94689783017c89c95b7275612349ea48a780be44e4016906d20d62f049e088a7240a015c086808b10c62184436887117a24f7410e8231045e08a498f938926ba4b8c798c07d0d96081c133832503d12f4602f9139021a026c02b8bd125c6083c98f807d29220a0c784c0f909fa4f525e8c05f227200b434f81ed048a03042638bd12756132c9ea4bd18942113a453c05f227200b45e393dd114e4d749ea88c102364c7c107805b04324b8c04593890d3e218c0f7942f065a4f8c36186e32b6e12949d5954d27b12f1e03b805f22720874117931f26ba0a74a4e4bc180be44e44f7c87527a9229e02f913920da41ac10a8221263e4b8c03a88a693c700b4086841c90eb1adc02e802d09ee046c32dc43b29e102669f0805f227241b4835887525c608a41078221044a00c49ee931f26ba4e2446086c5240a0264136820700fa278c9e0459380be44e4297c48127a9107602b865a8133017c89c887525c6083c98f822126ba08a49ee8225271200c402f91391182481402b93e113de10742c981a705d60a0c06980d90e86026426393d5022a13f42978bbf8c9607524f7c6c520da41ac10393e11182481403e93c100be44e44f1c05727aa0454240865a90eb017c89c89ef271221d498f821d042a278a4f7c05f227208ac11889e3a6ba4f74134895a90eb4f8402f913920da41ac43a935d045e4f74453807d00ea4f0490284ff02262dba43ac27304d207b48ba86690cd60c6c1039465002e080c1218357077d196e18b843ba9c6022a139c32504e5017e21d80970cb6017c9ae84b127ba085c43a465ba7aa017c9ae843b0cb60114256809300de4c7c10b93dd0ee61b9232dc05f26ba466c08e89e324da4eac01c84cb012e10ec02f935d08e6129c25893c127ba019c3b3865b0261278e8cd843b00be4d741ad93ab012e11cc25384b127824f549ee811d09964b3c3b388e71226196c29649c7808607b24cec6a903dd25be1ee940e92cb010c03788a692b71a7c0f64663848e132c60b443b8cc610ea4a7c5510881198e02f935d0cc64b8c02183668cc7088c105821f27ba4c7c475938884e709cc0f4443b929e4f0403886630875254e2838b6e929f253c9ec84550b5649b42bf920500be4d749ea84f9022e2f1a4a7c6632336245601f8936918b15fc23e845e8cc7) (q (ReplayFast.packedGroup 6 0xdc23e8fb8806f31dc73b8eb103b23d4c01b873d030a238c7168fb105163ee2716cbbd2a0506160ed8f8300d21afc0ec8f530322063ca6880f72616117c79a8fd30af206141b0820d1f5931de0ec8f5303b6083c7c14bbd8322064cad24bb5851e3e0a5c5c28f298d1cf639e8fb1176a004c00a898b1d623ee4a6784cb17163f2c5de8fb91f7a17c42f486570c9e1d4c7154bbd9f963ee47de83a70be20ebc2f4865728aa193c7178817104a3f4c9718e2c97172ed45de873d0d8631dc7da84b517152ed65de8e770e7a3ec47588fb9023612345da84a51f6a355e02e8d569b170a3c6c54d579f9613dc3a987b4976b2ef473b873d1f623ee42468eb10996046ca678bb499ab205c7014c7787720ebc0c9818f0d8a0a9c0854bbd93161cf45de8fbd09623ec434c8eb11f72533c26589e31f6a11d463b4bbd9f62010c0208f11074e0ee413b8eb1031a17a42fb85b10aa215cc7dc94cf0996305c66a80b717791cf64c5869900a201140278f531cee1cf47884b8b9f7239dc2408eb10236536c771473d8be217dc112820f1f5a3e0ca3f88eb0d8a52547e98f35067e016451d8fbd0b52160439e952711ea49047da84a112d128ee25586e293170ee41d3827d131628ec7e38eb117163ec402880451ea639dc6ab8229041e3f0c7c1869d09562f026abc0451cee3ef40288f53049a17c42fb8229044a083c7e18fad1f0651fc4758fd30b5255c479a4b8b94763ac47e3898b0bf617a42fb84370d22133c2788d57049a3d4c0268f1117163ef42b992cb8aa232225c5c0431cee00ac9658473092611ec5c58fc2a597534c4768869031a2f9405b808b00ba016c02c8fb51f064b2c79a4d578bd217ec21b84f114763ac47e383a7077209f46ab4b8ba8d23ed2539c11d09962e2a51dca73074e0ee413e898b2af2402cab58e93008628ec2f485fb09e23b2ca0e8efd021e2e2c2659038ab13507477e556b94e60e9c1dc827d13160054009956b2b0308bc82a556b84423dd434f85fb077208541158f9f1fda1b14ab586f10d0d55e602880451eea0884749557384423dc2ab8c581183955ae1da85f728fe55343c3556182060aaa6a7ce9700863de269acd3500a201147374d359cfe010c7ad4a7387720ebc539941d05552a8e1ae952a94e729cc5518d351cde559c117947d0d8a3dc269acaa314e6559c110822328fa1b147474aa394e62a8c753822304163b1ca488eaa954717a42fd898b008a13c41d383b904fa29cc6a78a3b008a55847ad84cf1a6a0a1c5518f4eaac30114111820b2ac2133c80394911f15558669a82bd1715353e7bc82230416353aaafc10b1dfd355e2678c1694e7262c1d383b904fa17ec0c885e9032651ec02184f114e6403c7678e97099e092c08c8b8a9a9f3e8ca48905894e717a42fd8193032251ec278898b00860e9c1dc827d14e6398c10a8eab28fa1b141178ec694e7064c0c7824b14e6133c69a8aa302162882551cd350be20ebca3e86c91046355c39d8d4e94e739fc10a8f8b28fa1b141179006947728ecaaf8eca9477091c1258f749443288414482851f4528862fd85f10bd217dc76f82871dfd262e1d383b904fa17ec2f4898b1f8e3ac451084ef1ea6093451d84cd1f71299e1078e7694433ac47e383a7077209f42fd8191031a17a40c981d928f600a42788fb1099e29cc51080b7133528e60c8819314cd262eab083a7077209f44c58191032628e4124824b1d4e07645518028aab713e4aad4aa38496064c0c882491d4e51ec2f485fb09e23aac1dc83af283a0a947518aa3050a1bf45474aa39d560ee41d383af0bd20a94751828528622a8a533c1ed03b219bc0144a39874e0ee413e898b2ac255ac2f485fb09e2507451c4a3b8322064c5388a73005128e61dc8191075e064c0c782a514ce28ec0148a75147255c45384a3b831e29dc5398a3b2ae303cc77584cf1d4555ae1d383b904fa17ec0c8818d0bd2064c217802914ea283c2778a711312142c05c8ec2aad355942579567aace082c1108e72aacf3d3c10a8e6eaacb559411182171e9d55967b8820b1f3555861d383b904fa262c0c881931f3e558401481d92ac955861d383b904fa262c7cf95612acb082c7ba55618cde07b24c5c5fb032217a40c981db005210bc33784f113163b2cab081ed1ee955860c682472ac9262e2f485fb085e13c44c595609423088c763498b8bd217ec21784f1049229cc4c58ebb09923b0a4c5c18d0492284405c824913155586337818d2ac2092cab2ca73142202e44c5556183da3a9a533c1910326299c5328028aabf0924753555ba83a3a8a497c61f07c224baaacc6cb00fa0d4aaa6c32d03d5551e05e819eaa8b1c1c3898686aa77141c30180bd033e4844a96553983ba076c152553782de05d401443318b5616bc29e85d0855b0cc41565535847e0aaaa96c60325ad538e38887050d0d535e3cb879b0d0d532633a86690f49531625e84b529831b0ca2241298592022409454978d4e3c242289483819a06aa12cc5f30bda16a2129c259072a094aa3ac3cf016e067aa39d399224211ec9d7544188ea123487a543f87ce203a96cc62725b150ee1e282b528754b6e86292db043a49f2156c6a903e10aa615683ad055150ee11b8254a85b14dc46840ef81de0a9aa0cc641282b103ca2a54098e760a4a9ffc90311354fde30c9430a7eb) (ReplayFast.packedGroup 6 0x356c2dd8f6e82cb027401b80c3077206441d381931cc63a0c08e84cb1cfe51ec13b8e6f048e059204ec037018606440c9809d1cc605a4737947b030e39fa003c475007214b43da8911000e21b406041879d0611d401c811d0326063c74b875709ee1adc36882f11cce2444487810b285e2544141834929a505a604e83a70772078413b8e63006e091c08e80c31d06059674b84f71719027601b80c30bf606442f885e90bee064c04e8481091a3feca3d8131844213d204ec03713d2262c47080c301661a640c88193013a3afc02e821504423aac753947b1aae38bc75d8743026213dc767409d806e0884016803713d2238406180b30bf617c42f485f7013a13d402e822b08760b6204ec169006e27a44c588e1018602cc34c816503260644a3d8ffb1cbe00b40c3821504563e3c7ed86c528fa525447588711aae0a0c19f8f3b1e321d0c04e4165805a00dc4f4805d087605a401b89e911c2030c059898b045601740c9819128f600b4172854d02ca19748db94f129423e2a32ec4f709f217ec1dc85f1075e17a42fb8193031e0a9caaf46598be20ebca2a906f294e41ca0b2c05d03260644a3d802d0d32061c362947d292a23ac6ab8283067e1d0c2aa87b509ee05947a48e610139155643a900e8a9b0174ad642e580ba064c0c8947b005a3f5c17295b885e31d5c27b852c85cb50bca69865929e213dc7f84169805a00dc4f4898b11c2030c0598699048a091c0b4886310c22194a1794d112260b9416c8193032251ec51c804d05e21d5c29684f71fb63fec78c954d233a40b2178d00f02ca3fc48ce954d20dd0b662fd85f10bd217dc27a8f5700ba0b64475947f1e5e24c47bf42e5845600da16ccf4f251628520b4c03711c2030c059816900ba016c02c8f8f1e7623ac1158fda82d300dc01689e9011505967bc8ff110e23ca2059c5fb032206342f481931d8e3a3c81a901f005a27a4240842900ba05940b482471ee20764a3d84eb096e401c6688ad915ba02cc014804d1e42065eadc8143a85e214c0a1843c82d33b1c7479035203e27a40b2805d090200b42fd8191031a17a40c982211ee20764a3d84eb096e401c6688d4915ba00a402681e51e4236cc0a2808b29ce10f20b2c1910326132c92090068187238401b8191032625a47479241006e23844b490351d1e27a40c9819108622e240ed802900561b2c803848d04423dc40268f2101863d0cae5809e818755bc971409f80b204b4045886105ca253a04ec059025a022c431886110ca50bc43682e5117a534c21e80c1018605a40b282d90cba19842aa854d028a027c04e81970c6e0fbc17888a492d3262c34c8b890be217dca3b92cb2ade278ca3f85a9298a25a2965d469094a36361d383af084a17a42f88657039f06340c781ce97134b2c7398e871cc62e244c58699006e17ec1dc8191075e17a42fb81930426559c73d947b10e2278c2758e7f1cd615cc74584cb0aa20a9c74b82871b194b2e4c58b890d3200dc2fd81910bd217dc0c982150456559c7558f931f0e51ec43889e309d63e2c2b98f0d1f2e132c965530b9f263e2c7a784cb048e35225c4c8e117114b8e1158fe8a48351ecab94b899d1e2e2401b4e2f805a00cc75d4e2d844208ac7ab4d578d8a1b7a63bc031005a3a9a156c04d05592e2610a8f9a9607084c73d4aa39546124c24c8ffe95473a1c2458e7e91c300dc11788e0942b507476d49ed89f2507477549e9823e04647614941856a2e22368c09b021e13fc36848e1806e085c11687d71ce639eca3f8e9e88bf088c737418580ba117a01bc03701ef0e9c0c683af031e10940e54037830a00dc7e18191031e03dc0be817b06ba0d847c188e10bee16c42f885a5086206440c9802903b208447a940f7830a03dc4a085b1032217a42fb81931f6226e478885730aa227b44f48028937306440c685e90bee0554a618152928303dc75883b903220e9c0c68193085e51ec0148277138626e405b897e81ef061401b8fc31d6203dc7c188e1842208747a980431ced03de07b8fb50d9616c42f885f728fe16a4a2240f780563cd42d88fc3031a17c42fb84550d62120c2bf80f700ce169c47888f9285e21a44708e7712822fa404584b9088e02e464548e1808a01047d888e11e21061601b8fc31d62063c0c28a151f6a1ac45818e77008a010c7d88f5308f2089c1088fad1f063ee444292cf15463f4c4718f3529a2019c2c1845e960708c4243821d1f5a3e0ca3f8fd300ba00ac0c7899115463cd4534c43b126128560c2802b006e3f0c7588a69142a39da534c1851f7a00dc7e18043094e3d4c10894531f0528560c88193045208c47a98fad28f61cf47d884931f724b3c08d95ac9323046c7dc473d80ba016c02c8fb51f0655bc79a4185806e3f0c0c88193030a00a40ec81db05173d4c1088f82830b3ee401b8fc31d6217ec2f4842f08623ec4275848b09962b7404684b6806f3ac42fd81910bd2064c39e8037005210bc2188fb11f6a3ee427584cb08ea2b740c28fbd096239dc08d8d56830b16c47dc85f10bd2195c3278b02806f00dc7de83a70772076413b81db0e7a262c34c8eb10bf617c41d785e91f7206147d884eb09963f2c1539455151a2c3c39d8af0830b07647a983a7031a0ed411984ab1e2211442b38fcf06760c4450a8a69016e264201bcc771cee00dcadd8fb4806f))))) (q (q (q (ReplayFast.packedGroup 6 0x534c05f80c10d2a050c1229067055a3c9220ec88108e6128420e9024942708947ba487390e63dd44c8802d0222418c11490551426284647586c50be217dc03e947f28c2511425285a890e702c404d8111132221cca17802d0bf617a427785f10bee418c509956f142201f4365900b28fe5184a2292cf0b52129482a4a13a04a120420e4873a0c603e6478887300ae13f407c82830a9a40942408316942317a42fb888100a21aac836849f13db3da40f7832b0ae926467cf80df07720ebc4c58991055e30ba4f4c473011526461479062931713f483149698c7a06d24a7d45929a524c60c9818f00ea042a470c06b283922f61538106914b17c4432c3af28a91af635e8de890c7218410a8f9309ee3e3a430cfb909ee3ed235ec2bb10923ee47da8f8309ee4b42331cfcb042a3e8a330cfc3090e3ed232ec1870aab13f427c90288a9b01f4a4e444991b2105a21dc41705e322c446d42d996fa2e3405e8bba840b081416c810d02223a1a16cce63022a3b0a102ce671d46046c77941878bf617c42f485f71de63bfc27b8eee82d33be410b8ede82cb06340a4c18f0395051e0a38f83045e3e6a0a3c215043a3f0a01ac18d031e0732005c037001a39dc0058e6700ea00d41d383b902d239dc0a387551d2d051e01a80370016399c03b807500e6027434c8e731d0639dc00683b90be20ebcab381ed1d2e0a9c14381470d8221dc36f84730e323a1ca2a84f71b3a4b444148d9a806b00dc0058e671cee00d474741479cda39cc74185f1075e0ed42fb8e9f06e616bc2c1834b1ae900d603a82171ce5002e73b8037028e3a0c03e8e730016085c747400b9cee00dc0a38e8300fa01ec1d780df07720a947398285006a075c7368e630136015400683a7030e1a640b28277001607ba01acb031ce5002e18085e90bee278c438832d1d1639ac2ba8e9b0aa604b401a8a95001605220c3ce77006e051c741807d077200341d3816984fa05964ad9566828f0274a668e86813b02740a38165021e044c7314165828e027401b81651cc63a8c03a82151d5505960a3809d023a04647434147813a00dc03581471d4604747794147821e045c761409d806e3ac404e8ee302223ee2098c13119f203ac68c413181ce30ca059cf831e6a0ebc1da818f1f5a0da41a18d0b01ce35d204ec06b132239da01bc187013a02cc0ed80370322064c0989035028e10c40148043044600120a3c187026240d481e809d0166076c1728fff1d8600dc0c9818f202e11e436881031de504c604e80b307720ebc0c9818f0262010c5de8168826300dc04e80b3030e04c42fd85e903b60b9427583b9074e09dc16c8a73200e088c7ad4131848a030c0b281db05ca051c098848b1d8e091c7b8413183b617c42fb820502621b2c16c82471ee208b47ab956f28fe5114a3084a70b5108161728147040a0b665088ea6840b047412384cb1ee23de435e82f0830f02cc1dc83af0326063c3628169aac251f20b2cec3048e00120a3c1691d75001e26580068167507405941318bf617c42f485f71d7e091c27a40b3806e288401b8187075e0ee41528165074e04c413b809d031a02cc33c8a651426091c05e8f61151a051ca6740b3816600dc0c3811d075e0ee41528165074e04c413b809d05ca0b642398205170a091c7ad848b1ee108162fd85f10bd217dca34820485cb06440c9842f008a00a216cc037030e0ee40b283a7026209dc04e85fb0be217a42fb84eb2aca0b642548205840a3e3a16cd5650bf617c42f485f728d24c2c102c20b09e9061e09880371d56082c7534165816600dc1dc83af283a0a940b28eab1d46045c27c8ba482cb0ebc1dc941d054a17ec0b283a7026209dc059809d006e17a416c82e509d6061c331811d1e9e081476d86bf09f2026c14295ae85cb0ebc1dc82a505b206440c98045005210ec53682e515bd10ee2f8818d0bd2063c25683498cae0732172c24709f23b6a16cc191032611d40c38045005228845328a91048e45520c3cf5b1dd63e2c12384f9050a34da0b2d41d02c905a61238f5a82cb0ee42fd85e9085e13ac0598037075e0592098c0b3013a00dc2fd83b903220ebc2f4819303b251ec02184eb005204c4a0e8165854a05945108a8f1526132c27c8eea82cb3aac75184f9050a2a4a098c431006e3afc7fd811d0996266a059cec3006e02cc087941d1de5030e0218a38816750747c98ec3013a00dc1dc8191074e0ebc0c982a51de60a144c7898d0052010c13b8005048e2e1204ec03707720ebc0c9818f01860274743901713d240f405982a71f26042c1438ef309fe2e5a059c03711c2030c059809d1d0e405c4f482d900ba06440c98221045600147f0947b11d651fc7ff8f3f208611ec534409d82ca0b6404e80c302d204c40c384cb2ab63afa0c3c9ed1ff504c60b282d902d200dc06185fb032217c42f485f7032651ec09884f7030d0b660c8819318ee51ec717416982ca030c0b48ebf090200dc4f482d90d6e3b3a16cc05d0cb505a6061809d099605a40b28ffb090215520b4c165006e027447080c301660ee40c883a7032651ec13b8168830f08847bc416983260644a3d85fb0be217a42fb8131075e17c4a2a8193032251ec0c6848102d2091c05e8f7919ba205cab38e2d28fe3dfa0b4c193032251ec21785f10bd229d46a580290956112432b8d590442) (ReplayFast.packedGroup 6 0xd0c142c28b050a0ccc1858aaa868717ec2f885e90bee3ed401b821f018613d214bc193032201bc0ed80290bee17a42b98093052e0d0c7de8037043e030c7b743439e3e0e9c1da828b11820a14199904d1dee0c2c27f8aa8852f064c0c8806f03b600a40c7857f165a269c529829711822c740748186852f269c0c68193052e00dc16a94fb01a61c6c59e42979e2215447d8428585162304001413b8be217dc2d38093075e0ed41b489911422084c1a1820d02760a142bf8c5a850b17ec2f885e90bee3ed414584f482773ef41458f6e8167024c1a48065074e17c41d783b50bee0a5c048836900d601c42d3899101663c347cb8edf1f1e15fc09d828b06663d3c7d1830b09fe36da09dcedf0d320ee41d383af076a0a947c1821f1e9e07bc0f6833704ea1e2404e8ba717320d141448658816726442f885f70b4e024c1da83af06d20ee41098343041a0a1415288e102763b8c2bf80b3174d0a161dc83af031e0a2c7b08edb055e0a147bc49919e66084c1068f3505163cba470cfbd04263e5a09dcf8f04263ed2032c13b052e01947c3413b9fca3c5479b85f10bd217dc25784a90ae63f5c2d389911fb5019679b806503ae3f9478a85f10bee024403580711dce169c7ed857f0d7e23844a28fe11d6e11f409d48e19fca3c542f485f70ae63f5c2a884771c1d0d26470818d0be217a40c7834891c3003401f80370ed612c437245558126155401f8043008a17ec2f48a1514d23f5c75b8ff111c213ac7f08a231dcd29a601f8043008a02041138d351a9e3a9c2fd85e911c200142758edb144713f42658c86942b0e9c1da83331e423fa47b890590616238481a8c4509fa3be22aac09305cb15547f482e505163dc4106831d1f350b960498fe905ca3f0c1098f9a8aab024c2aa82e5142a3e0c10d8fac942b08b410b8f8685cb01bc172455581260a2c2aa822704220c747c345559eae086c18e8f4e850b0a3c27f8d7319ed024e1dc83af0bd217dc049841d0aaa01ac037807100da0a947998f351dae3cec10b820b050a3d0c79791b910e252ac7a48a231e0e3d342bb84ff1e7226e62ab8d928aab1074172d583006d030e13a80c28517010c5094207896216920b4c76b0d321ca20a1c76b0d32081a049c093007e00340b28423006d024e20e816901260234035806f00e20a2c0a1952502ba17c42fb85a713722844105800282871a64038806f00d606340c9814314d21b0436f94fb0e36034a049c1690aaa024c17281db14291556351815d077217c41d785f700d601bc03882a5142a0a2c43b85af000629a41058a211f263b7c7c78fa90aaa28e2534c5f102ba17dc2d783af07720a947dc8ee31f6a3e0c7e58fd30aaa0a3c51cc5831b290a2eab2828a942b12bcab4828b85163f0a0b4c6a5142607b413a8a15144600dc035806f02d228e403883af07720a9404e855514d228845cb4a69806e015404e8eb11f863ed47c18fcb013611fc5c5416982d23b8a51ccfb91f26085c81a4a23895e546c38d86e4942b09d401b806b075e0ee403782a5013a050c5108b62828717ec2f484eb006e01ac038809d1f723b8c7588fb11f6a13e40a14a1384d64f62508c5f70bd215cc2f8815d0b4e3e5c7c78f8b1e1a26462bf8551194100c60189038926301040aa465b8d523da220ec18f031a54fa07cc3b9074e06340c980d501b2012413c40bf88f653c2018c0bf012e00c205fc031017e03e47ba84af20aa196c172806f0839196e01880bf095e415407c8f7503b610761088f9e80633a4c498841d1dfa3a4c02b811501f23dd4018902509f2120432d86b720c5262e0c8819303b601f401440bf81f202fc76583b9074e21b42f485fb09d202fc765818d0326262c01f80d4931706340c78e93131654fc7f6498b81f2284a498c0f91eea083c11482251f3e41545088fec883b03e47ba941d00d63a4c03a841c90db09e41b8c5fb031a17a40c980d901a6012c27440f9817e3b2c2fd81910bd2064c024886d06e2409407c8f9f017e3b2c1dc83af12623bf427c898b1f8e0a9408b8ba4931701240c68193131524c605f8ecb009206340c989311f8e262e13480d2926301ac74980f9042a3e7a1b8c0711d2603e47cf80bf1d960dc413482151f8d03e605f8ecb009224c403a806f00fa01e477e8e93204a13e41b882691f8e262c34f81ef0d8a03e44c8822b1fd9264634f8f47204a17c42f485f710e20cb451d8f2520ce15d482485a70afe154c71940f9817e3b2c2fd80490bd203e24c5d5811d250dc602485fb031a17a40c980db06e213a2498c0bf1d96064c02485e90bf60644436d47b01f313a4a7d40bf817e21b407c8e930bf617a405884ef08e61234440900a817f03e474980bf1dfa24c403b902510ea418a498c0bf2b1121b607c8e931eea21b4114905490e70a74498486d817e3bf4058886d1f3e230403a803690db3dd407c820f1d2510761078f9e81f302fc4708efc817f262c05f8e93022217ec2f480b109de0ee41d3818d0be217dc07c807100da40947a3814320160b6413f8881095a169cabd904881f302fc74981110bf617a405884ef01f2402c0a1c4cb177503e605883b903220e9c0c6819305ca51ec5118af104fe02f453a40bf932200b402b8111013617ec2f480b109de21cc7f6906309fa03e4a17886d142608c482a841d2016109c265848d15de)) (q (ReplayFast.packedGroup 6 0x53da6c6d3ef082d35d602584529ae7007c0c047838f061a1a6acc4bd096601c4a224d4f80de51ba6a5c23907ba002c9fe82769a9303440ea4d3581d218ec0da4d0b81ba074a67cc27919ef0c6c1df4cd382a206aa668c7b90d0d31f605d8c778a164b5a59ec6fd1679316e05d8124977708f42204bb58c6e06d25d3c3e301a209f25d2c409077d221e02488869733110c9f24b8d82c618dc0d94b8b8be613a25c4c61328e92df613d827f04720ba259ec0bb04a9235646a88b280130bcc0044b2d847209e258ec3f923812c0e292915695e30f3ca9d4a158d4e285205fc05d017d2316283952c90eb120443a406780ce23123e6c0730f9916fe2df8c7c95bf0f3c53348e187a62382555c0751eb914be01e852e95531aa4aa64aa38076467254ac3d125b92a3e027913884e701241394a8d8862548a330c3230cc104ce3538132931710c44c54a7587b64fda539c627287d29b6257951a88df01f42374a6980a2484a533c6112a8d294e30894032a8d28ee440894504ed28e60a781aa94471904205882294430f141668416942b112c312949694231834a3a48618c2221824f1c5e70355269ea5a81b2824f06d48df812693230b444ae48f9897e18242ef48e18c26067a45ec40518c921ce3918f6a90c7192c0e948618172067a3dac40f10391cfe2088f628e7b0e741f58341082d1af61f582b5046e105c1cf834186820a42270c4db09c217f2331c1bd081e041a330c1370f0104ce02781328cb31964330822f043a4712330d1d5042a473232cd08f2122085c84d4555a11e082c84644f5a35e4714107909085270af41fd8292828f06440c9814688bf165c3e4402da85e00b220ac00d28c1042e039810a876b105456643af8e3603521a2c4ff202d0d0e03a94f885b30074a7a419796ca05145ae414783b20124014413b8be20ebc411402d8d1a534a005c031027603dc005814705b2024c01b807d01ee002c16c8093006e065c0a3807500f20ee42f883af0bee00b4117901f1e863be41a28343055641642d7905f051228e21a2d01f09f240d2016c0f70016051c16c8093006e01d47da8ee3005a13e47dc42d985b23f0c1148f5285b308bcab9400b81ee01940058e771d1e024c22f402d81ee065c3308fb51f861cf411486b11ea653c404988f9013a3ac4434802d0115065e0cb8231045e3eb20cbd2e31f8503de07b82d90d8213d434c8197012600dc00681ef00aa0194005809d0be20ebc2fb958710ee0d0c331874302ca11cca2a83870f92118c2d3886314760d1410a8eb11f6a3ee43da8fb0868b3aac7c98f8f0f6a3e2a16cc4f5032e024c01b800d12b61a640f7801d00ca002c0ec83b50bee0d147e9822b042a3fdc7d4832d0d8a1e1c16c44f580ca065c049800b006e01e403d80730cc6155427a8fb5042a3e3a2aacee3042a3b7a27ac03700e60ebc03c83b9054a13fc6178a2117690b6634c82d8868b065c049803700ca0ee41d7818f068a1b0c36288bd00fd0d160cb8093006e00344ad869903de00740ec83b50bee13d41a28d8c89eb065c0498037001a256c34c81ef003a0194005809d07720e9c2f883af076a13d41b685550dbe1b8c3a182a728aa198c23984a5084a205c43186bd1b3915561dc83af00ea0aac10144f583b21a641da85f7068b0cb43c382d9a57a1b7a049c0490125065e34c80650be20ebc2fb819705b239dc737821f1cf623ac7368e97068651547438e9f102e13d44f18e830b5e0d1227ace9f0fb23a2a16cc065032e0b647a98e2d11d61a642f883af06863de4a2a8f7f102e13d44f187d91edd13d67bf80051ef23cbc2fd85f10bd217dc2d784f5068b160c27b8e3c85b308941108fad05b20d0e1dc83af2b9e4a0ca3f42d9875e17c4a2a8fd305b21f447e742d99fa623ac36295311f96205c16c84a50fb23ef216ccfcb1fa63cd42f885f71f6a16bc43085831c79065eab38f8314ce3d4a09dc057006102ce0288a1280af01942fd85e9083a02cc3528a1304d6012402884eb0276030c439805682771dac39f8168818704ec7478e73043639ea02bc0b314260144024802b009a09ac0f0841d00ca030c1a1819700ae3f841189034832f3fc4118905880af065c27e8056832f3be41188ee680af08142fd85e909d6063402b82d91d8e401c790809b0996109c2468aef032e334a16cc2050bf617a4275818d04620b6475b4343840a00ac7438d351cce398c74b84cb09fa3a3c3a78aa32589030e3528344816710740328297016639ec06183491d1d02ce032841d052e02cc1a483428167019420e829701660d2634c83458ed6355a172c8170ea6390a14bc3451cde39cc1068e7a850b0b941428e8e827704ec14b4345868a089410c8f4e868b3e1c1078f5686873fa41148f56816708c405942e585ca3e6c1078f7085cb08741148f4e852f3fa410e8f86850b39cc1088e6e827708c410c8f9a8187089c1188e6e81673a3c1128f7081271a9413a81ec80cb01940368191031a17c42f4818f02fa025c0e685c70cad0196049806500820b940c685f10bd2063c04b81cd0962195a032c5552a4a0d2404981910be217dc0c98065016612bc25485a70276076c037802906860a5c03785f70bd215cc0498f071e823ce42a882851e6a00dc10f80c31e5d0a161d383b505090d0e03785f70bd215cc04983a7076a3c6480d8ffb0aa2) (q (ReplayFast.packedGroup 6 0xdca807c6db0ee1402e1079164a00f0fd40934fcb80d601bc1524f4781ba3d1a7bac40903a53dc608690de9eb70b4c15e8d7e9ea709d40d54f47905a37d26e7c719246a10920f9c07903e6373c16d823908021fec1ee892f10e63ee47a390070de61c646a582db047210041c382a709b255f47ba80752b0612dc7a98cb305aa386c8724dcf83e6108c80581f300f200d444881cd01ba373a448c7fb07ba189c539889125b1373e03c8fb9201e3dc46ab8dce91230cbc18f88910355373e4f18dcf1eb53dc60f9900b07ba00d403c8873201e0e1c3fd90251fa63dc41328fcb0c4e29cc80dc32f03553f2e7e58f5a9ee301e43fd83dd006a0efc18f8a7300f20f744398f5b04ee278c80d800f001a3dc480f501b81aa53f400b958320353f4e1ee831b1fa5409603c83dd03e621cc80792d9101a3d1c7ad832d047609eca7f803f001a4092814d0b70422432a812c9e3203f041480dcf9b09e9403e8078078a02f3e6c61a500f8e321dca805c41903e5401e229906d009609da7a3c3dd1e8e20320f9c3dd03e63ffe20082db08493dd611c86c51cdd3dc61ee81e51ee107ce0f983dd080a109406e8f7483e707cc1708ff69ff75614020801902a93fde65b882d19653fb61bf8c5c9eb73d6c6d54fcb996e31746598c8d17d61ccc0fa80b922d13dd617080790ff60f74439841b039a06343138a7325b21c341388867064606aa0f9c3dd03e6100c2124dcf996e32cc399941a9aef191c0ba81c083e70f7421283ff00f2073496c871903e6373c6e941f39aee278c0fa837f03e64b926bbcdab1aee07cc7ba4fb987ba1e6c38f880c9b9f20b46e741f380f207cc10193e11a9e1b147c189e31f713e0e38c876e9eeb278c1bf92e503ea3d6e4168da693c70af416a8da680f301e44f1840110fd3b2e1e988609ae308ac117821525f9346e1e98d7093c7278c7ba40af820e02ba4f1c079083201e41ff8d1b03e6278c10193e11a9e1b141ff8403186a33ec15e8eca9a3701e41ff8c5d13c601e42018f5b1f0630d415e8d1b23893e0e0fa8c349eb701e4201810693c7106c03c41fd8c8a505203ccf5b18de3e0c11c8cb507ba0b6c7f68fcb00f23fec7fb86c903fa1b1426c881d29621dbc37994f904ee278c6a54ff7870e0b6c7fb4ffb839a01e67c182db1fda3f2c03c8387196a3fdc362877529613fde11c8e6e9b971eb46e54079831e08e43fe8f1f1152452c71680790e7d3fb67c18fe985b6505a7f2c47922293f3e17983689f973e0c16d8fca9f0732d47e78f832b9e209440e8cb69f073d6c6378fcf1f0632d41c38fe11f6330d462e8c07057a07d40738fb09fc3209406e8cb69fb70af40fa90ca9faf25cc4034fd384c60efa1d7c3af04ed3f3e7ad8c6f1f063f2e1ee84249f8f424489f811b23a53f0e7de8e7d045a3a427dece791f5e08c47e24fb999f63b2a7dad09120fe04448724ecba1223b2c11891d49f63041c8e24fad8dd23ea64a6870293c70cac4f14fa3a11a424c113909a9f3f1b2403a947c9f3703ac64c4f8f80d63e3c0464f978dbe1b0440e4f938d821f1a7c7c00f02013e2e2a485fc9f0f23849f381209f073dd41708f7f996a3de641c8cb292f7427c402909c852b1cec31c829512f620627bacf5b18dd3dc601f82769edf4fac40e4f6983f60a9a7b1c06f29293d8620693f89ebb103478f8e6e9eb720f465a42958e760a52669c62119a5220e9f5888328de01e42d5429581d60a527abc1411e813d4e0448c7e85eb0bd419a4f4f9162226a7a6c73327553d2611c83e10e320b744098f47865a09e27a1c3e11e193d06058819a9e7f1c1c2204da98de609520d7cda91ace08dc0d780dd1a513cee38d827a9e73207432287ca9e6f145c7994f358a1638fa799cd351e5f03a477141298a3604a2794c10723a10bc651082f12875177638c92d8835f4fb407381af0bba06d24c8c0e913213c96ac688609e4350040ad4f1f881e0a9c36491a09cb3211c72c4f198a2e049278ac3ad04fd3c4626485589e1b1c5c7b54f07878e218277ec4570b724cf226ac3ef1a6910e628d843909a9236e43e88db082d3be60f083389cff077c73f4ef785ba08e420787b51cde1b24a0b4ef38bc24ad2777c3ab06653bae400823d077d06be0c593ed116a06bc05a4e0f8c7a383a739c0d11ce53b9e0fa91c69dc7501444d4edf976a1e6471c4edb890e4dda76bc3f903693b3e0c882f527f1356e07f8d5a829b0534a414ecba3a24f849724ec7a4ee07025dac0e707f22ed2761d43b1d7f22c44474ebb8e361db2758c00d2a113aae993821125c93a9e03c947c9d3f50ac3814e9b829605340144e97920631da749c37d18b931f630786fd18f93a3e1d983a50772116a745ccab02c6301a6adc0fd005133b66ad80e919d90bde17b87869d070cd419b804d03d939fe17a80289cf70b8c3bb4e778f320fe49d54347a71222220d7c291068e06ba739c625035533463df8cd09cdf0a9c71682aa9cdb130426182429cd708fc15743718bd217ec1b884ee9ccf012c25e445ba822116c1df4e6385820b3469d4e618092256a72fc0492a310fae1f683ea9c5f01d4a3f4e2d80ea52521f5c3eb1aed388617b83be9c1f039c0da4db782c606ba66fccdf10c238826d9c66d0cd21f2a6cac3bf282208f43434cf987ba33e267dcd1b1b2e03a467d4d1b81ce03ac68d4d93a802) (ReplayFast.packedGroup 6 0x334c0a88d1686870aac1a182a69beb040ca9c42ed86660bb40f647278d4a1c9a6f9c8012b15378e29e85c50c3a110c2b84ddb81d2145c7718d549b5719cc393417382e605b40144d6981ea35961ea944c9aab0fd469a4ce78ffe388266cc2c905aa3592664d5192a6a034a178c61d28f10a5666c8cc901723552149d4590a5107ce7368df2835f560c01f801701a503d60f981d301ba07cc0e98293052a063403c83e10ff606bc17882f3081203d41df43479f6a3f1c086811522dd03d631383e125b229cc07a901a85e3339c6b4823720ce07cc14982950c4e0f840d7837500f24b6453986f3065e06ac05882f11bea378c78683471bb637d26bfc831196d35a60f98d6899cf07cc0e980dd03e635fc4188daa852b07540f9c29307c21fec0d78079083200d40f9862725b229cc197831f19ce06aa0f9c1cd01ba01e40d78c3503e60e1c14a4cd9816e336214ad067196e31743d781f5052a3262149c2931969396e3c5884e829b18941ef814c9be7396c4188df285270a4c73181c31cdb20f46374e639a5606bc0e98419070e3dbc0e984231f610a4e0e680dd052537c62a285fc9a2f0bb48ac8332835f06bc06e8d169b2f4ffc63b42ed86661aa419b41af996e365c41882ed035e378e4168df0835f0bb403c81af068e35fc6a0823707be3c346edcddb1ba2378a6cbccb71b2e32d26e8c3fb01d61cec31c850b097e22ea6cbc2ed1b1f20ac6374d2987a20954a8f8806974b0bcc5d243479cc60d1c6bf4d1783a60bb60d781c3180e06bc1ef81c31b1e101467d8079084a0bb41588c351a52307a62dc23720c50bb60d783df1b1e101421282b105da070c7868cfb297219146038c351dbe226c43e8079183e326464683418a16316a176cc3520de0bb40d783df0682101421282b1038608dc6038cb301ce345a69dc335077e078411a825089e3039c2784d29846e32cc68bd063193113c67a68e0e868352cc176c1af0386301c0d783df1b1e41bc1a0807909e23434a5c82ed0c8a062c65a8c350fee0f4411b83f91dbe22741cf44f1831606bc1ef81c31b1e101467d9049056241bc1a08079196a30d464c8d970fee0f4411b83f90f3202c405d8897191a2154a5c862505da17b419a915b09e1343619a86a51d05295631c93f492fb25f440c4341835e0f7c0e1818d0f1230d41a086a11a561ff4202904928220ac40838cfb29722074314877d20de08dc69d8d2914aa405c68b87072a8a33443648fed1dce343269dc237031a0f7c3fe94110d421e2403c83f9036a226c45b829113f234ec38381f519a231726d3c1ab05b2543a1a0c341035e30d403c8d8f01621e2469d8625256a52e26cfce6d077d363e0d78c3500f2070c60f82b71b1d0d0603c81af186a070c1a082b11a56101467d8d97996a307c6038c9907a208dc1fc90590f3221e4456889b0242093c45b91689b1f01e460f8cb7180e08dc0738c990e7639da1a0c1af186a0f7c0e19049084a0ffc1a04d3b996a307c64682b7046e405a695d13919690d066958079196a307c65b8c5d180e0adc11b83d10316039c1a08f2899cf03d41df41af835e2faa1a3c2c1056e35020d7c1d519ce06bc1f08347125e203440786f30c46363a673c0791a76339c6d382d1016e06bc1f08347125e20346cf86f31422223c458825303c20cd41d5915499cf06bc1f08347125e203478686f319ce363e83783cf016e0adc11b8cdf1acf3afc12a4ce7868e06bc1f0880f0bfe20343798f0d125e01e469d8d8f016e337c447890318ee365a0d7cbeb03aa30d41ea8189068e01e491a8d6719ce0f3c15b823724820bb477c8dd11ace08dc15b83f3016a1fe40d78e5a9df30f3c44488ad03363be41275241879e0cd419b81e10282490291acc3507aa0d1c1e9906f016e0adc11b8b89111e22c412781e1066a0bcc91a5273846e093a920d055033548d60c487f707a641bc05b82371712222444788b1049e078419a82ed016a0fcc62e4ef982823be2909c04b2a31470632381c0a37f179c2fc84e89ad301e46a088311ad10d1e1a381d4a2970b8c3b9505f87f603aca044347868e3e6e06e81cc868f2fac8a5879d07aa01e461a8f9b183e417c1a3519d899214ba1a3c237056e328c65b8cb314220fec3998346a0bf02dc1e78237056e3c3482f8cdf116a223c43e88b10242093c65b83fb22d3083c14851578c3a13a26e8c2f31ba145561738424a2970734149913f8c9252e2149c29317d5405e1e88a952a3e2cf2149cc3520de405c65a82371712222445a8c99196e1cec1495139904a32da848c64702ee0702839c6c70f8d41be03c8c1e86831fe41a0506787e60fec6e950638e6a39da82fc8ad11120f3c05b8cdf04aa1bcc7b5505987f24fb40da862928a9337e1e78a1119bd16263d885370b6a058c2c443418682383a82acebf049d0d0644b889b10aa22dc1a0504d844e4bba7ebc8931fad412620284249f0f02dc7c34d2b87f20fec69550438d421a6c3b64ce79ace02dc6735039a19a42d411390d6a06b17d42f38572a053046c8494e59846e22c412741f3857a0b2469d407983e6342c814807910623962814c1f300f23d1e6f88f4703a501e603c85dd205140b628580eb024940a60f981d4a04b1ec429b89a78c6e269a6c9cd93251e49cc8744d93a0520874114926e837706ec0b9816d1b25407e1b3958300de)))) (q (q (ReplayFast.packedGroup 6 0x48543e087bf297217843fe818d06c6504415783b30482544495e817d003a3dfa95ecff7258a1ff4202818d07b250440138f7f82b63dfa0accff7080a4b141ec87fd031a50440ac801d257a3dfa0acd2c507b23fdc202921529161ff40c69411020653e40078023035605647bf8a730e161e52900d2c525b23dfa1b1c36328c93c8696283d91fee10142129215020e0b9c6598e07259621cc3f84d07831a341a745ce8b18b9392e08391d29a0f189c79048c99192341a6e0c6a90f4136ee6dd8e4b1b8136ee3c78dba8fe320e465a47ed8fe2479c3f691e48fe31fc490042d9a00e0b6434351e9a42a074a8c2d18525c61d6487e810d23d14b8e87d810d23cd46168c28759230505860358160a5bb26740f786a510193ace0078eb2a5af003c00681029f471a7c7cb4783a8021e0c2fe42d985b2008c0804e139f4608c470952d1a362479c1148fa2a59733ec29d91e282d705ac94652c5a42a073295ec70b02b5485606e8ff6a2e30bbc1a7c3f5069d0c1631c80eb22e10c0e1e5860d242906860c48303060a0682739c3e31ce528e631083e3019628e2945c1ab20d609da941c2112241495e07381269c1f0fec7074503a8b6140a6ddc78d1b75457e8af93c110194906ac280410032056218ac3c3062948d60dc82ae9b733dbc3be8db8a31f150c2fe51798d8e535242ac237079221525d3c71b174d45c639d8502a2df0f3440344ed801e13b2792cf251a6936361bb8d8c9beb008400d8df4a2ab0f941df5139a7ce40b2848c6a70f4941be35287249b4f0f2c6d38dd2a03756345da50078042006c0804fed815613127ebc70d0e3e33427e3c01f003204123e5c53f0f95392e3c88e4a9f6b101ca0b47878a8e1e1a278c2c509e121ce1f288729f27100c1c584248a0712fc28585029b4f05146d34f878e2e202a74bce97111d3dc6010801301a53dbe3be87c69b5322bc6d44f4d8de64f8a79cc3db101d13c61fc84f09e6b1b0c3434eb3801a041239bc40921210c1618583050e6e093a181c3c90605299e98f8ebf14cd0e76183824e8607222444780b511620e74181824e9c571a947154eb183f20a92757c0491ca71a7c0f74e3f84524c9a715c04303dd386e1648f869c2708948dd4e07870631226edc6c51c59374e1e5860d028a06725c6c3f5171936e633487a0919303a46dc40fb80a203ea1a7c1630c6e0d3c46481b29b970b7ca26437998ba0de46244da7a83e0c526bfc01100320232695c61307a63f5c4704d1784fa09e466fc04913393326010801301a927ce2f684ea92d3012402383328e731ce46e58dd28e731ebc3d88e528b7b45fc87b810d23c514e61e28250868345ac7b891d081070f1412a407980f2074c04180f581ba35fa041cc6f00f334ac1f08079010603d41c38cd90682189c0e18a73065e06ac0588cb318ba32646ed8c0687ef43943b190e88683073406e83f681eb03d42008d2b07c21fec03c803507ee10941a082f30f82037414a8df328ca07344078fcf06d616f43cb879b0f7e369a1a0c0f5080234ac1f083f7125e00d404180791f36189c0e192d914e63fb43cb879b1f2e0d04394873907660c8c0d584e50a72215c77382ae90af53e403b806b096d1ce66958a730f364b6403c80f508020f843fd94110f2e0d04394814d084a0ac41df946505da0a640a594b9103a19140bf87cb20361b1c03f8081200d1bee00681548def47dc8c7810d223d17463a4932a8b7b068c68b453b9c363cd471545398ba216f4703937487ef020c7fb4341880219cc79c94b8852b1784a5c40e58c7a0ff40d9408587fa25a2041c0f5080234ac1f087fb00f20b7c7868425006a020c06e87b5039a52e43138a730c8a0cbc18f95c703560efc154823f1d62040a041c0f5080234ac1f082df084a0e1c786892f00f2384c0e180d9052a3f1c6648c1f17d6337c444888f112625d443e8903196e31747578eb30f5e31741fb89f313ee328c6468083010a183464c863911f20d0463b88190a7614e407286fb0dee1ce442b4cc9a0fe32dc7a68f9318ba1ebc6644e139a560f843fd803528223c3407a8079039a189c96c8a730e0a0cbc18f81ab077e08fc06b8015001a535c7da8cb71a560f843138a73065e06ac07a94f9055255f43648c5d19321ebc7b74e079c2638fc2928e069c27145c7095067808a0662831c4730a5d16f665185bd18fd3a4e7498c6ea03719dc73580289a5734ac65a4f7988c212ea736c23f018e13ea695ce6d196a34ac07a82df1ef13ec634c8f969ad31a7c34d83389a5735a469583871a1635a4695838703e534ae69581d301ba34ac0f94f6fa686477427f935e9a5732d46b48d2b083e3dbc0e18f7900f2307c07a8fc706ea1ed4a5c86451f6205fc1e88c0718ba3264655901b1aaa03a40b181b719a6225c92b839d016222bc4028254a00f301c62e8c99196618ec0748517200d406e0bf8c0718ba32ac65181630f1a495a80bc67b0ce61f2a7e3c0791f6b0b2460f4fb1a8d61b043ba4f4d835e3d327c9d177035e43ba7b7c1cd01ba34aa7a6c7e30fca45cca92917099930cb4664907f22f24534442877d22c21f1c10886c122e5332666481af001a43c4a3f877d1f26364a794c5c50a7a3be622194489c2714447094ee7a82a207432286c90f9535a66b48d0b1ad207ca76fc1dd03b60a9a731d329250a09348b54e2187be) (q (ReplayFast.packedGroup 6 0x3a147fe848d203113a62fc85e709d6024c27454dfa9be11cc37295732b17024c73082690ee555ce2fc85e72ae6456c27555738bf2179c38d84eea9bf537cabb955f1d22408c2409036a9bf557cabb94df1d12121c80c556baaf62202aafc4732abe3f6cab941e987760ea40f481ef0d4a09f2aafd56b1e6a11ccaaf9009110255ecac4cf3503b21aacac0d44d2ad355a47ce557b8bf2179c05994ff09dd557eab5847309320874aaf954b1f19557e0ec86ab289a3e52802c7ff0ffa40143ef955f20291f7e3ef87d31fb237048095579a0ea1f4c83847038dd21d14381557383b255ac74086ab0bde10c42f388010bf20ef48bc8ea11e6a3a4474484731eca125474685672ae31f4c74e556f9cea085c73c556baad6122c24984731fb63a22ab5cf352ad63a442398fda9e6b076434f8f34aad7123481b5569842a3f12963c033258d513640087ff08625132ab3c7670e9e3f32ab2c6c90f8955863ff87fd2abd41ce3ff87fd20e52a8e23c8aa2aabf1b1c2cb87c49b831ffc3fd8dc0aab73f543bd8fd09b830cb46e0554f94162094502554d8b361f1279ac8010ffe10c479a5547809209a4a84553b84363e826c4cd890e62361aa32d4651ec954e626794d2aa6b159c3cf552d8b32470a7fcc7dd0fe63fe28cec8010ffe076421786ab0d0d253e2648691129e14ca149d19d09920a4aa91c21720f922fe03788beaa3f241c4498ade92fb18f41fd87990e7622744be551b8e361dca62dc0f318b5541e202882299bf0cb466f5503898213baa7fc26922b553ee1348e60a9df1afca77454f8a9e4402a7ac20d21a5539e11582252521536e30e85708df7006437d54d5875a1092485c90b0ca1533630b955d0cad531e1ed880ca9331ad4a4c54c38c3606aa9f9c6150b864fcaa5ac3db1e1952ce361846888831c2c22052d180ea5242709ce1325a13d4e0c68fd30bce3d4a2c4c6370b113e0e1708f829b1f20a46c74db787ea36da3c3c2fd0f0d027e1dc800b0de60e9c13e402f805e027a35ec8b90d79294e1e78a52926701ec49954a187be3a6c73f833aa477088c1059312a183430491d53278862076c993549da212122c8955497866a3c241995483879e067aa3cc22d0456087c861409583b60252a3bd0e5041e4baa9ffc69d27fd455e2b49156a8cb159c19b4ed781ce3b5a087c3470226043c08b9082a0f3047c08e9078a8a7005c00680d2a89b1b2c34353f78096113a6bac4e51ae94fd6114820f26253d4e1ee832b1ea54b8e9fa910927ee44aa86ad2e32256085c86a5201a40215daa24c3e1102550fe105822121a54ff60ec93fca857189c409541d9b2633dc7e28e791f7b08747c24d719ae23ef2669c3df19a5506e3618330a813124c9cb4ba5831e2e92a02c60712b9500e7b28fc384d2066228cc99b0a32265a6b8cfc3045608bc7f54cd99ae233629ffc04b08a14fd69fa93a108f64ed29fec1dd04f14fde23c9116a7eb121c249938ea7cf1a9439653ab9eca06629c4c6f300154c9e3659544a63f439410c92eaa6171a84aa7872ca5df3a0c33a879ea5db1a6c34f8334a5c708541179316a5971a7422852c5a102437c08e90f694c720bc53152bd87c2535c409523ba51a4bb410790e69ae335c491d8217045a433291dcd7121ae084c87d521582aa0bb2860d21521aa082c86052158442085493c520191020ce265fc0b9197d2626532898d056a2622532c2cd058229924e3c6a5138d47a60bf813e8ac7003c00681008ac3158c2b04d9587ba36528ead3ad2786121c88f51858d46112a6bac6a31ae940e61d583a106753fde1d083329fb701c445f41b3912a06ca7d8c0bb016e33027bfc5b70b76328267bc32519ed3d363fe82f32b553a2e6d994389c0f381c7a68e8b042208a481c4f4d9c0e08c410d90389d1742e410e92709c0f381c745820d044a40e2745d2fd041e43ea703d2a124f608648614da79b4e381c108822921a9381e860821d24f1369e96a912b041e4c5a6bec6a70f3d34c61d983a50675336666c92e525de08c48654cd999b243a410d90de99b3087410c9326972301cc03a8fce94cf0adc6be406180c2299c69882c91721018666c80609ae719d4334879e9a531bf46944cfb8b6e30725c2c0891fb5018603082c7170933b61be8b6699b30b041668c0e996718ac2c24b87802e35ca533c2bd05662e1a4f1d58d1719232605e86f914cd1fc68ad93c122ea066229dc5e91e9a002a1bcc61f0f2a203a1b1c7911b4d0b2e177885482b347a403c8159071605647fb92c5242a32cc20283d9084a063416593dd06f205fc74591a719f6232416d8ced03c648ec9e0920522ea07a4021918485971ff408382992916541c40e41599fee101496283d9031a1ff40ac836313c6381c1658239077e0d4415242cba42a3fdc659840513c61fc47d893c10a7623241658cec8a773fdc2028cb313c6381c3f88fb119b214ea3f8d2c525b21fc2703d2c507b23fdc20289e302b20d8c3fe818d1c0e08e4790c3bf06a20a9a703d201278233647fb840502b23ec44f1921506c6527c1af82a7047e040c0358d9293c7108c0ac436382b23fdc20292c5242a278c0838cfb084632cc41c83631f6214ee8ea874d23b10d8e96c8cb482b33fdca4f8ff70f7e10147038cb3297217849008fb106c6056429d93770e9a4dea1b1cff7080a4b141ec84251e42) (ReplayFast.packedGroup 6 0x40dc0c290410da213cc81d86b10852537c267920906561fac7f144cf8d1a54e4a3884cf2082179c3fd85f51e3a15dc2ab8d5115ee388c37a878b0ccd1b46ad78fbb045e08b410b8e891fc6152e7ca888529c113ce12287df000e022c81b868d29be40ec81f86e90e8a13cc76284cf1d3e54e2279c007011640dc02482691f7608bc10b8e89063a3e520c2c68d29be1aa40c28fbb2b5e221c81d8ec5099e54e4473894d09e60914381903e81833e5410e821b018113ce35481ed1552010c7f183b584623a220c2c22f045a030674494ab1fc5022e00384e90d3e022cad78fbb018241acace90351b823f8c11582131d123e542588bc08183001ca6f84e9011640fcad78fbb01263b143688ef5208203040c28e2f0fa241120c2c7e71fc50306003904109d2022c81f95af1f761bcc3ef94df07760ec42f387fd0bea3e54153828704263f8c4388f1d0aee155c6d18d85152e205cacc408b8d3e001c3ef94df10020eec3ff83b10bce17d40ec903b207e1adc374808b0d0e1b0436290451f2a03047628e6104d23eec1538287042a084c7448fe30a6252ac4388ef520823c742bb84ff137103060eb8691085254e447194d1109e1eaca77408b800e40ec81f86e90fbe1a4434f84e929be1ff400a895b048a022c4438ec5099e54e45898af511ce1cc47d4408b800e40ec81f8fbb0e9600544ad83bb075209f41d8808b0ee63f8c21283b48117001c3ef85e70ff617d44388cdf1e3a15dc8208557100a2cd201dcefb1dca085c77040078fbe13a4a6f88010ff6076401d80c10e86022c83280930d4a1cb4ad78ed1048a3f34265811d000e13e478081851d3213cc82d822d042e3fcc7d294ab110a55e2279c7ff0ff61ff410392c30db638044128e02840f2c4c4128b0c830b11543ff85ef0bea08bc115821520b63fcc7d288eb0d8a38bc2d78f4b258641d42c18afe811703043a1803b0fbe13a4a6f88010ffe076434884c9040e3a6402e803329a6238c47694d110d2061434f8eed09f23c042798fcd023e022a279c69f006613243a194df0ff61ff44438ed1023623044a78fa50c9608647f98423178a363c5e141859d3211543fe905b096e1ac4118821d1c0606147f98fa50f5a565483a42078fbe132434886f3018200ec27494df0bf217bc2f385f5040e416c3b885311dfe567c478942f2a72060c76842078e86537c40087ff03b21a7c77684f909e5030601d84550fbe13a4a6f88010ffe17bc3fe85f503b223dc83284c90a96416c34f80c11f9a1d845848e311bfe1a1c36086c520ea3e9410a87ad1d32081c71340c18d3e23dc83284c90d22537c4438ed1007254e447388ed10de21a40608e9900ba046c04540c18d3e221c76885f90bde179c2fa91b9048a14c477f8111013603022a5c7df007613a447b906509921154a6f86cf0eb638746ff84f9096e13ce2988f0080771f7c27484f70a9600ec70588f720ae1d3c70e84e90fbe11542a584f70076537c70588f720ae1d3c70484b709963b340c184f312b123de40087fb20dd00ee27487df08aa152c27b94df10021ffc2f387fb0bea07643a188f701261a9439695af048a3af401d92c315c22bd425b84cb1d6a08b475c86e1295615dc7938ed30aae2c5a01dc7df09ee024c27495af10021fec352872d048a3af433b803b09963ad4116822f042e3ae47328ead29561b2476987d31da900ee3ef84f7012613a4ad788010ff61a9439682451d7a1a3422a94df1bfa12dc01d94d3285e2ca275ecec91f8a0474003403bab5e1a94049803b00723a94acd8eb50dc208b475c4b2989ee1adca6f88f129e2015414d48f789d21f7c3b6854b89ee20043ff87fb0ffa076434f8b290d3e13dca6f88010ffe1fec36288f70e4a382c7d091b711e22564a1788871d9a00e4265843d29a6152c34a879f20d125661dd83b1054e2562705c4c90e9238724accfa11f921d5c1438d9891ef537c3fd87fd0db6382c4128e0c8fbf13a4a6f88010ffe1fec3fe81d920021f7c804869f11ee4034392901109ee2c9434386c10db656a480a48f7a00223dc3a4901091ef400480884f720221adca6f8ebd12b223dca78805500ba0a6c7404ebd8fbe402434f900109d2537c40087ff03b23bb42668ebd110e3ecc7ec86ad0d8a40447c686e92b213f6640087ff0ff61ff4594c687164b2c944128b289ddb38746fe8af50db61a1a3efd00109d2537cad295a11dda567c47989132b563eccad7900d0eb61f7c80a852d1d7a221c35490130fd63f64ad695951d0208747c6452d899a044429655af90021fec352826b0e5956b6a5587e3202556ae116822f042e3f647408f8d00de51fc3ef9014ab4356ac7ec82312b4156aead286cf08aa537c3fe85311d0212dc10e8f8d00ea51fc80a90112b53205c70655a5a00213dc80855a18a623a02acfc06309f24b4aacec7ff0ff61e7aacdc8010ffe1fec0ec80930d4a3b2434386db0e49566640087ff0ff6076434f86870d821b6c392805e830709a40c15539807254e2793c4c909963c9c0498ea4ab2f15f47d55429a8521942aafc6a92abd56563ff87fd0d920d7c3e346e1809a1b82ac7c8171975557e3ff87fb20d6557aab9c2151f493856ab987350e763852ab9ce0d0e663822aafd0350f3d537e239957729be2204aaf9573090211ec80055739d1211d4740555faaee11cca6f88812abe))) (q (ReplayFast.packedGroup 6 0x1bcc3b6403b8de6001c8ce86ab22b61ff40ec808100760ef4333956b29fe55ec17086db20da12ec195944d0d1e133408d8bc510622eaa347cec91d5a086c75c46678cce3cd43b84667800e4674a6f85ef0ffa17d43bb86c10d8a1b6c2d28667176e381470687ad023e3f52333c68d09ee13a67db82151f210ef601d80810de6001c8ce83bd0cce5624345868f097613a2347c5ef0bea1b0436285a50d1a1a3c10a8fc11f6e3f5427b857d1c751a3e2f785f50b4a3e447cc84f72b2e38ea346d5731f991a2e3b087491f99199e01d8007233a55ec836832b0cce1d240f486c51fe608647d24667807617bc2f3865703050ef601d85ef0bce195c1de44e9800e1aac2fc85e70bea22047b2956b09de35c466f86e125990ef63ad81828657001c35580510bce17d44f642078dc215d2045c08107760ef41d88d71045e507201dc007007612ac379808b2af641b42e481e90eda060a0f4c75b0e92416a0c1c7fb0ffa060c72e882f1cad060e41d94b08117001c01d849f09560204379919d0d5a456ca6f83bb075209f43b8808b0ec208bc10a8f9d0d9235c466f902320ba416c830842900ba1a3c27b86e90ef653c458f927e8117001c01d84ab0de61dc48ad83bb075209f424f8081233a1ab407d94df077a0ec47db8fcd1f8a10a402e84f70dd21d2434594f1163e35c4a0e88f119be1b24aad896080770204379800701f61aaca6f83bb0bf20ef41d483b1076e07644408f652ad6455c2b3833701163cd4a26877100765072045c0072ad6537c379808b0ee600ea045cfb71f9a13dc63c403b823e1d845dc402f8b8a41b2003d4df03b2022c274803b0102001c79a8183040e1534365807d289a1a24354802f053a552ca2284bd0b2e16c40f490050992321c195907109fa3c0a195c32b09fa1f4c83a432b8fa63c120f4d00920ba416c77d9061084e00cc26494d30dd21ad427e877b28e22bbc333402f800e081cabe833f00fa1b2c79a803b0102022ca6f83b1076e1a347e2811f2a96511425e85990b2e17147a2836d005e3c8c026832b2aae07a2346c1d9000e081ca2686a92afa3cd401d8081045e3f446b8835f0fa63f52103c03b000e3cd410386d12ad1081e0c180071e6a00ec04584e9040e40247ce84c90d1a08647f58dc120ba1fec4028bc28d1b001c79a803b011613a408a811b1df6551c7644207800e00ec10e82311f1237047d387e90fa63e64ab08faa8307001c79a803b09d207640c190570d4a56bcac04183807602040038f35040e12f4003803b09d2060c11895af1fde3704ab090690a5b1f4c02f4207800e3cd401d84e9030656bc82b821d2a963e820c1c183000e3cd401d81d91f8a3f2410e86a5289a3e120c1c0071e6a10c401d84e90ffe0764117821520ae3e7447b81830d964b0a003c03b09d2001c10390230a5a409cad781848a5b001c7fe820720461a34045803b010212dc21384e929be1fec26492c71c022b6447182311fbe3704817902b0dd21abc72d42078076001c7fe80330116537c10390270d221324a6988e7129a1bd4122852c8deb001c7fe808b040e409c264803b0066537c34894d311c61a7c21388010ffe0764902895b002a1a1c36286f51f2240bc10c832d1fbd00ee04584e9000e537c40087ff03b200ec34f8f351ffa3a143a28207204e13248158eed0a620a22103c0071e6a3ff434f808b09d2537c40087ff0ff61ff40ec809311ee3b0481584cb040e1a1c36086db19aa40c23a2c00700763cd43a28fb7011613a43a1876111ee409a3a2c03b000e3cd474291b9048a3ff434f808b09d2537cad78887204e3b0434884c92a72239c4a6852d8a5a1d24815452d8ef240aa01dc00700763a148118043011a001c0378f91000e086c7ef8dc10fc640ba144c4fd1de100ee27481d9007614b41448e950d4a56bca26956e8e07085c73a4289851210c427487ff03b2557c38187e90fba41a483b88f703061b1c9614703886220042fc83bd0bde179c0ec904b20a21a943e9917920a514b601d808b09d20eec1d881d920ae402404986a52b5e3b24a268fc509963e7408e905b054e0a1c5ca403b81da00ea279cfc1045a3f9a144c4a71fb500ee74c808b29be1ba43a480ed1d223a0434586af099200ec73c82891cca4b3c47188e7129a244c37f84f31cd214b473a829d0a9914b6740842703ae086c4278e7d0f16370474e44f38e9214b2144c08b1d02132427483bb0762221caa386690d5239a474e84fd0fd23a34144944500fa39d41578d8a8513165c3e98ea08077022c0768e8109923a443a486f309d20eec1d882b109e61dc46c8803b054e35c403b947f1b8255c475040ed808603b201dc2b107760ec4155854d1b220a2401d452d89fa14b237ac6ad0d821b1481590311f221ba43bd81d7109d1b461178fbc8d63010ca6f83bb0bde0ec445f820101223e4477882af00da0a3c6c18b93038203a467a454b8d9e35c2279c283050e153473a44cf926e3bc20c2c22f1f6d03067dd82171f29022e00390191e6a40dc045800720323cd481b81d90d525134060418390021fec9f3408ba0821f4c3f490452ac240ca003c4e90fbe001c0459037030a410436884f3099e3b148ba818306563c7455188e329a21ac47dd822f042e152c74446b1a9be551c77a8317207d060e7f18231045a3a240c18fba899f13a43ef80070116) (q (ReplayFast.packedGroup 6 0x3bb43ba486f8e0618a44fc886f050f5544143486f932e29bc56e8a43163a2a2a427ca7307ce189c3c581ab0cde007400a868110220a1c04689df109b10c421784b48fd71c5c96c47e187ca1c6440647df9ba649b42ae47d5846e03cc73b47d38c3e1ece38c93e28f571c64596478b802a008ca5a85dd01ad1dee1f381aa8ef30e1c426434f85de0dec3d8834e8eb74a54940821521911d1630f85728e071fec0c6862728011ac6179838707fe0da22baca1b15ba02f453741b181be06c221aca4f15f62a5c58e8a78866f0cdc35844338c321fec21984350ae91bd6a6a82768da31b4427f84f723951b4698a84f9239d1ad616d94208d630a1c4ef46af8c323d7a2bac18f0ae91a3652c80e7153906160c2933c8d174d04944824d22d916b620094dc8b4b186431f86568aeb190c2fe4287850e11cc266454b8c8a17f2274c3d520910a1e14384e88a63188c40744e9886210bc2749109222e11d488f44e9886210bc2748481091a4e3a274c431085e4e5c23d93ac850f0a1c218842f09d113ce2498fe489d313a4882847d220d13a6244847722290a1e2488286899f0cb476544cd803a0054047445d85ba25ba1dac0e901090cde218801d002a10bc04684b4865b02e490b432b8ffa1904a004287886210bc24b84852719081e32095b283d300fc7334185a6a2160c92a418386ae1172060c6690ce61ca2045c6191e7100ee028800713165562003c08b007640cc003919d01f6060c7f1832d20821fa43ea80c083071f843f980c1a08a1b0481b408b811600ec06090368117022c00380fb07520edc255823328c9030601d8183018241020c1c08b00763f8c003954307690306367808b000e03ec35583a9076e1e2419b856920da5364abd8d70811700ec00380fb065a4104060919d01161b24a7040c1800e467404586c50305022e01d800722b6022c060903709562204a8d86e4818300ec060808b830a022c0c14185800e12acab54183807640da045c00700763e54ab584ad043a3a2201dc007011655d40c1803b000e467410381e90d9206120f4c0070306081c01d81e90166017c3ee904a83d33fe42794185830a0a1c05981e8850f3e8410d8fee840f0a1c04580070d56179c2fa94ab040d0a1e2f780070d56022c2d694d90bea467414386c90b4a456c0c186cf20da55ec097956700a20cac2668e47099e3f34827822d1fe652ac37090710aa63caa267c08b065613dc26744cd899a13dc80e90310b020d9c79e44cda05641d42be904e8657060c00386ab011616b4a6c906d2af6467414386c90bde17d42d2956722b61b3c0978e3b06561ff47218e35099a07ec6e487b30b6a414a266cd99057a2f22195cfb71faa15f47e04287800e41b4abd86ab011653642d681830d9e456cab3812f050e3edc7c28fcd1f82086c27b8faf1c6a52ac3708fd10aa63c4a143c00722b6060c367906d2af604bcab386ab011616b4a6c8217030a3e447cc8fa529561b8427b8fa70d5e3c3a0f4cfaf04363e120c2c217045a3e220c1c08b0076001c8ce86ab22b6179c2fa80ed030612bc2569057208e02cc0c294ab0dc241742ba8f2320da154c38d81e91f3a3f141dd83b1054e416c3ab82871b4107a682390230bde17d4364905b20c2169427b857d1c6506160458007030612bc01d905701663f142569047233a3fac1098f9d0d921f848304183812e022e01d80070306133404581851e6a56240599056830b001c8ce9027204602cc36284e88117133400381830076022c81380b30309022e0f48007011655acabd849f065641b2045c1d9000e1aaca2686cf01161336003818300761aac0ec8e951d0a02cc29841e98306001c35581d903d2133474285319e6a1ad2266c1e90306001c26695891f6e08ac7ef44cd8a9607a60c1803b000e1aac0ec80b3204e3fbc79a944d2a76415a0c1c03b000e060c0598e950076001c0599065000e02cc01d94ff10ea3b320c1c1e9000e060c8ce86c90d8a1ff43ba84cd045e416c83087570d1513363ba87fd1f8a3f347ea95670d1507a60038183233a1b243628e911d323a84ab384f70eea1ff42984183830607a473c87571d3107a60c181e90eae1a320f4c1830ea63f320c1c03b000e4674a6f818303d213347e480931d6a21d47e644cda9be001c8ce818303d200ec10a8fa11f4a024c43a8eac83d30eec1d88e791cea3a441538e9909ee0a1c6c186db1b31022e04580fa83071b3c00380fb011655ba01dc0070d56076401d8183099a07a435a86b11d091ad673c8e91289a1c0a358c183007613340f48e911cf21c0c266803b03d23a443ad80070de6060c8ce87fd0d921dc474c8ea10d1713dc298c8171c8507a6003915b0de60eec1d4818304fa13342f783b103d21dc434585310556199c6cc8bc9057a3b940738ec71a391a2e076902b03061334379877103d2001c35585e70bea1a2c25184ad20463edc80e84cf045a3f7ca5586e1205e3c6c2ba86af8aa638d2267c0070d16128c02884fd099d1a2e7ed86b0899b001c0c1803b233a1ab4a6f8f350d8a1a2c266868f895e025a333c4f909ee3c02266ce851cf23a6473a86e909ee0a1cad391b6830700ec00386ab29be20043ff81d92ad653fcabd8183095e3cd47428e651d3213343a484f71dd9060e003957b20da55ac2f785e703060ef62e4865683070ef43af8182877b) (ReplayFast.packedGroup 6 0x35d422986a71025270637580a70989005600a91b493730054a5049b7802a36524d6c0152579268e00a8e7e86f300541bc4997802a3a6a4bbc0151fad05ce00a817292df00546ad445b802a116a4b4c0151d1d258600a8cd0828f00540a3495b802a4b0a4a6c0152a6d240600a94e291ef0054aa248c9802a535a462c01529ed1e5600a879482b700540ad4687802a1a1a014c015005121d63b595be90df15a4a854725808e27ba1b6c0450899038e071836d28dd0c46003872506223d62392c007044e086c7a84311844e08447c4430f90021fec34c8724861b001c1868f591efa0c3c785430d9e5a0c341888f168e07001c3818f551d6a09347e4486b8d8a3d8a432c007044608bc738484d800e08741148f508eb31ffc3fd86a72a691d1e1888ea48e07001c3a387031eed1d1e12482471d991c0e1258ea88cfb082c1108e748cef001c7c28f55041e39e2337ce151b12360a2fac5ef0bea23acaca85ae8aeb1ffc1d887fd076e0dac1b486c12a99146633487c4899b14f42e1857088f31fec21ac53b077d10ce00a840704720bcc4548ecf0326027c4b4802917223ac219bc3b3074a0cca195c1e304a50a2687a90fb08fe43da104c015028e00da0c3c0112a51008e48d8900802b005401189f8802b061c2198337002a194c38181ca830f061c3fe954e830f0cdc32a8653280208240c7818680470054011420990ca0caa093c6411035008e4b0886e803b1b549ef4015851227e4093801510d610d400e80230206136410481cc886b44fc462415f87fe057a218c387290910be202887485ff10047f4415f870e057a13ac27525224a8c11590c484eb09d487e8221265109d6a73821f21d502564bb8095043e088c10592fc812b3aac106904c8123101440e4015802a0a244fc8091296a2532048c28904e9005614489f905fe146417f86770029009e10f8004802b0bfc144867d0cde009c00e8015004610bc39687290eea0b7c21a8a1301ae024404a8005109a15d44b7442f899a0bfc218842f27624e6c9e4847915ba29bc00a802301ae544c4cb44cd85fe1bcc3ac876d099a1d1a3acc2ff0cef19dc33786e28e8f29bc56e86f915d10bfe337801505fe1d1c0f680048e8f256c33e866f024e1ca417f8015004623dc96c80db0e8e4f449e491930e9a2c2454080bd145d1d1e47b867d0cde049c39493e30bc252e496c82ff085e10c44ad84b30b620a244fc87470eb22d54540862f049a23223a3d3cb13461d1c54049a3802a008c12680d7232123de093828911ed256e093866f0cee1b7a093c28913f2049c462c28912b627e2333c2a103050bfe14482ff13f119761dd88c485130cdc32a83370ca60a221a2c47f09324412144c2890ff614eca004289838e52ec19b801d0046194c08181872802279c1448667207e13fc77a4289886240ac1449018830f008c00e8103164a10c432e8187068a40f24cdc005287e51da4c7c2210416088c86b498b800e09da4c1d271250a085485c496fa2ca08448c84961824e258228cc5190a3e148c56e477987aa1de24b0c849105e2b5a4adc82f1415256616481e322991336266884c929b049c417883b16b524f6a358822921718b432848f790d627e213ac27513f1232651783cf0c0e242c0cf48c5800e09e245fc3cf1191225600383bb07520b6c13c487587b61092438cee3036916b616d85ac90df21244228acc90d727fc41f8a0485db0bcc176484d886210bc426947308f2213e2439106909b10c4217938d09e64eba346c651120624f2340c8ff1189049e340898301ba1e2c4e0868d0046007408186770cde005442682e105be07b4a3e82df05c20ac443580e9109e049c1fc89cc909f213c8e5486b952629dc07383f9046e21c4093889b116e0a44427c20f000921363468023003a040c426886b15260af407383f9024e0204427486b803a008c081884d002a03a404689cd109f19dc00e884d28fa19bc00a82bd09ea47140f781f509d2275a426c4050f6a0aac154947f074a41223c5c0dd10c51bd62118e068d1b18b43188a4a8d0b2254328468193ce14544c142ff85fe2bd428a899a89d30e1c27442ff8a3e141c4d14275908a27fa104c43504ea0822143c3f924ad09d643986770cde007400a81ed05ce51f40e1868c841310d496c862707ce06343fd867d0cde1ca40e1884d050e06ac43582750d0a19dc00e82ff084a0ffc10486770cde007400a808d0f150bfe00e86770cde009c00a868108320efc17f83510d1b023436f801d0046040432c8d930d1a263c15f89ac8d1b0b543464685a5b20f9c31381ab04ea0634342841911211a167778424850f10d496c867d0cde1ca4426801d14e60f9c0d182870d0a19bc01386810ad62044a3386f4850f10d496c867d0cde1ca4426801d0046070c0808a73002a023c143899715162ba41628346909b4b6433b866f003a00541358423011a51f43c5c6df1c0d10d631383e70862007400a842f296a4b64539871903861e2c0d5843505be1dac04684b710dd10d653992d90e320f9c313878b0356070ca5a801d109e372c43784350d0b56144264435a96a29cc96c871903860f9c313878b035627e44278dcb10de11cc21283e920921c0c31485b10ad610d441789b6886b10d430086850ca224e49f68a6310e306d469a80e715251a163a186850cfa19bc34085150a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x920e7c3ef1b1a2e320dec37705de0c520d3c3e50f5505260a480eb01d228f20a4ca9101ce291a06bc1490ff6035c1f281a72822073c23c8b16834f069c06b83e5029207640de8b0d0832106c6e78b491626056458280b103a227ec41982c5168a297a0e8c401154a20cc54d41bd834e035c1f2814903ba0764381871904fe4b6457041a781ae0f943d08149034e10140e941a781ae0f943d0814903a1035e0a48013004206f406981a715b2081406b87a103a5035e0098021037a034c56c820501ae069c0a48f0d0e071c0c0ac4205883600920dec205037a0524425877b1351212e4258205037a05244e7877b8ef63c324e7c0dd0e0521fe15b80eb2809212e0a481d3040b05245868b490836074656c81cc837b1fec33f8671037a2c940e883db161a106ca0885e927c61ca416f900704091dee1f381d48e07212c5698833159107463bd8b25029221fc0e880dd02f6273c3818abc939f147c0ed81d92106402c002487f837a0b8c0a4887f15b111e60ee81df07b6106c23c477b829227d2381c837161d10d63188b1c86830f2c43041bd8026006c04680250e0606f43138340837b009438181bd0ef60d060bd8b28837b0094381814903b6076421a81d503a62b640de8b2909ea043486590b7041a0d02381c2d3059229aa21ac0250292075401281491eea2b620a4c01b0c32052456c83e7086a1c0c91f8a1d035607144e78407200e274cac2834693a7104c17149cf82920f9c3818619247e071450e81ab086a104c4e983eb2832299480382e30683006cac283408e071c0c21ac149039227620a4c14913b22b843fd81dd03be0f6c5a4841b086905ee5388a0e829305241f089cf0e0648fc0a483a1146a0ac40bd4a3582920f84381923f08262d6c171941910621c0c91f841315c2076451a8a85155e02dc0f1838f229d2d6e1f0841303b6004c00d81d9011a0e3c5964341871a0d020a4c7fb08260524a08894b08220faa4e7c381139d2d562038372969307740ec83db04ee0092586c18f0ff62c32582c51f0a4e2c125a2ca4301ce3b8a59ad0d10422446258fc1db05fd1bd60ed81d90de9274e1be89d294e302dc05c8a7095ff406c5c44a01907a280257ac5370fbd2ba61088e7495730ad420b47a1831e1e8253bc16314ed27264448ade9387188c7c349bd856a294a4c4c63f0b86195a425c84b106e2d42485cae9108e2d323d0c7fd08225042381c84713f50fae4188a06849b1454485417b83b6077415389888203105c42483ea81b7189c3bd402581b6100c4de80db049a009406d83ff0036100c0bd84010042040420286790d061f1c4e981db12fe039c38182b713851c0e8e291dd06964692126c4011391036e12680db0ffa1c0c3a3c83b104a2d22381c0db049a1fec3fe841f96ae20bc5a2424d849a107c06d87fd0026008457f81c901a61c0c37987a10e8e20944d947478ffa1d1c4128aae8e8f076455c80b71a561d1c7544ab98ffa209451a47a18ff62802126c0db0ff6093220fc0db075210941c380db0d061ff433c87c70f421fec20f8b570f5e2ae23d0c1db03b23f547c0820b1f55107e06d87fd03b6004c00d8825150a02344d982c90ced09363fe8a83104a2a1206dc01303ba006c0ef8021049a0f6c56c83bf001600dc3798f6b01b5093612681dd0036077c20f87a0849b270c58f8af507b20f547b8824c8f430efc0c68f71006d0936338868303b21e8459a824d16aa09243f3914e96ab1bcc0ec87e71cc509360ec824d04961f9c9424b35966a09341259294966b457412491769653076c0ec916120fe083c8a64b1f83ba077c58f83be95eb2ca44bf475b8eb62bd497a820f21dd2cb64c190df041e4b92594c00b28222ca416489c296530f64009802101a6076c0ec8b25083e2ca48a69161041a45aa594c1db03b2266c08d90df216e08348654b258026006c0464b1f8026006c010818d01a600da58bc1dd03be0f5c9fe9389077d2c4e39183e527f92c3620183db28212bd6110820b21b90ebe1eb801303ba076401082e1075e4ff2577caef15ea2d5a516ca31145a209c51a4b09959e2b244138ad295ff004c01281c902a52bee0748f1895ef06540d681ca95eb20d45a64aef905621045a84ae9908227ea50ec013004248fc78680d6941f283c05d8a1c95c3004c01080d310e6332256ec6192b661c5c95a47ab85ba1eaa56cc18d0ff60f9ca08436987420da256bc4011be92b363828acd28aa17842f69431074a1bc2566c3a1075a50c42f286f095472584a4f4a9d8f7a286a54bc50924852a4e3619540868f0d1c0879079213204648a14a8b9516149c2898b6e95172ddc28a8c9a8a3b192c28e9149191d1476289851d190d2a061558edf12dd29e600b800d01a9237e0b1837b0f620fd446f4a778b6a4092537c615088650dc2e485f30ae529a622b85b92771298e3fb860b119d28165028888888309042204a599a6a14547974a4f8a8a05bc2d44a4b8f7a1edc3434a438c623b5a2aec5b30a6e1944ae6855c945f1904a834a1b8c8a206a505c3e1101d28169f6879893ff1904a2a47df8c1a05143ef49f98d821e1434349f386ce1cfa4d4c159135127be2f089f284df09bc1ed82ea93db11fc29494e525a5005605180470029279e8ad89c70331277e03b846a93af066453480048adb18fc2b641b38c6206cc32849cd8096) (ReplayFast.packedGroup 6 0x25ac31e80851136216c4f284290856142c280496b81d22792403cbc709a5182e216842b0c2202e45e845859406161441e89a713b607244c089bb13560f4c30587f7031610b42158a6311a2225c444896b1dae346ca3a88e11396154c4e280b1100e1bcc35a49a793d618544c389a707fa18f44ed87f7031610b421581c9137626044f2861328a234d244fc18b085a10ac2ef889f112606d4088819e9257184c3078a1e91a7481c46945858b0a062c4f88a03135227ac49589ab8c7627924d4c63f0779269e7af8a08933f058c2c38927113e2e322c2c42d0b0a264e3d883f502c6269a2c2c9d51406161430989bb039220f44ed4585831618dc3fb842d085210ac4678923132616124c3c18b0b62171c2e489f113d618dc53b89d5130e280c495c60b1255261e31b818b085a10a44c985851246261c304860d13c226ec1f392b9141220b44cbcf0d13f9264e3d487ad144628224c6c78d0c161562495c427085a10ac3fb878d243224aa4c3c42b085a298c50186191232109c2ac87890f22282c4e849838c8e491a4bfc3d529d925de4bb80eb01ce34724bbcd9901d233f20f9c1f3109207cc41d882f1bf525be13089ce92c30ebc0e0495b8a2a32724a6c2f322b20cea1f9c23907460be413c8ad9009200a2148c3f303ea0af41484935885610b4467490b8e16035a091c4bf036a225c44d88ff10fa216c269812308f61402480c37d06f630fa47bc71b0d69235611b82b71ba1232615b823718fa23544fa48ab8d321b8a404c5810afa49723eac239055d1e961d594128f2b4974934857d24c11e0e6208be3028a31ea375c6a10dd6035a009c013130511060098440802b004c00a473d80262a8a381c013149510ce00984328d0f004c4dc4683802626b233fc0130f050de600983788cf3004c4cb467180261cf22aac01312ed05ce0098172875f004c4b7431580262582188c01312b50b66009894c83bb004c48041db802623da0ecc01311910746009893482b7004c3ca41498026056a06bc0130d0d00a60098028804b2024407402180a2196a00dc73b0fa9004e06b87a503ba006cac180210f4a00941eb93fd0de6002c381831506221c6c0ee867f0cf219c40098683029253f40e18ad705b105260e881d903b6107c3d28021004a16b41eb93fd0de6002c381831506220ebc0e18148862b1e940e48314883f155410a822123590c5601087a5004a0f5c9fe86f300161c0c0e88b1f075e0c5415e82bf1355074601087a5004a19e433881db03b2074404a841f03920ebc36f441f80421e9401283d727fa1bcc0058703083d074601087a503b62c9433b841903a120fe109821f21691e9650089d88e8f18fca22441f8e8e107a0a4c149133e261c079898c83bb00840ee81d91156009237ac1e3236117c696d85f12632083c89745f18452084486c44218ed64b621f5c3e10f490a5e95290ff041e4c020e7c3c3039d09fe05e8ec315bd05ee2af85cc804305ec01083ea82f705ec13f82df13b100860bd81dd03b6103c157801b00420374081427f83b6004c00d81d904fe17c42118421052e1c0a13fc0d704fe19e4338801300361bd20bdc6790ce2004c00d817b107e1bd604686df0de920fe0bd85f181ae17c2188c311135117c64858ac910722b3a2f3c3e303a905ee06b8a0102f60b844ec417b8cfe19e433881db0d06264c1718423083610840bd818d0386504416c81491dc229541068ee886230c445ab8833169905ee06b82e3084217c44d9841b1326004c01080d302f628b42f39411140e2a0c5ab8b4d016e1ccc7684311907e0c422f3c0d70ce219fc009802101a6264c33c8683031e0b6450389ae862320a45a8417b80260b8c210841b0846076c00d81d902f6504414bc08d052d05ee17180130042034c20d84210bce035c21185f11366264c0ed801b0bf20414188876b09de05ec7568a3d041a3ae2188c31112fe3e741478efa8bcf179c2f49410940f17c44128a0693672a7c4128aa48be30b8c21087030be252e24d7ca9f150628c452d80b701ce3a8a1dec6150779264e06b89af136620f44c949b381ae26bc20d8421104a26cc38185f128a929ae1ee8f4c92ff29ac7f9820d1f49035e06b897e961b188c4094b09a7d6206a4d1c1e513452c1635586e095df17b42f594bf1eae3be2570c64303952b6616e940e95a70f9ca154abd8d361a644054181802200340c0487f8a2a21fa53bc3f514ed2abe0c78f6089e7122c27949f98572316a087c0df021d262630a898883bf077c4fc456d8b8615b2527c647149d2a6e1eb8ffe88630ffc21844cd8c2a13324b4c3ad12d1259600389649383137c4e0465d87521972548c1db28992a163878bba94e3001c7a84a6b800e3dea532c0071ce1297e0038f7294ab001c76e4a47800e3d5251ec0071d5106861e781a091bb00fc80f46bd91ba1af239ec7fb1a0d06ee1dc81ba87270e4c39e4a3587c64a2a50ec40f1dcd283e13594029123063444849fb800e3f4a4fac3d1167904a605d812893a70fec52a4353a33a0d4a4e7c00719ed25a61dd896888831914a5284411495260e3228a4b1045212e1f387010e460344739906b16f915ce2a085728f5708e45d347a1856e2d12381c1dd03be1ff420283be88f31fec8aa4377881e0efa18aca9f1536209c552427f95de2c22102c9830416088486641d1962e)) (q (ReplayFast.packedGroup 6 0x15ac3059415164626c44928aa08ad74f744c288d289a718845ac8ad516a64b6453981c3296a1ecc3798a6116222a1c0c58631136a180c213842d0856147c05d84d317a215ac099900289a3211442489271296109c216842b122e2d6456a8b3716a64b645398601296a1bcc3c48b110ab22474481858509a1245e424896b1296191448b94b915a1245e4b586451092249c213842d14e64f7406e8789158628fca0a86010ab22a2448b93ed0f322b024c2d2d914e61c1454e815a92d7232c4a58b41167e249c1f388cb01ba294458d89a5031614541cd860315fa3c344228b3a929720ec495c02313ed052e2a2816f029652f2493c0231456249c4248a16924f232c514892727ba28da493c023105e28aa269c603084e10ac26980da9247008c4918b2f0c122c02491c6010c062be2469c84911a5232e4dd802313ee232c30189e10c0a280c01189f70fd621144fe48cb804627dc315842d085210ac49587a91966248c4658a030fee233c0c588df937e210c0e189da9197252c504802313ee10a4216892b0f5232cc49388cb1246246421380dd25b229cc4df87890efa15644f5892f13a2211446f89fd13aa1efc0ee494b804627dc214842d12561ea465989230c5610ac3fc8837119e276c0c581c3137d24ae01189f71256251e4178a089257008c4fb862b085a10a406e89bf103a102c4cf89d4924b0fe4075851512d523ee4228b5291a72114565480787ce189c4e680db009e04cc22986a315a51b4e55d8ae715b652d4575460b94ba070c56844d381621a3426945858a3e26d2196cb23296a2bca011c32d13b6008c36944cf885a10a450f449d85b61de2011c32d13b6251c403802313c220944168a03296a27f2011c1890c22133c24e81890c22071c01144cf8b0a133c2dc89dc8047008c196858515762b142dc84cf8ff210b4214842b0c6a1eb4492449d8ff2008c2c28ae514a2182c4d24023930212744f084cf0b8627ac47d8807099e16c40118609129624740e488d3135624aa469c8d31465252e47d8807084e10ac48184d30172251e0e489ba8047182440384cf0b62109c216842b14ea022c3798789004523ee2c289dd093a146c4f0449d899e170c2c2849d15c623ec2888b1491f7133c2e1849d100e23ec59894bb105a2cda47dc4cf0b86127440394b5038e07245268a27031626b41cd8b14893b201c24e88250da752ec504449d8da624ac501891d11f6201c26785b10b0a52d4213842913ba27f4292849c9257183440384cf0b62109c21685590f12022c50146d38da626ea469c427085a2632369c1c9100d1276369849c913f0fe44e2439b885a10a42158a3101d218ec1cd88d28c17146c31e86110c15133e2678807865a276a267c94b0c7e1614a5d81c9099e195c2ff8619038e201c4c0851b14822bac5768e170c7a0ff41e9889e900f261450c44cf930252ec4a581c7099d182e213842d0856062405c8806899f182c26389871256251c51b84cf16b1251e263892b084e10b421587f9128e062405c84d311fa241c46888930c7a238452e498794ea1bcc4cc87f9132e261c4a3c94707fa292a4ccc427085628dc5a98611247e1344a8f8a868c1728244cc8a750de626ec3fc8189132e182a4ccc4c7084e10b4215892b133228cc5ac8a5d031202e43fc863d100d26664138a37099f109c21584ce9297278431f95b2925724ac519861116150cb62c289dd065a252c32189990b6256cc4f0499993b2266419688311412081c4f0499993ca266428889809333289419689e1129607144cc85c30c2a16142138429247e1c5c405856703324e34a29846a944b252c0e2832d085a278430b89d913323c3438b83e11492202a4ccc83d1405252e4a5832d148a2664418883d14c22974503cf6d1e1926664a5884714ad252e4cc8a071296289441e8b2325b21c5c4238b20940f281c4c0494b832a252a4ccc32d15e6281c4cc4a63831a072a52dc79d0e0129263c489eb13a21f7c4dd4a3d912e28f2516c04b1141281e2888a48865b281c516832d0c363d7a52ac46908d619a4006844e949728c45124a2d8b0a20c45768a2d14c20fbc5938505146226024cbc63d132d28f651e89be94930fbc5184a2d940e104c2c281c5145a2bb44d4861910562baa51ec3b513c928c6074896a930b146c4c24a079062281c504432d93020cb44dd4a07940e2604196c585065a2772503ca07137528b64dd832d1301287e49a9144865b146c1964a07831a19043fe8a07107a280c53992d9138315ac2b089c101b5283602594c2940f281c2c285cc940f20c42c289d9141227744c0851b107a0cb450189bb140329cc96c86a10e0a1c0c09349d9908e27f24e5c44b230a1a9c405402389a2008c2ac494b835a252a4e2c0f312d526e630c865693532b8432b4585935220c42c28a09137e26ce20889fe935f1e443ef49ad8c26183459949ab8c26109c216878d0ab126a64ed81c70b0a26fa4cbc6391491261e0c4860a928f071c0e48a0c8b0b16144a389870d5e2822196c42708563c1c308832c92d710a4215863b28ba06d24a3c96b13c2251c4c0858510e618f41fe8429085627944e280e91a6a225c44d888b10b6284428089bb0a2e0f9c4cb49478b0a18644c386570bda17ac4d4894713d526a64b589e0934f52d478683e70395251e439892f1df2251ca5f496b9302) (q (ReplayFast.packedGroup 6 0x245c42a844907ce190496c870514e606343fd851310361abc33889c12991144e5b9891710aa112491f94190a26071496c86f314e61e746458c1d1942325c6028c330176182428585da932f245c42a8449247e2dcc6ec8d3f017637840e28d11124e03a431d850b0c5221c41f489ff1bdd11264cb8cac86c70e04508836311160e5c22449998886172425a4997908e31b24cac83119c926361c08c468a0703a431d83b50e62140a42ac8551955261e7a78e0e930b02e44c0d1391e0d21564248c6c834f1c040d383e50e2e2b64024845d13390be617c956c873b22bc1e183ed046e0e7442a497b819600a24b5c5171c71252e6f787af1b89249e16982c91a7d144e2898926928f39543d78dcc926b0b541648d6092570af416a8da4924f34e41608d3e924b0f2c0cf492394f253e248ec6310c5a3462133c25b04ce0efa48dc91b017602e4663491b9aa602dc66b4917922e32ba314c50b01d218a248bc83d0a1923ee04b8e0691bf1ffca43489f87e20fbc693485388521142011c02310a514362868b7318da227c46f88fb039250640e38be91962301464b83b5112e222c4708b89016223dc60e48df913e31b42868b73191607245f483d3283232c40e38c0507fa245a44fcc6d0a1a23ec44f88251961227e6198b7311be071c60280e707f207245f48a2f040e325c08387a91a6a225c44c888b10b22e2444f8c1c91bf2dcc61981c917d2322c46f83d307f2245e7928c9691f720e465648df838e3012469d0bf02f9234616f951a913f16c41eb82e10e3641243bb83752a4a1b3c3fa8789100a25ec8fd811f23ad1eae17090488f0b0adc11b89f488bb103438d823905ba117432e80cf1d9e2a02369d3e911c118a677180848c171c6c0688ef28bcb12cc3638d588bb7039c092887910f64fb447f85db1dad161616e87aa8ab70be41d745598162334a2aac5150a3e3862289c2cd14cd1436655883b195d134e18883f2899f189c3d944718c761cd4079879928b62a5a216c62f0a0e10ae25f879901e61cec91e442980221522213c38f06dd0e6e11c840f05ba1ed4a0b83430f0a1b241888ad886f31b1c23841018c8a5482011c10109a624ac21380230856101489f809100261cf43d4884514ae2cec1cd8ab68047134c2168091084e0de41ed94b90bc2052436386c127c61bcc3d987a90c5204042028013296a008c4958607031210a428685b7099e40843f7877508463f72286c92b004629ec57e8af1163510b64a3892a884f0de4269892b084e10aca5c80910bc2191480b93e30aaa1bcc38588451256008c5838b2115e229fa215c58511f624aa213c6730cf60de426994b503ba2b34a6393e30f12179430f86f1047a109c495882f0b762cda213c92b105e008c4958607084e10b45888b37150e15649368ade86f324ac469837912962ccc2dd842b0c150de6495883b113e134c2898379297219142f088d30e86104c49589170c16141c286891d0da61c1c5cc4379925620ec469892b06f210ae28a89b086f30404269889f080a004c49588d30c5a008c3038189085a10ac1bc86511272024446887a90fee156c59f489f9256252c4178b5886f324ac08084d3080a004c41d89168203134c49586690cd620ec0808a03065b0f6c1bc41019256237c19681010c1724ac469862d0046181c2168429105e20ec5ac860b14ba227c3288aa112721ed4a0a89210f5219146598b3e8c1724ac41d882f01ba2d62080c91b0cd619a4269892b07b61c44305837927c607642f0882f020252e459b4101925620bc269810129722ac248dc51309a624ac417884516a6246c14a8f38923719ac289866909a60f6c1bc892b108a2cc40ec81011559144e495883b108a2d3a196c32d0a2624ac4228b20865b144c495832d0a3e2682469c94b16450cb6289894b065a134a289c92b0a26141c28a88d3123620ec4d8491f8dba1dda48ec92b10762c2a48dc66b0cd2134c011842d07b652d430583790f12076457c87df154d234e269892b160e20ec5a783db0c461c74a18460b8e22531a269c92b11a6134c305882f10762b545688ac10c5a515406e881d159a191451f87a9158a16dc2ad839b0a0e2acc55f83152086270a0adc61f02b6202a305c8491255134e4958849074224ac469882f10762b545688411081e28fc544892b1e1a2afc269889f1581156e011892b0c0e10b42149429196511c6a22847100ee1cfa1cdc92b0c5610b4214839a820324ac0118dd3028a223448d855a8047008c08089f68b17191c16c81c08737058c5c694270b1504064dd839b0202260448e89bf0386182a48ec9eb0c0218bc3fc81ad031624d451e460b906e276a080ca0902020e6c30548cb8e06286a305c91d119513461f3860b142a134406d491da7ba008c68540c7818e15ae0668028873704041cd882f0ad5245e2db8b3e8ad7280c50485b70ad627c246fc5bb13d50e6e08088df0c0a193c4c0818b07362792465c5b70b762caa42fd4b503a5156e213842d0c02156a305c04f1e124abc569410182021616417892a89a7147c4ca44d19aea2b4a080c9271196008c4a584d1168e2ce45a5802327ba2b1c08088471685040601193dd158e19141f38427085a3c342ee8985282a248c53e8a730f822cbc54c83c50f122ad415a855906fa247c42f810089a325ac493894b1092211426884d30c8a) (ReplayFast.packedGroup 6 0x166488f899f224127de4228d2c84b71fec135825b13ee4b72530ca310dbd293691d8a4c85f70bec1b949f793ee203252ec65d07ae33e42124a3986ce28e45208a4894b320ec4178cbc802710140094a57905e327a528c83b192129369758211268d292e1ff88de9493276c4ea89cc948b32444128c92948320bc1c84a3f907630e251ed431101a187ca644a37908a20ec65c44d383f2134c10483be92570b6c11c83d712550276005809d01f31bcc07c44d385f607ec2694a358f22348a2b1c731185d0d561aa85628a971ff42a54a33a9921b7a3a2c53d0e8928c623086c10b5528be2f0955c945720bc3304a298a9a3e7c19846e78cda1b9a513c1131236289450f86c50dc61a7c0028225043e4392512c22d04624392089d1e3264a044c87b4a1fa68e448408991f88fdb1fb40e647c78a861f1a50cc6c71edd285e0368071248d2856a8b85aa93c3145428f8db48a4720bc291492b8d6a24ac13c49c181ce27824d8c9c101ce26c24e0cd2101d6340248dc91b263e08ac4e04a098ffe1c3c32e4a07800a281c87b820f25f1281e11294f4940700144fec9fd044e083498949fda6ee084497c49f786420efa4fad375041a4c424f8c2db04720f5c92586b493d70a6c13b49e5aa0a1d749e4875127a11d763a5875d279527860748d9a93bb0af45a249db8c0a180c64849d981ce03ac60049d58c621a14521486590ca3a424e8d523210d273661d882918712716065834713363abc92487769383084c86949bfa1ca4264892875512ed26ee87290d3042e448213ec27704fa1b824dacfcb2b0509f613e86a504ed26c60748d9c8ac73bac06b40cb8196158c1a349ad907631ca465cacd119526764cb899d1357192c0e9864b134b03740f949a18936267e2479106933b17745df4995909226524cbc64b1092342c4c64995908a20ec6fb498d905e21146fc4935931a24d4687498d81d203ac679497b8966011425d496b8bc62e2a11ec23d1e7d25865e285071799254e36386c109751a0e3118682926b039c6bc45978b2e4682495c04929f9249e0c88df0832f065c5b843778ffa08e41bb491ba1ee4be410a9324920333b45b4410da32e44a408691fe91d30b0416b8c36909f213c4808c50909f2404427489f82f205c401448559b3603a467f484f870230f238acded1b621e346d7470988221c2438a80129097254c5b647ef96fe20f45c0472185e60dca387c7210e1e035a3f6c585020d12e672980fb09711e0625581988a4f149c28a851f1c3919be33791fd224a04348ca4729a8e613cc427938c8a47148c28f8e028cc3145428f8e1e8bb710344b045bf8a46145428f8dfc8b77552ca0b45558196010406d4513803e151490744498b0a212a217c0c512f50e462dd8ca886cb147c643432f84720b7413b42ad905e20ec5ea4201905e20ec697416982d2037409941698c9604ac0e6413190e2174c2ed412b8262245c09583f10c4e1ecc5b982c9183904c6098891702560fc4a5a81c916e615546554131922e0fc40958627039204c465593e307b6372c16f87050e2205a40a7813282d30e2c49785cb0a264d12098c85507e204c405881c916e632ac6028b45186504c648b812b07e2189c9f187050e2229cc3d994b503920f6c5b980db055a04c416f8dcb065e0e2c0a781331b7a357c71281e3017645320a7c3150f6904c648b80db10aa04c41c84133905e32c2098c3f1122e04aca5a8a730266189c9f187050e221ecc0e48855084605a4098949b195652043be87c50d8e12cc2df8137a6ea1fbc9e1413187e22dcc048873d0262041c9f5891a82570fc40e48b730892245c1f8862727c62dcc09b812b01b621540a78935125609942008342829f245c1f883db026e10bc20084250c4e4f8c09580db01262dcc0e48159016221541b28005070e08040a780e923a653e49ea806b28ed10be09b885507232dcc0988e4a86cb053c1008a5907ea21146e64137922e04ac06d83f10c4e4f8c13886f316e607240ac82b101622154224814f040203a452c812507320e4443d88af04aa21146b0412b82560fc40e488e916e504ae1f8812b0346072442a89170c4e2dcc79c93e30d42227c09b870b06ca10bc197873d07150d96313840127c63ce435084230e7a07240ac814f1f2e526c1b280e904010d96200862707b64f8c79c818d0ff619841df88cd0fd908064228e3a829f21146924137922e189c1f88f39055a526c5b9840127c61a840ac818d07b61fec09980c10e521bb46f98091064604dc3c0836523360abc0a78f971ab216fc1008da6913f189c79c82db0472227a474c8e902b104ae42a810716e604c41f881c90892245c3138f3902b2526c8fb88450255246e8f191cb043647e2474c845105e395244fc627146921560e183f08a273dfc655444991d225ac72843f1922e215422483f1140e31b44188cb087e30fc428981ca87e3245c42a844916e60fc491f892687e32154321889f0892144c6368b73122e48fc48d86190cae0fc41de8997131a1bcca1883c107c230744188ce51b7e0d8c724498d9062339471e8f070c223a5a1f8cc8b0b9a2654497898d183a294c1f88cb0932f20c4714489f8a2619c606e81ca8a27245c42a8449247e2dcc4cb81c50a2619c416688311ac519c644f88310ce11abe0fd8b548ce338a471e8d271ac602ec2858f328a27)))) (q (q (ReplayFast.packedGroup 6 0x2b7c5f6499f927623fc4cecc77193d2656164832a931b20bc4fb4867905e219a4bfc82f1ad90cb620394ec83630b7c200832d12c21f0c1b982a902ba06c24b0c92f065a07ec1c540c18c4e4b64060845291ef21244c6432f905e33a204fc239065e027c0038f209197249c0144865908a30da216c86527ba10b2432c865112b20bc61d4883905e324a432c42d27ba20bc4328c9290cf21146b54865905e10b44328265086a508c432887f193d21960128c2490872114610447188e2327a184cadf017a359a05ac3d10dfa1fdc56f80bd1112223c69580b511620c22419c83b18151fb641d8c9c8fb720ec61147c7907633a2215cc1908562fca165c3fb0ff20b2a29ec3db0ff6191c201818f0a7a24bc30f9431101e17f438284c5015602b439b91508ebb02ec65f44f589ea13123aacc450f322fda3a2c6db0ee91bbe64f8c3b0f32303227ac6ef077d09f64d8827c813b0f8c04e43bb8c560eea20fc41f09e91cae3b0875c8a1b200c28646bd87fe25fa340c995295d05a601281688cdf128c9fd466585b635922aec3c50d790eee300855c83770eec0dd443387ba10ca330c6070ca10bde56683e108a607642f1880d0e22077438182f68c4319844b0445387c20764407442d909230ac4248453135a2fec633862118ea10b4634462197f6524c53992d90d42232c63885f588e231a22dfc3ed17e2324c4de8c248aab20bc63a445388a6210c41b855501ba32f22aac45301ba20dc61d8453106e03746498453106e03745df899d25b21bcc64f8b7b184a155405d868110f515565bd85231849149e6078adf17b5148e05d82b72059134e1f0879b1019114e229819518d230ac63381ad01ba50940128b6911aa3052229cbe118d230ac0128b6910fe30521aacbc9172e1ccc5e641f186fa30a2026c1f1009a012406d43238472134a187c5c52a9103e600580f9013d0bee079883b179509f65d08b8301e62f32101c7af171d0096012820304cb20bc5bd4203a7ba2672100c6450f822c22017c82f005d03565268004805f21145e94025933a192c012802f01aa13643f6871b112a23dc064840105b608e41eb818f08ba03fc1df83f31f2503564ce8025005e07f4100864b01a908064ce8025005e07f40e184d912561c6452c40d5839a133c52c409d9ce6034413e402f84022674012840105b608e4132802f25ae03540128239133a0b6c200864b07ae2a6c01781cd013a29747a9834304ed03561a189f0805f26741eb802505b6100454d820304ca149c04e8239038624ac01782ff03060c3c7448fbb045e40da017c02f133a00941eb82db08022a6c1018265038624ac07e809d04720e2c4fd827701aa012c17f8e6f2afa1b1425b402f933a00941eb82db0802080c13281c31256149c11c85bb0dca28ec394802e840708e47e5820284cb267426c802484b7219473c4203847226d44f5402584060094439951b146d080e4ce802510e60b8451b420190e628da065c447096d0096012899d27ba192c12d81cd01961de408383231456133c1008a490b62220c2aa40cb933a4f74515899d27ba009412d83230ee60bec3ba86db0622150c0658a6d096212a436e864b039a133c1008203020e47dc52086210ae228e450a40cb933a4f7412d864b039a009419180cb05f5080e41789b0819726740838025013a4f741eb87750ee6032c1a386db249209941888a4b0716080c5158a068647041c293866f23fa474c3aa82bd105e36b217dc64b04b60734012809d133a4f741eb80970b7e041c1a382fb0eea1dcc1328a27138a0e2c2a685f503050bee2df86e5137e19bc50f822f23a5096e012809d133a0f5c201842506460d540dc825b05f61de422993e10b2a294428f866484b70d540dc8323133a0f5c0128403084a191c04e93dd0c96025c514825b0a4619963b989fb1335096e32583550372191c191899d07ae00942018425013a3e4c3ba87730d32096ca0d86e285f70f5c20184251f261dd43b992d10d321b6c12d82fb06210d56191899d07ae009420184250c8e02749ee8737038205d47c9946f06aa199404b4355933a100c32381c102ea1cdca3783d7004a3e4c04e93dd06a919962298555939a295c15e80eb23b2471439d81f518c5114e3fd87e11f063ee43cb831f0db626da1aac7750ee60d1c1328ce706221b6c4178c8518c62e1461d4323933a097e9ee81df905e077a12dc7bb0f860d520efc845197504363e385aa805f21146404025933a00bc17085270c960f5c20d8423006a04340e68a370ff6155496c862714e6096c18e808d06ce09c412f86a10e1a06ac012886706461994501807103be16aa086c99d0836515c211802f012e165417085270c8e1cdc0e08d4f00da1cac1b3829b008a00144fe84b1146e1d14417839113e900be4ce82e10a4e192c1eb841b084600d401781071d6651b4323810d08a623045034453940601d42a68a2928fa12ec25b86690b8a114a086c25b146d00be4ce842305c2149c325802f021a073451b92d904d60d24503410d805e267420d842305c2149c3238737038205d4a378a0704d21a7c2de86df0d821f6c086402f933a106ca2b864b08460b8401781cd146e4b641358e130cdf25dc41989b0805f0b84293864701ba1cdc0e0817528de381c134866f133e12ec01784b6933f168c2cc94808cdf220433787290112) (q (ReplayFast.packedGroup 6 0xf264158c9286ef20ac612431f904a31d214ac8311849053e3cc8c9c81eb04c407a814f052a0b2c65a8fe1063d0d3676580b9111e240c63b86f312560aaa18fc13101ea053c14a8b7500f20b8411c840109b20d0c1f4431987ae0dda165c23908020b841eb87b30e321f842f48a5d1a2d0a5607a8c8d186a0a5465a82cb16ea070c5f58ecb01720af4447887d205a3262165cc8d052a32d461a80f50262053c6038b75059632dc707889b10b60c1464c42cb96ea01e46248c35180e039c0c5860f0fee0b841eb87ab06ea326425f863b0f32142c44b889b113225b4467885b10b214049ee809119561ea42bd878f22de1fd437992ba852b30d407a8131029e0b841eb8c8d099e1ecc3e9871917d61f842ff8ca30f120a54201842516ea0dd403c80b91892055c49283cb028a2234461831903c2532413d82bd14f2560ca3e90a1041e486a14acc0705c20b2c62482950ef232dc18f8c5c85971f4c65184cf17d6374c23c8888829f13c4646814f183e32d45ba878f152a25c44818c7d1931053e09880f505960b7c64683db029e070c5ba89f701b20c0460f915f12b1053e60382cb01ea04c41ed8dcb06020e2c60f8c8d16ea02ec07a82cb0262053c65b82c90c523262165c4f1183e30d411b82cb180e2dd415b80f5079232340f180bd03862faa165cc35183e32341658cb509e2307c3c78a9512e222c43c28b74859703d46468131059613c218fc7af12fa3262165cc3507f2062c18f8c5d06f60d3c1778cab27ba32dc3d7863d059625e444b88c710320214147834c863f0f2411b831f196e0acc0f180bd17d64b643798b75130e094205ec0bd20aa2b7a278cc4900f22dd207acc6f01ea074a23cd3ed0f32326218fc71117d632645028ade826304c44fe42d7862a208a15cc2f3067504c64e2813105ae0c7c0e482b9191e2fb461b94bb1976184453a86f3038e30245bb8e0f0172225c47f8a6c8727383c4fa42b9a9760e4c16b831f2976071c15c4471869e2dca18fc08b08020b6c11c8a9b01f211e40e381c9063e0aac49183e9a5ae27c216bc2d71842323c53a86f316ee02ec0e48bed135a184453d42d7a9760b5c1c9c82d19250b5ea5d81c705ae30945f98b610a06306216bd4bb038e0b5ca5d81c90a1220b45f88b7b193e18444c842b985720b5e4168c0c857320b42388c3a826327141c9813118e20ae46108c8f0c32506461b82b507da0b5c5f6827f14a61bcc1c0943107c2312a16bd419186e308464792d925721bcc62f837d106e2364457943b01762dda15cca4d02630b5c4238c671856305415c86f909e203744ff8bfb07d22da429080bb026113c66338c2b117e2f8411b8c75038a2fec2788b6885af506447442cf859e0b5c5b04393938a29242fa8c71186e323c1c98c71070a30dc15d83ed17da0f1c20b88d911163c1c5bb43e5811232121c9ca6716ee0f9430c8641257229cc06e8c5f28621a84604870d01ce0df41608c9b0f32206c44d93ed0e0622dc46b8cad072606da2fac5f5108e319a524ca4914a129ee447890314db31dc64d4a67906232ea528d419149b32ec525c83118e12926a0c85f518ce20d4649481387ca1c7c34d881294774e649e18491224128e61c7832d071928ae4ef8a268e672da44188b7a8ac71ccc2b18c3a8a1314242908b6e94532f846358145187d289eaa582a88beb17d44744a1f897a1b0c25a47a787061e9a50acc5706fa31a2399c7350e66327a0f8c1f1185523a6423882d18e90b0e1618c2b11d22d8a161c2c3058a2da22fac0dd2832285442385f4942b211c61545f58bea2fea4e2c9c513fb05645ba49c5938a26f24fbc9f7017602e45ec49f796ba02f45b049f5838e2ffa4e2c9f5138a52ec4128cba93eb20e44e249eb838e30324e6c1c716bd2716a5d8cbd197232445bc81c71816140c64e49bf838e302a4dec9bd107a20e463849bd9972211c639413181ce04c2420c9bd18ea32ec4208cbc937b26f4413883518e526f6638882b19711c4696c8711159a1cf24c5cacd08a623de334873c89a71ee418a81dd09a5237e11f8028914b4fbc41bc3c507da2ae2414c67903551f1e0f182b31cb11bb61599272829f0f6ca0a85e1029d0cbe19788290f8d031616e840907c6063c11c80c4829f2b340a7871128611ace80b87b48cbb0f745d2439b870e1aca1bbc39b06ed1886539879b25b206341ea8f4d0dda1cf229ed2f9043a4dda14ac2950f65144e1ee840b05e6063c77581e7062a4682219c7fd20921ed4452951487e708fc196432387ba08e44c58aae854b1fec45484330bd23d22062c0c511be3da418840c585ba08e420483e3031a2b6413c865d018a0c8c1df82a501fe0fca216c62b0c5a38f20d8c42d03fa220c21681fd03620e464178620836306c41c8851301ba23da289c3910362191ca5c81de872310b40fe83910a26212463a4513872220dc21681fd0aa90e46012842d03fa06c40e1853d0a2620bc64f8c2517e218b456f888b12760e44330453d83fa2962289c7fb0c8e063c30f853d27c61c1428941b1836210b40fe89b7905e30324cfc845181106c621681fd03be192c0e9882f16f6009461280bb0a3e18c4301864b14b2073496c86f303620e444cf86508363296496c8705085a0f6c6e582df080218c44978961054e0aa41d9838b01be0b2477181b0936b078c00249ad9842) (ReplayFast.packedGroup 6 0xb7c0cf8611079e2b7c444888f11264fb44ba8903010a03940ae818b1e4a311406f810f29560a5431f89890cae32542e3843918f10a560f1800283170ff431e818b0ff22dbc25f85df09ae14d428284fd16d620643d487ad16e618fc2e385a8833f07240a7cb5d17ce0b243144121803603d405a81c913ee50645bd8bf1079e21844478903052a0724a0c8bf10c222dec53a86f3133902d605a8c17185a08dc5b682b703922f94a5d8c930242225c1c94121879e02dc44588af1712095464886f314e902d605a81c90242053c0e38bf2829f0484209819f029e29d43798413046e24b41e78309056e27320cfc2b3125a0cac1e78237056e0c2437e89be829f071c5fa4121835a18f40a7863d060a067c53a86f30242149c44493ed07d104861fe863d13ee04820cfc63d035a053c1fe863d033e0c1615983050657209461c43059dae225c44588af15be1e145f742b3904a2de20cfc9f70ff629d437981210a4e2f6c5b1888f079e14ec16488b106120cac11a86bd184d048611b819f01ce0adc76b8897113622bc43e88b704a645a4090419f846e2d741e782b2829f303c60c83c1085502d605a814f03920c140cf89f7080a0f141bb88e11112223c9f688b107d21e641e48c1887d330bc6148d5516c50f263cc878516dd0f165ec8bdb16ba11e45f740b5816a053a0cfcc2518762dec5f88cbd079e1bf40cf43c18a162d820f8c1f116f1053e20981c7039224b45f98bf516be0c141e782b7046e302c37e8308816b0ffc0e489f7029e0c14094837711c2223c45880b5184a30ec3c28b7a816b07244fb88e111124fb43e089170c6e02d46078799183102d63fe81c913ee23844498973111e22c41e983ff0dfa2a543c480b50ef20bcc1c38d0d056200c469d40b5839227dc470888927da02d41e2437798460ddc4e44305a97629d46128c3b16f62fc437983cf033f08dc15b8308829f07244fb83ff08260f041ed83d5060a18440cf888911264fb44b98377029e1f042868637016a303c1e28a94816b3b5c05a8b60878b1e3c61340b5831606b41fc8237016a1d521bbcb79197a30e40739058860b27dc5ec8bdb16ba2f745f78237056e1e3c3078d2885670acc184414f8316309461d8c4f046e0fe405a4129a9762fc200dc0f50262006c094814f283231d491f882518e50ad61e48c90829f506491f827e825303d4098801b247e04a4648883d18cd04a607a8131003604a491f8c73029e2fec6348b690a1630ac07581c517c202e415e86d2829f48fc639831f16d230ac07381ad0c8231a4083850b103651542058c5118564fac0a741f58f261f7a094c0f5026204a400d41f18a1632720a7c1f5239504a6418923f025248fc0f88129107a0fbc5bc8cbd01ce19041c2814f0582226c9f688b711ae105c1ca8291256e31820f8c83d16f2302c16081c517de261464e4129907a30e2041c3151445006e07a801b03e250640418c1518ea2da40948c7318d231f447e890727da224c1da8ecb289d04a60418c1516d20b2430c8083283231d43fc8b69182a0ad45f0818915be223c449887d025231944d485c70b920fc463586350a6e23e463442b5810630545b480bb283231d40e28bfb0c5231a20e7c1cf18490a5665e8bf1193e2b7c9088c7c8107020ca0c827f906220f465e4083a8320a54418861928322dec05d82cd01060b34a0c83c5038a30341f78385082e235c9f684d5193d02f63cb81dc81072fc456f888f11620f141c28a530732020c05e86f303c60c120f8d419192620c463341cf9056308a0d0d1851ece1dda00dc0f50262006c63381cf1062324a00dc1cf003630ac4188c3a8037073c00d8c7516d2305446a8c688037073c00d837710562dec4648c9e8037006c229801b13ee073c11b82b5034207c40e7861910622fc42df827f07021bcc182d433189d068615a823707da2de45ae8b7b0c32184413f8a530ff21bcc0d0943107c22d9200dc1c5039e006c6128bf316c2383c44d885b060a306200dc1cf046e0ad400d83e9181a374460043e981760ad411b81f125b21bcca1d88ad27da383c37741f1997a374464e401b856a073c5bd8b5f00362dba0e7c1cf18ce30b441e8c67182e19c464880dd0e2228045ff8c5502560fa49f688d706fa20da0e7c1cf03e220f461541f1839e07c460a8b69119231a223cc8c917cd07c641e81cf839e30546158b6903e22f8456f888f10fa148c63441f196d20adc05d8c730c8203743888a0117f631444ff812b07f2039c31b88710a3629dc45e83bd18d5073e0e78c39181e19c45b180dd0e2228045fa8c2902560fbc5c693ed11ae07c451041cf81ba073a229c9f716c230645ec82c1130110ee30c8452839f10ec6118bf316c20b040e587111402304c09581cf14ee30444978c1a8877072c21d861b056a0f141f686410cae11e43e085c714022de46418c610176039c28d837d11b6049221dc2b5078a0fb46058b5f0e224b6405d8bf90de60df421d943a88f304ac15a83ed0c820fa431b93ed11ae20dc23c83bd09b22de464180bb01ce146c43844d98e2224bc427447982560fa49f688d7106e225c48c88af113a18dc30d86410cae16c415a83ed08f22de465380bb01ce1f9c304853728763c44438447983161c4496c817f13fe1bcc331943b142a02ec07994cb16ce3b642ae43e9971a2ed45b3871116f1))) (q (ReplayFast.packedGroup 6 0xc7449b82a88aab18ac48e42958cd219ac14a453ba646438c118933e8a431e04372450b8c0e180c5f2442d8c5e10b21fdc48127690e462f192ac82972454833413781ba04dc4978a58826f0c04017814b01ba21242aa82df0ef204dc06e83fb2a0215e43e48f7f0c96172c1c893c687f7052c06e8f4314b10d963a2825f83b61dca0cec8df0555062e42583650a2a212a0a7c3cf0c0e06720a5c14b0386265a0a5c14b177d04de06e8133026e053c0d894b501ba29620a7c137029744fc0ef410d821a169a09bc301005e192c1f881b103aa10340a5814d075e39b42c5402f84be062c017850b029e04da197c82f195229dc6314137936e15e40ef8a59125e3dfc32585cb296a0e4419783870ef2073496c876b026d0cbe2bc8f7f0c560fec34285791efe1754301899318a90bee6538a7718c1076662f8a771949053e32581cd029e24bc6698833016220ec5bc852113b9053e19785791efe07640a7883310762de465385210c0227520ecc5791efe192c2e5832f02fe076441982fb02c614d641d8c6083b315e4a5a8acd14e6201c0ec80910d821b1c2f2809725c631ec5fe8a7718a50cbe32581cd146e24bc3108a8b133e15e47bf864b0b9605fc19794cb02c627543008c588a4703e48de452192b62de21fdcb8d14862d9a17dc1072356039c17d432f820e46ac4228522856f20ec4178c7318ea24bc0a782ad98d629dc628425f82d20ab412f850b031600bc48b94b51916301460e843516e50ab612f88451959097e29a850b04be062c0d894b5056e4f7415681b1296a009429083fb0c0e1934197897e8a4306c4a5a80250c9e25fc52b887f065f1e842ac832e856f06c4a5a802527ba0ab40d894b514820fec30286010a42357415b8e4e87f718c476b93ed1272093452b42b787f61cec15b45358a1600bc29a802f036252d44194535a7ba2632293c0f301ce2f2a291c97701e62f22290c6050c0238da286d5651f9d062e0c58c268a1700bc431418b805e21945fa883b105e30e461d892f029e062c6188c2914ee30ca071c0e30d6114261318261033100be06e802f1129141641d8c4c805f03740178503905e313a017c0dd005d13ee41d8b7889e326b464742b7856e08dc31680eb0a2a547445d88b90bae241412644d98f5a252a26bc7b1175100be01784bf0386134e4178bf0897f21242aa40858bf2367a017c84914ae00bc1328a59125e077c417887f0362181c0c4864b192632c463a8ca9184a12fc26982e1049a172c49c82bd1f7e0212017c4d7055a0f84786802e89af21fc52c83e110e63c3443344d38b6632a2241c23b09f511e601f951888a725a4153444193a20854117916688774f04902876e887300149e089d6886308748d643e987d2432496f821d250110ae87b90fb091643ca1cec3c907390fb61d1952e87d30fa4108822921b90fa698d820f22650f061e083e9043608c486c43e9a632086489743c98792268451d43c98912125424b910a878b43f49bc848126dd0f069c290fd043a4bfa1cfd12123aa120c88a439da93a447a1cac04f089d0e4e03d817c86ef42e4240929a86d304d4a754153801a054a0adc717159a3c340ad83a1103a1b043b6434d846e1eb44e9432b87460da20e8cef3033207444114311a8d21dd2184c38705e64bb436f8d570d8210c2183c5cf1df90c163ec92968607006400692148337222ca41819b0bb20e7217bc2f70e3a110217bc62328921e6c22042958e3a1a0a148cdf3018101361f3862726ba013212bc589284e36da0f8c3ab07660aaa0a4cacd0f6a50542f08148837b22943cc418b953a0bda0a7cacd1316207c3df84d28263298437241298252507c1814129828a1e440de41238a6e16d44d740f993b230bc0748bf481eb2f5c0b18bde81cb19ac37140b58c6a18e464b409f928a159c40540858c6650b200dc13101ea006c042923f016a506452281c7016a072417080f90472100491f809f17ae2d7c6058c010c220d3204fd23f07ae0b840e394190802072454d809f0566039441280b90c2248fc1eb82e1038e506420081c91536027c1fe863d047232740f880e91e4a048c1e58c83189a1d14673831114b9027e11c8b7b193e32f45f883d31e4a0fd41a1809f18c502d691f80b52976291205ac2e1038e48fc0e481290316209405a4129838e04a40a79443139a2fd476580b9111e21f460082bd2059053e91f89be82530b8491f80b5025204840d68ecb11124fb4a5d86ee824352ec5bd40b5993a18ec05a40d9ab1a3b5a05acb7917de30e476b80e7112e226c44588b710c20d041ca8c4d0ef20a446304085803603d409880b5283202145228c17016a07245f283cf16da02dc0c4941919261fe416f840107b629d40e38dcb0de61c145ff83fd190e0ed444b889d111622bc508819b191224bc4b08c43054e08d41cf830704ad021600d80f5016a50640428c2501b2209461140d983922f643088b61283230944fb8a75038e1bcc5f98c191b2e0ed2042c01b01ea04c405a81c913ee03640908085029e067e0e3818b904a302a0a7c0b5039203644fb808505660ff407283cf1e4a043e4128c9c81cb20945f74085839229d40e386f3010a2d7c5eb861115be223c4818c771801021653a870503920b7c072843b029e2b7c44493ed010a037c15486c50ee903961fe8a750de60f6c6e5808b0c32) (q (ReplayFast.packedGroup 6 0x3a4a2bdc0251eb515de0128c068ab7009460f4555804a2e6a29ac025186914ae012852a8a6700945d74529804a1702293c0250a65147e0128ca28a3b00946244515804a32aa282c02518b9140e0128cb689f700945f544f1804a32d2274c02518fd135e012852888e300945ba4449804a3262070c0e1089211c410892630afe4db2269c68128322102267cd5908c612ca25fc07b00da12da238d2f70afe4932224d38104224bea070d29f01c24a6a21dc43b044608a473c443b9d2208847e2443981fa05ca21ac5a70cbe16a2219c7bd294910be4b482aa885b1ffc40080d687f34bc487582192651006e012801a87eb1a7c36f43c9879234143c68d0887931e3c51a439d873a0f241fa8a3b091a4e821fac49928110f2e86f9325023645aa1ddc11523a10d060128d4105922eba191d0df2642123499243198226045c08f909285ef0f8c462842f04ed0a3641e828c859f115c9b941b781d206da165c11521710a364188dc280f3009403c42658f5a135a12bc0250e71056601281588483039c12b41df804a39020d9c0251e8d06c611c83dd0646268c13b4195881a05cc0fd828d0ab60dca0c5c0d108921c8c35a402f970200bc67f4149938205220b4c2cf16ee0b3461040b990aa00be07580e71a3d00960178169109202e406e818b004a00bc681418b835a218c05cc02f004a15ec01780b902d3009428140b9804a037405c802f031617749ee92d902561554379871102d22fdca5a89e107f2310c1fa81630c0616dc0d9418b804a14120b4c02516c902e606e95a2809b076c2774025809a00940ef404d809a009425f404d81720654165802502d200940ca8265296a220c0c5830101720b2c026851f1369062e0128195296a220c30182650a3e06c421680b90596134c1a0888b1276194467d8f7f0c3e4f8c3798af114ad02e601284bf0172009444a4169905e309205cc195004a02e43e984cf0fc205a43c4857681730094120818b017206c40e18883136e147c301843519f6275205cc0250482062c26983cb11060d0405c882f111e1f1c612424da2ea48240d54241a96a06560128a5883170094132417d8fd652d40ea41498a4e2e7a05dc06d02f9009606e8863227e00944cf95a3017606540c540bb81760524ad192d90e1a1c7c39e418b804a211462f834f03164f74671418ba7ba04aa0a4c149004a2114ad18c9b108602ec180804d0a2a26d20a4c025108a2dda05dca37004b03743c58241296a10cc01281b11809009621983010f16090418c8025077652d4315814925b21bcc0c58c0117e602ec5ff4149a96a2f5c0a482f70c562494445893b049a34542db851f0cc109362db824c88670c043c58241063200941dd94b50c62568c96c93dd02561bcc0c5834f07f3304c62a8c57017716dc30180bb0d1a31da012c02509e10eee18c878b048252d45b38b5f036211c218cc2410c961c440e6424189f6568c3c58301031a0f641dd87b503fa0b7c18c8dcb07f20fcc4af84330f720d7c1b0843b2a824b5c49b824101ae245c180864b0fb60b240f18d9324724a2436786dd0afe173c27443f99b960dd448b87a9106645c429a43bb8b1614743e089170aaa20cc51f83bb01ce0fe418087db0fda0b240f1851510e202c421c43bb87761fb228ec78b27ba245c28e88328b171e2c08382e10fda148c51f8515057a474a1ddc515077616dc4ea458985c61dd22bdc845189515de2bc8f7f105e2fc42aecaf5195114761a785348a172e3462b87991851141e3d687b11b8d07d629b81f486f30de48d044f1880a0f6c3d987190fc2178451e893c89d34304729934e89b3205426c40ef880e03ba184c3d50611027e30f809e85871d0c161443385be10ca241c713123d0f262d883c884cf001c133418b8316006a1f9c67311ed0eee4ed801a86f703242414363878e0d8a0a0c07502810bbe1118221224106de177837b036d0cbe15581fb12d10bee26184ea85ef181c3018cc0856f0d5439d873117390a964b486f0829f012c77940858bf602120a4c75d1f6233aa0a0d57d292a1b1425d4137a5da1b8a099c19307e500d6512934704564482017c035060200bc099849d132e0b7415289aa82670c040178035026e218c32584010cca07344488a591dee28da01ac301005e00d409987b5029e06c40a089ab05be13a480b8db30e5a1dca0a0c301005e00d409994150bc21ed40a7813707c224bc0a49431101e1b0436486f30f12050417d82f710920ada17dc1b11916307464b8af105f505060d88bff17e6300c6028c0110922bc42838bfb17ae0eec16f81410552036c96b9508826700d40a781b1026e0c040178a59136e21244978133065e13c415b432f82660cbc4db44f185be1de217dc12b17d1053e01a8137060200bc7a18a59106607f4a0a87b50bd617844d584e91b660bec17b86c110ee51ac22185770282054441d8c61195e278c0a744e985be13a217dc83b05f632ba0a7cc23029e2fba17bc2df0ee9076620381f90e4103061fe83f518c500d651b81d9026e0c04017864b0182265c1798034818307640ef81b1125e3dfc09b8301005e0bdc35980c085ef142c4cf86310a3a194449d888b108a13c2148c3ef07ea314201ac40107c2073401a829083b328dc09b864b039a0c0401783e11ed61c2c14a892f026e267c0ef82f70e7a04ac42281d88ab3) (ReplayFast.packedGroup 6 0x31ca047d577011d04de8c5811d26fd023e144808f037e0b3ca0c81c7038a0c44274813706621c5c3b9433186622f544188bb08663209441e8bb2862303fc2398310826f03fc2398331023e04647f18137062214ca198c0ff08e639f487b811d210204dc2999469085504de07e80ff08e610340c7804b296e484c01485bb0a8a15042a381370d3a214a167c0dd059d046608f811922fd0b3e1448473011e11c416784e906621f2412b83c5a6fe0dde08f91028663023c07f8289037e0ddc23982cf026e06e434e86e30d820cc2167c0ff059d0dde2398533059f51a4aa58cd885130a243238473011e0b3c19e843301fe51a416f838d0e3a025c14e82dd06ee10ac044873286ef456c47d42cf8512191c16f838d0e3a11cc04b808f0e861c7c2998137131206e43b5869d08a221dc02583910b5d0a2616e82df08e6025c04780ff08d61c741c680dd0f920fc414e8743098e0a0c299813722b61dac34e8a07052e0f1437183770dd21ab4349871f0c8656cc2e6856703be201437f894912a21d04a4c82ce83bf4c0c1079100826f0a2431083c726d1023e09b84730e86023c0e394b505be03740be89171456095c3e481df08e6173c534408f8e3a04dc23983f1081a12dc23886430382060432f808f0c01197e09b840d096e11c432181c107e201b4300c38d0cbd12de09b84730c0228ac25b47298e861c7e0be8803134912de2398097071a12da300c7430c02190c324866b02f9180609b83f105ba1c741c68159026e10340e08181170e11cc04b865f283207143e495010c02034c2b6937e8cbf04dc239840d08e2506432187c904ca07049bf9103238612049b94137826e0b7c38e865f08e25064399471d870a0dfc628465f88e604dc04b82df071a0674a0c865f011243da32fc51118d220c464f46018112424a2b6c11502224202299c533288243cc24093608977045c08e9140896f0c642744323838e067606e8634826f04dc0b7c38d0716071c2f24137881a47041558239074a0ecc239809702de05d40ce8a27096e50640e381c51e1a04dc4278323097504de786856d068a04dc4c486048adb456ca4b44e9a64a437c2409322897712ec2aa4323868e0c640258322897715b46dc865e896f11cc04b8471011201e4341831921bd0e7e25d839f0251105e2e5845082b311c44d2801b0ef605621a2c4b7068a04a2209c3df10510f1e24c848126d90b062af896a825304a427483c7003620b464094b505810f1ea5d8c84858320946414189930e1bb2094cc65108e20f4640812900361fac6414129825220f4641412997c61c7438f84e9082604a41f882c1078e18045dc8189112e2ed44d98d12878f006c274871d040e056c2e642c18e3a006c38f8d871e86056c6b781231b0904a600d871d10e62f8c38f87c118a60b045c98d871a663d0c0ad80b71ade04a46c242c1803621cc160871d0f82314c1be871f12862f8c1e3841711b2222c3948bb90313006c4398d4d111606245088c4b125e3842394c71d17c60f1c00d8f0d1e861c5c4e1815b159a0e843c194c91e82074238fc831190a5064274471d9062321238cc4c70035053e2258451029e56ca2f1c5e329591c460fd82e28e1b1c5c00d414589f614740a2851e8e0707040e546fda5b2531cabf81d485830b044a046f99eca525a2e0c9e50b821d8c3af93528de31c0c8d046ef8cae185c00d46858eea18ba046c08d012e01c425940e385e60ffc07146358c6a140a187c6470b8a0c3c6f18a19130518d6412882d02f90e6e1ea839a88a71a1462543c3a522201494a43bf82fa200c0f9417d8c5e13c40be801a815b02b41df434185a60d020cdc40f08a506260c483c3016e066a317c15916ed077e41281de87f70b74a25439f873e18bc1fd8635222d17fe02f85ff0e961d249a646b3a8be5182346c8391979146633685188d0b1e3c3c88e4c88b710b422d468387061472340ca71148e0854532466b904a140a062c0c503a9149e26592cf28b2149a315c7fb0c5519866ee88251bbd197e266804f27e515ee5bb8847105a2eca2aac72f02ae065c5d192268a674d8c9b4847b21ed02960528028857715ec29982bb0aa9194638e890a8c9f055c1c792248c9b211c41c8c728c9730244238bfa886310c484d91cd041e46ea218c431211e08448464431845210c231ec63d261a083c95f463d8452087493a463990e6210231ac62f08fe44aa318c00527ea4a0c869462f873e0fec24a847d22310fee24c849707f518b618a836a8c571ff4420439f873e475424d8485275d109e9c3821126010f76390842685730f7415c462986760bcc1c643698ad20da229ec53d21ed189e1c68a6b071d18862408eda8c3f20249b9461189561b9216bc40b05ad183e1d08f1489e7186440943458c1e1ca427983448c1f1ca4307848d08ea4462307d10b09024e42304ca8d024d181e957844d11422c32302c66925dd180e30c8a0a8c032ee46c382c11bad136626c85071bdd17fe9af876127ad17d629a82df0bd3056423845e580f211c22f0c42d0bf9177e3348daa8bbb24bc625420980ea040a01bc03704120ee61dc83a700161bcc43645d9a96a006a2e5c69d0d461dda2e0c72b13ca1d5c3b393da8b7f49ec10a90c28b5312342d445b78d6e0174a784025804a36ea2d9c02513d916a6012894e85270094149458b804a))))) (q (q (q (ReplayFast.packedGroup 6 0xb7c170801b03120f3416580e7296a106c48b863706020ac40f1838323c647b4412872f09f6309460c82070b9206aa27dcd371a7a149c25b441b85960f341a68301003606240e38617296a0b8416f863f1312195c39785c7020e025c3c7841b01cf039c07481e31a6d106e84f822523d90b2e00d8189038e0b8416f82cb069a1e3c00d818905c20c043f894b513121cbc1c192a6879b0d3400d82e103120c043f881c7296a108c1e6878f0706106c95389890e5d106e16f82e1003606240e38423079a0b2e18087f10706041c0028003059646c21e6c1e317e50d3600d82e103120c043f881c7296a0b7c083802f0846308c1c186f4850f33fc6778d2f069a347a127c1c9031106ae04484b7050d0626294852b079a17d400d82e1056213ec0e1862507b214bc0d5841b0162156c2bb823703c6039c1278189115a4164281452f85c213ec1ec852b0602006c312824d038617d416f855b0aee078c07384230d0646c47c78005217246c408d8725229d13ee27d852b05c2078c2ad44fb8a5214ac17084fb079a17d42ad80b70dda3afc5c4452b8bca1472294c01b296a13c2293c641077914961e2912c8a37171c2d2451188e219042bd450f84ae2dda27acd7b057a2eb2274d307266a082c958447388e614aa273c4730a5110f6239843c89c711cca6944d788e653c222cc47308b1124623984d68253124409444d98dae04a2249c4930251123e2478128811302240944087810e04a225ec51b025112de28881288937143c09444998a4a04a2246c48d0251122e2458128892f125c09444958b7204a2243c48702511216242812889031204094447f88fe04a223ec47d025111ee23d812888ef11dc094447588ea04a2244c49b025111e624c812888bf1254094445d8db204a2000c47f0001038e1c380e288af102c31644338916149a215c0330b510fd636283f4884f180c2f243fb93fe17920efc1df28910d8e166836287d720946f443cb906220f472243c7a81652cc14443958d3a0e520a9c01902a50526a5d83f0805f052401743c5891204a21dfc82d0d190eeea1883eb10150e761f893e3122d06160c2857f0afa49621bbd253030a16049a141918322185c2fe864329150ade15b8b7686ab13d42fe431f8ee217045bb4319804a072a18bc59f0b42138218ac6cb00fa1d1a188c16918e1044e18c81130776437a08cc3cb02324b12187c5bd0ada40a48a0425785a6095a15bc2b706aa1cd45d04307884e4a9212bc2d5057a36020f9c1f304ad0b3e36586c506890a4e299812885130e7425e812883e70a240f9932485131d9c3a8937a84af4ddc3a99386849343b410792f283e71d3c99541df8c3217920c0c457025100b68bd917f08ea13dc01690810b6e23cc489875309ad00b627b8475005a1d3c3ab918322d60a2c8a7852f11c6534418b91b7228223048b1402d88ea3adc26b80011222243c8c1942f29a214bc8db914f12ca458a000c4d70b662444000802c82df0c1c09441458e3646843bb86dd062a0e2a047c40d28be1acc515833d1aed01e61328b72805704dc99640258e860c8c01286430e3d00960158323004a139426f84e70e361c4c38b8707011e04a43a1818f00f2076c216867f0bfa14fc38f94a5081a0714a29816f288a070439284791cbe0d143b59495071a1c747378337165a095c2aa4079881a1b6c39481c528a605bc3a281c1110e560c14e838d1c0d00ae01284df09ce023c094818f0c8e00ac36d8461051100ae389818103b50096047812900560094236807903860b7c0a280770b5a514a03cc02b004a1034394864300f2077c0e08a930ed9077e206816f127e0fea03cc1c50e5100960478129005607f4231957d2b0600940ef81f308e2092416f807907163362124c743077d07ce2308647031e185c2e38a4f03d212f42ed844509ba167c2f041df804a023c094802b08c607f42528a4f018e077c0e3863483bf191cad981d4804b023c094802b08c6560cabe81fd08c2191c0c790730b3a117c2d18f6f296e0c3c25e81df2b661d0c238817d00f2200c0128eaf0eb5077e16f95b3138607ca0a2d00f288900ae06e802b05be05140ef808f0e8609240e2871e84931f2438e838d07e210340b781d50c8607049098e5f2a02017c9b9937f25524e2c9b384f7052500ae0a281df011e04a43a1840d0492506432181c7038a1f241f8838d0e3a514c0d7816f038254649098e5f0056032c36d9495165a095c132805f26fe440c2d4936684af1f241e282d309b109260a281df0e8611c403c86830716037423887c90e3e095c0e1937f265a06bc1bb41df85ba08e47ae87c90c6a0b7411c81df019e069c22e808f0252190c2ed83bd06ca1cbc3c341df881a24fc15541458512023c09482490e86077c22380cd008e12d479485c708e205f403c880307161cbc0128683028a489a0efc1290dba1b6c3a1840d03be24fc0ba82d9292a39aa0efc1290492191c20681c10bb638b42a285a70b8e1714238817d00f2200c1c5872f004a1a0c0f781df254d0a2604781290492191c3a1818f073e0d1406585c70b8a1374271847102fa200c03c838b0e5e00943418ff52aaa249c2ed42498c8e103401f8367122a07020c0c42d231d05be5c3818101a5023e0b7808e848f1a2c123915304924632123c24704964b02047c08f033a071c38e41bf863e) (q (ReplayFast.packedGroup 6 0x1c7408c4067803601c4036871d023e006c04e90f9019a019c8798289143e01cc178834d0132523c2a740cd85a60af4615406789ba0274222811f00ce43e473e82f10282028c1588073005206442a3813d0a8a42b41f885812206254c0cd87ce80e7047c87c82f1013a01cc03b80ff215a0e7c87a81cb0afe03441f8816b0c7e28c4086406d80360bc404e82b10e3a03342558d750eee03c412b80d100da03fc0e540cd80360bc408f809d21e601c42e383f1019a01cc03b8189215a43d4851858322061f240b588731d165064880855702a5033603382f1014600a40368fc680e335241a0406d85e20d34078887309a5019e06780cd00c20c64078402d8036131c08e809d00ce12b42538217033245f4016918680cf006c08b809d0602245401f958323ca0c7402a807100da06248e391e1234e467c35f857f025a019c1f888f50b56549c49481670502139c0d691df0aa6072c22291ed287203443f580f08603047425d9181126e01acac28045228e45ec2a882d318d5085e2588117122a00fc8f3831d042e471a04ec09d003507562f2838882f7172c9fb409d8e3a025c158817b05760d0411c809d03a905ee38e80970562185c18280f104ae08e4372862b071a0c0404e8119019e072c0c78643011e0ebc1cf834509ba52dc493817a878703440e54361823206c41c4409d813a034408c434d8146040e0128102860b0c1419ac2d305923052182c2b12a350c0e20686431d8d0bc615882f086030ac41a3825701e208e417d81cb01a2006a17dc2b1081a0aaa178c38d0e3a044a165d08508be421a12fc6e710ed093e169893483ff4b5c1a341a5a23a11d489341a3904a351205ec0bd084d05aea0c806082a70b4c27a41318f621eb46ea40f185a60b541648d4281330b4c16a8dea80b3016424b83c521c101668728129266101064c485e30c7e13848c2403980024a341828039251e1b04000928d00361f9494a877d04be50f201cc0010d9e05aa001c097000612bc0784003812e000400184a902d5000e944800300024a3435d86bf252e49bc44295628007000404b84b325124a1c02c8005251a000c8a680390996010491c806711e223cca17891309c61a2494984f7192e12443a1813080834a1c002914d099600e404b8001251a01b404c88f1285e138c21e86950aa24a54905801b008204d40d282fb0051026602c8005049e025a001d289013223d4494928700b2025c000928d0502482c0d1958303fe24540a980030bca18fc50b42818aa2139a0ffc1a31ff5026602c8005012e0004946806708b248e427c8099235d058e038958280f718fc1784059800205ac000928d092a16d42bc807b00b212a425792890afa15fc94b92390d82147c00d861d050101ee000928d0af201ec000928d0036058c3f2929482c715e40008207294d01660b18001251a12542da85790a3e006c221861d03fe1b0402c923905030a04ab1405982c60004946801b098e12542da851f08864a1c85b8033087a23b443485790afe016494489e9000a045454991ae85030a041b087cb0ae107fe000928d0af201ee94b95330afa48e4944807b2981058e000928d0af24a3c3ee87e90fe64a5c94a92852b8e364a078c16b000300040ff92888003058c9478001216e001402e871901e107fe00081631b2607fc16585c708d90bb60e381068003058c94781ff094e4a2416585c7000612b49438005122a00048a640f181e24a4c27b85b28597058c947800501e21a12000c4cb01e24a4c27b8000849f116427b9292846f17941c541ff83fe058c6c98163251e07fc85b84872a964a220ffc163251e0014245847f250e4fec944416382c6549485b416382c600120d5d4e508e5058e0b181ab0caa07fc34c869b157a4a441e1875f197107fe36f92930d821d4c94b81272b1d06ae2f4816382c64a2424084ab250e1d0c0d5929309ee02fc47989130e3212420d5c6b7252506260d186fa82c712940d490b7000a1234adb928682bf0034228412186b210fa07cd133279a12049de40f58ea61d8c3af93da81cf350c4188d6a81c71e54071936b0b064e0a071c57f0c3d021625b8b768107006c0418471296a2de44128120810703e400d81890c2e020c31f86570b8e02240c480830036185c31f86570b8e025c12781c7296a0b8416f8107213212dc5f38c9d1c363062041c01b296a245c127823701ce06240e382e105be03d41ff816305e60f541c3808501060bb40d5828706060e6c19a856f286d020e12782e105be038ca2982df01c61ac40ff815f070e0f541ff818900360b841798617010a13bc17987070e26020ca468e8282c731346138bdd15fe304207ac237003652d41278189038e0b8416f810702fe245c07a84232352469c0b180b10236422c4f380031a9e08348d14163a27606bca29946f059503d60b180f518c230a457f8c128597422c8d184230432469a143c18728a6234a11bc23701f306240e382df01f108de0c481c9031252ec00d8189038e185ca5a82e105be0ac414389170c7e262432b8c030b8e08dc1658cee846f08dc6618d1f0c1a12dc4ae4287803606240e382df296a0b8414342ed82fe061ca8782ec850f0ac41438237059720946784237846e20946624237971222245fa8c01181a22d411b905e8357456caa98093286d039e2118189038e0b7c083834d0f1e) (ReplayFast.packedGroup 6 0x17f20acc1c5038605620c2c18506ed06de0db81be83ab185c42841cd839a4cc205cc9b1104a02e20e9c0b9107a24d20e8c1d1272e441c242938c83a30744094847b2759074688a8477223d06fe0df939a838f071c5bb41cda1ca11ec99d41c7908e2ec20dfd3b108f6448a0dbc1b708ea120488641b7a726123488d41b58c520e3a0d9d0390e41069e854847f214906960d381a5091a122c87d41a7a6c643dc2499376834b43cc23c9364833f44b424093b6833b27e4615419ba48a42cc107924e828305049d9912708f64e720b7c51910ed05ae9e4848d225d05a62458493224502b605685fc82cf123424b93a282a735a419c8d730dc50516a649530828305049ca84812221050624681a4826304c44a34137a6fe440c2409372824b43fc9bd848126e1016602c9333268a123487340d980e202d65fd864b0036269c41e8c0a80e301c4a5d801b01b252d403880830392027405a8125026e0ff40a08bef16f203a41da88971116546c61183cf016e284465382c910e212dc1de85c915dd0506412809c826f027400d80d9296a067c038408d807e0232092c09d01b2006c087d4b5021d036603880d901bd03ae416809c80e301c428284490a2a06742bb85e50a3a06dc2384071824a13c4075855b0bd2020c238866b01ba073416487790a3a156c00d862507b209340384125803652d42f440eb803603ac27886230f6617a2075c3d70a2a112400d85e9010619ac11e9049024a14d409b87790a3a11c43c782bd01d60de40a2816e81d7006c0418471024a14d415e844901d60fcc11e84050e36073408380d103a2476a09bc5e9010619ac1eb8237209104962c28f9a82471a0433e867681b320b406c410d8efa424206fc62f01be190c091809d0822515206fcc9b021a31c4604812510620434638801b013a037c4398c210f82317c1be81bd03fa30da092cc09021a32b4091809d01be049462f8a77069e17746524125a57218ba091ca4b021b049431781c917da048c6048c9b16ee04341da8c21112e02dc44588af11c2284465c8ca5011629d43ce86f3132a312a092c0d90c5d048e0e3862e821b03cca5d81ca81e7006c43980f1813a20b44128cb881bf32e441e8c7081b352ec04e40c5820e148c20f40c18a461962058c2c30a1d027604c8067018202746068c9f0162031404c8c7516f6140c0e28bf101be006c4398c25059a02dc4ae81250bae174c3068879195224244c48501030232c2058c09918ea02c404e8c0d0a0607145f8864301b2006a062cb7b013a303428181c517e2190c00d80c5193e145c65d80d99e86146cad989c3077a313c65885b10f121572062cb7b096e327a060c503013a30343218099003607145f880c1197656cc06283bd0b8e32a46588123189e03367a18066818b140c04e8c0d0c86006cad98b7b193e12dc06280eb187610340e0952d012e022488a84ff224903165bd809707ca4262060c099108e31d204ec09d184a026400d887300cd027604c8067193e026463a83ef16f613549f688d714420274058c8471975027604c8c7500363d0c1c08c4e8133006c64f8099184a027460680b1197a52d40668cba8163327c058809d181a18ec61d8099184a140c0e48bf10c262dec06c9474816302646128c9f016232ec04e80cd181902c605886f30a0607245f88099184a0f3c64f801b038e52d46068cbd16f618ec30980b728ea03a4444888f27da22c40da839905920952058c099184a327c28181c917e2006c53a8cbd0c260274606863b16f60314a3a80e91976222416f93ed036a03043bc8c4f0fe20b2403840998a0627ac07982db01e20f5c11c827903c21ad4058850316f607245f8801b10e632f41e98c9f0c7603a44708889111a2a6c9f688c306ea06d41cb80c1093a02641898c4e81e7043404e8c0d0036546c079410d993e027461d82e119762dec083950c81e732ec61d8c9f01e606b42b18b7b020e0b148ec40f180361c6c65d80f1193d040e25384a51c0d03c604e8c0d003603346128873077d03365bd80c58a0607245f883cf0a2e03a405b82d10da63cdc57d8cbd073221ec6d48a74813b071c2814099803621cc65e849d0f1e313a039c4f709f247aa038c1e3007101b608f87610855019e13f81be80870c440b48b6905a23052016c02d019a01cca0c801b05a60b2460a81a7037d00b61a080cd002a0b4c06281b2802b005415d8341047200b417d81d2805b00b400a8066805b00542c5834105760ac4016893703aa0462016c2390b16003c00692d706c20a6c2f38276802b00b400a804300da560c038406d871a0054035804307e200b438e806c808718fc04e85c70ddd005604e82f100860e3400a407385a60b546384015805a00541f8871d00e5010e15885c702820e3400a891a805b50640b58641013a0ac412b83bd01321654021824f071a1c7401691e2808727cc39f803f00860ca4384827a81331904584809d077a0ac41c6802d123501b63e4806d23de045c9bf40738f9201b49bf40718e3a0e341f887c900da04da016c71d071a00b400a406d85a6141a00ac06d002a019e038801a802b0bc40368067013a005400d85c9088612d403b80a30206041200ac2f1013a019c2e4861500da028c15880f10036110c06784b5143e0a2403b8a09005215cc2a0801529b60644a62943d04b1019e033806d8562))) (q (ReplayFast.packedGroup 6 0x3d9c180804b1de600c427784c1072204a4009d2cb009e3d9c180869d073a04040cb841b002604b2018c0e5004200c49d88485278900c60728021092e067a011c0e50062120424293c5069e0ddc1ce8181004206dc01185670dfa20f464e412983022dba018c0e5004206dc9d88497033e159c01093bf036e021c07293b1092e067c813803105c21bf4094918d0236057c9a087e726de108c19892b70719057e9d8918d02360ac43b4877316ed054e13d824716c104a602594f325960b04a5b40e581ca006c18080212236448c23e819f1d2a021c0db80310252012c96582c106ee027ca5b839d069a06045e68825179504a6010911b224611f40cf81b7010e1a740948567226e1f4443b805e8253006c1808ef309de13041c880e5004206dc043911b224611f40cf823321561a74965812902a604040cb841b0027057c19180130392097ca9585ae82bf072c378833082030b2413f92d902020cc20a9c021036e3d9486280e5010e446c891847d033e08cc85590fd06162d94096cf650836054a094c0212236448c23e85cd033d0396010911b224611f40cf8087036e039437e841b0ace0512072d123003600840db8087223611f40cf8e950062039402592cb05820b84a5b40e5a24612dc00d8021036e021c88d847d033e42247798111213a0394965837700e20f2c331945481cb4b5c759832307ca0f2a043c021010e446c891847f225d021e043847909024eea043d3c9090e4ec202dc0711379008e1ce807105a10086011802102d205aa011c023004204b4361833d28d252cc1bc80870632057c02d4087886e059c292405ba24604a437b4023804210dc16186e5010e51a436194b300620c4c1bc8021004616342fe80e500b62a340e987b500cd074ea34812d0d8652cc018831306f20084011858d0bfa039402d833d03ae074c2cb806683af427424691fa81cb005c07284c482bf0c441808a78825b006c372946929660de40108437076a0664546805b1436026e198808781061dca02dc00d002e4b6443980d280473a54246903a8043057c227954b0996105498c81d700b6085404385f107824d4c7b28021160a53fc1e69233233211a48e189df246e1ab49359203051e017c1a5812d0136008a20ac4150997552c0af844f274a4c2426586c30dc5132e34f820f2565113e0af910d225e105634e86c30996105422744cb86021a74a59946906f2003422883770631057e265910d02be44b422f912282bf057c1bb8f650d9e552c2f8415f82be159c26691368997132c2448479278a11e426a83771eca08a400244d582be159c9e984cd951a14b20afc46b08d219a40af44cb88f24e6a1f5c38f0f4e193c911847f2441069e0d390a687970f2c1f58de68977117c24b9134895f121c23f90a689531dd4420449d871e1c841c641b3871e06cc1c6449b9de60c6224ac34f060244f2249c7a7071e069223bc74f0ece4ce21b6d3350eae4e9a16fc36d05be29521b6cf6708960db42268669082a0e7a239c301046f13ac2f6831883a3074411b81d108e6442423a9116829f025c36081270ed6020c3348477060a0d3c1808331029e093c25e81d088ef1b0409383190682020c0e5842100cd11ce0e88481091a4e3a147d31924060a3c9ed447192ee2dda152c2a501ad008e01188a303ed11661bc8318849b4bc410790ea838b0714110820b21b1016602c899b049a4302042c49b0109064e1808193281911261bc876b05be0ed40d0443d8c6210c40888115210e41ec108907c82fb35cca9840a3814605f20eac1d502f910ae279817c883750d40be41c3838605f2020c04102f90c0e181817c8823146c0be407b80f605f2176c2ed02f90c5618a817c832306440be4405aaa605f21fed2ab02f905260a4817c829f053c0be43f38c1205f21f7c9b902f9049e093817c877b0ef40be43e5a83205f2103c20702f90f66537817c87a72b740be43cf899a05f21e6d3f302f90f16a66817c8117022c0be43bfa98605f21dad5b302f90ebe53a817c873348fc0be4397a97605f21c0d43702f90de631f817c86ef170c0be43618b9205f21aac5c702f90d3e30a817c869b19040be43418c8605f218cc65702f90c4e32a817c8623186c0be43058c3205f2180c61702f90bee4238c6885e31e9c1c781f285c3194c0be42df931205f2168c18118d10b3627b86b7035504d687190cb00d21afc0fb4121824204d4894848b226904d6249848d279d04869d4911308f24e7a052c1350242011c05241c982fa07241c38196859305f41198a0d25950b1e19a8b61058e2da2162c2dd01e50b0e0cc801a856b0fc40bf87c901c5062e15a818b00350af60708227041a493a15dca6515d23a4215ac27f003616142694281933205f213fc1c902f909e635c84f700d206aa102c205007209e45964205840a08ac41f4279841a089486541e3812a38ac66c41c5a18a085493e41ada5ce083c870417d8bd21d0c0d6857702fa037433541ad838a078c0d6801b10be17a212cc07728c506ae0d584d6814702ac051943684af122422f90e484ab43a49a38497269d093e15a8660849b125c1e290bb0416433a11ec4d908a508de24b847d078a441210bc83516ed07f620883fa81fb03f473541e38cd613c20e2cd0b00e21914a5c8d0a838718542e485690abe159c90040ad815a0d520dfc7fd0c92) (q (ReplayFast.packedGroup 6 0x274087c10f06460a42087c1c90036043c0e54291906231a20e4c01b0fd620540e4417b87de0d040e587eb07ce10841ca817b077d0a3e03881ca851b0d041da427784ee0a348f9847b23e90a36240848d23e109de84c909708ea4252137c5430549091614482df073d06f62158a330e0105fe97b9323042a43d2088c07f00361fac03340db8f4e0d8492084b10396036c0b0872f00fe0a3c08880210e2904469be918902220cc20a4c4fd23c1036627b84ff23c501fe06e826f06aa05fc03f834d077a0f9400d871b0e2e4adc0a481bd01b2142c9f688d7048a0ab441e8962848b0a441228a210559091613b8c22837b24045b087ef16d22d8c0de8b6e82ff006c0388355040d01fe06e807e814f394c102407f869a4adc053807f00e21c7203fc34d0eda4adc053817f07ca1d0c03f828d071a499492f81cb06220c6425584b124b642b403686910066132492884e305c6239c93382451f590a3603880a782ce4f74a44407f80fe059c3b98083291101fe3b682c300e20ae4160815d07ca1db41a686dd256e243436d801b0602081c20293e509621294ae181cb014e035c03f828d0ad50b0e1f2810685831db416182b9895609ba147d1e70fc647b2146c66d0a8e0bf439e91e884ef20f460a426f840e006a134c43f02ad09961a081ca84bf076c152424f89ca0d1a0dbcda7036e12240cd41d78c7a075a125c4970976117c2c090b283ff18c40ff843082e305c431840f981f2092c243847f224d092e88e8479276505f60a28f4302f9091e1bc843483ff044408a82ca817b02f420d41d7966a42f20eacd93131e075485e847f21850756240863c83a70d040e041cd85de439411493468387055ca7583d505e906fe201817e836f42c4857848f2165069e1bb828882f3130426180d708ce00a20b5c10702d6100416d8239068505ae08392d713e20f5c16d823904ee001c35a86f30802352c332416786f20d5418c41518e1e0f1209dc16702764da423c936c8277121c2409376818f1f04033404f813e05447b2835b027605ac0b48599018e013c268827f037e05c619884b70795013e063815106b605a404f813b0b3205e40b8804f034e05dc7b281bf1eca070c24c80df039606dc04192af128a07fa0e1c1970736072a063c15106b605a42cc809f027605e40b8804f034e05ac7b28089013a031c0cb839b10622da2063c4d104fe2de441e8b68809f3cc41b4886f009e19e406381c2839309fc03341bfa2420014318822706ba059a0d3c1a7037e48ac240922e83874abc0ea41bf834e12bc23c9228831b0bac3ea82e882d704ec3e081688277027c2e682e1062604ec0a8835b013e16642c7859b02d606fc0c684d106d2070c191808b2a5622820e1c4d10ff6072c1c6871d031e06e418784e10836065c1f541bf8b36027c04891a1103a072c1c683ab07420efc37c886e831b027c0a8835b02760634a9592af127e05bc07881b781061dda0c6c323037205be198838d0e3a0c3a0b5cf65089a112c4e5800d2a5619a4a4a832323420e340b5413b813e054402584510cda2f3c89e84dd092a05a42cd816f0276152a0b7c09f02a23d9424a8a2d227a137402584510cd219b45e7953d128a1bf40b4816f02ea55540c683b906e2072c04180f282eb0edc1d883a906760e2c186828d02ea109404180f082eb0e2c38e87151fe905be0c78175037e0c8ca4a838d025905a604f85cc82a352a4a96834482430484748848b1d01048623c848d2011027e04f837700e1027e04f838d05c24adc04f838f125e019a04fc121013e0d8404b837702a211bc16782932a621f9c0a0415186c2048404f809706ee05a414987a70e3a0bcc0a8816f039505461b086e519a605441ef958b066505be204948501ba05ba0b4c36102420ddca594121813e0d8404b8377068a124c4978121034a1c7417981690742102c20481cb19a605447108333012609a43bb884082d30bcc23789331f9d04861b08097013e124c1a2838d024210240b4412186c2025c04f8345151a0d8404b809f0926072c1ef815119a606340e1838d05e624bc1bb834508de0b8409081b7057611a48e1846b0ce61abc00b81c91ce613142b081b501261db442041c985c612a20e1c361012e027c1f98344836f02245b9819f8f5a027204fc37700e2027a080c0830ee9027e2af856706c2025c1a7801b02021fec497809f0dfa270c407838f0f4e136c13783a70bfa04642884101803615a40c38e73031a04042af837700ce1ff41a684e100b6505473d41878ce2019a0c0c34d256d05a61bb836108de2a348e1872082cf43dc87a847f21f504061bb83f10ad2159c1b08097069e1b9434e86e310ee19cc362812702ce2204a79804b02d2070c3d3810102d61bf4407876b07460e8408c836b04c905ae1278331097a281a0b4c38f071a06d449790391a620ae41f6872d030e1dcc91a82e282cf0d84372869d10ee049c2b389c300cd057e32e81ca825b025c1e58331096e281a073c24b01cd04a695b8840806300c40e641018d3a56dc43b813681cb0c1455e40878456087c85d4031806211d424690e280634384240932e804711140cc402190620272009c0e5020200840db808700464b2c0258481231a046c027922d1ece0c04779803109de13041c880130af21732080c0e5011200840db808700464b2c02792312762) (ReplayFast.packedGroup 6 0x50c0ae808d05d600ec1aa846d019100ee0208143003a02dc0ae808d0512137422281e905d6088c1808179062a11b403e86cb0a9a2a444ab803b124e176ca7c8e6d039505e617582f51b25023625184a7011905760b180410286040400e815d06aa11b47038175884603220aec143016e007402082890886111427283af0f3e0a2427283af060209fc1919453076a059c18a9447122e0a1c1f487e30335054618081508287010425086c30602050c0a8c0d727ca1c1c36f4147862a0ed20a1c4a50942045e34c83c4816f010405b81170d8612940a8411782c602dc00e804105120d542368ebb01da381c14280c9084609741368a3905d1032616580de816f03240678041060219bc24f84450942137401d846d016e03b615d884d14be083c7ce40b78082111405b8465150a035a05bc66f003a139402084a10602033c064849f088a137401d846d1c0e034401480b70bd60d040c884312a7e045a05bc041093e0ed201dc3791ef2118c21688ca803b007401d94ff09ca01040a182fc807700748ad8041088a012423084650075012618080d70e1e540a01dc01d0082050c01d8447093e51145de805122b62c1407d800713f6098c739804907fe057a024c419071900760208143007605d4232801d05360a2200ec66908c2119402480930702130c37086cb0d8e03b400381e108aa0c04253801d15521fc418d8325082602dc04581010e4d02de2d883810bda0f64379800b0cd20e3416b813f021e3d0c3ba82b105c6245c51c86af0c6608d40ae8331016e073c0d18d46816f051c129853904a202dc1e88cce828f22b4459892110ba161c2ea853728ea33344188ce0827f109c2ef401d81260e0426185f30de6002c04d812f0e4600741c7838d03ca27ec1ac94a30051007604882ff122e041432c8323068e09f423882b70f5a0072024c6e1033210144b58049028e130c0f781ed00520c6c4b7813f06b206fc1c64175808203b40a1803b000e035c3528199080a09cc2fd817506aa5114aa0817908da062428485ad147106263528199097e0d543548273101a1fc4a29827f071a076428c807f137905e60208143007603b406b86a5033205d41aa9541288a129c3548273101a101426185fb0a9a05e412187f128a609fc0ac82e3071a19647a68483039105e6352809b03ce0e3c09783230cb217042384175899e0b0a076c30101d9050e18086c309421a7c06b80ed89824f94049838080b317b41da403b81da016401d804080b3010424f84a706aa11b466c809b0fe201641758f43024301fc03340598082016408ec35500e1026e1358fc280b303b401dc289007611142238cd9110e284c028cef30769010602c8051013601041cb954b1fb6336404180df018320b404c40418136108c04d80511fb6016402082b92a960c8c51380c08083026c0288fdb00b2196c04580412a961064191812f0b76041c32c802f107211c2020c051013601040f693d90cd209fca3094530331026e02880590082552c7ed809b023a2a34a96836f0e3a0692072ce730395026e020809b02d20f1a04dc37900a2001c1c6838f0136167c0bb81930396053444f409b80a23f6c02c804105120e347ed81a72a962a3424e80e50812041c0608a0f05c5014602c954b023a2a34a96809b012e23ec1c6849d01ca1024028409b823a0c8c02080590136552c180809711f60a1431881210b2209642188423144e148a08ec04100b2025c1444051820e0142072c4070939026eaa5940b246e470c038816907e206dc6d3819b0b02123c244911280b31b0c371869f008251a400680192966164caa5830100b2050c202819902f21b9434d80e501060f3c07a8127031206cc0964059a8d21b0c19e8593035252ccaa580591336027c4539531151a1b9434c875b021e039425b8ba3023a024404d411d883e08141c6873703b2148a020d5b700810146291843080830144180804100f61aac7b28887013e126a03dc66f0082552c180807b01eb48dc546845880f718c43b6808501ea381c0938e431062108c6f24041aa960c0426d86a30166010404f804f151e2a3417783b70ffa1fec1d8875906e605d2020c66f2a9602cc31886f3001625146d3845f092e3a4403d804113be48dc0ff824b16e5010624b866f08be3a44020407b862e470a028c66f2a96048c17e86f309b62514351800b023a014407d81ed1eca296c387809f00f61b1c168825504ae470c48b824b05bd0476aa5866f1b2618c41658441023a2ddc080812f058d0bf63b885c101bd045e6c98631022e0c7a17ac33505962dda177c66f013e17347b282850b210b7e98982151375095e12a82d108be08bc4dd425584ae0952168d0d504ae4d3a165c6311b26263c3b385be8593106c42042c3ab060a2212dc43b04b600041178a5e8447088ca3c8039044a089c8744223844642e401c822f2541088e16190fb0446437a161c2211c7d074625a81d082d753e40b5945285830fdc3b4876522410ae619192d684af095c873847926890ab6180842d288a035c00c84c11f150a9615287530ec64d52152d3470e9a4d2a086c6fd083604320cdcda70336160489a931d041e4b82148c5490325072613e802f104e11c20adc72f17464b7c9ab82212265043e087809d072e31a400d81c916de20f464e87eb02b60e647a18be7192a30641b18c448393)))) (q (q (ReplayFast.packedGroup 6 0xa5a031c71d1fe24dec00180730a2e0a7414f8b69052e026c1358267107a03ec19081df16f1016606f801505d21c74001805900c60364398829d053e027429e8fa3140d018e17d80de80b31d4c06f405185d2131c87b90ff09ee1adc02884d711e6244c3a9849080a301a403190cd053a424a01dd0ff045e088410a9387254a0fd498040158e3a00ec021801516ee21cc41c81c68077000c00e84c721be4c8c992805d265613dc35b81ab0232044c06f81f30e92376c99480930409000e01d8341076a000c04b84b100a6025c258803b00060c8c17480b1054a037a01dc03b0006025c028805382023aec2c440518d1e012201dc03b0006014406f828f04fe0ba405882a480a3025c3478301096208dc02c84b10d1e00ec1da834d01e6561c93b8003003a01440d782e704fe014a02cc4b10d1e045a024c6db0dba054201fd29d04161b448e484fd261d00ee01d8355012d00ee1bc83b480070c0404b81670006025c01d8341081a00fc191830303820ca41b38447033201241f2871700cd01261758873025100fe01d8341012e01f448a8003012e24dc22383810bf201acac283d902960a6414e803b009235fc3e6840d031e007419180dd007e19a436687c9065646cc1fe8066807f1944073403b82c201c40018097007612c46bf80bb0092007402c803f2b060c74032876d07ca076c36687a525921f2202cc003012e00ec256809f009206640e5818b05d6036c0ed8717029a0f7c18e87a50c0900ee001803b0d1e01642398875078901961e182ea80b31a3c00182db00b20192028c12b076a06bc4f7403b80e2007400180491afe02ec04b84b312f60c7422283f100760a2c44380508093000c02483b5069a0b140018049012e0ed421183410396044417540498006108c0244065870209fc0d740578bf6015c2024049871a000c20e806503f60122032c38f071a0bcc203809706aa12b403282eb07ca076c3e288dd033101969fc870f237d01260018049071a19cc334873d000610741c782f3080e025c256803f070217e406688ee80930e341708407012e24dc1b381c1039604440c640458552101c197402b8602059a001c003008a1562001c097003a02bc259835500e2000c0cc803f122a0c74154400380560384024840d00060e941534003803a02bc04b84b300560384035829b012a0e3419f80d5122a0e040518065009206c4ac2809f0506131c0da86a10dd61e7c3568f430086029400182a520c6238c473810912261244081821103ee01a499f4103a5d213dc97940e180560aa2032c38f03c500ae0379583070217b40158065012e02bc070406580de561414d8065066e0aac0f88ff680cb0c740a6838d080e0d74381402b80de560c1c085f9063a003cac2829b00ca025c00e80af09660d5404f820905420a8c070802b071a28e40fd83e101cf076c269402b8bf20ce435086eb23661e7c3648f1f0e3a3d0c0f98b77026200aa070c2f106ca037a057c68f015e0384154886b0d8a101c21740e1922a0e042f6807d012d02be04b8699145e01f625883b480a702c40c2404981464fc2020c2a9080e0a9c1d9823f280e1aba01dc0e10076089c10d9279104249d201dc03b057a083498b857f261900ee96a92bf0afe491200ec041015e111401d805300fa007407380490cde127c08181470cde05e2081c3b506f20c54aa08e07087a2ddc21182ca81cf010423080710d8e049c02080af0076014c03e866f003a1b2c23284470d8e040c073872302f1039e18088510be204e4014813d05d6364c16580e70881040e02080af093e00ec0818050827b381c076827b0c1e0ba40e581951d9e0e2209cc17907c62df2081c0af0cde010401d805300fa00743658e0701da11942238bbd08860c042ef810302b20f8c1df813908260e3a09cc01f04760dec27682f7087e0a7c0834103808202bc24f80b7851a072a057c0410076014c03e801d0702533c2f685f9015e0ed436584a7020605d41c6838f11ca0322057c04100760664029807d003a1c3c0578473094e040c0ba8178815f0c040b3846c814b0bac27480a516ee0cd4001821125cd029623b836c80fb1b0c25095930331014e01d804100a61284252847280a700ec0208053088a013423086cb00f9013618080d70982013203ec0410202014c337801d1c0e0e3c1c682850886111401d849f07a61e7c223830100fa3bcc42882ad0d8e119434381cb081205cc24e407d80820404029866f003a381c1c6838f05e603b41428443088a00ec24f83d30f3e111c26d81db0d8e119403e801f0a9213841a08393093a1abc1d680ae80fb381c1c780ed050a00a4343807d04ca138203ec38d027a04e41f681b480a70104080803b003a0c041c094cf033217e426181db0e2e4c9c363846500fa381c1c784131c0e0e34144809f0396102424e817300a609a43ba8189119a10f203ec3810bda129c1da403b82c600ec0a1807d051213943b6407d816e057403e82e3008200ec0a1801d013e0d5423682851c0e03b41c6838f0eda01fc24f8355080e0bcc7a1819108da0c0426f81db0d8e11943578bcf014a17f4698834110ae0aba0c8c46d0f3e35cc28c9445097e0dca0c4c07f066101f6020803b00fe05740a180b7003a088c1c78f4300fa0d542368d93011b0cd4198407d8076050c14484e50ee100ee020801d016e) (q (ReplayFast.packedGroup 6 0xe34013838e805f05a404f802f084600d406f80c1143a080201ac7c11eca09fc01a839b01e2424404540359eca3c240e1402f82d200a417482eb03f62a1406b86a70e02031a009c09f1eca0004001801d021e004c0418029005e1db4019c0830e361c440ed402f83ae18c424084f708fe44c2014c71d071a04ea009c0010ee9002e0ea899a8003027c001801d00160004087804900660c8c0418013259656d496b86c5083e266c27e803f0051004e000803301060124087800b0006007400981db059e00e2009c003003a00040198049010600c404f817d028252d413f8323021e002c0098199080a00d4402816b0986106413b802f11a2034c02380371a620aaa01bcba301d20f22019c001009205a41bc809f02fa002c00e8033259656d49ff86c50d82049c01b876b0dfa0e4409685af071a0e3c0bb814d039500de0008049006656d436086c5013e4b2c006800f04664ffc0b4837902fa043c0058003003a00dc091820513360e341c781b5096e34c481c83ed054e2f3c0bb810b09c2107c27c815280670004024816906f2043c0058003003a00cc0188039059e076c009896b006a0e341af88eb0b5d00e6018899b007212042468215260900e601c90bd0416434201cc4f708ea443a01ac29300aa021c10f800508ea42f2019c00100660f94024809f02fa1dac37e806680670004024809f02fa00cc3b582e303321bf40688186806700040248003003a00c4a8d806080031b943088033004600ec00a838d0016000c02180df00020d7c16795930bfd00060118003003a131c4cd8035000202c4379803c800300e4000824d0e9200a2021c6e5006600541c687a9293e1b941aa8033033e0fc2019c11d0dc9002e02b86e506aa002c038802280171a7c02b86df0d821b941fa80450006002c028852100be037c1fc80151d5e398415f82d501220bfc18482031741002e02b86e507ea1844022809300861c8c00580030066016401a80b080b30bfc176834716ee0afc41c8b9e8087015c372835507ea011401980710085015e022869f013e000c00e8049002605a47b2887701261c6c38b876b06f2286c018838103d607b42f985af011a0c8c3bc952a808b027c379804529f6148402493aa808b1bcc3b986110dca0d540388044809312ac02440518d3e001c001800b00260d54255804903320fd4ac394fb1d5e398402f826100c600cc02b82d500a201e202bc3550262014635e80448067037c028800b00060074263874300ae019402c934125e2004c9a9805d0c224d240cc933726b2337c01982cd26b61a54581406580063364372835500e2005202cc6a50006007402c81eb22b62aa41a2813f2b25016604f872300b21b941aa807104c62104031c3970c4d01660498003003a131c1a294e9267e45cc7b28063268d015e028821d0ec64baa028c09f000643ac0288f6522b612ac38d82c101bd014600e800321c60d14028804900610146875959321da1b0487284f721e2049c172403d8e8607441a286e5000200a40d6869720c600f447194d1049a564c356805121c6432c581827880a3083c9748103017d01165178015071e0e3495b82c8807717ec07b840480731d840e240358046000c00a838f071a101c09182f327f200741a28035033239844cd828303a20cfc2638043000206b483188e3021204d406f820f0ebe4bc201ac015071e0e34203800300460bcc00e83450d32564c022958706e606e4020402984920002011c015071a0e3c179800306020ba417584070046059447780270bf20e041388404804f0ba420382f311de17bc0768611063100560018015004e0ba417580230052111c2228039018600d201cc2e9080e0bac36f818d0d820dbc21c818b039500d670380ed115203ea014c015004e0ba4175802301be000c00e828103a20d1402b809b0b620d542ba8a0707e222a40c587a7037a155428b8c9d192a2f9c0fa8c448047101c14e81fb03f22a141bd870f01ae008c22280cf00ae101401485f905f1009e01380150006007401a803b03f607e401b80511aae0fd4ac9844504ea015401c80de80ab0884115800500da4a62028c34506a6088a01cc3f52b2609d401c82250ba24c9201dc40719b2081407782a70d3e1b044b44035804e0054001801d098e00d466c891b040a1a7c36f86730d8200ec179948508ae1024028811f022a037c083856323b1014600180351236009c00e84c70162014402c8219020501460bf805d00c900ee102891b19b21e9c757811902fe0174166803b00c900d600a8003003a0a0426380351aae52449688019001a015402887a7022602c4032d323264a0b34995405185e635a497683df02a900d601380150006007426383451ae2088c02880b10a76017406f81f30f4608c401a806382360b349aa4051a2b603ec13080d102bd009e00a8003003a014402c80df0f4e009c17482eb00c601940b288a880cb3a1427b8e9880c73a2474388a8804f018c032891b006a43941fa802680cb13dc3ab90e280c743b410f822d0426431c89883f521b501661c28c6880a3000c00e90f721ea43fc02884f721be1d5c6f282d316ed005600a82eb0e3a000c00e805921ea4da49b880df0e9e1d249b6936f04d60d2494d820f25ed016600a82eb05d21c74001805101be01649bd806316de046c08a86d5230e47ac9c394fb1556) (ReplayFast.packedGroup 6 0x43dc01090ff003213f484980ff053a381c059828906aa06e4a23800900150086003876c8023001c3b6800d001e0d041de802f1afe24c400e8007002e008408789c706720044501830709ee009458c80b707de4c2a012d29b26da084497b4011803a003c206806f053a074c00a801108d9008616e8774802f005c006800f06820ef401781570f4e001c00e83e50036027401287f1004248348518229244900864188a28802f00340078341077a00bc00b80211451009616e812e804300741f28020802f00340078341002e006c1da84ad005a0ef401781570f4e00741f2921d00ce0b7438b81af0331005e006800f06820ef401781570f4e001c3a18017032e0e641f79223244a06bc25691470866487a008c00d06aa05dcabe8007001a25541cf4007801a00bc00384a50021001e01781cb000e007e3b9870d0045001e00381b9068200341de818f0dba1b6c00e829d0ed6008c18283ef077602f437e9431095619ec1c7877f06563fb40128198803343dc87a84f721fd001e00e83e500ce003436d8007017a0e3c00a401783120032008c0b700350036017801d012e00340e5840d0022005c0e895b50d8a053c154801d001a004401781cb081a005c04b81d1037203fc00c83f10d821b1401383dd0e3a038a00cc69d0892091c2d586c10069005e2c9946900ee074a008c02f0396025c0068341076a0912006c02f039600440b4800d037205dc00f400d801a007420681d3002e00643b58023013e1bf420d81448033025c008801d07ca1dcc1538699076621dc019849d024a04dc40b809c802f230436288ab0ee5003600e840d009e074c006829d0ee900360068011012e0d148ad8029009e05a404f801d07ca0f743e187bb02e207740864011801a05a404f8097003a552c5468599001e10340e9802707ba03fc19e871d28d219a43ba81a50896456c03d400f805e072a006c02f003a0b7411c8037005e072c00c8011001e003400e82dd013e005ca3d81a100963cea00bc01d05ba0e6404b83e5002d006600e82dd0732027c04b83e5082e005e018802d066100360b48379005e007400b8019001a072c16c85da806f023c0e5402f805e006a01ac5f304dd00ce00e83752a221c72017c7eb004700741f280668017002c1c687c921f61f5c881401d80360074011806700460e6438b914a804f0e34204849c803b037400e40238646007600e81cb00361fac033801d2912041c1a6807f063205a43e0801f01ea049a00fc71d071a005200ec397003a01c42ec8107021e006c0158097096e02e40449098803b17641598098802b043c00a936901b24dea00ac07302924dc2009c0910f6e0002005c01300161f041cb871c8027027400a88250026007400d94b506fe318200ec37501060ffc3bc842507b60e0c6264013904a0054010801318e5005607580de8017002c06f80eb00e20604005801506fa211c62f40158302213c00a83fb081e24bc0fe800b0c9631b46358c2b18a20904480401580b6002e00580710027006c7a187a6801701c400d806700fe05a410340078db602f43d3400588121434004400391d2037a000c01d00060004002800700160a040e8839f0d3a111c00f86df1aae005401189530026048c1c6802722b600bc02080c4805f0e341a08409093a05cc0b681770521009e1c683011f6a009c204865d03761272013c10707860d1a00fc005000e007c10b8b68803f027400082068017000c000801d073e1b94003c0050002000c00e80070015004e1c780a680170e7c0e8820702f6019a003c001051a0c040b38001003a081c00280070e3a0e3415a40078002000c00e839f0db6074434e804d050200140038f431afa0ed40e595c307be182c4a6400780020ed4001801d0002074422384b9000a1e9c1c78207073e1b6c3e2869d009a137412f81db06020e740e580e30c163a9c1718204800b01c41bc83b50003000c00e8001068a00141aa8071000a000400180070016008c009801f019203948ad401f8006002c0028023002a0e342b28445000e298ca4f8841071e0d5c00f8107013e0c041dd824f0af5007e17981fb08b60f844204013800a002c00a838d071e000c0008023088a2044370832701921594a4f85311081002e003800100060074087800b0026381c07682850396075c318838d071e0f7c27c8431020e0cb414c8774802700043ba800500fe0004009400b800a456c1cc8120800f0014003807f0016456c1cc806680170014003807f001600043ba80138006014c3b6829d0e2e1394019816e801700040018e07019a0e3a003c341031e00140018001003a032c1aa8301002a008c1c6838f0812002c0e08013000e456c2898638800f001c0648e2f00ea527c082884107c2199a003c00704b5004e1a0818f013e007c05580a90a9217f44e7825a80170d0404f8003179e0d740b98123032500160018001013e3d940138005044600d4050801d0026096c005802f0646021401b83af0c0e139496b834716dd00de01b80de800b073400240378582022441c8b78806b000400e80030026009c04f8f650446096c005802f070e424407c808b047a114c0ad8089058100be0278169013e00a41c7856506f216bc2fb83510f82210414a83e110e63dac22881830ca21c2c00786af0485009e009809f1eca0004001801d060200bc70382850846))) (q (ReplayFast.packedGroup 3 0xacc002801b00e200ac08784b7000e001400d807100560002003c005003601c401580888003025c00d800108ba19b433a86e322410016011801d001a00141c68407071e00bc3fd892f017a106c7a1842707c21c143a2813302ca131451c829904ca104418287fb12ce074c0e54005801a00741f2800f031e0d0420683bd002e001c38e82f300461fec182841107de02f47a183e10cea02b45e78004800f00741f280670012020400b800d001e0d041de801d081a063c00387fb060a104405e841b1e861c1433a8745001603f470384c5142610a42fe400b88da0a7400a4009803a0034003800f002e043c1f2801f0022) (q (ReplayFast.packedGroup 2 0x1405a4001800a0002001c003000b002400d8071105a004c04e40038012193400d8873105a211c001809d182a0f940ce40038012000c002827f05f500160028847105a332c1cb8cdc80072bdc1cb80070139000600080028013000406f4007905a043c64d4005821e336a000c005003652d400e83e50132) (ReplayFast.packedGroup 0 0x6037400040038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38872 : (runProg 6 (evenMask 217) (s38872,get4 s38872 0) p38872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h76 h80 h84 h103 h104 h119 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3151 93) 109),(R Z6540 u104 104),(R u1 Z3 1)⟩,⟨(R Z983 u84 84),(R (R Z4114 u12 12) u76 76),Z7152,(R Z983 u84 84)⟩,⟨(R u93 Z1581 93),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2330 45),Z5759,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z141,Z3417,Z6720,Z141⟩,⟨Z1147,Z4356,Z7498,Z1147⟩,⟨Z1825,(R (R Z5017 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u113 Z2518 113),Z5992,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3674,Z6836,(R Z347 u72 72)⟩,⟨Z1307,Z4603,(R Z7584 u119 119),Z1307⟩,⟨Z1999,Z5234,Z1999,Z1999⟩,⟨Z2756,(R Z6156 u119 119),Z2756,Z2756⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z3975 u12 12) u72 72) u76 76),Z6985,(R Z562 u76 76)⟩,⟨(R u60 Z1426 60),(R Z4782 u72 72),Z7712,(R u60 Z1426 60)⟩,⟨Z2199,Z5538,Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z6396,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3261 u119 119) u128 128),Z6579,(R u65 Z29 65)⟩,⟨(R u20 Z1001 20),Z4156,Z7239,(R u20 Z1001 20)⟩,⟨(R u80 Z1646 80),(R (R Z4962 u12 12) u76 76),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2362 109),Z5797,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3498,Z6752,(R u1 Z206 1)⟩,⟨Z1186,Z4415,Z7516,Z1186⟩,⟨Z1847,(R (R Z5036 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z6024,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3716,(R Z6857 u104 104),(R Z374 u16 16)⟩,⟨Z1342,(R Z4635 u103 103),Z7633,Z1342⟩,⟨Z2046,(R Z5291 u103 103),Z2046,Z2046⟩,⟨Z2779,Z6210,Z2779,Z2779⟩⟩,⟨⟨Z696,(R (R Z4019 u72 72) u103 103),Z7054,Z696⟩,⟨(R u93 Z1484 93),(R Z4825 u72 72),Z7748,(R u93 Z1484 93)⟩,⟨Z2233,Z5568,Z2233,Z2233⟩,⟨(R Z2994 u124 124),Z6432,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3279 64),(R Z6620 u104 104),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z4215,(R Z7312 u104 104),(R u93 Z1083 93)⟩,⟨Z1736,(R (R Z4981 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u109 Z2411 109),(R Z5831 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z270,Z3563,Z6799,Z270⟩,⟨Z1209,(R Z4523 u103 103),Z7534,Z1209⟩,⟨(R u109 Z1905 109),Z5064,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2603 113),Z6068,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,Z3763,Z6890,Z459⟩,⟨Z1362,Z4691,Z7655,Z1362⟩,⟨(R u109 Z2116 109),Z5459,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2810,Z6266,Z2810,Z2810⟩⟩,⟨⟨Z776,(R (R Z4056 u12 12) u76 76),Z7092,Z776⟩,⟨Z1500,(R Z4872 u72 72),Z7789,Z1500⟩,⟨(R Z2264 u12 12),Z5645,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3044,Z6468,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3351,Z6668,(R u1 Z100 1)⟩,⟨Z1127,Z4251,Z7346,Z1127⟩,⟨Z1799,(R (R Z5000 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u49 Z2494 49),(R Z5939 u119 119),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z302,Z3620,Z6819,Z302⟩,⟨Z1242,(R Z4560 u103 103),Z7555,Z1242⟩,⟨Z1967,Z5177,Z1967,Z1967⟩,⟨(R Z2677 u84 84),Z6120,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z528,Z3856,Z6959,Z528⟩,⟨Z1396,(R (R (R Z4736 u12 12) u72 72) u76 76),Z7688,Z1396⟩,⟨Z2165,Z5495,Z2165,Z2165⟩,⟨Z2856,Z6366,Z2856,Z2856⟩⟩,⟨⟨Z883,(R (R Z4087 u12 12) u76 76),Z7119,Z883⟩,⟨(R u93 Z1533 93),(R (R Z4910 u12 12) u76 76),(R Z7844 u119 119),(R u93 Z1533 93)⟩,⟨(R u109 Z2313 109),(R Z5726 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3062 60),(R Z6502 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3202,Z6548,(R u1 Z12 1)⟩,⟨Z988,(R (R Z4119 u12 12) u76 76),Z7202,Z988⟩,⟨(R u93 Z1591 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2334 45),(R Z5764 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u20 Z160 20),Z3451,Z6726,(R u20 Z160 20)⟩,⟨Z1158,Z4379,Z7503,Z1158⟩,⟨Z1829,(R (R Z5022 u12 12) u76 76),Z1829,Z1829⟩,⟨Z2522,(R Z6000 u104 104),Z2522,Z2522⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3680,Z6841,(R (R Z351 u72 72) u103 103)⟩,⟨Z1316,Z4608,Z7592,Z1316⟩,⟨Z2033,Z5245,Z2033,Z2033⟩,⟨Z2764,Z6178,Z2764,Z2764⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z3990 u72 72),Z6989,(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4803 u72 72),Z7725,(R (R Z1460 u76 76) u84 84)⟩,⟨Z2212,Z5550,Z2212,Z2212⟩,⟨Z2946,Z6408,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3267 64),(R Z6586 u119 119),(R u65 Z34 65)⟩,⟨(R u20 Z1005 20),Z4167,(R Z7257 u104 104),(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4967 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2382,Z5806,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z232 65),Z3506,Z6758,(R u65 Z232 65)⟩,⟨(R Z1197 u119 119),(R Z4440 u103 103),Z7520,(R Z1197 u119 119)⟩,⟨Z1854,(R (R Z5041 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u113 Z2557 113),Z6048,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3729,(R Z6861 u104 104),(R Z379 u16 16)⟩,⟨Z1346,(R Z4648 u103 103),Z7638,Z1346⟩,⟨Z2051,Z5305,Z2051,Z2051⟩,⟨Z2783,(R Z6218 u119 119),Z2783,Z2783⟩⟩,⟨⟨(R u80 Z712 80),(R Z4030 u72 72),(R Z7060 u104 104),(R u80 Z712 80)⟩,⟨(R u93 Z1488 93),(R Z4848 u72 72),Z7757,(R u93 Z1488 93)⟩,⟨Z2238,Z5579,Z2238,Z2238⟩,⟨Z2999,Z6442,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 (R u60 Z3283 60) 64),Z6634,(R u65 Z67 65)⟩,⟨Z1108,(R Z4223 u103 103),Z7317,Z1108⟩,⟨Z1753,(R (R Z4986 u12 12) u76 76),Z1753,Z1753⟩,⟨(R u109 Z2424 109),Z5842,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z283,Z3575,Z6803,Z283⟩,⟨(R u20 Z1213 20),Z4538,(R Z7539 u104 104),(R u20 Z1213 20)⟩,⟨Z1936,Z5097,Z1936,Z1936⟩,⟨(R u113 Z2616 113),Z6080,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3810,Z6918,(R Z483 u12 12)⟩,⟨Z1377,Z4706,(R Z7662 u104 104),Z1377⟩,⟨Z2133,Z5464,Z2133,Z2133⟩,⟨Z2843,(R Z6278 u119 119),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4066 u12 12) u76 76),Z7098,(R u80 Z819 80)⟩,⟨(R u29 Z1505 29),(R (R Z4879 u72 72) u103 103),(R Z7803 u104 104),(R u29 Z1505 29)⟩,⟨Z2279,(R Z5683 u103 103),Z2279,Z2279⟩,⟨(R Z3048 u124 124),Z6476,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3359,Z6680,(R u1 Z104 1)⟩,⟨Z1133,Z4318,Z7351,Z1133⟩,⟨(R Z1812 u103 103),(R (R (R Z5004 u12 12) u76 76) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2506 113),Z5960,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z309,Z3637,Z6823,Z309⟩,⟨(R (R Z1252 u72 72) u84 84),Z4576,Z7569,(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z1971 u104 104),Z5192,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2682 49),Z6128,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z536 u12 12),Z3868,(R Z6967 u119 119),(R Z536 u12 12)⟩,⟨Z1407,(R (R (R Z4740 u12 12) u72 72) u76 76),(R Z7697 u104 104),Z1407⟩,⟨Z2177,Z5502,Z2177,Z2177⟩,⟨(R u64 Z2860 64),(R Z6370 u104 104),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4094 u12 12) u76 76),Z7123,(R Z930 u84 84)⟩,⟨Z1553,(R (R Z4915 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2317 109),(R Z5731 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3066 60),Z6510,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3208 u128 128),(R Z6556 u119 119),(R u65 Z21 65)⟩,⟨(R u20 Z993 20),Z4132,Z7206,(R u20 Z993 20)⟩,⟨(R u93 Z1595 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2338 45),Z5770,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3456,Z6736,(R (R Z190 u72 72) u84 84)⟩,⟨Z1169,(R Z4390 u103 103),Z7507,Z1169⟩,⟨Z1833,(R (R Z5027 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2528 49),Z6008,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z357,Z3690,Z6845,Z357⟩,⟨Z1327,Z4619,(R Z7605 u104 104),Z1327⟩,⟨Z2037,Z5262,Z2037,Z2037⟩,⟨Z2771,Z6186,Z2771,Z2771⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z3998 u72 72),(R Z7010 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),(R Z4815 u72 72),Z7735,(R u29 Z1468 29)⟩,⟨Z2220,Z5555,Z2220,Z2220⟩,⟨(R u60 Z2962 60),Z6416,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 (R u60 Z3271 60) 64),Z6596,(R u1 Z38 1)⟩,⟨(R u20 Z1009 20),Z4182,(R Z7267 u104 104),(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4972 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2386 45),Z5813,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z247,Z3531,Z6772,Z247⟩,⟨Z1201,Z4467,Z7525,Z1201⟩,⟨Z1864,(R (R Z5046 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u49 Z2578 49),Z6054,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3738,(R Z6870 u119 119),(R u1 Z415 1)⟩,⟨Z1353,Z4659,(R Z7644 u104 104),Z1353⟩,⟨Z2055,Z5420,Z2055,Z2055⟩,⟨Z2795,Z6240,Z2795,Z2795⟩⟩,⟨⟨(R Z746 u16 16),(R Z4043 u72 72),Z7084,(R Z746 u16 16)⟩,⟨(R u93 Z1492 93),(R Z4857 u72 72),(R Z7771 u104 104),(R u93 Z1492 93)⟩,⟨Z2242,Z5606,Z2242,Z2242⟩,⟨(R u60 Z3009 60),Z6454,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3319,Z6644,(R u65 Z71 65)⟩,⟨Z1117,Z4231,Z7332,Z1117⟩,⟨Z1762,(R (R Z4991 u12 12) u76 76),Z1762,Z1762⟩,⟨(R Z2457 u16 16),Z5853,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z293,Z3594,Z6809,Z293⟩,⟨Z1217,Z4547,(R Z7543 u104 104),Z1217⟩,⟨Z1945,Z5148,Z1945,Z1945⟩,⟨(R u60 (R u20 Z2643 20) 60),(R Z6088 u119 119),(R u60 (R u20 Z2643 20) 60),(R u60 (R u20 Z2643 20) 60)⟩⟩,⟨⟨Z504,Z3818,Z6949,Z504⟩,⟨Z1388,Z4718,Z7671,Z1388⟩,⟨Z2151,Z5474,Z2151,Z2151⟩,⟨Z2847,Z6352,Z2847,Z2847⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4071 u12 12) u76 76),Z7107,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1509 29),(R Z4890 u72 72),(R (R Z7808 u104 104) u119 119),(R u29 Z1509 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5700,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6484,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3382,(R Z6692 u119 119),(R u65 Z118 65)⟩,⟨Z1137,Z4334,Z7490,Z1137⟩,⟨(R Z1817 u103 103),(R (R Z5008 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2510 113),Z5976,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z316,Z3644,Z6827,Z316⟩,⟨Z1278,(R Z4590 u103 103),Z7573,Z1278⟩,⟨Z1975,Z5221,Z1975,Z1975⟩,⟨(R Z2731 u119 119),Z6136,(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨Z554,Z3877,Z6975,Z554⟩,⟨Z1411,(R (R (R Z4744 u12 12) u72 72) u76 76),(R Z7701 u119 119),Z1411⟩,⟨Z2183,Z5522,Z2183,Z2183⟩,⟨(R (R Z2889 u104 104) u119 119),Z6378,(R (R Z2889 u104 104) u119 119),(R (R Z2889 u104 104) u119 119)⟩⟩,⟨⟨Z934,(R (R Z4099 u12 12) u76 76),Z7128,Z934⟩,⟨(R u29 Z1557 29),(R (R Z4920 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2321 109),Z5743,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z6518 u119 119),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3237,(R Z6572 u104 104),(R u65 Z25 65)⟩,⟨(R u20 Z997 20),Z4151,Z7210,(R u20 Z997 20)⟩,⟨(R u80 Z1638 80),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2358 109),(R Z5790 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z194,Z3463,(R Z6740 u104 104),Z194⟩,⟨Z1177,Z4403,Z7512,Z1177⟩,⟨Z1837,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R Z6016 u119 119),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z365,Z3708,Z6850,Z365⟩,⟨Z1333,(R Z4625 u103 103),Z7618,Z1333⟩,⟨Z2041,(R Z5286 u103 103),Z2041,Z2041⟩,⟨Z2775,Z6198,Z2775,Z2775⟩⟩,⟨⟨Z689,(R Z4015 u72 72),Z7022,Z689⟩,⟨(R u29 Z1474 29),(R Z4820 u72 72),(R Z7742 u104 104),(R u29 Z1474 29)⟩,⟨Z2224,(R Z5562 u103 103),Z2224,Z2224⟩,⟨Z2989,Z6424,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 (R u60 Z3275 60) 64),(R Z6610 u104 104),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z4194,Z7308,(R u93 Z1070 93)⟩,⟨Z1723,(R (R Z4977 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u45 Z2396 45),(R Z5823 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z262,Z3542,Z6795,Z262⟩,⟨Z1205,Z4506,Z7529,Z1205⟩,⟨Z1868,(R (R Z5052 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u49 Z2588 49),Z6060,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3758,Z6876,(R u65 Z441 65)⟩,⟨Z1357,Z4675,(R Z7648 u119 119),Z1357⟩,⟨(R u45 Z2089 45),Z5425,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2804,Z6254,Z2804,Z2804⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4050 u12 12) u76 76),Z7088,(R u80 Z755 80)⟩,⟨(R u93 Z1496 93),(R Z4864 u72 72),Z7780,(R u93 Z1496 93)⟩,⟨(R u60 Z2250 60),(R Z5627 u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3038,(R Z6462 u104 104),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3333,(R Z6658 u119 119),(R u1 Z90 1)⟩,⟨Z1121,Z4240,Z7341,Z1121⟩,⟨Z1786,(R (R Z4995 u12 12) u76 76),Z1786,Z1786⟩,⟨(R u49 Z2490 49),Z5865,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3615,Z6813,(R Z297 u72 72)⟩,⟨Z1225,Z4553,(R Z7548 u119 119),Z1225⟩,⟨Z1950,Z5160,Z1950,Z1950⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6107,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R Z509 u76 76),Z3824,Z6953,(R Z509 u76 76)⟩,⟨Z1392,Z4731,(R Z7678 u119 119),Z1392⟩,⟨Z2157,(R Z5481 u103 103),Z2157,Z2157⟩,⟨(R u64 Z2851 64),Z6360,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4078 u12 12) u76 76),(R Z7114 u119 119),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z4906 u12 12) u76 76),Z7825,(R u93 Z1529 93)⟩,⟨(R u45 Z2300 45),Z5719,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6496,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3392,Z6713,(R u65 Z128 65)⟩,⟨Z1143,Z4344,Z7494,Z1143⟩,⟨Z1821,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2514 113),Z5984,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z323,Z3651,Z6832,Z323⟩,⟨(R u93 Z1292 93),Z4595,(R Z7580 u104 104),(R u93 Z1292 93)⟩,⟨Z1984,Z5229,Z1984,Z1984⟩,⟨Z2750,Z6146,Z2750,Z2750⟩⟩,⟨⟨Z558,Z3882,Z6980,Z558⟩,⟨(R u20 Z1415 20),(R (R (R Z4749 u12 12) u72 72) u76 76),(R Z7707 u104 104),(R u20 Z1415 20)⟩,⟨Z2189,(R Z5534 u103 103),Z2189,Z2189⟩,⟨Z2893,(R Z6386 u119 119),Z2893,Z2893⟩⟩,⟨⟨Z979,(R (R Z4104 u12 12) u76 76),(R Z7146 u104 104),Z979⟩,⟨(R u29 Z1567 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2325 109),Z5749,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6528,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3158,Z6543,(R u1 Z4 1)⟩,⟨(R Z984 u84 84),(R (R Z4115 u12 12) u76 76),Z7158,(R Z984 u84 84)⟩,⟨(R u93 Z1582 93),(R (R Z4930 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2331 45),Z5760,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u20 Z147 20),Z3422,(R Z6723 u104 104),(R u20 Z147 20)⟩,⟨Z1148,Z4362,Z7499,Z1148⟩,⟨Z1826,(R (R Z5019 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2519 113),Z5994,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3675,Z6837,(R (R Z348 u72 72) u103 103)⟩,⟨Z1309,Z4604,Z7585,Z1309⟩,⟨Z2001,Z5236,Z2001,Z2001⟩,⟨Z2757,Z6160,Z2757,Z2757⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z3976 u12 12) u72 72) u76 76),Z6986,(R Z563 u76 76)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z4783 u72 72),Z7716,(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2209,(R Z5543 u103 103),Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z6402,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3263 u119 119),Z6580,(R u65 Z30 65)⟩,⟨(R u20 Z1002 20),(R Z4158 u103 103),(R Z7240 u104 104),(R u20 Z1002 20)⟩,⟨(R u80 Z1649 80),(R (R Z4964 u12 12) u76 76),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2363 109),Z5800,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3500,Z6753,(R u65 Z221 65)⟩,⟨Z1191,Z4416,Z7517,Z1191⟩,⟨Z1848,(R (R Z5037 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u113 Z2554 113),Z6030,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3718,(R Z6858 u104 104),(R Z375 u16 16)⟩,⟨Z1343,(R Z4643 u103 103),Z7634,Z1343⟩,⟨Z2048,Z5296,Z2048,Z2048⟩,⟨Z2780,Z6212,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4020 u72 72) u103 103),Z7055,(R u80 Z708 80)⟩,⟨(R u93 Z1485 93),(R Z4831 u72 72),Z7749,(R u93 Z1485 93)⟩,⟨Z2235,Z5571,Z2235,Z2235⟩,⟨(R Z2995 u124 124),(R Z6434 u119 119),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3280 64),(R Z6622 u104 104),(R u65 Z64 65)⟩,⟨Z1091,Z4216,Z7313,Z1091⟩,⟨Z1749,(R (R Z4982 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u109 Z2412 109),(R Z5834 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z273,Z3566,Z6800,Z273⟩,⟨Z1210,Z4527,(R Z7535 u119 119),Z1210⟩,⟨(R u109 Z1906 109),Z5071,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2604 113),(R Z6070 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z466,Z3765,(R Z6893 u104 104),Z466⟩,⟨Z1368,Z4695,Z7658,Z1368⟩,⟨(R u109 Z2121 109),Z5460,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,Z6270,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4062 u12 12) u76 76),Z7093,(R u80 Z806 80)⟩,⟨(R u29 Z1501 29),(R Z4874 u72 72),(R Z7797 u104 104),(R u29 Z1501 29)⟩,⟨Z2269,Z5652,Z2269,Z2269⟩,⟨Z3045,Z6470,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3352,(R Z6674 u119 119),(R u1 Z101 1)⟩,⟨Z1128,Z4252,Z7347,Z1128⟩,⟨Z1800,(R (R Z5001 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u49 Z2498 49),Z5954,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z303,Z3632,Z6820,Z303⟩,⟨(R (R Z1248 u72 72) u84 84),Z4563,Z7559,(R (R Z1248 u72 72) u84 84)⟩,⟨Z1968,Z5179,Z1968,Z1968⟩,⟨(R (R Z2678 u84 84) u124 124),Z6122,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z531,Z3860,Z6960,Z531⟩,⟨Z1401,(R (R (R Z4737 u12 12) u72 72) u76 76),(R Z7689 u104 104),Z1401⟩,⟨Z2174,Z5498,Z2174,Z2174⟩,⟨(R u64 Z2857 64),Z6367,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u20 Z894 20),(R (R (R Z4089 u12 12) u76 76) u103 103),(R Z7120 u104 104),(R u20 Z894 20)⟩,⟨(R u93 Z1534 93),(R (R Z4911 u12 12) u76 76),Z7846,(R u93 Z1534 93)⟩,⟨(R u109 Z2314 109),(R Z5727 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6504 u104 104),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3205 u128 128),Z6550,(R u1 Z18 1)⟩,⟨(R u20 Z990 20),(R (R Z4120 u12 12) u76 76),Z7203,(R u20 Z990 20)⟩,⟨(R u93 Z1592 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2335 45),(R Z5766 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3452,Z6732,(R Z163 u12 12)⟩,⟨Z1160,Z4384,(R Z7504 u104 104),Z1160⟩,⟨Z1830,(R (R Z5023 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u49 Z2523 49),Z6002,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3684,Z6842,(R Z352 u103 103)⟩,⟨Z1321,Z4615,(R Z7597 u104 104),Z1321⟩,⟨Z2034,Z5252,Z2034,Z2034⟩,⟨Z2768,Z6180,Z2768,Z2768⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z3992 u72 72),Z6990,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z4804 u72 72),(R Z7728 u119 119),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2215,(R Z5551 u103 103),Z2215,Z2215⟩,⟨(R u60 Z2947 60),Z6410,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3268 64),(R Z6588 u119 119),Z35⟩,⟨(R u20 Z1006 20),Z4171,Z7259,(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4968 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2383 45),Z5807,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3512,Z6759,(R u65 Z233 65)⟩,⟨(R Z1198 u119 119),Z4444,Z7522,(R Z1198 u119 119)⟩,⟨Z1858,(R (R Z5042 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z6050,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z406,Z3733,Z6863,Z406⟩,⟨Z1347,Z4651,(R Z7639 u119 119),Z1347⟩,⟨Z2052,Z5306,Z2052,Z2052⟩,⟨Z2784,(R Z6220 u119 119),Z2784,Z2784⟩⟩,⟨⟨Z722,(R Z4034 u72 72),Z7061,Z722⟩,⟨(R u93 Z1489 93),(R Z4850 u72 72),Z7761,(R u93 Z1489 93)⟩,⟨Z2239,Z5580,Z2239,Z2239⟩,⟨(R u60 Z3002 60),Z6444,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3284 64),Z6636,(R u65 Z68 65)⟩,⟨Z1111,(R Z4224 u103 103),Z7318,Z1111⟩,⟨Z1759,(R (R Z4987 u12 12) u76 76),Z1759,Z1759⟩,⟨Z2435,Z5845,Z2435,Z2435⟩⟩,⟨⟨Z290,Z3579,Z6806,Z290⟩,⟨(R u20 Z1214 20),Z4539,(R Z7540 u104 104),(R u20 Z1214 20)⟩,⟨Z1937,(R Z5140 u103 103),Z1937,Z1937⟩,⟨(R u113 Z2617 113),Z6082,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z491,Z3811,Z6946,Z491⟩,⟨Z1380,Z4707,(R (R Z7663 u104 104) u119 119),Z1380⟩,⟨Z2136,(R Z5465 u103 103),Z2136,Z2136⟩,⟨Z2844,(R Z6280 u119 119),Z2844,Z2844⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4067 u12 12) u76 76),(R Z7099 u104 104),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),(R (R Z4881 u72 72) u103 103),(R (R Z7804 u104 104) u119 119),(R u29 Z1506 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5693,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),(R Z6478 u119 119),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3372,Z6682,(R u65 Z115 65)⟩,⟨Z1134,Z4326,Z7383,Z1134⟩,⟨(R Z1813 u103 103),(R (R Z5005 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2507 113),Z5962,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z310,Z3639,Z6824,Z310⟩,⟨(R (R Z1253 u72 72) u84 84),Z4583,(R Z7570 u104 104),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z1972 u104 104),Z5213,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2713 113),Z6130,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z537 u12 12),Z3873,Z6971,(R Z537 u12 12)⟩,⟨Z1408,(R (R (R Z4741 u12 12) u72 72) u76 76),Z7698,Z1408⟩,⟨Z2178,Z5505,Z2178,Z2178⟩,⟨Z2879,(R Z6371 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4095 u12 12) u76 76),(R Z7124 u119 119),(R Z931 u84 84)⟩,⟨(R u29 Z1554 29),(R (R Z4916 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2318 109),Z5734,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3067 60),Z6512,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3209,Z6560,(R u65 Z22 65)⟩,⟨(R u20 Z994 20),Z4134,(R Z7207 u104 104),(R u20 Z994 20)⟩,⟨Z1606,(R (R Z4954 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u45 Z2339 45),Z5779,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3458,Z6737,(R (R Z191 u76 76) u84 84)⟩,⟨Z1172,(R Z4392 u103 103),(R Z7508 u119 119),Z1172⟩,⟨Z1834,(R (R Z5028 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2529 49),Z6010,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z359,Z3691,Z6846,Z359⟩,⟨Z1329,Z4620,(R Z7606 u104 104),Z1329⟩,⟨Z2038,Z5273,Z2038,Z2038⟩,⟨Z2772,Z6188,Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4006 u72 72),(R Z7011 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R Z4816 u72 72),Z7736,(R u29 Z1469 29)⟩,⟨Z2221,(R Z5559 u103 103),Z2221,Z2221⟩,⟨Z2965,(R Z6418 u104 104),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3272 64),(R Z6604 u104 104),(R u1 Z39 1)⟩,⟨(R u20 Z1013 20),Z4183,Z7278,(R u20 Z1013 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4973 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2393 45),(R Z5817 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z255,Z3533,Z6773,Z255⟩,⟨(R u20 Z1202 20),Z4471,Z7526,(R u20 Z1202 20)⟩,⟨(R Z1865 u104 104),(R (R Z5047 u12 12) u76 76),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2579 49),Z6055,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3739,Z6871,(R u1 Z420 1)⟩,⟨Z1354,Z4667,Z7645,Z1354⟩,⟨Z2056,Z5421,Z2056,Z2056⟩,⟨Z2796,Z6242,Z2796,Z2796⟩⟩,⟨⟨(R Z747 u16 16),(R Z4046 u72 72),Z7085,(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),(R Z4858 u72 72),(R Z7773 u104 104),(R u93 Z1493 93)⟩,⟨Z2243,Z5608,Z2243,Z2243⟩,⟨Z3018,Z6456,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z87,Z3320,Z6648,Z87⟩,⟨Z1118,Z4232,Z7334,Z1118⟩,⟨Z1763,(R (R Z4992 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u80 Z2468 80),Z5856,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R Z294 u72 72),Z3595,(R Z6810 u104 104),(R Z294 u72 72)⟩,⟨(R u20 Z1218 20),Z4550,(R Z7544 u104 104),(R u20 Z1218 20)⟩,⟨Z1946,(R Z5157 u103 103),Z1946,Z1946⟩,⟨(R u60 Z2645 60),Z6092,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z506 u76 76),Z3820,Z6950,(R Z506 u76 76)⟩,⟨Z1389,Z4719,Z7673,Z1389⟩,⟨Z2152,Z5475,Z2152,Z2152⟩,⟨(R u64 Z2848 64),Z6354,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4074 u12 12) u76 76),(R Z7110 u104 104),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1510 29),(R Z4900 u72 72),(R Z7809 u104 104),(R u29 Z1510 29)⟩,⟨(R u45 Z2297 45),Z5701,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3054 60),Z6486,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3384,(R Z6694 u119 119),(R u65 Z125 65)⟩,⟨Z1138,Z4336,Z7491,Z1138⟩,⟨Z1818,(R (R Z5010 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2511 113),Z5978,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z320,Z3645,Z6829,Z320⟩,⟨(R u93 Z1281 93),(R Z4591 u103 103),(R Z7574 u119 119),(R u93 Z1281 93)⟩,⟨(R Z1976 u104 104),Z5224,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2734,(R Z6138 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z555,Z3879,Z6976,Z555⟩,⟨Z1412,(R (R (R Z4745 u12 12) u72 72) u76 76),Z7703,Z1412⟩,⟨Z2184,(R Z5524 u103 103),Z2184,Z2184⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),Z6380,(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩⟩,⟨⟨Z936,(R (R Z4101 u12 12) u76 76),(R Z7129 u104 104),Z936⟩,⟨(R u29 Z1564 29),(R (R Z4922 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2322 109),Z5745,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3072 60),(R Z6520 u119 119),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3258 u119 119) u128 128),Z6574,(R u65 Z26 65)⟩,⟨(R u20 Z998 20),Z4152,Z7215,(R u20 Z998 20)⟩,⟨(R u80 Z1640 80),(R (R Z4959 u12 12) u76 76),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2359 109),(R Z5791 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3464,Z6742,(R u1 Z195 1)⟩,⟨Z1179,Z4406,Z7513,Z1179⟩,⟨Z1838,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1838,Z1838⟩,⟨(R u113 Z2550 113),Z6018,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z366,Z3710,Z6851,Z366⟩,⟨Z1335,(R Z4627 u103 103),Z7620,Z1335⟩,⟨Z2043,(R Z5287 u103 103),Z2043,Z2043⟩,⟨Z2776,Z6200,Z2776,Z2776⟩⟩,⟨⟨(R Z692 u16 16),(R Z4016 u72 72),Z7029,(R Z692 u16 16)⟩,⟨(R u29 Z1476 29),(R Z4821 u72 72),(R Z7743 u104 104),(R u29 Z1476 29)⟩,⟨Z2225,(R Z5564 u103 103),Z2225,Z2225⟩,⟨Z2990,Z6426,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 (R u60 Z3276 60) 64),(R Z6612 u104 104),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z4196,Z7309,(R u93 Z1076 93)⟩,⟨Z1733,(R (R Z4978 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u45 Z2397 45),(R Z5824 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z263,Z3543,Z6796,Z263⟩,⟨(R u20 Z1206 20),Z4515,(R Z7531 u104 104),(R u20 Z1206 20)⟩,⟨(R Z1869 u104 104),(R (R Z5053 u12 12) u76 76),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2589 49),Z6062,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,Z6885,(R u65 Z446 65)⟩,⟨Z1358,Z4679,(R Z7652 u104 104),Z1358⟩,⟨(R u45 Z2090 45),Z5426,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2807,Z6258,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4051 u12 12) u76 76),Z7089,(R u80 Z757 80)⟩,⟨(R u93 Z1497 93),(R (R Z4868 u72 72) u103 103),Z7782,(R u93 Z1497 93)⟩,⟨(R u60 Z2254 60),Z5633,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3041,(R Z6464 u104 104),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3335,(R Z6660 u119 119),(R u1 Z91 1)⟩,⟨Z1122,Z4246,Z7343,Z1122⟩,⟨Z1787,(R (R Z4996 u12 12) u76 76),Z1787,Z1787⟩,⟨(R u49 Z2491 49),Z5868,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z298,Z3617,(R Z6814 u119 119),Z298⟩,⟨Z1229,Z4555,Z7552,Z1229⟩,⟨Z1956,(R Z5168 u103 103),Z1956,Z1956⟩,⟨Z2660,Z6114,Z2660,Z2660⟩⟩,⟨⟨(R Z511 u76 76),Z3825,(R Z6955 u119 119),(R Z511 u76 76)⟩,⟨Z1393,Z4732,Z7679,Z1393⟩,⟨Z2158,(R Z5483 u103 103),Z2158,Z2158⟩,⟨Z2852,Z6362,Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4079 u12 12) u76 76),Z7115,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),(R (R Z4907 u12 12) u76 76),(R Z7833 u119 119),(R u93 Z1530 93)⟩,⟨(R u45 Z2303 45),Z5720,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6498,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3393,Z6717,(R u65 Z129 65)⟩,⟨Z1144,Z4347,Z7495,Z1144⟩,⟨Z1822,(R (R Z5014 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2515 113),Z5986,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z325,Z3656,Z6833,Z325⟩,⟨(R u93 Z1293 93),Z4596,Z7581,(R u93 Z1293 93)⟩,⟨Z1986,Z5230,Z1986,Z1986⟩,⟨Z2753,Z6148,Z2753,Z2753⟩⟩,⟨⟨(R Z559 u76 76),Z3884,Z6982,(R Z559 u76 76)⟩,⟨(R u60 Z1417 60),(R (R (R Z4750 u12 12) u72 72) u76 76),(R (R Z7708 u104 104) u119 119),(R u60 Z1417 60)⟩,⟨Z2191,Z5535,Z2191,Z2191⟩,⟨(R u49 Z2895 49),(R Z6388 u119 119),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z980,(R (R Z4106 u12 12) u76 76),(R Z7147 u104 104),Z980⟩,⟨(R u29 Z1568 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2326 109),Z5752,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6534,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3169 64),Z6544,(R u1 Z5 1)⟩,⟨(R Z985 u84 84),(R (R Z4116 u12 12) u76 76),Z7165,(R Z985 u84 84)⟩,⟨(R u93 Z1583 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2332 45),(R Z5762 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u20 Z153 20),Z3424,Z6724,(R u20 Z153 20)⟩,⟨Z1154,Z4366,Z7501,Z1154⟩,⟨Z1827,(R (R Z5020 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2520 113),Z5996,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3677,Z6839,(R (R Z349 u72 72) u103 103)⟩,⟨Z1310,Z4606,Z7588,Z1310⟩,⟨Z2031,Z5240,Z2031,Z2031⟩,⟨Z2762,Z6164,Z2762,Z2762⟩⟩,⟨⟨Z564,(R Z3979 u72 72),Z6987,Z564⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z4799 u72 72),Z7718,(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2210,Z5544,Z2210,Z2210⟩,⟨(R u113 Z2934 113),Z6404,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 (R u60 Z3265 60) 64),Z6582,(R u65 Z31 65)⟩,⟨(R u20 Z1003 20),(R Z4159 u103 103),Z7242,(R u20 Z1003 20)⟩,⟨(R Z1654 u128 128),(R (R Z4965 u12 12) u76 76),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2364 109),Z5802,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3503,Z6755,(R u65 Z226 65)⟩,⟨Z1195,Z4418,(R Z7518 u119 119),Z1195⟩,⟨Z1852,(R (R Z5038 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u113 Z2555 113),Z6036,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3719,(R (R Z6859 u104 104) u119 119),(R Z377 u16 16)⟩,⟨Z1344,(R Z4644 u103 103),(R Z7635 u104 104),Z1344⟩,⟨Z2049,Z5299,Z2049,Z2049⟩,⟨Z2781,Z6214,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z710 80),(R Z4027 u72 72),Z7056,(R u80 Z710 80)⟩,⟨(R u93 Z1486 93),(R Z4836 u72 72),Z7754,(R u93 Z1486 93)⟩,⟨Z2236,Z5573,Z2236,Z2236⟩,⟨(R Z2996 u124 124),(R Z6436 u119 119),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u60 Z3281 60) 64),(R Z6624 u104 104),(R u65 Z65 65)⟩,⟨Z1095,Z4219,Z7314,Z1095⟩,⟨Z1750,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1750,Z1750⟩,⟨(R u109 Z2420 109),(R Z5837 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z281,Z3568,Z6801,Z281⟩,⟨Z1211,Z4531,Z7536,Z1211⟩,⟨(R Z1920 u103 103),Z5072,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2605 113),(R Z6072 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z478,Z3767,Z6903,Z478⟩,⟨Z1370,Z4702,(R Z7660 u104 104),Z1370⟩,⟨(R u109 Z2122 109),Z5462,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,Z6272,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4063 u12 12) u76 76),Z7095,(R u80 Z807 80)⟩,⟨(R u29 Z1502 29),(R Z4875 u72 72),(R Z7798 u104 104),(R u29 Z1502 29)⟩,⟨Z2270,Z5657,Z2270,Z2270⟩,⟨(R Z3046 u124 124),Z6472,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3353,(R Z6676 u119 119),(R u1 Z102 1)⟩,⟨Z1131,Z4314,Z7348,Z1131⟩,⟨Z1801,(R (R Z5002 u12 12) u76 76),Z1801,Z1801⟩,⟨(R u49 Z2499 49),Z5956,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z304,Z3633,(R Z6821 u104 104),Z304⟩,⟨(R Z1249 u84 84),Z4567,Z7567,(R Z1249 u84 84)⟩,⟨Z1969,Z5182,Z1969,Z1969⟩,⟨(R (R Z2679 u84 84) u124 124),Z6124,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z533 u12 12),Z3861,(R Z6963 u104 104),(R Z533 u12 12)⟩,⟨Z1404,(R (R (R Z4738 u12 12) u72 72) u76 76),Z7691,Z1404⟩,⟨Z2175,Z5499,Z2175,Z2175⟩,⟨(R u64 Z2858 64),Z6368,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z926,(R (R (R Z4091 u12 12) u76 76) u103 103),Z7121,Z926⟩,⟨(R u93 Z1535 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2315 109),(R Z5728 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6506,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3206 u128 128),Z6552,(R u65 Z19 65)⟩,⟨(R u20 Z991 20),Z4123,Z7204,(R u20 Z991 20)⟩,⟨(R u93 Z1593 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2336 45),(R Z5767 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3454,Z6734,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1165,Z4386,Z7505,Z1165⟩,⟨Z1831,(R (R Z5024 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u49 Z2525 49),Z6004,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z354,Z3688,Z6843,Z354⟩,⟨Z1322,Z4616,Z7599,Z1322⟩,⟨Z2035,Z5253,Z2035,Z2035⟩,⟨Z2769,Z6182,Z2769,Z2769⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z3994 u72 72),Z7004,(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z4805 u72 72) u103 103),(R Z7733 u104 104),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2217,Z5552,Z2217,Z2217⟩,⟨(R u60 Z2958 60),Z6412,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u60 Z3269 60) 64),Z6590,(R u1 Z36 1)⟩,⟨(R u20 Z1007 20),Z4174,Z7260,(R u20 Z1007 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4970 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2384 45),Z5809,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3527,Z6768,(R u65 Z239 65)⟩,⟨(R Z1199 u119 119),Z4455,(R Z7523 u104 104),(R Z1199 u119 119)⟩,⟨Z1859,(R (R Z5043 u12 12) u76 76),Z1859,Z1859⟩,⟨Z2575,Z6052,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z408 1),Z3735,Z6864,(R u1 Z408 1)⟩,⟨Z1348,Z4652,Z7641,Z1348⟩,⟨Z2053,Z5309,Z2053,Z2053⟩,⟨Z2785,Z6224,Z2785,Z2785⟩⟩,⟨⟨Z724,(R Z4036 u72 72),Z7082,Z724⟩,⟨(R u93 Z1490 93),(R Z4852 u72 72),(R Z7769 u104 104),(R u93 Z1490 93)⟩,⟨Z2240,Z5583,Z2240,Z2240⟩,⟨(R u60 Z3005 60),Z6450,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3317,(R Z6638 u119 119),(R u65 Z69 65)⟩,⟨Z1114,Z4227,Z7321,Z1114⟩,⟨Z1760,(R (R Z4989 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u64 Z2449 64),Z5848,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z291,Z3589,Z6807,Z291⟩,⟨Z1215,Z4540,(R Z7541 u104 104),Z1215⟩,⟨Z1940,Z5141,Z1940,Z1940⟩,⟨(R Z2626 u119 119),Z6084,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z502,Z3813,Z6947,Z502⟩,⟨Z1382,Z4714,(R Z7665 u104 104),Z1382⟩,⟨Z2145,Z5469,Z2145,Z2145⟩,⟨(R u64 Z2845 64),Z6282,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4068 u12 12) u76 76),Z7101,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z4882 u72 72) u103 103),(R Z7805 u104 104),(R u29 Z1507 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5694,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3050 u124 124),(R Z6480 u119 119),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3373,Z6684,(R u65 Z116 65)⟩,⟨Z1135,Z4330,Z7390,Z1135⟩,⟨(R Z1814 u103 103),(R (R Z5006 u12 12) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2508 113),Z5966,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z314,Z3641,(R Z6825 u119 119),Z314⟩,⟨Z1254,Z4587,Z7571,Z1254⟩,⟨(R Z1973 u104 104),Z5217,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2714 113),Z6132,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z550,Z3874,Z6973,Z550⟩,⟨Z1409,(R (R (R Z4742 u12 12) u72 72) u76 76),Z7699,Z1409⟩,⟨Z2181,Z5508,Z2181,Z2181⟩,⟨(R (R (R Z2887 u104 104) u119 119) u128 128),(R Z6372 u104 104),(R (R (R Z2887 u104 104) u119 119) u128 128),(R (R (R Z2887 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4096 u12 12) u76 76),Z7125,(R Z932 u84 84)⟩,⟨(R u29 Z1555 29),(R (R Z4917 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),Z5736,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6514,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,Z6564,(R u65 Z23 65)⟩,⟨(R u20 Z995 20),Z4138,Z7208,(R u20 Z995 20)⟩,⟨(R u64 Z1624 64),(R (R Z4955 u12 12) u76 76),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2356 109),Z5785,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3460,Z6738,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1173,Z4395,Z7509,Z1173⟩,⟨Z1835,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1835,Z1835⟩,⟨(R u49 Z2530 49),Z6012,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z360,Z3696,(R Z6848 u104 104),Z360⟩,⟨Z1330,(R Z4623 u103 103),(R (R Z7608 u104 104) u119 119),Z1330⟩,⟨Z2039,(R Z5277 u103 103),Z2039,Z2039⟩,⟨Z2773,Z6190,Z2773,Z2773⟩⟩,⟨⟨Z671,(R Z4007 u72 72),(R (R Z7012 u104 104) u119 119),Z671⟩,⟨(R u29 Z1470 29),(R Z4817 u72 72),Z7738,(R u29 Z1470 29)⟩,⟨Z2222,(R Z5560 u103 103),Z2222,Z2222⟩,⟨Z2978,(R Z6420 u104 104),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3273 64),(R Z6606 u104 104),(R u1 Z40 1)⟩,⟨Z1042,Z4186,Z7285,Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4974 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2394 45),(R Z5819 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z256,Z3536,Z6793,Z256⟩,⟨Z1203,Z4495,(R Z7527 u119 119),Z1203⟩,⟨(R Z1866 u104 104),(R (R Z5049 u12 12) u76 76),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2586 49),Z6056,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3741,Z6872,(R u65 Z434 65)⟩,⟨Z1355,Z4668,Z7646,Z1355⟩,⟨Z2083,Z5422,Z2083,Z2083⟩,⟨Z2797,Z6246,Z2797,Z2797⟩⟩,⟨⟨(R Z748 u16 16),(R Z4047 u72 72),Z7086,(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R Z4859 u72 72),Z7776,(R u93 Z1494 93)⟩,⟨(R u60 Z2245 60),(R Z5617 u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3025,Z6458,Z3025,Z3025⟩⟩⟩,⟨⟨⟨Z88,Z3323,Z6654,Z88⟩,⟨Z1119,Z4236,Z7336,Z1119⟩,⟨Z1765,(R (R Z4993 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u80 Z2474 80),Z5859,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R Z295 u72 72),Z3613,Z6811,(R Z295 u72 72)⟩,⟨(R u20 Z1220 20),Z4551,Z7546,(R u20 Z1220 20)⟩,⟨Z1947,Z5158,Z1947,Z1947⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6096,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R Z507 u76 76),Z3821,(R Z6951 u104 104),(R Z507 u76 76)⟩,⟨Z1390,Z4720,(R Z7674 u119 119),Z1390⟩,⟨Z2154,Z5476,Z2154,Z2154⟩,⟨(R u64 Z2849 64),Z6356,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4075 u12 12) u76 76),Z7112,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1527 93),(R Z4903 u72 72),(R Z7810 u104 104),(R u93 Z1527 93)⟩,⟨(R u45 Z2298 45),Z5704,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3055 60),Z6488,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3385,(R Z6696 u119 119),(R u65 Z126 65)⟩,⟨Z1140,(R Z4338 u103 103),Z7492,Z1140⟩,⟨Z1819,(R (R Z5011 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u113 Z2512 113),Z5980,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z321,Z3647,Z6830,Z321⟩,⟨(R u93 Z1286 93),(R Z4592 u103 103),Z7575,(R u93 Z1286 93)⟩,⟨Z1981,Z5225,Z1981,Z1981⟩,⟨Z2743,(R Z6140 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z556,Z3880,(R Z6978 u119 119),Z556⟩,⟨Z1413,(R (R (R Z4746 u12 12) u72 72) u76 76),(R Z7705 u104 104),Z1413⟩,⟨Z2185,Z5526,Z2185,Z2185⟩,⟨(R (R (R Z2891 u104 104) u119 119) u128 128),Z6382,(R (R (R Z2891 u104 104) u119 119) u128 128),(R (R (R Z2891 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4102 u12 12) u76 76),(R Z7137 u104 104),(R u20 Z941 20)⟩,⟨(R u29 Z1565 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2323 109),Z5746,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3076 60),Z6524,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3259 u119 119) u128 128),Z6576,(R u65 Z27 65)⟩,⟨(R u20 Z999 20),Z4154,Z7227,(R u20 Z999 20)⟩,⟨Z1643,(R (R Z4960 u12 12) u76 76),Z1643,Z1643⟩,⟨(R u109 Z2360 109),(R Z5792 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3465,Z6743,(R u1 Z200 1)⟩,⟨Z1180,Z4408,(R Z7514 u104 104),Z1180⟩,⟨Z1839,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1839,Z1839⟩,⟨(R u113 Z2551 113),Z6020,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z369,Z3712,Z6853,Z369⟩,⟨Z1336,(R Z4628 u103 103),Z7621,Z1336⟩,⟨Z2044,(R Z5288 u103 103),Z2044,Z2044⟩,⟨Z2777,(R Z6204 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4017 u72 72) u103 103),Z7039,(R Z694 u16 16)⟩,⟨(R u29 Z1477 29),(R Z4822 u72 72),(R Z7745 u104 104),(R u29 Z1477 29)⟩,⟨Z2229,(R Z5565 u103 103),Z2229,Z2229⟩,⟨Z2991,Z6428,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 (R u60 Z3277 60) 64),(R (R Z6614 u104 104) u119 119),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z4198,Z7310,(R u93 Z1077 93)⟩,⟨Z1734,(R (R Z4979 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u45 Z2398 45),(R Z5827 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z267,Z3547,Z6797,Z267⟩,⟨(R u20 Z1207 20),Z4518,Z7532,(R u20 Z1207 20)⟩,⟨(R Z1870 u104 104),(R (R Z5056 u12 12) u76 76),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2590 49),Z6064,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3761,Z6887,(R u65 Z447 65)⟩,⟨Z1359,Z4680,Z7653,Z1359⟩,⟨(R u109 Z2110 109),Z5430,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2808,Z6260,Z2808,Z2808⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4054 u12 12) u76 76),Z7090,(R u80 Z758 80)⟩,⟨(R u93 Z1498 93),(R Z4869 u72 72),Z7784,(R u93 Z1498 93)⟩,⟨(R u60 Z2256 60),Z5638,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3042,Z6466,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3337,Z6664,(R u1 Z92 1)⟩,⟨Z1124,Z4247,Z7344,Z1124⟩,⟨Z1788,(R (R Z4997 u12 12) u76 76),Z1788,Z1788⟩,⟨(R u49 Z2492 49),Z5871,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3618,Z6815,(R Z299 u72 72)⟩,⟨Z1231,Z4556,(R Z7553 u119 119),Z1231⟩,⟨Z1957,(R Z5171 u103 103),Z1957,Z1957⟩,⟨Z2666,Z6116,Z2666,Z2666⟩⟩,⟨⟨Z512,Z3830,Z6956,Z512⟩,⟨Z1394,(R (R (R Z4733 u12 12) u72 72) u76 76),Z7680,Z1394⟩,⟨Z2159,Z5492,Z2159,Z2159⟩,⟨Z2853,Z6364,Z2853,Z2853⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4083 u12 12) u76 76),Z7116,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z4908 u12 12) u76 76),Z7835,(R u93 Z1531 93)⟩,⟨(R u45 Z2304 45),Z5723,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3060 60),Z6499,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3395,Z6718,(R u65 Z130 65)⟩,⟨Z1145,Z4351,Z7496,Z1145⟩,⟨Z1823,(R (R Z5015 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u113 Z2516 113),Z5988,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z340,Z3671,Z6834,Z340⟩,⟨(R u93 Z1299 93),Z4599,Z7582,(R u93 Z1299 93)⟩,⟨Z1987,Z5231,Z1987,Z1987⟩,⟨Z2754,Z6150,Z2754,Z2754⟩⟩,⟨⟨(R Z560 u76 76),Z3885,Z6983,(R Z560 u76 76)⟩,⟨(R u60 Z1420 60),(R (R Z4760 u72 72) u103 103),(R Z7709 u104 104),(R u60 Z1420 60)⟩,⟨Z2197,Z5536,Z2197,Z2197⟩,⟨(R u113 Z2921 113),Z6392,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z981,(R (R Z4107 u12 12) u76 76),(R (R Z7148 u104 104) u119 119),Z981⟩,⟨(R u29 Z1569 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2328 109),(R Z5753 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6536,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3183,Z6546,(R u1 Z8 1)⟩,⟨(R Z986 u84 84),(R (R Z4118 u12 12) u76 76),Z7174,(R Z986 u84 84)⟩,⟨(R u93 Z1590 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2333 45),(R Z5763 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u20 Z157 20),Z3427,Z6725,(R u20 Z157 20)⟩,⟨Z1155,Z4367,Z7502,Z1155⟩,⟨Z1828,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2521 113),(R Z5998 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3679,(R Z6840 u104 104),(R (R Z350 u72 72) u103 103)⟩,⟨Z1315,Z4607,Z7591,Z1315⟩,⟨Z2032,Z5242,Z2032,Z2032⟩,⟨Z2763,Z6170,Z2763,Z2763⟩⟩,⟨⟨Z618,(R Z3982 u72 72),(R Z6988 u119 119),Z618⟩,⟨Z1440,(R Z4802 u72 72),(R Z7719 u119 119),Z1440⟩,⟨Z2211,Z5547,Z2211,Z2211⟩,⟨Z2942,Z6406,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3266 64),Z6584,(R u65 Z32 65)⟩,⟨(R u20 Z1004 20),Z4163,Z7245,(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4966 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2365 109),Z5803,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,(R Z6756 u104 104),(R u65 Z227 65)⟩,⟨(R Z1196 u119 119),Z4435,Z7519,(R Z1196 u119 119)⟩,⟨Z1853,(R (R Z5040 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z6046,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3724,(R Z6860 u104 104),(R Z378 u16 16)⟩,⟨Z1345,(R Z4647 u103 103),Z7637,Z1345⟩,⟨Z2050,Z5302,Z2050,Z2050⟩,⟨Z2782,Z6216,Z2782,Z2782⟩⟩,⟨⟨(R u80 Z711 80),(R Z4028 u72 72),Z7057,(R u80 Z711 80)⟩,⟨(R u93 Z1487 93),(R Z4843 u72 72),(R Z7755 u119 119),(R u93 Z1487 93)⟩,⟨Z2237,Z5577,Z2237,Z2237⟩,⟨(R Z2998 u124 124),Z6440,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 (R u60 Z3282 60) 64),Z6632,(R u65 Z66 65)⟩,⟨Z1107,(R Z4222 u103 103),Z7315,Z1107⟩,⟨Z1751,(R (R Z4985 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u109 Z2421 109),Z5839,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z282,Z3574,(R Z6802 u119 119),Z282⟩,⟨(R u20 Z1212 20),Z4535,Z7537,(R u20 Z1212 20)⟩,⟨Z1924,Z5096,Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z6078,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3773,Z6906,(R Z481 u12 12)⟩,⟨Z1374,Z4703,(R Z7661 u104 104),Z1374⟩,⟨(R u109 Z2128 109),Z5463,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2842 64),Z6274,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4065 u12 12) u76 76),Z7096,(R u80 Z813 80)⟩,⟨(R u29 Z1503 29),(R (R Z4877 u72 72) u103 103),(R Z7801 u104 104),(R u29 Z1503 29)⟩,⟨Z2273,Z5662,Z2273,Z2273⟩,⟨(R Z3047 u124 124),Z6474,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3357,Z6678,(R u1 Z103 1)⟩,⟨Z1132,Z4316,(R Z7349 u119 119),Z1132⟩,⟨Z1811,(R (R Z5003 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u49 Z2505 49),Z5958,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z308,Z3635,Z6822,Z308⟩,⟨(R (R Z1250 u72 72) u84 84),Z4575,Z7568,(R (R Z1250 u72 72) u84 84)⟩,⟨Z1970,Z5185,Z1970,Z1970⟩,⟨(R (R Z2680 u84 84) u124 124),Z6126,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z534 u12 12),Z3866,Z6965,(R Z534 u12 12)⟩,⟨Z1406,(R (R (R Z4739 u12 12) u72 72) u76 76),Z7695,Z1406⟩,⟨Z2176,Z5501,Z2176,Z2176⟩,⟨Z2859,(R Z6369 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z927,(R (R (R Z4092 u12 12) u76 76) u103 103),Z7122,Z927⟩,⟨(R u93 Z1536 93),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2316 109),(R Z5730 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6508,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3207 u128 128),(R Z6554 u119 119),(R u65 Z20 65)⟩,⟨(R u20 Z992 20),Z4130,Z7205,(R u20 Z992 20)⟩,⟨(R u93 Z1594 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2337 45),Z5768,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3455,Z6735,(R (R Z189 u72 72) u76 76)⟩,⟨Z1167,Z4388,Z7506,Z1167⟩,⟨Z1832,(R (R Z5025 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u49 Z2527 49),Z6006,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z356,Z3689,(R Z6844 u119 119),Z356⟩,⟨Z1323,Z4618,(R Z7601 u119 119),Z1323⟩,⟨Z2036,(R Z5260 u103 103),Z2036,Z2036⟩,⟨Z2770,Z6184,Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z3996 u72 72),(R Z7009 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z4814 u72 72),Z7734,(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2219,Z5554,Z2219,Z2219⟩,⟨(R u60 Z2959 60),Z6414,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 (R u60 Z3270 60) 64),Z6592,(R u1 Z37 1)⟩,⟨(R u20 Z1008 20),Z4176,(R Z7266 u104 104),(R u20 Z1008 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2385 45),Z5810,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z244,Z3528,Z6769,Z244⟩,⟨(R Z1200 u119 119),Z4466,Z7524,(R Z1200 u119 119)⟩,⟨Z1860,(R (R Z5045 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u49 Z2576 49),Z6053,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3737,Z6869,(R u1 Z414 1)⟩,⟨Z1349,Z4655,Z7643,Z1349⟩,⟨Z2054,Z5312,Z2054,Z2054⟩,⟨Z2786,Z6238,Z2786,Z2786⟩⟩,⟨⟨(R Z745 u16 16),(R Z4042 u72 72),Z7083,(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),(R Z4854 u72 72),(R Z7770 u104 104),(R u93 Z1491 93)⟩,⟨Z2241,Z5601,Z2241,Z2241⟩,⟨(R u60 Z3006 60),Z6452,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3318,(R Z6640 u119 119),(R u65 Z70 65)⟩,⟨Z1116,Z4228,Z7326,Z1116⟩,⟨Z1761,(R (R Z4990 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u64 Z2452 64),Z5852,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z292,Z3591,Z6808,Z292⟩,⟨Z1216,Z4546,(R (R Z7542 u104 104) u119 119),Z1216⟩,⟨Z1943,Z5146,Z1943,Z1943⟩,⟨Z2628,(R Z6086 u119 119),Z2628,Z2628⟩⟩,⟨⟨Z503,Z3816,Z6948,Z503⟩,⟨Z1383,Z4715,Z7667,Z1383⟩,⟨Z2150,(R Z5473 u103 103),Z2150,Z2150⟩,⟨Z2846,Z6350,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4070 u12 12) u76 76),(R Z7103 u119 119),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1508 29),(R Z4887 u72 72),(R Z7806 u104 104),(R u29 Z1508 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5698,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3051,Z6482,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,(R Z6690 u119 119),(R u65 Z117 65)⟩,⟨Z1136,Z4332,Z7489,Z1136⟩,⟨Z1815,(R (R Z5007 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u113 Z2509 113),Z5974,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z315,Z3642,Z6826,Z315⟩,⟨(R u29 Z1255 29),(R Z4589 u103 103),Z7572,(R u29 Z1255 29)⟩,⟨(R Z1974 u104 104),Z5220,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2726 113),Z6134,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z551,Z3875,(R Z6974 u104 104),Z551⟩,⟨Z1410,(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),Z7700,Z1410⟩,⟨Z2182,Z5511,Z2182,Z2182⟩,⟨(R (R Z2888 u119 119) u128 128),Z6374,(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4097 u12 12) u76 76),Z7126,(R Z933 u84 84)⟩,⟨(R u29 Z1556 29),(R (R Z4919 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2320 109),Z5742,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6516,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3216 64),(R Z6570 u104 104),(R u65 Z24 65)⟩,⟨(R u20 Z996 20),Z4147,Z7209,(R u20 Z996 20)⟩,⟨(R Z1627 u16 16),(R (R Z4957 u12 12) u76 76),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2357 109),Z5788,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3462,Z6739,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1175,Z4396,Z7510,Z1175⟩,⟨Z1836,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1836,Z1836⟩,⟨(R u49 Z2532 49),(R Z6014 u119 119),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z363,Z3707,Z6849,Z363⟩,⟨Z1331,(R Z4624 u103 103),Z7612,Z1331⟩,⟨Z2040,Z5280,Z2040,Z2040⟩,⟨Z2774,Z6192,Z2774,Z2774⟩⟩,⟨⟨Z688,(R Z4012 u72 72),(R Z7014 u104 104),Z688⟩,⟨(R u29 Z1473 29),(R (R Z4818 u72 72) u103 103),(R Z7741 u104 104),(R u29 Z1473 29)⟩,⟨Z2223,(R Z5561 u103 103),Z2223,Z2223⟩,⟨Z2979,Z6422,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3274 64),(R Z6608 u104 104),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z4187,Z7307,(R u29 Z1044 29)⟩,⟨Z1712,(R (R Z4975 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u45 Z2395 45),(R Z5821 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z261,Z3540,Z6794,Z261⟩,⟨Z1204,Z4499,Z7528,Z1204⟩,⟨(R Z1867 u104 104),(R (R Z5050 u12 12) u76 76),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2587 49),Z6058,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,Z6875,(R u65 Z440 65)⟩,⟨Z1356,Z4671,Z7647,Z1356⟩,⟨(R u45 Z2084 45),(R Z5423 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2803,Z6250,Z2803,Z2803⟩⟩,⟨⟨Z750,(R Z4048 u72 72),(R Z7087 u104 104),Z750⟩,⟨(R u93 Z1495 93),(R (R Z4860 u72 72) u103 103),Z7777,(R u93 Z1495 93)⟩,⟨(R u60 Z2248 60),(R Z5626 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3037,Z6460,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3325,Z6656,(R u1 Z89 1)⟩,⟨Z1120,Z4239,Z7340,Z1120⟩,⟨Z1770,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1770,Z1770⟩,⟨(R (R Z2482 u104 104) u128 128),Z5864,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R Z296 u72 72),Z3614,Z6812,(R Z296 u72 72)⟩,⟨Z1221,Z4552,Z7547,Z1221⟩,⟨Z1948,Z5159,Z1948,Z1948⟩,⟨(R u20 Z2647 20),Z6106,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z508 u76 76),Z3823,Z6952,(R Z508 u76 76)⟩,⟨Z1391,Z4730,Z7675,Z1391⟩,⟨Z2156,Z5480,Z2156,Z2156⟩,⟨Z2850,Z6358,Z2850,Z2850⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4076 u12 12) u76 76),Z7113,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z4904 u12 12) u76 76),(R (R Z7813 u104 104) u119 119),(R u93 Z1528 93)⟩,⟨(R u45 Z2299 45),Z5713,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6494,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3390,Z6704,(R u65 Z127 65)⟩,⟨Z1142,(R Z4340 u103 103),(R Z7493 u104 104),Z1142⟩,⟨Z1820,(R (R Z5012 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u113 Z2513 113),Z5982,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z322,Z3649,(R Z6831 u104 104),Z322⟩,⟨(R u93 Z1287 93),Z4593,Z7579,(R u93 Z1287 93)⟩,⟨Z1983,(R Z5227 u103 103),Z1983,Z1983⟩,⟨Z2744,Z6142,Z2744,Z2744⟩⟩,⟨⟨Z557,Z3881,Z6979,Z557⟩,⟨Z1414,(R (R (R Z4747 u12 12) u72 72) u76 76),(R Z7706 u104 104),Z1414⟩,⟨Z2187,Z5527,Z2187,Z2187⟩,⟨(R (R Z2892 u104 104) u128 128),Z6384,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z962,(R (R Z4103 u12 12) u76 76),(R Z7145 u104 104),Z962⟩,⟨(R u29 Z1566 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2324 109),Z5748,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6526,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3260 u128 128),Z6578,(R u65 Z28 65)⟩,⟨(R u20 Z1000 20),Z4155,Z7238,(R u20 Z1000 20)⟩,⟨(R u80 Z1644 80),(R (R Z4961 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2361 109),(R Z5795 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3467,Z6745,(R u1 Z201 1)⟩,⟨Z1182,Z4414,Z7515,Z1182⟩,⟨Z1846,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1846,Z1846⟩,⟨(R u113 Z2552 113),Z6022,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z372,Z3715,(R Z6856 u104 104),Z372⟩,⟨Z1337,(R Z4633 u103 103),Z7625,Z1337⟩,⟨Z2045,(R Z5290 u103 103),Z2045,Z2045⟩,⟨Z2778,Z6206,Z2778,Z2778⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4018 u72 72) u103 103),Z7042,(R Z695 u16 16)⟩,⟨(R u29 Z1483 29),(R Z4824 u72 72),(R Z7746 u104 104),(R u29 Z1483 29)⟩,⟨Z2230,Z5567,Z2230,Z2230⟩,⟨(R Z2993 u124 124),Z6430,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3278 64),(R (R Z6616 u104 104) u119 119),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z4211,Z7311,(R u93 Z1082 93)⟩,⟨Z1735,(R (R Z4980 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u109 Z2409 109),(R Z5828 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z269,Z3553,(R Z6798 u104 104),Z269⟩,⟨(R u20 Z1208 20),Z4519,Z7533,(R u20 Z1208 20)⟩,⟨(R u45 Z1873 45),Z5058,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2591 49),Z6066,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z455,Z3762,Z6889,Z455⟩,⟨Z1360,Z4687,Z7654,Z1360⟩,⟨(R u109 Z2115 109),Z5458,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2809,(R Z6262 u104 104),Z2809,Z2809⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4055 u12 12) u76 76),(R Z7091 u119 119),(R u80 Z759 80)⟩,⟨(R u93 Z1499 93),(R Z4870 u72 72),Z7788,(R u93 Z1499 93)⟩,⟨(R u60 Z2259 60),Z5642,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3043,Z6467,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3339,Z6666,(R u1 Z99 1)⟩,⟨Z1125,Z4250,(R Z7345 u104 104),Z1125⟩,⟨Z1789,(R (R Z4998 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2493 49),Z5919,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z300,Z3619,Z6818,Z300⟩,⟨Z1236,(R Z4558 u103 103),Z7554,Z1236⟩,⟨Z1960,Z5173,Z1960,Z1960⟩,⟨(R (R Z2676 u84 84) u124 124),Z6118,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z525,Z3854,Z6957,Z525⟩,⟨Z1395,(R (R (R Z4734 u12 12) u72 72) u76 76),(R Z7683 u119 119),Z1395⟩,⟨Z2164,Z5494,Z2164,Z2164⟩,⟨(R u64 Z2854 64),Z6365,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4084 u12 12) u76 76),Z7118,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z4909 u12 12) u76 76),(R Z7838 u119 119),(R u93 Z1532 93)⟩,⟨(R u45 Z2312 45),Z5724,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3061 60),Z6500,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z139,Z3413,Z6719,Z139⟩,⟨Z1146,Z4355,(R Z7497 u119 119),Z1146⟩,⟨Z1824,(R (R Z5016 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2517 113),Z5990,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z343,Z3672,(R Z6835 u119 119),Z343⟩,⟨Z1304,Z4600,Z7583,Z1304⟩,⟨Z1996,Z5233,Z1996,Z1996⟩,⟨Z2755,(R Z6154 u119 119),Z2755,Z2755⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z3974 u12 12) u72 72) u76 76),(R Z6984 u104 104),(R Z561 u76 76)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z4773 u72 72),(R Z7710 u104 104),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2198,Z5537,Z2198,Z2198⟩,⟨(R u113 Z2927 113),Z6394,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z982,(R (R Z4108 u12 12) u76 76),(R Z7150 u104 104),Z982⟩,⟨(R u93 Z1580 93),(R (R Z4928 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2329,Z5757,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6538 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38872 ok38872)
