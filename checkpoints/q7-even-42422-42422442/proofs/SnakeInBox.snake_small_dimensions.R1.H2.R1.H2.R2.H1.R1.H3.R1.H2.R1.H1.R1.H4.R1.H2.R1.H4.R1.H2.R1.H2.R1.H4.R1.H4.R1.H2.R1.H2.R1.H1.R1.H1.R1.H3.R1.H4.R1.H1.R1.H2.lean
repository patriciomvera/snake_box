import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s37827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 138005219033176) (lf 57349)) (node (lf 1368227) (lf 864785690951942188) (lf 936838888352776228) (lf 1368227)) (node (lf 614467) (lf 95667980976156) (lf 614467) (lf 614467)) (node (lf 6510338135) (lf 7822338327135587500096) (lf 6510338135) (lf 6510338135))) (node (node (lf 13356032135) (lf 3309863) (lf 9002758780282980319240) (lf 13356032135)) (node (lf 103915460010125) (lf 963880284506996808) (lf 9445669815625443835960) (lf 103915460010125)) (node (lf 128107132035271) (lf 12214255656) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 13691125836) (lf 15906676933) (lf 15906676933))) (node (node (lf 1225023080049508360) (lf 3359063) (lf 8707691942095406694412) (lf 1225023080049508360)) (node (lf 31339772698647) (lf 917571) (lf 9445840965605423759440) (lf 31339772698647)) (node (lf 5436465229) (lf 9371810775139363586092) (lf 5436465229) (lf 5436465229)) (node (lf 139104127639725) (lf 1130537656016338952) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429642887) (lf 3408255) (lf 8560172037099036901396) (lf 14429642887)) (node (lf 417835) (lf 7084369463003828371480) (lf 417835) (lf 417835)) (node (lf 135804116164759) (lf 139649654702126) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513849524) (lf 1130517866685792292) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1597575) (lf 141304291885280) (lf 1153059509289091182) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1008901984982138926) (lf 9445795905419894161444) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 105563585773596) (lf 125907840344261) (lf 125907840344261)) (node (lf 8657838169) (lf 9298122889031309770816) (lf 8657838169) (lf 8657838169))) (node (node (lf 109961364447366) (lf 3473717) (lf 8560172030501967134728) (lf 109961364447366)) (node (lf 16040452239) (lf 13691543628) (lf 8707755023276515573828) (lf 16040452239)) (node (lf 13758980235) (lf 112155421147176) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 138546787516494) (lf 6912794663) (lf 6912794663))) (node (node (lf 83417800140907063963435012) (lf 3318163) (lf 1107962482066653196) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 6641530511643681980440) (lf 9076897092324469669996) (lf 101717107859607)) (node (lf 123159329734856) (lf 117659287601196) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438094895) (lf 1130537656284774412) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 31337759285257) (lf 83568118751256) (lf 7674584207470803320854) (lf 31337759285257)) (node (lf 4362575925) (lf 7822338305145354944536) (lf 4362575925) (lf 4362575925)) (node (lf 53332287332425) (lf 9298077846437966217268) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310421687) (lf 1130538757541249062) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 5534689829625983565832) (lf 4630814725)) (node (lf 57727112241189) (lf 13087703092) (lf 891803991590617126) (lf 57727112241189)) (node (lf 98531217821735768159698950) (lf 9298113862040845713436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106994141370981130044981282) (lf 1008916274136858696) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5167620109) (lf 3440961) (lf 1062924286098604040) (lf 5167620109)) (node (lf 16308953267) (lf 138546787237955) (lf 9445795923012080205892) (lf 16308953267)) (node (lf 114912724082829) (lf 15033172008) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282160193960349040712) (lf 1008923971792142422) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117110136316053) (lf 3342697) (lf 7305739393590442262542) (lf 117110136316053)) (node (lf 35737953558581) (lf 1008889885857480728) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327403610133) (lf 8265006131814288850990) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084202577) (lf 1130485979774369812) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 101165338624136) (lf 878307490923020316) (lf 9076861016248450646038) (lf 101165338624136)) (node (lf 16980091061) (lf 9298113859841822457880) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 12080513076) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 1130517868833275972) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764803079) (lf 3277077) (lf 6789140484234552836104) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 954868679756505152) (lf 9076870032243798425638) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 1008900880973791272) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 1008918473160114252) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3391821) (lf 7674512144379207122956) (lf 1171471)) (node (lf 103916265447589) (lf 14362894422) (lf 9076843028238220197958) (lf 103916265447589)) (node (lf 8707854107422429315212) (lf 98967589650476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 138002668584987) (lf 16040943819) (lf 16040943819))) (node (node (lf 10256777027746147745798) (lf 3252619) (lf 9445795893325266255886) (lf 10256777027746147745798)) (node (lf 101717107974297) (lf 9371720692151699734552) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002017000365523092) (lf 1135002771931119662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 1130494776001740822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14899724438) (lf 1144021518205829148) (lf 7674674287159932289060) (lf 14899724438)) (node (lf 1564855) (lf 954848888546983964) (lf 1564855) (lf 1564855)) (node (lf 8389369941) (lf 9298077847537477845046) (lf 8389369941) (lf 8389369941)) (node (lf 70927023792239) (lf 114355115524123) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 155655) (lf 70927023841345) (lf 1130537662458789992) (lf 155655)) (node (lf 29140078370853) (lf 963864884029186092) (lf 9002947946860493013028) (lf 29140078370853)) (node (lf 1663171) (lf 8264952078723155656732) (lf 1663171) (lf 1663171)) (node (lf 8523604055) (lf 9371864829330008408128) (lf 8523604055) (lf 8523604055))) (node (node (lf 40134925950981) (lf 3440941) (lf 7305739390291907379208) (lf 40134925950981)) (node (lf 61026049777679) (lf 13423370312) (lf 1107986671322464312) (lf 61026049777679)) (node (lf 114912455598217) (lf 105558351282216) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 1008922871206674510) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 3490135) (lf 8707745985290935238668) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 139646433361987) (lf 1153049056546455640) (lf 93694038668630720082395158)) (node (lf 6510223439) (lf 7822338316140471222316) (lf 6510223439) (lf 6510223439)) (node (lf 139104127393965) (lf 1130484879725854732) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1677910037) (lf 3539327) (lf 9076734914359372414996) (lf 1677910037)) (node (lf 94905178124558540946620442) (lf 7527136356769936703512) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108007568553951430) (lf 7527136372163099492404) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023543) (lf 1130534359360454692) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 141304291655872) (lf 5460866824533992112136) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 864790088998453300) (lf 7305739406784581795878) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 7896125283639350624284) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345474257) (lf 9298167925027583557696) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9597722763) (lf 3424567) (lf 7674737322161552801800) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1135019269370642508) (lf 936856480538820676) (lf 8781505959233624260750)) (node (lf 59928551710789) (lf 13690830888) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257831) (lf 1144052852273938510) (lf 15638257831) (lf 15638257831))) (node (node (lf 83418980840616371656237060) (lf 3490145) (lf 9003074034455920082956) (lf 83418980840616371656237060)) (node (lf 135801968418983) (lf 7822122132363240767512) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728595) (lf 9298167914032467279916) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 1130494775464869902) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5972893705) (lf 1008895936929988632) (lf 7305739397988488773654) (lf 5972893705)) (node (lf 4094074925) (lf 9298077831044803428376) (lf 4094074925) (lf 4094074925)) (node (lf 103971162662587912732344344) (lf 98963563331636) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1144050111280365750) (lf 1130517868027969592) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 666607517547266056) (lf 13221568645)) (node (lf 31338833158153) (lf 918834384642531382) (lf 8560226090190170095654) (lf 31338833158153)) (node (lf 963880284776317062) (lf 9298167905236374257692) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876163) (lf 7896161336625625464904) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049483) (lf 3195205) (lf 8707908112678497615880) (lf 95118293049483)) (node (lf 64325255864357) (lf 1008922871206674499) (lf 8781587036667273412678) (lf 64325255864357)) (node (lf 130306155323589) (lf 138546787516456) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282160193960348811304) (lf 138552827412566) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 117110136283269) (lf 3162479) (lf 8560172033800502018062) (lf 117110136283269)) (node (lf 35737953558553) (lf 1143997876691861528) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762089264516544363790356) (lf 900815588220796974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084153425) (lf 882786895388696596) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 85837127663780156267462668) (lf 918841536836894748) (lf 7231871364596804927524) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 1008889886931681304) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 9372080995515052818484) (lf 1827019) (lf 1827019)) (node (lf 114852675792889672658419772) (lf 1130534361507938372) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2617434119) (lf 3326231) (lf 8560027915313891016712) (lf 2617434119)) (node (lf 11068532857727317475340) (lf 12886237248) (lf 882806687940509752) (lf 11068532857727317475340)) (node (lf 57729796874309) (lf 900815587817930792) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 7896161338824648720460) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745222791) (lf 3359055) (lf 7305586270103599759372) (lf 11745222791)) (node (lf 134702591025301) (lf 123156241973344) (lf 1044949469739286608) (lf 134702591025301)) (node (lf 61028331806735) (lf 7822239236948668891180) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 1130484879457419272) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 3449251) (lf 7674584206371291693076) (lf 10268893331)) (node (lf 105565532897460) (lf 8264925054926368129048) (lf 105565532897460) (lf 105565532897460)) (node (lf 48934106488855) (lf 9298113871936450363438) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781667380) (lf 1130517865746268182) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 532509) (lf 109964249595944) (lf 9002839860469435924516) (lf 532509)) (node (lf 2089151) (lf 6641602571436743295004) (lf 2089151) (lf 2089151)) (node (lf 8389369885) (lf 12214452278) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 1071971067906097179) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1106053) (lf 70926889525345) (lf 1099008059235991579) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 11543273516) (lf 1062939679261392932) (lf 88255274414894044026257412)) (node (lf 55531042086981) (lf 8264961085922410414108) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843423) (lf 105560633098304) (lf 1843423) (lf 1843423))) (node (node (lf 40134926082057) (lf 3408175) (lf 8707691939896383438856) (lf 40134926082057)) (node (lf 11142328850567594819598) (lf 112155421147203) (lf 9445795916415010439224) (lf 11142328850567594819598)) (node (lf 936859236700815496) (lf 109956397858856) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986815079) (lf 117655261069390) (lf 7986815079) (lf 7986815079))) (node (node (lf 945853788350218387) (lf 3293529) (lf 8707800028486463782924) (lf 945853788350218387)) (node (lf 93696104730989123407757334) (lf 16913031292) (lf 1108019656671527000) (lf 93696104730989123407757334)) (node (lf 62128917192781) (lf 9298077842039919706156) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135037413930401964) (lf 1130504670935449612) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1677910025) (lf 774702703288090648) (lf 8707908119275567382548) (lf 1677910025)) (node (lf 2056381) (lf 8265006119719660945432) (lf 2056381) (lf 2056381)) (node (lf 1108007568553853078) (lf 9371810779537410097204) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975031351) (lf 1130511269750145062) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1409359877) (lf 3195139) (lf 8707493781512778776584) (lf 1409359877)) (node (lf 127005875364007) (lf 107214463942708) (lf 8707691956389057855526) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 954848888547295260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564942032) (lf 1144019866925006912) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624270987) (lf 3277113) (lf 9445624753240890982408) (lf 13624270987)) (node (lf 1573038) (lf 117653516173379) (lf 1044942872669519940) (lf 1573038)) (node (lf 59929625468997) (lf 123151745400872) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781959) (lf 9298167936022699835476) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626131) (lf 3195235) (lf 7305586271203111387150) (lf 99516339626131)) (node (lf 135801968320663) (lf 9297861658262689251352) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916691) (lf 139649520484396) (lf 14295916691) (lf 14295916691)) (node (lf 139654017663150) (lf 1130517865209397262) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 101715094462613) (lf 10201096216) (lf 8560181045397803286550) (lf 101715094462613)) (node (lf 8389107757) (lf 1008889885857792024) (lf 8389107757) (lf 8389107757)) (node (lf 12691792317210304249880) (lf 116560312827956) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 9372058511608756486326) (lf 1130534360702631992) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074183301) (lf 3326217) (lf 6051207670890045292552) (lf 11074183301)) (node (lf 1400875) (lf 12214362166) (lf 1062940778773020710) (lf 1400875)) (node (lf 1646665) (lf 138548935098396) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 9371900862525073948744) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835717) (lf 3342661) (lf 9445777875628221857800) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 14228676692) (lf 1062958370959065158) (lf 93091568025198314593337380)) (node (lf 130306155323533) (lf 1144052852273938472) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108541542600) (lf 1144037459111051360) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7822230218758660702340) (lf 3408241) (lf 8707800029585975410702) (lf 7822230218758660702340)) (node (lf 31339638497305) (lf 7084324427007554584600) (lf 31339638497305) (lf 31339638497305)) (node (lf 117112149942421) (lf 7822338317239982850094) (lf 117112149942421) (lf 117112149942421)) (node (lf 1990771) (lf 137998642118676) (lf 1990771) (lf 1990771))) (node (node (lf 120956816359564) (lf 85769423708188) (lf 8560036937906308562980) (lf 120956816359564)) (node (lf 4228309039) (lf 10201464856) (lf 4228309039) (lf 4228309039)) (node (lf 2056395) (lf 9298023804341949300790) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 1130517868967493702) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 9445471630853560107016) (lf 10134560903)) (node (lf 11611234445) (lf 1135014321366990912) (lf 8560181064089500958776) (lf 11611234445)) (node (lf 57729259970569) (lf 954862082686615592) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 9298113888429124780108) (lf 7852564549) (lf 7852564549))) (node (node (lf 5435940877) (lf 3490127) (lf 6789149493632830849036) (lf 5435940877)) (node (lf 134702322458773) (lf 15033983072) (lf 1153035862406791248) (lf 134702322458773)) (node (lf 100948774286038799349235726) (lf 7527136367765052981292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 1130504670667014152) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12282175639) (lf 3391869) (lf 8560036929110215540756) (lf 12282175639)) (node (lf 105565532881048) (lf 7084360455804573614104) (lf 105565532881048) (lf 105565532881048)) (node (lf 103367511432038939215151174) (lf 9371909855430677545006) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 1130534358420930582) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 794649) (lf 13086867496) (lf 7674728330355460833316) (lf 794649)) (node (lf 12953575609) (lf 7822194192156302082076) (lf 12953575609) (lf 12953575609)) (node (lf 15101304989) (lf 1008906379606097974) (lf 15101304989) (lf 15101304989)) (node (lf 141304358953183) (lf 1130538760359821392) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 1597573) (lf 141304359002337) (lf 1130538762238869612) (lf 1597573)) (node (lf 810742502000967812) (lf 1144008871808360492) (lf 9076843009546522525732) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 864776895597117468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 116561118134336) (lf 1843297) (lf 1843297))) (node (node (lf 83572078723204) (lf 3522863) (lf 9445561702846107680776) (lf 83572078723204)) (node (lf 12819226791) (lf 963882483530252364) (lf 9445840952411284226104) (lf 12819226791)) (node (lf 1044949476249731208) (lf 109958679560232) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449927751) (lf 15033172046) (lf 7449927751) (lf 7449927751))) (node (node (lf 46731190542357) (lf 3440987) (lf 9445669791436188024844) (lf 46731190542357)) (node (lf 135802102669491) (lf 1144052856904466556) (lf 9076861061328427384936) (lf 135802102669491)) (node (lf 7583965257) (lf 954857686519414828) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574823) (lf 137998105247756) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 48932092846103) (lf 864774695835664408) (lf 9445831925420820168724) (lf 48932092846103)) (node (lf 1466539) (lf 9371810764144247308312) (lf 1466539) (lf 1466539)) (node (lf 48934106603545) (lf 918833285265195060) (lf 48934106603545) (lf 48934106603545)) (node (lf 13798732086116386258998) (lf 1130531060959739942) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 6789041405042750504968) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1008905283517022260) (lf 9445561719338782097446) (lf 1035927981061849222)) (node (lf 56630687899719) (lf 7896161312436369653788) (lf 56630687899719) (lf 56630687899719)) (node (lf 942181) (lf 7822338331533634011208) (lf 942181) (lf 942181))) (node (node (lf 3020005387) (lf 3506491) (lf 8781587002582412951560) (lf 3020005387)) (node (lf 12282405043) (lf 7516831811) (lf 8707908145663846449220) (lf 12282405043)) (node (lf 100344827885064449117683724) (lf 14227767336) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 1144030862041284692) (lf 1908841) (lf 1908841))) (node (node (lf 99516339658901) (lf 3211625) (lf 7674584203072756809742) (lf 99516339658901)) (node (lf 9076626847213796245654) (lf 864774695634141208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 8264961095818015064110) (lf 1744981) (lf 1744981)) (node (lf 70926084202605) (lf 1130534357884059662) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 84122707067016) (lf 89620666974236) (lf 9445669796933746163734) (lf 84122707067016)) (node (lf 12953559197) (lf 1143997876692172824) (lf 12953559197) (lf 12953559197)) (node (lf 778315) (lf 1008905280094470196) (lf 778315) (lf 778315)) (node (lf 2072827) (lf 891820483057057819) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1105927) (lf 3457297) (lf 8559964864919107715080) (lf 1105927)) (node (lf 15772000427) (lf 918839882200670272) (lf 9076843010646034153510) (lf 15772000427)) (node (lf 40136939708425) (lf 900814488306286632) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 1135017065582559304) (lf 1925283) (lf 1925283))) (node (node (lf 918828891447050372) (lf 3260743) (lf 9076870015751124008968) (lf 918828891447050372)) (node (lf 101716973740181) (lf 117655261069379) (lf 1153030364848652358) (lf 101716973740181)) (node (lf 8707854109071898132676) (lf 7527082324569524437036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 16912449648) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830433718291) (lf 3195253) (lf 1062927584633487374) (lf 47830433718291)) (node (lf 11511025036863824265240) (lf 8264916047727113371672) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1098999269653364932) (lf 954858784151945262) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662515) (lf 1130537656821645332) (lf 16443662515) (lf 16443662515))) (node (node (lf 12819030159) (lf 1134996726765027356) (lf 9076545771971115532324) (lf 12819030159)) (node (lf 12953575599) (lf 139648178307096) (lf 12953575599) (lf 12953575599)) (node (lf 6510321741) (lf 9298059833138968330294) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345000124) (lf 1130534361642156102) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 747672310840082440) (lf 11208351879)) (node (lf 11611185293) (lf 918844288233209928) (lf 8560226100085774745656) (lf 11611185293)) (node (lf 57730333745161) (lf 100060793061416) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 9371909871923351961676) (lf 16443580645) (lf 16443580645))) (node (node (lf 106505) (lf 3391829) (lf 9076545758776975998988) (lf 106505)) (node (lf 9002839869819446395028) (lf 1144037461594194016) (lf 9445795929609149972560) (lf 9002839869819446395028)) (node (lf 100949364644899552838074382) (lf 8265006130714777223212) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623630630988) (lf 137997836812296) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 118209782161559) (lf 3506557) (lf 8707691946493453205524) (lf 118209782161559)) (node (lf 1007677) (lf 7822230218754297856024) (lf 1007677) (lf 1007677)) (node (lf 103367511432038939215052822) (lf 9371954891426951331886) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664330421) (lf 1130494776941264932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 319523) (lf 1335336) (lf 891802892078989348) (lf 319523)) (node (lf 17248559289) (lf 94568469331996) (lf 17248559289) (lf 17248559289)) (node (lf 16980353229) (lf 138550679928886) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106334) (lf 138004547862616) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 155653) (lf 2105473) (lf 140754333728856) (lf 155653)) (node (lf 1400995) (lf 918841537910636588) (lf 8560226089090658467876) (lf 1400995)) (node (lf 680003) (lf 7084360458003596869660) (lf 680003) (lf 680003)) (node (lf 6510338127) (lf 8265060184905422045248) (lf 6510338127) (lf 6510338127))) (node (node (lf 1122313) (lf 3326247) (lf 9076545756577952743432) (lf 1122313)) (node (lf 130303739076749) (lf 109964249923656) (lf 1044936275599753272) (lf 130303739076749)) (node (lf 114912455614601) (lf 1135007169977434152) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 138552156323916) (lf 15906676901) (lf 15906676901))) (node (node (lf 1204243) (lf 3408215) (lf 7305793435686459179020) (lf 1204243)) (node (lf 65424767508519) (lf 1597552) (lf 1062977062656868440) (lf 65424767508519)) (node (lf 62127843434569) (lf 7527172396562072010796) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307900154029) (lf 1130538755527983112) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14429905047) (lf 3441023) (lf 891794095985967124) (lf 14429905047)) (node (lf 417819) (lf 8264961083723387158552) (lf 417819) (lf 417819)) (node (lf 135804653068487) (lf 9372080992216517935150) (lf 135804653068487) (lf 135804653068487)) (node (lf 1103514964915290292) (lf 137999715860516) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1204363) (lf 141304291885248) (lf 1130538762775740532) (lf 1204363)) (node (lf 1368103) (lf 11677491246) (lf 9076870031144286797860) (lf 1368103)) (node (lf 112713432342661) (lf 9371810766343270563868) (lf 112713432342661) (lf 112713432342661)) (node (lf 8657838161) (lf 9371909865326282195008) (lf 8657838161) (lf 8657838161))) (node (node (lf 109961364447364) (lf 3506485) (lf 8707745983091911983112) (lf 109961364447364)) (node (lf 96218744414351) (lf 13690830915) (lf 9002902928456405270596) (lf 96218744414351)) (node (lf 15772246155) (lf 954875276826345512) (lf 15772246155) (lf 15772246155)) (node (lf 16040927463) (lf 139646433361998) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980732527781374738436) (lf 3375457) (lf 8707908114877520871436) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 6715317487938654404632) (lf 9445831973799331790956) (lf 135802102669479)) (node (lf 14027423944) (lf 9371909854331165917228) (lf 14027423944) (lf 14027423944)) (node (lf 110621361578709332567834670) (lf 1130538755796418572) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 48929945329673) (lf 107212584894488) (lf 8560027923010472411158) (lf 48929945329673)) (node (lf 4362575917) (lf 8265060162915189489688) (lf 4362575917) (lf 4362575917)) (node (lf 53332287332377) (lf 9371864822732938641460) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310323415) (lf 1153059504457252902) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 6124985639985762959368) (lf 9463472261)) (node (lf 31338833174537) (lf 1144013269854871604) (lf 8560181054193896308774) (lf 31338833174537)) (node (lf 127008023060679) (lf 117658213859356) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 109958679609416) (lf 1892581) (lf 1892581))) (node (node (lf 5167751181) (lf 3522881) (lf 1098953083654438920) (lf 5167751181)) (node (lf 8929043885775664726162) (lf 138551552344142) (lf 9076870048736472842308) (lf 8929043885775664726162)) (node (lf 130305886871749) (lf 1135030259721961512) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282160193960349040680) (lf 123159664394326) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 99516339626117) (lf 3195245) (lf 7674674275065304383502) (lf 99516339626117)) (node (lf 31339772813353) (lf 83570400231448) (lf 31339772813353) (lf 31339772813353)) (node (lf 51132995510293) (lf 105564793733166) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926084186217) (lf 1130493676355878932) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 237595) (lf 900805692213452828) (lf 9076897045045469675542) (lf 237595)) (node (lf 12684992669) (lf 9371900836136794882072) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 1135006070466281524) (lf 1810635) (lf 1810635)) (node (lf 70926889558125) (lf 138001863344196) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1543626759) (lf 3293461) (lf 7231862342004387381256) (lf 1543626759)) (node (lf 1417261) (lf 1008911876090257472) (lf 9445804913718660546598) (lf 1417261)) (node (lf 48933166964745) (lf 94565516541992) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 112157702864972) (lf 7315726437) (lf 7315726437))) (node (node (lf 5301985295) (lf 3440973) (lf 8559955859918876213260) (lf 5301985295)) (node (lf 103916265447573) (lf 1135024762163740739) (lf 9076861042636729712710) (lf 103916265447573)) (node (lf 8707854109071898083468) (lf 9297969755648862617644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 16845045787) (lf 16040943787) (lf 16040943787))) (node (node (lf 10256777044238889312274) (lf 3277175) (lf 9076870019049658892302) (lf 10256777044238889312274)) (node (lf 106115288719513) (lf 7084333434206809341976) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269653250196) (lf 1144009971320078382) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007157) (lf 1130504671606538262) (lf 2007157) (lf 2007157))) (node (node (lf 14899724430) (lf 94568939094056) (lf 828752497295687716) (lf 14899724430)) (node (lf 17114325175) (lf 1008892084880736284) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 954863182198456374) (lf 6241820701) (lf 6241820701)) (node (lf 69826975227999) (lf 138002668650576) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 548871) (lf 70927023743073) (lf 1130538761970434152) (lf 548871)) (node (lf 88253503491431971867082756) (lf 1008913530458210348) (lf 9076734923155465437220) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 98966515908636) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 954868679756595264) (lf 8523604047) (lf 8523604047))) (node (node (lf 2751668233) (lf 3457325) (lf 7674674271766769500168) (lf 2751668233)) (node (lf 11142112669538808283150) (lf 1135017070347386952) (lf 8707908139066776682552) (lf 11142112669538808283150)) (node (lf 128106595131529) (lf 105560632983592) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 14227767374) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 3178841) (lf 891789697939456012) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 139651063988336) (lf 1108015258624950360) (lf 93696104730989123407855654)) (node (lf 7583965263) (lf 7896125292435443646508) (lf 7583965263) (lf 7583965263)) (node (lf 1135037413930598604) (lf 675616911731638284) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13745439023113) (lf 13087146019) (lf 1044916484390453268) (lf 13745439023113)) (node (lf 1564861) (lf 864774696573861912) (lf 1564861) (lf 1564861)) (node (lf 999917328870719638) (lf 864790089736650804) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975260759) (lf 1130537657895387172) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 7158066364012550996100) (lf 141304157438144) (lf 6789032397843495747592) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 918833285130903604) (lf 7674674288259443916838) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 918820093407363100) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564942032) (lf 9371954901322555981888) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476770955) (lf 3473719) (lf 891787498916200456) (lf 11476770955)) (node (lf 12953444525) (lf 1144026463994478659) (lf 8560226106682844512324) (lf 12953444525)) (node (lf 59928820162629) (lf 1135019264605519912) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 117661971955796) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321931657363) (lf 3514795) (lf 9076861010750892507148) (lf 86321931657363)) (node (lf 135801968418967) (lf 8264843990133075312664) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839167571) (lf 9371954890327439704108) (lf 5839167571) (lf 5839167571)) (node (lf 139654017663206) (lf 1130504671069667342) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5973155865) (lf 1008889885857701912) (lf 7305793441184017317910) (lf 5973155865)) (node (lf 4094074909) (lf 9371864807339775852568) (lf 4094074909) (lf 4094074909)) (node (lf 12691792317210438565912) (lf 12080234548) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1144050111280234678) (lf 138001058037816) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 10000375941) (lf 3211529) (lf 8559955857719852957704) (lf 10000375941)) (node (lf 57728185999397) (lf 918841538581725238) (lf 8707800042780114944038) (lf 57728185999397)) (node (lf 1035937878814244998) (lf 9371954881531346681884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876131) (lf 954873079682203720) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093899) (lf 3227973) (lf 8781695088973470040072) (lf 112710479093899)) (node (lf 64325255864341) (lf 116555749425219) (lf 9076734941847163109446) (lf 64325255864341)) (node (lf 114912724033677) (lf 139646433361960) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960214593576) (lf 139652339056726) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 6641530511650192507012) (lf 3285391) (lf 891790797451083790) (lf 6641530511650192507012)) (node (lf 31339772715033) (lf 6420241640352802766872) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974726248130400632852) (lf 7896107279136445759534) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577380161132323242064) (lf 1130511268542185492) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 103914386137229) (lf 85767142006812) (lf 7305658340891777351716) (lf 103914386137229)) (node (lf 4362592311) (lf 123155503644696) (lf 4362592311) (lf 4362592311)) (node (lf 2056415) (lf 7527136373262611120182) (lf 2056415) (lf 2056415)) (node (lf 114852675792889672658288700) (lf 1130537660042870852) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764917767) (lf 3490077) (lf 8707601867903835865096) (lf 4764917767)) (node (lf 11068532865973856059404) (lf 12885450816) (lf 8560172056890246201400) (lf 11068532865973856059404)) (node (lf 44535120437257) (lf 1008901980485435432) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 8265096220299510841420) (lf 7852630117) (lf 7852630117))) (node (node (lf 95667109314694) (lf 3408207) (lf 675616915825278988) (lf 95667109314694)) (node (lf 103915996881045) (lf 123158389456992) (lf 1062963868517204048) (lf 103915996881045)) (node (lf 61028197556295) (lf 8264961094718503436332) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930667) (lf 1130485978969063432) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 100615582834835) (lf 3187075) (lf 738671708655091732) (lf 100615582834835)) (node (lf 864792845495992472) (lf 95667712540696) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426915254295) (lf 9371900848231422787630) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724904574675183108148) (lf 137998776336406) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 794653) (lf 112155286634531) (lf 9076626836764408348708) (lf 794653)) (node (lf 1581121) (lf 6715389547731715719196) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 8265096208204882935862) (lf 15101305045) (lf 15101305045)) (node (lf 115457138711704186097745982) (lf 1071971068778758224) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1138821) (lf 70926889525313) (lf 1130537662727225452) (lf 1138821)) (node (lf 99517413499013) (lf 1135001672419401772) (lf 1107975676206186532) (lf 99517413499013)) (node (lf 46734412128261) (lf 100066027552796) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587351) (lf 12885540928) (lf 17114587351) (lf 17114587351))) (node (node (lf 79791760605869319544422404) (lf 3440943) (lf 8781478916191355863048) (lf 79791760605869319544422404)) (node (lf 11745452199) (lf 112163272900684) (lf 9076870042139403075640) (lf 11745452199)) (node (lf 8560226109437932765320) (lf 954873077803057192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274567) (lf 14362001486) (lf 7047274567) (lf 7047274567))) (node (node (lf 1220629) (lf 3342681) (lf 8781587004781436207116) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 17046986878) (lf 1153056753127964760) (lf 93696104730988573316399126)) (node (lf 6510223437) (lf 954857684640317484) (lf 6510223437) (lf 6510223437)) (node (lf 9298226494919463764140) (lf 1130511268005314572) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5972893719) (lf 783709902542848024) (lf 9003056024455457079316) (lf 5972893719)) (node (lf 1564851) (lf 864774698855563288) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 7822320306140008218676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 65427854778423) (lf 1130512369261789222) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 9076428662987640897544) (lf 2483101701)) (node (lf 819750800901554310) (lf 954862087988478004) (lf 8781478932684030279718) (lf 819750800901554310)) (node (lf 8412670172895966150788) (lf 963856087936253980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140752589668560) (lf 138551351017536) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 13624500363) (lf 3309881) (lf 936823495189987336) (lf 13624500363)) (node (lf 1573036) (lf 123156241842254) (lf 1062957271447437380) (lf 1573036)) (node (lf 59928551661581) (lf 639016) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 9371954912317672259668) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525670547) (lf 3228003) (lf 675618015336906766) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 9371648634557661675544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 9372080991117006307372) (lf 16309215443) (lf 16309215443)) (node (lf 139654017630382) (lf 137998239465486) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 101715094462601) (lf 13087473688) (lf 936831191771381782) (lf 101715094462601)) (node (lf 8389107741) (lf 83570400542744) (lf 8389107741) (lf 8389107741)) (node (lf 778333) (lf 9298113875234985246772) (lf 778333) (lf 778333)) (node (lf 2056315) (lf 1130537659237564472) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 6124994647185017716744) (lf 13221666949)) (node (lf 3154485291) (lf 13087719478) (lf 1107976775717814310) (lf 3154485291)) (node (lf 44535120453701) (lf 139648446742556) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892515) (lf 117661166649416) (lf 1892515) (lf 1892515))) (node (node (lf 112711552966797) (lf 3162439) (lf 9003074032256896827400) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 1135023662652096579) (lf 1071965570348023878) (lf 93091568025198314593337364)) (node (lf 130306960629957) (lf 783720898397323308) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108541542600) (lf 138553498501216) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7822230220957683957892) (lf 3457393) (lf 8781587005880947834894) (lf 7822230220957683957892)) (node (lf 35737953443865) (lf 7527046284777389129752) (lf 35737953443865) (lf 35737953443865)) (node (lf 134705007206597) (lf 8265060175009817395246) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913395) (lf 1130531059751780372) (lf 7986913395) (lf 7986913395))) (node (node (lf 120958896808084) (lf 10940022812) (lf 8707610890496253411364) (lf 120958896808084)) (node (lf 8523341879) (lf 1134990677303492632) (lf 8523341879) (lf 8523341879)) (node (lf 1126021967398977738) (lf 7896107283534492270646) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141304224719037) (lf 138001997561926) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 6789149491433807593480) (lf 11208302727)) (node (lf 15906218155) (lf 1144019869408149568) (lf 8707755016679445807160) (lf 15906218155)) (node (lf 57730333810761) (lf 1008905279020367912) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564517) (lf 9371900864724097204300) (lf 7852564517) (lf 7852564517))) (node (node (lf 122889) (lf 3539279) (lf 7305658327697637818380) (lf 122889)) (node (lf 6936804533563976614036) (lf 1135030262339436640) (lf 8707908152260916215888) (lf 6936804533563976614036)) (node (lf 100949364581849158054887438) (lf 864785691690139692) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 68727060930605) (lf 1130511267736879112) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429659287) (lf 3416479) (lf 7305739396888977145876) (lf 14429659287)) (node (lf 516157) (lf 7379508360984463310872) (lf 516157) (lf 516157)) (node (lf 103366625961301253300994070) (lf 1008901981559586862) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706483601589) (lf 1130537656955863062) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6510092313) (lf 123158389325864) (lf 882795692824231972) (lf 6510092313)) (node (lf 17248559295) (lf 7895981168451274506268) (lf 17248559295) (lf 17248559295)) (node (lf 14832804045) (lf 123157516910646) (lf 14832804045) (lf 14832804045)) (node (lf 141304358887647) (lf 1153035862406725659) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1138823) (lf 141304359002305) (lf 1153059509154873452) (lf 1138823)) (node (lf 1026919682631049378) (lf 1144021519279570988) (lf 9445777891021384646692) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 7822284264148849655836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338137) (lf 9298113881832055013440) (lf 6510338137) (lf 6510338137))) (node (node (lf 900803497552822404) (lf 3375413) (lf 7305793433487435923464) (lf 900803497552822404)) (node (lf 11745419407) (lf 1008918473160097859) (lf 7674737355146901635140) (lf 11745419407)) (node (lf 1663051) (lf 13422362664) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 1135030259721961550) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801155093) (lf 3473755) (lf 1044912086343942156) (lf 46732801155093)) (node (lf 105015777091751) (lf 702645107438092312) (lf 9076870068527682142312) (lf 105015777091751)) (node (lf 7584096337) (lf 116559775957036) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574799) (lf 1130531059214909452) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1677893641) (lf 900803493190197272) (lf 9445840932620074926100) (lf 1677893641)) (node (lf 2056371) (lf 7822320290746845429784) (lf 2056371) (lf 2056371)) (node (lf 53332287348809) (lf 7822338320538517733428) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798700558169410289718) (lf 1130533259983028262) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 8559928836122088685576) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1008905279020490804) (lf 7305793449980110340134) (lf 8486322024707295297670)) (node (lf 47833655336967) (lf 8265096193911231774748) (lf 47833655336967) (lf 47833655336967)) (node (lf 942183) (lf 918844282663174216) (lf 942183) (lf 942183))) (node (node (lf 42333143932939) (lf 3350935) (lf 9076734907762302648328) (lf 42333143932939)) (node (lf 12148170899) (lf 1335374) (lf 9076843027138708570180) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 1135023662652096552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454227529) (lf 138552693194836) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 117108525703317) (lf 3228009) (lf 8560027918612425900046) (lf 117108525703317)) (node (lf 9076653869361651826838) (lf 900803493189976088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 46734814781461) (lf 100067235512366) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946257) (lf 1130537656418992142) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101165338640532) (lf 774708756574732316) (lf 1044917583902081046) (lf 101165338640532)) (node (lf 16980123837) (lf 7896161310237346398232) (lf 16980123837) (lf 16980123837)) (node (lf 680011) (lf 123157382692916) (lf 680011) (lf 680011)) (node (lf 2089211) (lf 1130512371275055172) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1006706695) (lf 3490065) (lf 8707538817509052563464) (lf 1006706695)) (node (lf 11745452171) (lf 918841539252813888) (lf 9445777892120896274470) (lf 11745452171)) (node (lf 48933703852103) (lf 918828887084204072) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990851) (lf 138551887888456) (lf 1990851) (lf 1990851))) (node (node (lf 918828892453707914) (lf 3293511) (lf 6789041407241773760524) (lf 918828892453707914)) (node (lf 99517816152213) (lf 117660831318102) (lf 8707908146763358076998) (lf 99517816152213)) (node (lf 8117504253868195217548) (lf 7822230229749414133804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 17046683760) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447000599) (lf 3277173) (lf 1107963581578280974) (lf 47832447000599)) (node (lf 11511056563710617518104) (lf 774702706307989528) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 990909030104334484) (lf 963865983540903982) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880275) (lf 1130538756333289492) (lf 16577880275) (lf 16577880275))) (node (node (lf 14966513807) (lf 1134992876326379548) (lf 9445480653445977653284) (lf 14966513807)) (node (lf 1581247) (lf 9372080980121890029592) (lf 1581247) (lf 1581247)) (node (lf 8389402717) (lf 7822338321638029361206) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513899808129212) (lf 1130537660177088582) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 8560036922513145774088) (lf 13355835527)) (node (lf 15906218149) (lf 109956397858883) (lf 8707800052675719594040) (lf 15906218149)) (node (lf 114912455614661) (lf 963870381587218472) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 1008918474234003532) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435924489) (lf 3424597) (lf 7305739392490930634764) (lf 5435924489)) (node (lf 9002857884217955877012) (lf 1144037459110920259) (lf 9076870055333542608976) (lf 9002857884217955877012)) (node (lf 1712209) (lf 864785693971841068) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630956) (lf 1130531058946473992) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12282159251) (lf 3539325) (lf 9002839851673342902292) (lf 12282159251)) (node (lf 516147) (lf 810731503327019032) (lf 516147) (lf 516147)) (node (lf 103367511432038389123694614) (lf 11677859886) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 134705544077493) (lf 1130504672546062372) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 352291) (lf 548904) (lf 8560181053094384680996) (lf 352291)) (node (lf 1153027620231151800) (lf 6715398554930970476572) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14832738461) (lf 139650191573046) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099734106302) (lf 138004682096728) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 286725) (lf 70927023841393) (lf 1130533264412213352) (lf 286725)) (node (lf 1466531) (lf 94568939372588) (lf 8707800041680603316260) (lf 1466531)) (node (lf 1614019) (lf 810733700068573212) (lf 1614019) (lf 1614019)) (node (lf 8523620447) (lf 112163071557696) (lf 8523620447) (lf 8523620447))) (node (node (lf 2751537159) (lf 3375405) (lf 9445480638052814864392) (lf 2751537159)) (node (lf 8707709974640019669132) (lf 13423108168) (lf 1062950674377670712) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 1144014369366392872) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 139651667968076) (lf 16443547845) (lf 16443547845))) (node (node (lf 1543675923) (lf 3424599) (lf 882782498684698636) (lf 1543675923)) (node (lf 65424767508503) (lf 138551552344176) (lf 1071984262045827160) (lf 65424767508503)) (node (lf 5436465225) (lf 7822320301741961707564) (lf 5436465225) (lf 5436465225)) (node (lf 139104127590605) (lf 1153059502443986952) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7896026202252887867526) (lf 3473791) (lf 8560181044298291658772) (lf 7896026202252887867526)) (node (lf 352283) (lf 100065759117336) (lf 352283) (lf 352283)) (node (lf 122609976533143) (lf 8264961099116549947444) (lf 122609976533143) (lf 122609976533143)) (node (lf 9298262528114529304756) (lf 1130531060825522212) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1335435) (lf 1157564759124213952) (lf 1153059509691744372) (lf 1335435)) (node (lf 30239724216359) (lf 13087653934) (lf 9445840941416167948324) (lf 30239724216359)) (node (lf 117111478853765) (lf 109961632350236) (lf 117111478853765) (lf 117111478853765)) (node (lf 106390194929471084095537232) (lf 1008911877164236864) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1138699) (lf 3522869) (lf 9076680864566774104072) (lf 1138699)) (node (lf 131403384971407) (lf 13691805772) (lf 9076689904751377694788) (lf 131403384971407)) (node (lf 1053954476615417994) (lf 1008918473160097832) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577798375) (lf 16912449614) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840616371656237074) (lf 3408225) (lf 9076842996352382992396) (lf 83418980840616371656237074)) (node (lf 135802102669463) (lf 7526974227183351070744) (lf 9445840980998586548332) (lf 135802102669463)) (node (lf 15034097868) (lf 1008900882047959084) (lf 15034097868) (lf 15034097868)) (node (lf 110620845065368920025317422) (lf 1153059502712422412) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 48932092846101) (lf 954846689523949592) (lf 7305658333195195957270) (lf 48932092846101)) (node (lf 4362575901) (lf 918817894384107544) (lf 4362575901) (lf 4362575901)) (node (lf 48933972287513) (lf 954862082686828596) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310192311) (lf 1130511270958104632) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 6789068426640514777096) (lf 10000343173)) (node (lf 57728185999399) (lf 900819991971561526) (lf 8781541983078813581350) (lf 57728185999399)) (node (lf 118210990497927) (lf 1008892085954936860) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 13422411848) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3547567) (lf 1107960283043397640) (lf 42334217805837)) (node (lf 1482805) (lf 139646433083459) (lf 936857580050448454) (lf 1482805)) (node (lf 112713566560397) (lf 1144037459110920232) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807456308923179341512744) (lf 14362214486) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117108525670533) (lf 3244397) (lf 7305793436785970806798) (lf 117108525670533)) (node (lf 31339772813337) (lf 10200875032) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327135043605) (lf 9298023799943902789678) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 1130494775867523092) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1286173) (lf 900827138327379996) (lf 9445840933719586553878) (lf 1286173)) (node (lf 16980091053) (lf 8265105198911463276568) (lf 16980091053) (lf 16980091053)) (node (lf 2056413) (lf 138550545711156) (lf 2056413) (lf 2056413)) (node (lf 68727329366077) (lf 1130531062973005892) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617368583) (lf 3162391) (lf 7674584199774221926408) (lf 2617368583)) (node (lf 59926403915789) (lf 105564055928896) (lf 9445840942515679576102) (lf 59926403915789)) (node (lf 57729259986953) (lf 11543085096) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 13690847308) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961593105863866925062) (lf 3457357) (lf 8707529812508821061644) (lf 9961593105863866925062)) (node (lf 101716973625493) (lf 1135024766928781398) (lf 9445804931310846591046) (lf 101716973625493)) (node (lf 61028331806791) (lf 9371756731943835041836) (lf 61028331806791) (lf 61028331806791)) (node (lf 15772246187) (lf 1130480481410842632) (lf 15772246187) (lf 15772246187))) (node (node (lf 84023517546404981246148614) (lf 3309943) (lf 675621313871790100) (lf 84023517546404981246148614)) (node (lf 106115288703129) (lf 7527055291976643887128) (lf 106115288703129) (lf 106115288703129)) (node (lf 1761367) (lf 8265096203806836424750) (lf 1761367) (lf 1761367)) (node (lf 68727329415253) (lf 1130511268676403222) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 122058542596238) (lf 100066497314856) (lf 8560118002699601379364) (lf 122058542596238)) (node (lf 1564847) (lf 85769423487004) (lf 1564847) (lf 1564847)) (node (lf 8389369933) (lf 963870381587415094) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227967) (lf 1130531063778312272) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 155659) (lf 70927023743041) (lf 1153059508886437992) (lf 155659)) (node (lf 88255274378863047984037892) (lf 107213927350316) (lf 9445669804630327558180) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 7084369465202851627036) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 963875879145553984) (lf 15101321431) (lf 15101321431))) (node (node (lf 4899151881) (lf 3506477) (lf 828737104132898824) (lf 4899151881)) (node (lf 11142328842320922066958) (lf 1144024264971190339) (lf 9445777902016500924472) (lf 11142328842320922066958)) (node (lf 128107132035209) (lf 12885426216) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 1135023662652096590) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3211609) (lf 8560181039900245147660) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 16912769148) (lf 1153051255569743960) (lf 93696104730989123407855638)) (node (lf 62127843418185) (lf 8265060173910305767468) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135037413930598572) (lf 1130493675819008012) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 31337759301653) (lf 89620398538776) (lf 1062930883168370708) (lf 31337759301653)) (node (lf 1548467) (lf 7822284261949826400280) (lf 1548467) (lf 1548467)) (node (lf 1108007568553951382) (lf 8265006135112823734324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975260727) (lf 1153059504323035172) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1089541) (lf 3162371) (lf 630578720528236552) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 918841538447507508) (lf 828753596807315494) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 112160655638556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709958095056) (lf 12885819456) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624254603) (lf 3178809) (lf 8560181037701221892104) (lf 13624254603)) (node (lf 1425580) (lf 1144026468625399884) (lf 8707800059272789360708) (lf 1425580)) (node (lf 44535388872717) (lf 1144026463994478632) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 1008922872280514644) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190675) (lf 3539297) (lf 9445795892225754628108) (lf 99516071190675)) (node (lf 105015642742935) (lf 702645112269930520) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150867) (lf 11543642156) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 1130511268139532302) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 48932092846089) (lf 83570400452632) (lf 8560172038198548529174) (lf 48932092846089)) (node (lf 8389107765) (lf 954846689524039704) (lf 8389107765) (lf 8389107765)) (node (lf 12691760790363645214744) (lf 1144013269854961716) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1112522164304265398) (lf 1130531062167699512) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074117765) (lf 3260681) (lf 8707529810309797806088) (lf 11074117765)) (node (lf 57727112224777) (lf 1008906383028650038) (lf 8781587019075087368230) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 10469900316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 116561655005256) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049477) (lf 3260741) (lf 9003056017858387312648) (lf 95118293049477)) (node (lf 64324987297813) (lf 14228414548) (lf 9445669823322025230406) (lf 64324987297813)) (node (lf 130306960662733) (lf 16912449576) (lf 130306960662733) (lf 130306960662733)) (node (lf 128108541542600) (lf 15033303136) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7822122132367603810436) (lf 3309935) (lf 8560181040999756775438) (lf 7822122132367603810436)) (node (lf 35737953542185) (lf 6641602569237720039448) (lf 35737953542185) (lf 35737953542185)) (node (lf 102762974726246480931749908) (lf 109962840309806) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577380161132323209296) (lf 1130512368053829652) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 121506572181645) (lf 107212853329948) (lf 7674593222366639472676) (lf 121506572181645)) (node (lf 4362592303) (lf 9298167903037351002136) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 8265006136212335362102) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672121417788) (lf 1130538759554515012) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 9002749773083725561864) (lf 4765048839)) (node (lf 11068532865973856010252) (lf 13087801408) (lf 7674737348549831868472) (lf 11068532865973856010252)) (node (lf 57730333745221) (lf 819754091852234792) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 954875278705459276) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739465) (lf 3440975) (lf 9076473701182937939980) (lf 1006739465)) (node (lf 134702859460773) (lf 15033172003) (lf 1098992666073038928) (lf 134702859460773)) (node (lf 61028197523471) (lf 819749697698054188) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792478797) (lf 1130493675550572552) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118207768879251) (lf 3219847) (lf 7305658332095684329492) (lf 118207768879251)) (node (lf 101717040857240) (lf 9297942723055982067736) (lf 101717040857240) (lf 101717040857240)) (node (lf 65426781003847) (lf 963865985285799982) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936101521842143284) (lf 1130531059885998102) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 6510092317) (lf 112163272884264) (lf 9445561718239270469668) (lf 6510092317)) (node (lf 8657575993) (lf 7084324429206577840156) (lf 8657575993) (lf 8657575993)) (node (lf 15101305037) (lf 116560447045686) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 1130534362313244752) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 70926889394241) (lf 1108015258624950299) (lf 1204357)) (node (lf 125905692565637) (lf 1135014320024813612) (lf 8707908128071660404772) (lf 125905692565637)) (node (lf 97926681115943860034904130) (lf 9371765730346996776988) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1827031) (lf 1135012667535769664) (lf 1827031) (lf 1827031))) (node (node (lf 110511187370119) (lf 3457327) (lf 9002839845076273135624) (lf 110511187370119)) (node (lf 11745452175) (lf 954875276826345539) (lf 9445804923614265196600) (lf 11745452175)) (node (lf 1044945627757707400) (lf 963880277192015912) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047274535) (lf 1144031961552699470) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801122323) (lf 3359067) (lf 9002947933666353479692) (lf 46732801122323)) (node (lf 101717107957927) (lf 17046683715) (lf 8781713156148537688168) (lf 101717107957927)) (node (lf 7583965261) (lf 1008900880974069804) (lf 7583965261) (lf 7583965261)) (node (lf 1135037413527748780) (lf 1130512367516958732) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 31337759301641) (lf 810731500307120152) (lf 9076861015148939018260) (lf 31337759301641)) (node (lf 1564843) (lf 105563317338136) (lf 1564843) (lf 1564843)) (node (lf 53332287348821) (lf 8265042163909842763828) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798732086116386390102) (lf 1130517866820010022) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4630585349) (lf 3260675) (lf 6051171642093026263048) (lf 4630585349)) (node (lf 1035927981531652258) (lf 954870335466537012) (lf 9002839861568947552294) (lf 1035927981531652258)) (node (lf 1630279) (lf 1008892084881047580) (lf 1630279) (lf 1630279)) (node (lf 140752589652176) (lf 139650862661696) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 909820592747806859) (lf 3359035) (lf 8560226073697495678984) (lf 909820592747806859)) (node (lf 1466419) (lf 123151745400899) (lf 1107993268392230980) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 963886874261880872) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 14227996756) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283283) (lf 3342691) (lf 9076473702282449567758) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 774702701744554008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 8264952088618760306734) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983726) (lf 1130531059349127182) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101715094446217) (lf 1134990677303123992) (lf 8781587010278994346006) (lf 101715094446217)) (node (lf 12953559221) (lf 10201186328) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 9371900851529957670964) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 1130538758749208632) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221798021) (lf 3244303) (lf 7231799291609604079624) (lf 13221798021)) (node (lf 11745468587) (lf 900825483422752832) (lf 8707908129171172032550) (lf 11745468587)) (node (lf 48933166964805) (lf 9372080982320913285148) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990891) (lf 123158724870216) (lf 1990891) (lf 1990891))) (node (node (lf 774704907278172292) (lf 3211591) (lf 9076861008551869251592) (lf 774704907278172292)) (node (lf 93091568025198314593222676) (lf 1144030862041055299) (lf 1098987168514900038) (lf 93091568025198314593222676)) (node (lf 121509793800333) (lf 7822203208151649861676) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638249672) (lf 139653010145376) (lf 15638249672) (lf 15638249672))) (node (node (lf 7822230220957885309060) (lf 3482023) (lf 9076734911060837531662) (lf 7822230220957885309060)) (node (lf 11511056563710617616424) (lf 774702704026288152) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 121510330671253) (lf 112161863598126) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 1130533258775068692) (lf 16577896691) (lf 16577896691))) (node (node (lf 120958896808076) (lf 10469531676) (lf 8781397866791225835556) (lf 120958896808076)) (node (lf 8523341871) (lf 1143997876692451352) (lf 8523341871) (lf 8523341871)) (node (lf 1810525) (lf 900819988549009462) (lf 1810525) (lf 1810525)) (node (lf 141304224653501) (lf 1130531063107223622) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 7231871349203642138632) (lf 13355786375)) (node (lf 95119232770189) (lf 1144019866924638272) (lf 8781541992974418231352) (lf 95119232770189)) (node (lf 48933703852041) (lf 12080021544) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 963882477960216652) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435940873) (lf 3244369) (lf 8560036924712169029644) (lf 5435940873)) (node (lf 9002857885867424759972) (lf 1135030259721961539) (lf 8781695128555888640080) (lf 9002857885867424759972)) (node (lf 100949364644900102929465358) (lf 7822284272944942678060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 1130512367248523272) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615582834823) (lf 3441021) (lf 828743701202665492) (lf 100615582834823)) (node (lf 499755) (lf 7527082313574408159256) (lf 499755) (lf 499755)) (node (lf 103367511432038939215151126) (lf 123156980039726) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 1130538756467507222) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 794689) (lf 7516520483) (lf 8560172045895129923620) (lf 794689)) (node (lf 12953559225) (lf 8264916049926136627228) (lf 12953559225) (lf 12953559225)) (node (lf 16980353237) (lf 9371954895824997842998) (lf 16980353237) (lf 16980353237)) (node (lf 140204310388959) (lf 1153059507275825232) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1204359) (lf 141304358772929) (lf 1130537662861443182) (lf 1204359)) (node (lf 1026915284114751620) (lf 864786796906020910) (lf 9003074047650059616292) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 8265006121918684200988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510321753) (lf 9371900858127027437632) (lf 6510321753) (lf 6510321753))) (node (node (lf 109960357789828) (lf 3391797) (lf 7674728314962298044424) (lf 109960357789828)) (node (lf 16040452263) (lf 112157702848579) (lf 891820484265033796) (lf 16040452263)) (node (lf 5302231115) (lf 1135017065582231592) (lf 5302231115) (lf 5302231115)) (node (lf 7986798663) (lf 1144037459110920270) (lf 7986798663) (lf 7986798663))) (node (node (lf 46732801187861) (lf 3490139) (lf 1062926485121859596) (lf 46732801187861)) (node (lf 105015777091735) (lf 6346382606463792283672) (lf 9076870070726705397868) (lf 105015777091735)) (node (lf 101553901350691461298487368) (lf 9371900847131911159852) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 69826572574767) (lf 1130533258238197772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825410069) (lf 918817891968114712) (lf 6125057705276382412822) (lf 3825410069)) (node (lf 2056363) (lf 109961363914776) (lf 2056363) (lf 2056363)) (node (lf 53332287348761) (lf 918833287546896436) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798732086115580952630) (lf 1130534359494672422) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 8707502788712033533960) (lf 2483200005)) (node (lf 31338833174565) (lf 12080930868) (lf 8560172046994641551398) (lf 31338833174565)) (node (lf 98531217785703672605851654) (lf 954848890426392604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843843) (lf 112163608428616) (lf 843843) (lf 843843))) (node (node (lf 42334217674763) (lf 3375425) (lf 9445669789237164769288) (lf 42334217674763)) (node (lf 16308936883) (lf 639043) (lf 9445777908613570691140) (lf 16308936883)) (node (lf 100344827939109294114897932) (lf 14362001448) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 57731139051561) (lf 139652204838996) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 99516071190661) (lf 3260777) (lf 7305658328797149446158) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 918817891967893528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327403610181) (lf 864786791201767470) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084202601) (lf 1130538755930636302) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 828746454143238280) (lf 819740898585133084) (lf 1062931982679998486) (lf 828746454143238280)) (node (lf 12685058221) (lf 954846691403137048) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608356753915930) (lf 9298167918430513791028) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 936856480001851419) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543577607) (lf 3178773) (lf 9076473698983914684424) (lf 1543577607)) (node (lf 15772016811) (lf 105558351306816) (lf 9076861025044543668262) (lf 15772016811)) (node (lf 57729796874311) (lf 954857684640038952) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 139651399532616) (lf 1990819) (lf 1990819))) (node (node (lf 7527046286980775231620) (lf 3342663) (lf 8707502790911056789516) (lf 7527046286980775231620)) (node (lf 134702322573477) (lf 14362001443) (lf 8781695123058330501190) (lf 134702322573477)) (node (lf 8707800064226900869260) (lf 8264952087519248678956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 1144052852273938544) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832446984199) (lf 3309941) (lf 8707908115977032499214) (lf 47832446984199)) (node (lf 11511056563710483300376) (lf 94568200896536) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1098999269653364884) (lf 1008901980485697582) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880243) (lf 1153059503249293332) (lf 16577880243) (lf 16577880243))) (node (node (lf 12751913102) (lf 1135014318951071772) (lf 7231952429390097743908) (lf 12751913102)) (node (lf 17114341567) (lf 810733698323644444) (lf 17114341567) (lf 17114341567)) (node (lf 6510321693) (lf 8265060179407863906358) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 1130538759688732742) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 8707610875103090622472) (lf 11208417415)) (node (lf 12684992653) (lf 963880282359513160) (lf 8781587028970692018232) (lf 12684992653)) (node (lf 128106595147973) (lf 1008906378532012072) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 123158993305676) (lf 15638241445) (lf 15638241445))) (node (node (lf 663565) (lf 3490133) (lf 7674674273965792755724) (lf 663565)) (node (lf 9002857885867424645268) (lf 917539) (lf 9445804936808404729936) (lf 9002857885867424645268)) (node (lf 53331750412365) (lf 105564659515436) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016382146554406048989228) (lf 1130533257969762312) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14429642899) (lf 3359103) (lf 7305793440084505690132) (lf 14429642899)) (node (lf 516139) (lf 98966247473176) (lf 516139) (lf 516139)) (node (lf 135804116164807) (lf 1135002771931398190) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980628) (lf 1130511269615927332) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 417827) (lf 1597480) (lf 8707755005684329529380) (lf 417827)) (node (lf 565315) (lf 7084333436405832597532) (lf 565315) (lf 565315)) (node (lf 16980353181) (lf 109964048269376) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099733975230) (lf 134148203937819) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 548869) (lf 70927023841377) (lf 1130534363923857512) (lf 548869)) (node (lf 1351717) (lf 954857684640227372) (lf 8781587017975575740452) (lf 1351717)) (node (lf 1630403) (lf 7822230220953321111580) (lf 1630403) (lf 1630403)) (node (lf 6376054863) (lf 9298077853035035983936) (lf 6376054863) (lf 6376054863))) (node (node (lf 2751537157) (lf 3391789) (lf 7231952413996934955016) (lf 2751537157)) (node (lf 1433647) (lf 13422362691) (lf 1098979471933505592) (lf 1433647)) (node (lf 128107132035269) (lf 900825483422728232) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 9372081008709192351820) (lf 16443547813) (lf 16443547813))) (node (node (lf 10134659219) (lf 3473751) (lf 8560172032700990390284) (lf 10134659219)) (node (lf 65424633159703) (lf 139648916504688) (lf 1108013059601662040) (lf 65424633159703)) (node (lf 62128917192783) (lf 109962706092076) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 1130481581190922252) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 3506559) (lf 8707800032884510294036) (lf 1253401)) (node (lf 1007659) (lf 9297978751853001097240) (lf 1007659) (lf 1007659)) (node (lf 135804116066455) (lf 100067638165556) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041811574325428) (lf 1130533259848810532) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1597579) (lf 1157564759124213952) (lf 1153059509825962102) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1135014320159031342) (lf 7231952430489609371686) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 7822338307344378200092) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490641) (lf 123158187999296) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1006739467) (lf 3359031) (lf 9445615746041636225032) (lf 1006739467)) (node (lf 131403384938639) (lf 1135019264605519939) (lf 9445624786226239815748) (lf 131403384938639)) (node (lf 1679437) (lf 112157702848552) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 17046683726) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840614172431630340) (lf 3473761) (lf 8781713105571002810380) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 702645109988229144) (lf 9445840982098098176110) (lf 100617327796375)) (node (lf 15034097864) (lf 123156845821996) (lf 15034097864) (lf 15034097864)) (node (lf 140203773485231) (lf 1130485979371716622) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825410057) (lf 963853888912908312) (lf 8560036930209727168534) (lf 3825410057)) (node (lf 8389140541) (lf 112160387203096) (lf 8389140541) (lf 8389140541)) (node (lf 53332287234073) (lf 1008905279020580916) (lf 53332287234073) (lf 53332287234073)) (node (lf 1144050111280365782) (lf 1130512370469748792) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 7305577260705321746440) (lf 11074084997)) (node (lf 57727112241161) (lf 900819985864613942) (lf 9002902911963730853926) (lf 57727112241161)) (node (lf 1035945575462789314) (lf 123155772080156) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990885) (lf 1144024264971239496) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017453136196747268) (lf 3178821) (lf 1152996279988191240) (lf 81000834017453136196747268)) (node (lf 31339638464533) (lf 139651063988302) (lf 8560226107782356140102) (lf 31339638464533)) (node (lf 130305886871693) (lf 917544) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282128667113555558440) (lf 1144031961552912470) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136348821) (lf 3260781) (lf 882783598196326414) (lf 117110136348821)) (node (lf 35737953558569) (lf 1134990677302902808) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632900) (lf 9371810776238875213870) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084186193) (lf 1130504671472320532) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1946329101) (lf 918820090991370268) (lf 6789149506826970382372) (lf 1946329101)) (node (lf 16980091037) (lf 117657945423896) (lf 16980091037) (lf 16980091037)) (node (lf 1827027) (lf 139650057355316) (lf 1827027) (lf 1827027)) (node (lf 114852675792889672658419804) (lf 1130533261996294212) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4764852231) (lf 3277079) (lf 738665111585325064) (lf 4764852231)) (node (lf 11068316684945203691532) (lf 105560633008192) (lf 7305793459875714990136) (lf 11068316684945203691532)) (node (lf 48933703852101) (lf 1135001672419213352) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258181) (lf 1144026463994495052) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222795) (lf 3490125) (lf 9076464693983683182604) (lf 11745222795)) (node (lf 134702591025317) (lf 1144031961552699459) (lf 9076897071433748742214) (lf 134702591025317)) (node (lf 44535523106831) (lf 7084369473998944649260) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023324234301610) (lf 1130481580922486792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256777044238889312262) (lf 3342711) (lf 7305649324896429572116) (lf 10256777044238889312262)) (node (lf 864792845495992472) (lf 783709903281045528) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426915254343) (lf 116559910174766) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329169461) (lf 1130512368188047382) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 237593) (lf 109962102112296) (lf 8707691955289546227748) (lf 237593)) (node (lf 17114325167) (lf 10469310492) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 1008906378532208694) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634747998) (lf 1130533262801600592) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023611969) (lf 1130534364192292972) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 11544059948) (lf 1044925280483475492) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 819740899323330588) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114603743) (lf 1008911876090347584) (lf 17114603743) (lf 17114603743))) (node (node (lf 4899282953) (lf 3359023) (lf 8560117987306438590472) (lf 4899282953)) (node (lf 11142328850567594852366) (lf 1144024269602144328) (lf 9076861034940148318264) (lf 11142328850567594852366)) (node (lf 1044949476249747652) (lf 918844280247222312) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449944167) (lf 1008923970718318670) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161436819) (lf 3277145) (lf 9076689873965052117004) (lf 14161436819)) (node (lf 93696104703966975552176150) (lf 16912449603) (lf 1108016358136594520) (lf 93696104703966975552176150)) (node (lf 5436448841) (lf 112161729380396) (lf 5436448841) (lf 5436448841)) (node (lf 1067481769849749676) (lf 1130494775330652172) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 48929945346069) (lf 107212584583192) (lf 1098959680724205588) (lf 48929945346069)) (node (lf 1548459) (lf 7896071238244798824472) (lf 1548459) (lf 1548459)) (node (lf 1108003719927611542) (lf 105565196386356) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 65428660084791) (lf 1130504672680280102) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 872488965) (lf 3187075) (lf 8559919828922833928200) (lf 872488965)) (node (lf 100617059360903) (lf 98961281540148) (lf 8560118003799113007142) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 9298077833243826683932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140752589668572) (lf 1135012667536048192) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 11476787339) (lf 3211577) (lf 8707754990291166740488) (lf 11476787339)) (node (lf 12886327468) (lf 116553870327875) (lf 8781587035567761784900) (lf 12886327468)) (node (lf 59928820162573) (lf 117653516173352) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 123159530176596) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235091) (lf 3162467) (lf 9076870017950147264524) (lf 117108257235091)) (node (lf 135802505322663) (lf 85772107743256) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309199059) (lf 138550008840236) (lf 16309199059) (lf 16309199059)) (node (lf 131407344877742) (lf 1130512367651176462) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84122774184073) (lf 10939990040) (lf 891795195497594902) (lf 84122774184073)) (node (lf 4094009373) (lf 963853888912998424) (lf 4094009373) (lf 4094009373)) (node (lf 12691792317210438467608) (lf 954862084565925940) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1144050110474928310) (lf 1130533261190987832) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 13221601413) (lf 3293449) (lf 9002677715489687502856) (lf 13221601413)) (node (lf 57728185999369) (lf 1008913531129298998) (lf 1044926379995103270) (lf 57728185999369)) (node (lf 1035945575395639430) (lf 1134992876326748188) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 9298113886230101524552) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093893) (lf 3293509) (lf 9076842994153359736840) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 14227767363) (lf 1044943972181147718) (lf 93089501971846011145191444)) (node (lf 121510062301325) (lf 17046683688) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638249700) (lf 1135030259722092640) (lf 15638249700) (lf 15638249700))) (node (node (lf 7822230220957885309074) (lf 3375473) (lf 9076689875064563744782) (lf 7822230220957885309074)) (node (lf 35737953542169) (lf 6715389545532692463640) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704470319301) (lf 918829986730311726) (lf 134704470319301) (lf 134704470319301)) (node (lf 13577380161132188991568) (lf 1130517865612050452) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 103364630315148) (lf 963856087936163868) (lf 747687704002871332) (lf 103364630315148)) (node (lf 8523358271) (lf 9371954879332323426328) (lf 8523358271) (lf 8523358271)) (node (lf 2056403) (lf 105565330604086) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 1153059506470518852) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 9076536749378697986056) (lf 9597689991)) (node (lf 11611234469) (lf 1135012667535679552) (lf 891813887195267128) (lf 11611234469)) (node (lf 48933166948361) (lf 900818886352863272) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 116561923440716) (lf 7315693605) (lf 7315693605))) (node (node (lf 122893) (lf 3457359) (lf 7674584201973245181964) (lf 122893)) (node (lf 134702859460757) (lf 15033172035) (lf 1107999865461997648) (lf 134702859460757)) (node (lf 100949364644900102929465414) (lf 100067101294636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930661) (lf 1130494775062216712) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10268893319) (lf 3375485) (lf 747678907909849108) (lf 10268893319)) (node (lf 105565532897432) (lf 9371729699350954491928) (lf 105565532897432) (lf 105565532897432)) (node (lf 65426780905495) (lf 117659421818926) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 1130533258909286422) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 532505) (lf 10939383848) (lf 7305793448880598712356) (lf 532505)) (node (lf 11806492703664705601592) (lf 7527046286976412385308) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16980386013) (lf 117659958689846) (lf 16980386013) (lf 16980386013)) (node (lf 141304358953199) (lf 1130537660848177232) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1335429) (lf 70926084087873) (lf 1108015258960576620) (lf 1335429)) (node (lf 125906229436549) (lf 1144008874291871788) (lf 8781695104366632828964) (lf 125906229436549)) (node (lf 97926090784102505085681668) (lf 7527136358968959959068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2089183) (lf 1144019866924728384) (lf 2089183) (lf 2089183))) (node (node (lf 110511187370117) (lf 3506479) (lf 9076626821371245559816) (lf 110511187370117)) (node (lf 16040452267) (lf 963882476215304259) (lf 9445831945212029468728) (lf 16040452267)) (node (lf 1044949476249747592) (lf 1008916274136809512) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986864231) (lf 123152819290190) (lf 7986864231) (lf 7986864231))) (node (node (lf 29139004497941) (lf 3391835) (lf 9076734909961325903884) (lf 29139004497941)) (node (lf 101717107957911) (lf 17047249022) (lf 9003074085033454960744) (lf 101717107957911)) (node (lf 6510223433) (lf 8265096202707324796972) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 1130517865075179532) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346057) (lf 819738699561877528) (lf 9076870022348193775636) (lf 48929945346057)) (node (lf 2056383) (lf 9298023787849274884120) (lf 2056383) (lf 2056383)) (node (lf 48934106603593) (lf 109963242962996) (lf 48934106603593) (lf 48934106603593)) (node (lf 13798732086116386390070) (lf 137999850078246) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 6124958618387998687240) (lf 1409392645)) (node (lf 1035923583015338118) (lf 963869282075697204) (lf 9076626837863919976486) (lf 1035923583015338118)) (node (lf 47834058006599) (lf 10469621788) (lf 47834058006599) (lf 47834058006599)) (node (lf 843877) (lf 9372081002112122585152) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3391803) (lf 8707800026287440527368) (lf 1155085)) (node (lf 3691421747) (lf 123158389325902) (lf 1153029265337024580) (lf 3691421747)) (node (lf 100344237589254090412032012) (lf 116555749425192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 1135023662652325972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657349) (lf 3178857) (lf 6125057700878335901710) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 819738698689347608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 98967723868206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946281) (lf 1130533258372415502) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 828746454143238280) (lf 1143997876692082712) (lf 9076734915458884042774) (lf 828746454143238280)) (node (lf 12953559213) (lf 1134990677303214104) (lf 12953559213) (lf 12953559213)) (node (lf 778323) (lf 117659824472116) (lf 778323) (lf 778323)) (node (lf 1040507) (lf 1153059505665212472) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7231862348606289805445) (lf 3408145) (lf 675614716802023432) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 918839888039215168) (lf 8781695105466144456742) (lf 11611234443)) (node (lf 57729259987013) (lf 810742494416699432) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 13422690376) (lf 1925315) (lf 1925315))) (node (node (lf 918820095354028164) (lf 3227975) (lf 9445795890026731372552) (lf 918820095354028164)) (node (lf 101716973740197) (lf 1008923970718318659) (lf 1107994367903858758) (lf 101716973740197)) (node (lf 130305886822541) (lf 8264925065921484406828) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638233288) (lf 9372081019704308629600) (lf 15638233288) (lf 15638233288))) (node (node (lf 1237015) (lf 3178869) (lf 1044913185855569934) (lf 1237015)) (node (lf 11511056563710617616408) (lf 7822194189957278826520) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 134704470204565) (lf 9298077843139431333934) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 1130534358286712852) (lf 16443662547) (lf 16443662547))) (node (node (lf 990895282651824268) (lf 13087506460) (lf 9002758795676143108132) (lf 990895282651824268)) (node (lf 12953575607) (lf 138548666662936) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 109963377180726) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131196) (lf 1130533262130511942) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 7674593206973476683784) (lf 10134610055)) (node (lf 12684992677) (lf 1144021520621748288) (lf 9002902921859335503928) (lf 12684992677)) (node (lf 57729796874249) (lf 900819985864507432) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 117661435084876) (lf 15906709733) (lf 15906709733))) (node (node (lf 663567) (lf 3375445) (lf 8707610877302113878028) (lf 663567)) (node (lf 9002857885867424759956) (lf 1135030264486920288) (lf 9076861048134287851600) (lf 9002857885867424759956)) (node (lf 100949364644900102929432590) (lf 7896071249239915102252) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 1130517864806744072) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118207768879239) (lf 3473789) (lf 8560117993903508357140) (lf 118207768879239)) (node (lf 499739) (lf 810731501045317656) (lf 499739) (lf 499739)) (node (lf 103367511405016791359471638) (lf 9298167915131978907694) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664461493) (lf 1153059503383511062) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 303139) (lf 7516741672) (lf 7674737337554715590692) (lf 303139)) (node (lf 17248559293) (lf 774704905331245084) (lf 17248559293) (lf 17248559293)) (node (lf 14832803997) (lf 12214730806) (lf 14832803997) (lf 14832803997)) (node (lf 140204310388927) (lf 138004279394392) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1335431) (lf 141304224555201) (lf 1130538762373087342) (lf 1335431)) (node (lf 1026919682161262724) (lf 954858784151855150) (lf 9076861023945032040484) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 864776897878818844) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510288977) (lf 117660629778496) (lf 6510288977) (lf 6510288977))) (node (node (lf 900803497552822404) (lf 3424565) (lf 882780299661443080) (lf 900803497552822404)) (node (lf 12819226767) (lf 112163273179212) (lf 8560181070686570725444) (lf 12819226767)) (node (lf 15772262603) (lf 1144024264971190312) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 917582) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801122309) (lf 3539291) (lf 1098955282677694476) (lf 46732801122309)) (node (lf 135802505339063) (lf 6420169582758764707864) (lf 9445804952201567518828) (lf 135802505339063)) (node (lf 123709085556937) (lf 963864885774172204) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856700463) (lf 1130534357749841932) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5972893717) (lf 918841536568459288) (lf 7305649325995941199894) (lf 5972893717)) (node (lf 1126004373065187498) (lf 918817892102406168) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 48934106505241) (lf 112162266251316) (lf 48934106505241) (lf 48934106505241)) (node (lf 140204310421719) (lf 1130537658029604902) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 9076437670186895654920) (lf 4630683653)) (node (lf 22542605918217) (lf 12080144436) (lf 7674737338654227218470) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 116558702215196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942147) (lf 963880277192065096) (lf 942147) (lf 942147))) (node (node (lf 3020136461) (lf 3408193) (lf 1044909887320686600) (lf 3020136461)) (node (lf 12282388627) (lf 1597518) (lf 9076861041537218084932) (lf 12282388627)) (node (lf 114912724082885) (lf 123152819290152) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 9372081013107238862932) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108257235077) (lf 3309929) (lf 8560036925811680657422) (lf 117108257235077)) (node (lf 1515577) (lf 954846689523728408) (lf 1515577) (lf 1515577)) (node (lf 48933972254741) (lf 7822284274044454305838) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913489) (lf 1153059502846640142) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101165338640520) (lf 864776894858919964) (lf 8707908120375079010326) (lf 101165338640520)) (node (lf 12685058205) (lf 116558433779736) (lf 12685058205) (lf 12685058205)) (node (lf 1827037) (lf 9371954894725486215220) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 936856482887630916) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 6125057697579801018376) (lf 2617319431)) (node (lf 15771984011) (lf 107215269249088) (lf 9445795906519405789222) (lf 15771984011)) (node (lf 44535120453641) (lf 963864884028997672) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 954875276826361932) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828892453707908) (lf 3375437) (lf 6789068428839538032652) (lf 918828892453707908)) (node (lf 134702322573461) (lf 14362001475) (lf 9003056051943247773766) (lf 134702322573461)) (node (lf 8707854109071898132620) (lf 810742498443296812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 139654889193596) (lf 15906726059) (lf 15906726059))) (node (node (lf 10256632912558071889926) (lf 3162487) (lf 9076861011850404134926) (lf 10256632912558071889926)) (node (lf 106115288719541) (lf 9297933715856727310360) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098995421161226388) (lf 11677581358) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16309182643) (lf 1130493676490096662) (lf 16309182643) (lf 16309182643))) (node (node (lf 14899396750) (lf 1144000075715338268) (lf 7305739405685070168100) (lf 14899396750)) (node (lf 12819292335) (lf 85767141785628) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 112162400469046) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 1153059506604736582) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355901063) (lf 3260711) (lf 8781397851398063046664) (lf 13355901063)) (node (lf 15906218125) (lf 963880277192015939) (lf 9076734934150581715000) (lf 15906218125)) (node (lf 110514274869385) (lf 100063074762792) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 9298167931624653324364) (lf 16443613413) (lf 16443613413))) (node (node (lf 663561) (lf 3539285) (lf 8560117989505461846028) (lf 663561)) (node (lf 1499191) (lf 1335408) (lf 9076897076931306881104) (lf 1499191)) (node (lf 62127843434573) (lf 9298023798844391161900) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127639757) (lf 1130534357481406472) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12282159239) (lf 3383707) (lf 882786896731209748) (lf 12282159239)) (node (lf 516123) (lf 9371756720948718764056) (lf 516123) (lf 516123)) (node (lf 118211661586583) (lf 138550143057966) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980596) (lf 1130512369127571492) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1351843) (lf 139648916504616) (lf 9002902910864219226148) (lf 1351843)) (node (lf 581699) (lf 8264925057125391384604) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 918839882334961728) (lf 1826911) (lf 1826911)) (node (lf 9445881521099197104318) (lf 138005084799064) (lf 9445881521099197104318) (lf 9445881521099197104318)))))))
set_option maxRecDepth 524288 in
private def p37827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x256e4a5895aa8db0ae41cf546b84021abc32f54698e6621223f9c7f30e6121c6438946792da212aa32c733126d518e469896b109151867d982c71eb1517e2a3945d92ea23ee4b488faa6871ed49a1545b809210c2a2cc65f0f7a1d6c2e954578d461b3aa2ac3cd07dd514e1fe8418a8a325ac469544f860631daa26c1f70419512e038809a8f8f1ed43e347c98f6a0eb43e454438f7a510aa24c3fd0cce11a420c54478e5e09541cf544584e60e7aa21c7570ba551061638669007a083aa1fc66708da1b1aa1ec35910f625ac456543b820e0532a1cc1e107d20f9439840df8c2e0fa43ff40db81b6004c06f535b87c24d6a3b7c7750ede197aa1ac3b10dee1f323edc7bb07ba183c40e87fd0d560eec2f787db0db6055225ec60f286912e625c85b5097950de2f286f1268550d63dd881d28670f743ff54319d9a201476a4c1d983a38ac71288051c51307660e8ed110123b3a60ec80d10263b5a5c8cc1d165607a45c84c1d83ce07bc60e542f8bf21f6a0aac7b90fb21f6c3aa867f0cbd053e0a7801502a950b60ff80470d0e0b9c10f40a381460044050542b80e20282a14c053085920ce00788331061509e37084a4a84701fca115425a67a248aa11c4070b0e5086358844ea83f19a4106486384020c8411c4837906e218aa0ec4810da9506e2a785530ba550663548238a82f08043548236a82b14e421854138d1e1cf436454118f3618e4363540f8cf21b3aa06c755064a1eb2a05c2c1073d502615c8334a80f014c2ab8150915f4f8445754058fc21cf476d53f392d624da000c00900024fcc1ac540384c60abaa00d331185a030c5fc53ff820e0612400c7bb10014ff64a588b0a7f710140ff805500554fe62648524a7ef14b42e953f585ba0bb41cf53f3824e4fb445753f18d02134c21953efa7d21b1a452c009000222929f6c96d10bd25264b5894892bb20dc4ae53eb9e72174a9f4d3e112714f9e3448055085d4f9649088ce914b049c45285aca7c724349f0c96d10e14f7e3aa87aca7bb18642d753db89024f6635393cc973714fc5cd487982120e7a41dc83b10f14f5e14c8293073d4f5649e93d39296243a9e8c2cb1b614f3e2038448a79b101c225535184024d429e3c407278d4d4611c86a90d6a1252477d35111dd4f2e36d872aa7931eec11d86af0d6620029e3c6b508954f163598238a787147c31653c18be24cca9dfc3c3265d23a6474897f12454ef60a2813300554eee097813f00554ee632a877ea65f17dc99753b78be6156a9dac407089d4ece20386b5089d214e4b08852a76317dc09d8562a75f25fc47453ad919a21864a58860928b25844a253978eaa1df2452d39710bd211642288a4a7571ee43ed53a992da23229d3c6b504714e964a28961119524064bf890090832104477488792e6221a9d1d33f124924264958908907f20fc48253a18bf64e7e1dc81d4a73b233c4908876a73716b49ccc8c9272f25b448653358bf64cd299bc641266e231a9c9c5fd27251fee3dd87fa8017002c000866708321b1c9cac8c912da24e29c9c3c703a94e4636d870c92fb25f43a5538f913e25a44ba538d8d561caa9c5c6a50d994e263bf86d78c861ea236ac6d50c861b5a9c3c64f0caa1caa9c2c6430c8a1caa435c86b12f14e0e38d937d27031d344bec97d12fe253a4a9c84112a54da61d79368a6ff4cf44b7537d8f6e182c38d87e6a6f70e641545379819e07529bbc203040a0e7a9bac10b00554dce25085d2a6e31ee41e287090fb94d7e3da935ea6c306e416c81be90b70f2c9b048439086216a9b7c0e903c522764b9889ca6db102420585d2842714ac2ba40d181a2084c1425341a6821d3a9b5c6f304d54da62f486f30f9925c615c884784aa0ef41cf483da67e22fa2d9c7b507621bcc3a5894f12a2211c41e88e912e21f342d99338a6cf0efc9b2c13903a54d8e0ea81d1077e05429b0c2b706194d7e2f487caa6bb05040e0535b82e207829acc68508614d5e437873392d621ea398c7310c9a1cca9aac989125f0fbc461c845118522664228898905f20bc4978640a6a72a143f5535192aa26129a6c175037d4cee1478a85930a22564aa8894874b147c31385ed09f6200c7228e57074a2a141e483e91cba1edc38d860b0fd625f442388bd26760f6c6fe533b87920e2c0f481ef07de30945ce81d307c204e46eb83411b2d2a1672293471cae2a2454285ed100607840f180772676206440e8e5b1bfa07a40f78c25173a4cd40b881691a0e375c37983cb269a3534073802b269f033c09b81d0a69b1c7c129874b26930a3c4a7888f92fe223a99dc077074a395c5448a850bda200c72e9349103e396c99d8b9d03ce30941dc81d503a6032c067934b820e00aa99dce450c161c6c3db807702e2375c1e987eb130a4cec42086f3112a341c9a582ab01d54d2e0738d4d0522089464d534995122a146fe882303d207bc6128b9d078e05a40ea80cb019e00aa9a3c0e103c54d16296855ca6871d2c3e6934192a24cfe4b98970a67b25fc4be533b92fa2614423884112de23bc3e693398b6a13d299bc96b125d0e962f693391a0e4cd461283b3074a4cda99cc3b107464cde72d881f1bf94cd6069933387860752435c84310d54cc605f80c11a1d4cbe09d81d2a65b195432681e102e605c43d65329a6524cae74084fd1d3d4ca628385111cc9) (ReplayFast.packedGroup 6 0x6a4049803523e219ec367555d909e557449082ff2afd5536aa688d2ab671a947c082012b6647dc90082370472565c1918329066247c48f091a107fa00d40d6805d0126212c4b688c90f5e516c20d92090a7219e43aa877d07824f5aad9c2010d4a018411b823905fe0c8c19891e123420654ad98093000648042b4816510ce252c46c9438ab67018442888bb2acf2374a1cd4392ace481c34c9476ab6318842d755af852a09cc0578260ab5b06c41b655ab8986174aad4c0612ab5569e194832f073d56962b2844eab4722ec4b3493192da24c432055a18e3e3b6aacfc92112c9567633b959b8d4a1b3aaccc201047125764ae88ce92bf25ac4af55978d4e565623e94f6ab2706a490055918f863b7aac7c55705d21e0aac6c6470d9d562e310920cab131a9cabd558783f2017ca3ec69f28f956161918238ab070ff401a841aab031b6c397557f9102558a9ffc1b127fd55f6354957b8cee1b3aabcc7550fa21df2abbc84b12da2324abb93d908fa47c41fe803508361064a2d853f2aea14e4259920922d2482c87782e9060e012c8d081b1297955d61fe9574aaef017c0fc884b109e25b449088c9110208ac31e869f24164f6423e91f12aeb00d420d945b0a7e1ebc90482e922d155be17f83012ade55ce2c391a0aae31fbc398556f8d4e101c22687ad08fa1d548f8956b241155b68f8847d0895519ea3388c88f3b05e45ce47998f3a18ec3cc556b806a516a3d7c0350836516c29c92090cf21ebaab4c1f90d3e0c1c1155567a8720a6c90384ed2271559635486ceaac707e4350822aaac31aa4431555d8d4a1a840fc83ff10962144427896d1176248449888dd110210fc1148565050e5572aafc8db2a8a08a2aaec7ad0caa1d4439786410db2481aaadc3ff0d3a159c21f5439853a505a91fd23f2872419403a91f708c24802aaac2c506b150e60798465227201ec8fb523fa40a0164a1c906500ea01c4039806f23ee46848e6923f22720ffcaad824523c2550c9008569087e236c4908881127e1b043a1955507f24832aadd4e312d6556649b86c6a873481402c80f3227201e403d8077239a48fc8fb82472ab225ac49b86c50e6e1d0c903920d05421fcca1c555987fe07e48d0887b11a6540ca8f843f05fe482c2b287ab2aaf0fa430b81e0aaab07e41588287045a0bfc1b754e383f2538aaa9c93f0d8d5546a1e9506aa9f1a54180950728ca54e2aa6c96b1092024aaa5c27d2a9309c41cf55478f561eb435584bcaa8b24844405543830e06d490091690ad20414a8d55418b921362a9fc27f01b2129c26b91f1006a1062a9dc0110036198ca9d553daa721b1ca9dd2050cce09fc8f884d701b154e633186c6aa6f4194a9ac0772a6703cc89c55318d561ec432a8734aa5f514449b552d864a482aa95c03122d2041c01a91f1080a54740168f8101e644e4054802b040a080ca9481d9073d54a613e81cb29b5516e1fe86710a7a106a2c8c40708fe516a2c7c58f0b8e1642a93c081278d54963aa86850cbd548e29f841aaa33545ca8c8164a6b310149ac552180ba05940018092aa3f0c1ca83551d806600bc877551b87fe10fc0b09519a9fe2362a8bc69d0ade10faa8ad4e500c2544e49f95118126543e490884e86771ac403a844c86730ce41c9833aaa1b010ca5c550b80c60582369c6790da551060fb9440aa131df415e8780aa0f07e4a81550583f2090c11494690125540e34a80690455111e2038446831b07e4082818d060208ac0b2950190fe53fe4a5886685fb01ec22542f985fa0e3417c54fd8bd653ee306862ca74f02049d354f982e618542c654f78cf61b32a7ac0430132006c06c54f3869a53ba3cbc6910cca1d4c360893712d6257c3cb54f183fe013410c54ef96fa0d4c6c753638ece30fa3c3c5eb0c591e063c386470f011c5601180cb26c51c4638a86450e2153b628f85ed09c553ae3da85e5018650d437b826b29d325dc445c9551115539e316860f104618caa72c6930d8d538e43d88d30452038ca3c54e18d1208822a8c5510ba5537e38d94dd8a1616caa6dc0a901a953663aa877ea9af1d54a6ac6850efd534e1c594d18c22078aa67c3e107ca08eaa66c4050d12088409881470056032c21954cb87be0cca9bad375073d454e2859152a9931a0426b8714a98f49e493e873724f55316470897311d5454e071871f22a5530e285851b0a2a39829a9c28f0f6e4d4aa60c8bb128148fe3498695247d08360fb803904ca0832a5fc755294952f60838150a97702a407554b981520362a5bc7bb0f722092a5ad377073e1d7416154b38b960e7a3d7c7550f051eae3d5864f0f5d5276099949ca96303ac12b80a9050952be0fa81f1172952b620285eb0bda10ca31ac635295707c40f78e268c6b2e540fa8bca8c6718d42df8632a9530c34a53c983115325a445454a58d561fbc3d454a3880a1a1421985f70aae074aa50c1f1293f07ac597549d8bee074aa4dc4050d124fec0998432a9331ea43d383310b15525e192858aa92b5244a49c1e703de3082a48cb2f03d22e52a47c6110c592e465c8948d83ea522e0f58c20a913311c0f38bcaa90f02a406b54858a5e1d82a41c8d512b325b44ac548185b2052aa3fc20304ae00aaa3ec303045551ee00f865ea8f31a84a3bc3ff087951d607f9116a8e70294075547187fe01b421f546f90ea)) (q (ReplayFast.packedGroup 6 0x54dc038807300de46848e686a12a8648042b4843f11b2252c433819302ce0bfc1b795d987e20772ae0c1a30a8216b2a9bd203010a54dc83291a103224f448d091f7239a1a840fc95bd07fe0164ae055d38eaa1e9aae0d2010ad210fc46d88d3124225ac440890b2b82482c18395b1045a483414395c587f20ac29e8d3d120c956f68fb95bd00e6473435091e100e2468418083ff00b248040cc85692b8956f68f091f700b2419490095bd239a0284a9a91a0ab970fac162835c814315a405055bd8d5256f2ae3c72f0caa1eb2acec69909da51daa8cd53320c902861ff80a0a83315bc18295188143090c05054178f86396a9e8c0792a650286350959d0602558a042d203010a4194ae880a08fef4eb4adb40bb808a026a050c08520ca480c8fb83ff27a2505c05080992402122c00a802d008a010c8f8916921de14fc05d95610fee473403686a1087e235446d896d124223244b295cb082e106c90484a7096618e433092050d9e515c32686a5240e1c2c90587d1241a1f843ca40bb810a419490193d1282e026402291690142122c8f892012342063c05d5417a406021483293d1030e06cca0c809d0916505aa0cc08520ca480c9e881b3030e0124a0bc0bb23e14f468fb91e1282e50648d080a10132122c022920123e245a40d293d0a83301ac05080992832122c022920123e245a40cc85692b8d505e8fb86d50916505c0d78187240247c48b493d1aba64734350806d0a7e57642b393d10d4a482aaecc3ff087e575e469896b121616b29e8d40f240247c48b4853f23c2482417c855f27a1575665c959317cd574e1ff82010d5208e417f833124161a742b395c8a82f47848fb91a1283248042b4806b030e0ffca0b91cd0d425716ae2843ea82f47848d0941923ee48042b4806b282d506617f83012831574620386a7090a112aae7c201274d568e3cd95a3110557360d7809eab9700b4024945b23e150668e682012831158e02280988abf157c2e08562ab9314fc01f85ad121a24444b689211192259420d86390f3551f6036947cab8f041429f81650b5a570e43488bb122556ee04c80452a5b067c8b447f78aca159ca96818481774804042906523ee0ffc8d0806b0ad21fdc0fc86a1087e23544b688c91062217cadd8099005a0114021916921de041429f800f024602ec20b55bb80d6550a3fbd1f7240246842b4806b2406021483283ff239a1fdc10086a9047206d417f832322d2482c0829518ab6f00ec082853f038e048a3fbd1f7240246842b49203239a080435482390646163c5e347f58fee1fd40f1559f880a10c2aced545087d564e2fb81d0ab1b191439755758cf2566aa0bd5c5282d55ce021809ca9ef122ca7b5439807e14fc082841b02ca231c9b0c96b10c90216901808526c21a9ca1c556f860208aaab6c4d7086518f6202804f0c794dd646d959f0f354d86ac991f700c202140418f8126c255bc8e6824323c203cc07c913921de02a4900956d2416556c2b395c72872234c8d086510ca625ac48595b1241a0fe436a82b105664dd4248556d8cc2566aab3c295073d50e633086cea6c347dc03080850cc24d84ab291cd2a564684ae3959b24150b8e17182d9073d505ea1c9416a6c30184042863701264d8442891cd1176559ca0b547daab6551499b536180c2024c424896b29c644e4adb80a92ad94cde0fc947c929b44e407690ee8e470c0c1809573241515f6464853f12da24342d84085810a55b2043c6d90df902162be80872ade47340fc95c30d4e565c8f8808524161a7c0799139015203ac900920b0542481c36783fd0cf219dc90492050ea6516c18cc6d9266d02162be95c32b2e47c4ab791cd0486478404280832b3a48149009575119e2484440894d2a661a9c7c0936107ea0fe41f8920d29760a1c1508295240e0e7c34d86d90e720c643ae87230fbe1ea29b0c6a703f252ec143829f0542481c34d958d045a0bfc1b4836f0f5a56ec2c39360ab8715f4ab791cd04864784045808501063e048fb80f3227202a4ae1920b2b8e4684900955b0ace234c4b5890b2b6248341fc86d52b7a0acc15884910ca2194c9bac27d04e20a7c0279374ab8f0ffc183856f2a2e571646c894b10ce059aae1c0832b831a94ade55bf8eba0e7aadec6cf0daa19ec24855bb9f0256e6aa582b2ab2b15943d55589820a0592abbd55d046d15f62be805f00b656e48e6556d81f243ba2bed59523ee55b42be920b2ade473434f81f9240206a4049884f12422204115830323c255dcac49204aadb1a9c20380352ad956e689c95b58536505aacac0610afa482cab791cd2b2a4684a95857d24160184ab791cd2b2a46840fc869d1f0203cc07c913921de02a4adb8093030e069c0cd91e122d2012ca9481072b7256d446d55b987fe10fc2b281d901d6061414a8317073d56de0fc884f2b6b248444082292b670a1c075559587fe0c1ca8b95632a8b551446d556fa82e557614d95328afb1a94abd857c8f5f008c00a80d48c7b135c217457da40a56cc8e6805f2aba47dc900857d0c7a47840d49577012515f620386a51f0200b401a951d23e219ec23e844d085e15f42c184d5098a174a31ed20100be06b4049884b109e25b449088c9110222ccab781ad00be07e4352822b06b218f416287af2b2a47c2abfc57d0ba55576ad991cd00be481435292012aba) (q (ReplayFast.packedGroup 6 0x8ee003906523c2113c2aa805900be017402d91cd234244e410086b50536060c11d4555a3c2113c203920120ca06b404280070aaa21a42bf85870b0a482c348951323e227e449f8921109e54aa4fcc053010a3e0436395390cc2199490292090aae10cc9f895aa90d34784227800710d2111464d4869800e021490091e1089e41948d08869241627e43588555080e06b454094070d1e1a5490391cd053a08ec3d28730a80f0214a8995fb23e12a060429065240246840d68937127e25ac490887b109e55bc04995ff239915568f0844f2402419404280070aca45a4afa8851109e22ec49088810aaa161c90593372822473417f95ce8aab001c2b2920120ca47840d691692bea21244b58865234204140b0444fa40241940d68085000e159435c91f7092e0ffc3498061087e544c46d88d323e224844b5893f10921b1ca9c80930cc2481431e951c800f480483280850aaa001c540920b0d22113c0d88107282601fcaf693ff239a0bfc0fc805f0456220c45d8941280d504e0428a812416480435c91f7092e32562b38e52889f2a0490580070aaa48048329169192a47dcaf691cd00be001c83292011502482c8b48c9523ee01fc20381a3010a1a44afa951310a247c445d89410d8e54e43308665240a482422784490c9e19343569207282648343e8870b083e1df2a64c08504fe135ca64870f0fa21b6ca60d20d2826481a64ac0612ab6518cafa4a81800e15548328325150245a4a9a93fe950315540038325240241940428a8123ee1ac403f93df10c648248e686650d2a017c36394c12be92a060d18031010a0184a8a95f50cca57f49048a812399001e9009065010a468402e8c95239a001c905856b060e5482003d1a12be6419490081970aaa017464a91cd2be2024ca8e802d000e57d48b480850d2a544c8f886b12a7a24e44b688c9247e02148d095f30d6232548e6869520ca480402e81972a2647c4202844eaa7b1014042953d004a57eaaf9d201010a1ae48fb84970ad2394aaf8c0850d2a214442788bb1242250444086c72a3e199490595f1241132569008555010a1ae4afb91f7092e15a464a55f1810a2a048e6869510a2213c45d892111ba2204a8382ff27be1ac48fb952587fe57c2540c6b306464f7a2aad20120ca02148f081ad1502101cb06807f2a4a473434a805f0aaa582c90586b12be5582e832805f010a1a5490081ad266e0c0c441887b117625ac4a08849115a54e4049835b2c164812af9c0852402544c8f8960f127e248442795f2ac1f27e4afd5513806a544ca1f4555a0ca54948e6805f010a1a545408407240247840d691692bea214442788bb12422504440943f266e47c490586b10aaa07044c640019f0214e400082cb28364822a64c27f29915836900906523c206b404291a100ba54948e683012ade553c43d920512d62124456809306b6582ea8e83eb04fe0aca434c56b10d157fea8e906501e644e4aaac29b2975549654088b381024eca2aac84f124222cc42888bb1282021436395390cc2199490292090eaa549436d9207282648343e887ad2aaa1dfa2a8c5550aa157ee02980850d8e54e43308665240a48243aa85572a4a10cc37f877c9503480483291e1035a021435c91f7092e0184aff91a11502482c9e291cd2bfa54ae04995352a55505614395fa950301840428693035a556c2b388db11a62a04490896b127e212448586c7287e024c2d6866123e200b4a0a53c580fa0cc61008331278957fe83291f7240206b42b495feac13573c8e64869860a0654a0888bb10d150463489410ac0f1514b02c3fd0835580e33286c6ac0307e4115556f83f21a54ab755afa40a1b7e36f95aeabff021434983ff20ca018421f88d312d6212404980032a3555b6027956caabf07e4ace82892abd57f60fc80850d260ffc428884f1176248446e8941110210f411482872a721b2490295fb8e3e481ca9fc6ab2b0154ee3f787a6a47f4194042801b2a7654fc91f556d880a021434994e52a721984ab69204aaab0bfcaaa55f98cfe55e2a90c69503f208ac44188bb282325044b39410a74f021423c8201274e57b417f95f9234222ec0cb886990a221a4a9055f992ce250404282ff0646482c3489410aa6f0174afa95372b79501ea1f86c723e2199490482e9280d57b610095ecabef08049d38323241615ac65e55f58062068c04955f3aa56024aaf8c569087d57be02f95ef04024732482c90512d22462af7c05f00ba47348d095ed86424e9aaf5c0ad0ba557a603d93b4abcf1994a72558f8eaa1a14ac755858d665612af2c6dd0ba5578e0cd8092abc31f0c76c54c1a9822142aeed467012556f6082818f02c902ee0da80baaaff160cabf54f7880e01fc2c3844ca40717cc2ae4085a9ee480c353808508a2101cade8075089510c62ab8430ab7b4194a7b95bd29ee021422893d9240553deaee805923ee0ffc90195e320ca01c4039806f2342473489c81f90d4253dc35186a5240e482c14484ed0ade0c1caf054f7810a480caf1906523ee53dc8f884552401578e8fb808508c648024a1c96d1285578611695450881577e33885450ed550f61218303287a4cdaaeed1f7010a1144900846308aa41948f895db8092027245ac97f116a0e22a9bc86712962132042c0852a6e01d483295bd80f654caa9bc08500b2480c8fb83ff2b7a) (ReplayFast.packedGroup 6 0xb640d791a10ad21a4c1ff843f11b2252c43381b523c2482c182816685b302148fb920108c2001c05280450d260ffc35c8f810a862e7424787950fea46842b4843f178e234c2c7896b121616b429c8099003a01bc0a895d905b20dbc15982b1063e211a3fac4d5000d1e564d789b3010a11848f0824528fa482c3ca893712d621ecab787f523411e5604284610d265394af395392bf6198490492050d56155cabc94c08ea307e41ff887b11a608ac21f82ff0aca06122a1c007239a01cc2b180a489ab01140c640a5810a47dc9008461014a1a4c00384d50366550c8d044d5810a47dc9008461014a45a434983ff0d722e7424784d5234215a421f88d311b225ac4a5890b10ce16bcade82ff06de0fe4ac544d5800e0cc6024818d80e2026208fc6ab2a750456a3286c481cb061400a8098814b45a404291f70d26478490080a5239a09140c6808523c20914900846128fa482c34983ff01ca10fc46d88d3124225ac49f890b0d8e579ca9c85ad0b5e198490492050a721884abc920c81cb02148f08245240211848b480e5010a1a4c8b4920108c2091491f91f128fa482c3428755022a1b24a9c9205023e0cc44a588b1121e16c430c8621241a1f443bf95cb105510f61f5835c866307e4042869307fe236443f843d282a08a208fc085240211843499539240a001c8b4923f23e2012420285392ada4fc487781d1038e2f9a08ac08524021184349893712d609140fc887b04520a1c11582ff127a252c4878565000e01c48b4923f23e251f49058f81022a16c4310920d0f5632e4a7181eb0fe2153c2a991392baa174c05680ea822b021490084610d260ffc49b896b048a07e443d8229050e08ac17f893d129622c449c896d106248fc8f886850aca51f490585390b2a0cc490683ed06ba538c08a811f227251cc00743318eaa1df43d588191981039690495e70596150449e894b1162243c1ae81f50b6102968fb808523c2480423091690d260ffc003820100e602948d081050ad2217c21f920b11b21acc9e840a5800e01cc10091f70a8602148f0920108c245a43498f810f2a0cc490585672ab6236c46988d7124225ac4b08965121621542d685af2b6214e42a0853f241a48248f88685080a012421980a505fe0cb4193816b0f3600ac3a880e505620ab41fb947f073d03962508405040208c414e82930536197c05a84d70dcd02960038049080a01cc10091f7047208cc35782870536481c89c84ed09aa05b401580a501c913566f2834701de07ac70690ef18660fdc26a81d28f2b001c0398201010a480423086930662482c2b3955b11b6234c490896b127e259448586c72bce54e42d795b10c72198490492050c3248343ca879b0fa21f7c17f8827047208cc32682ab0e1906368d085690319150e042920123c2150c8e6824516891fd6003807103f2021434983ff10f6234c1158229087e0bfc1438565030a008c3fa80eb22711fd6042869301c2557c90387f52a61150e042846122d21a4c1ff8007040201cc2a1920b0d664e9c8d08569087e23649e8c94b10ce56f417f8238a74f45a42a1920b000e01cc198523f807e50fc9ca844e8a87021423085672ab6234c4b5890b0b5a14fc8f88007009214ee0398098883701cc04e4419807e0ffc49c893712da25ac46488d30832106c21f843d0a8614ec303849d120b16f44828574a0cb091499b8a81a8ca1b1a4fcc29b129b026447cc01301d5217e1ff94188e2b0804a6781dc800f02148328007049e478438a80612bde47da427d5c302c91c560039065010a091c8e687150102080435a95768e2b02148328007048e4734100824f23c2217c8328191010a47dc34983ff20ca119438a8565087e23544b688c9109e4194042800723ee1a4c1ff84650e2a159421f88d91296219c12391cd2a661594100829b046621a617f8166909f02148328007048e213c8e6485fa3420c8403e823305365462427c01100f248fc4a647158e2a02148328007048e473403e8201049e4784190955d04651c568328085000e091c8e693d12342021483291f708ca001c12391cd049e478435c8431241615bc24b8e528b0f080411c8237062a4f5a2aac5fb0e2910c61009584800f4194042800708f2480211dc97311f1001e832885f239a017c042885f239a1a542188407000e4804832855522d208ec8d0857f0b0a161c8f889f9127e248442781a92a55161e04281a92a2508ee2aa916920ca480411d885f239a021434a81972a2647c42c386c72a721984332920524125324a8e8093109e2484440951f2b1e482a2c3d0652402001c0cb8565126e24fc4b5892110ca213c049800302c115568329201000e08ec218885f239a021434a8565034657d442888bb122625044b385af0d8e1b2430c86390aaa46842c3920b0f2a1f7c405920d07f220a22aad0652402001c42f91cd010a068cafa88511176159448995c12412213c49088810b5e547c90585552b15217e218823b000e159490093a720c915560cb8755010a00c4afa9537020a212c42882ff12da22eca5288c910be2504903868f089e47c42aa92050cc61cdc36245558d0a55e43e8853929ae0b14093444f87fa199ca914431800e15949009065010a1ae48fb849707fe1a4c030843f11b6234c490896b127e2124af395f5241245a4a72943f0cc247c420280530861)))) (q (q (ReplayFast.packedGroup 6 0x154a4d496b84024f224b4c3b126d5001e202800692cf010c04c496380de02624b0c4612bcd255635186d092970ffca8b493587d653ca499c109290124ae0fb941e92531ed4a1a47db8fb612f2490c5fb26f11f3e3da87ce842307dc108420b83ee082a107c1f7041d07260e181c8882b0ff420a441787fa105a20ec3fd0839216e1a0885a845b07e4116422783f2089a21fc3ff087d08a60fc8228923f0f949b747ed8f6e1fb23f4c7b70fd11f9e3db87e6918b1ed49b447cb8f6a1f2a220c3ff08811f363da87cc8fd71edc3f5486988da21a2436c8c510d922de49588b691fb24ac49448f1925623f2473c92b11e122ee49588e6907322ec41c485191762142488c9211221236e49088da91cb2554472485992aa216244fc969113d20d64b98834871325cc1c448e192e6238248ac97f1229229e4bf88a6923b252c4b148f592c223d2416c96b1059190649a8640923724cc32045bd923e16f248cc9190b79245e48d85bc922b24542de48b7923a16f241ac9170b790e2645b8388801f20d4007482d905a003a41cc839001d259632a870c92831a8403684e728ed243e356844691a7019cace48cf8be2523a464c06d2ac522e623195a885fb101c17e48b18402533a456c1ff29c119be3de9484841b19bc106488380da51e243dc409284d21963dc942e90c7092ca2047ff880a50a23fec7bb28651fe620293f08fbb01f443147618f7a1d82130c20304c11f663dd87f88faf1eec3fe47998f761ffa11bc201046d08d61008234894b1024252422183fe088210fc1ff043d086e0ff821a843b07fc10e4233840208ca216c405085910ce20284328dcf1efc37347238f721f6236fc7b90fad1136203844c858708141614537881614da10cc1ff043116463dc87dc88970ecc9af442f880a10ba215c4050855112635894f686b701f4ab0433184061b7a072c0792b69037e3dd80de817710149f340a58bf24dc2003c4cb085d000600091f7014a01b48e68007017601c4072806713f244e20afc29b01d5039600091f7014a01b48e680bb000e019c89c8071053608040b88232810b05a401540018176001c9008001030e01c4add400181ca001c05d8071278e039400380bb010a480400091e10366057c8f8846d1739057e00380bb03660cc2000c0bb01ca001c0389201010a473434a824510ca0d6c8e680e5080e001c05d807108921c8c04282452402057c05d8007035e45a4072840700e211240b6844b0c86194c2c280490b2210bc01584a100010d6e8e680e5080e001c05d807108921c8c042824508961ab490392010c861594a11920b266e5484441887b08da22ec4b591f11226259c45685910f320d6c29c87df0fc20fac2d5920d0c3220a2432c09b009201148f891690e2b11b491f415fa3e211b40af44d5836650aa072c00701ca02ec18ec071008a06360d7809881cb001c90080e5239a1ad4042847f23e2114420380bb00e245a429f8869119225b448688b081cb001c23f91f1240211440728007008a02ec0af818c81cb001c05d80e5240211fc8f8845107fa508c90580850d2a45a4ae48565063908ae34a81f9150208aa18ec451010a001c23f91f10cce1a54900916910d2233c490893f0d8248fc12291e102be0c7405d40e585fe58242288007240211fc8f8815f01ca45a400384d50175039617f80bb08a2001c900847f23e202140af80710a7e21a4464896d121a16b42b280e482bf021434a80bb000e06bc0d9916923c2091491f40bb800e02ec8d0815f00c644e403591f70d6a0a660398201053608da0afc0070176080405280730d6a08dc38a829b017746849008193000e46848e6829902be45a402280bb00d2029403a8098889f516c9cc85b082bf01a40528007240202ec03a8007089e026205dc08500d2029400380bb08fe47c4228920100ea101c0da9169020a21a4463896b10ca22e40af83072842482a0afc06902bd22e62b2816090cf1cdc36047f58b7a0e243fa891c8fef01a40fc95bd2a02540a05dd201000e02ec0da9169089e01a405280750139113e00380490086113c8f887f721dd113e0038085005a01248f8833b88da113a05dc00700d2029403a80bb060e482c35893cc817701a490080a50676001c03a80850176027c8b4804923e20ff4333846d28710a668d091cd00d2029404291e10532091418084512a0e21fc4a58867240206640b3833b880e0cec0034299a40246840528407000e02148f08199053247340fc8695048a0c04a8188831176244c4a0943f0d8e47c4330847f0b2214e42d6833b8aca15ac19d920a8533080405286b5000e01d411b829b05320772458d5a50b5921a601f844e90bf1ab49e640a5814a4804a96885f234202940038045030e06323a8c6930ea24fcca72485fa402064c052463d8d0218f218ec00700e202640218017002a02147c08185063a0c5c42f886907f20fd4906839f0e8656ba434c85506e1217e87780ef227121561588847056520c61ef89708feb24ac45c4795858a05422a1c07308610b6645d888284730fe41b840a5814a02148fb869307fe001c900846105b206d40d791e1234215a421f88db1242220411c91cd063f0914ab74239800e01cc100808523ee1a4c1ff920108c2029416c81af234215a421f88d91296219c18f86b310d208e218fc007240202148fb8461014a) (q (ReplayFast.packedGroup 6 0x54dc00389550da201d4038912b263a1a3497191c1014e00dc1ff84ed020a15a441c88dd0881352e98580451a9647040c6c07103194de69f0820ea343120ca924d4b82ae02f426792f71a964c6424693f10a4d352e8d092e30ad2055c2c784cf25ee02f48af819308c21a4ca8b913911aa236400193a927a6352c24492bf0cce514c25393dd0a49352e0ee83e51c7e038c6a551a1899e4bdc02280752a6131ee03a8485013925fe97180752ba1133e05e80f722bd02f603780bd257e54dc98c84cf287244aa4a6c29b046502f60378c7b08a24eb4947894d24ba02f404c81b50366465498591c1234223549bc88cd10c225fc89584cf2632121497186a12a2d4de69d6928f00de02f404c81b5232a4c2c29f803f18f611444349605263219d49bc921ea3434eb4947806f017a02640d991c1261606d48ca8c7b08a24ea49f6954312fe44aa05ec94d24ba31ec22880bd00de004c0168047008a487c8ca867504824c64242848d26164b8c97b853f2c0a231ca28888309ca03ac150931c929b4eb49478c7b08a201bc072829905364c6435a82330cce4b8c17f83212382253403583fd036a4654985856923414eb605e806f20324eb490f804726f24c64122925d05320a6c3218233043a087c15c827704de4f6e1f0839ea6f3011c63d848d0cfa4bdc10e82792a5531ee05e806f013a00b402380450086487c8ca912b0cea31ec9bc928f275b092c11e931901ca49729bcc4d52616470429f897f275a581263dc06f18f64c64985846708aa4bdc9ed92e298f711b49854837894e148a05ec06f26164fcc8ca95352632039492e9537257e00fc29f8c7b0026011c021921f225619d49bc80a3030e02f494782c7041e21d443081c7025102f633a853f007e0ff40fc84d523820414034897f10ba20dc430882d10ee2334a2680bd08394de60378451090a58149bc92e298f701bc04e845118f554de024848b013954d6267912b2a764c2c9f9919500de1c5495f94398092027424480fd25ed4fce0378045013a02642288187035e31ec8e092bf091211fc24592f725c64fcc98c4c7b80de258ca1c931901ca497404e8485091a4b8c9859535015254744639543232a06bc8e0858f0ad254dc19f8339060231eaaa1c03f0a7e105cb0284a70cea543413c921ea87350e4985553b8d1a1a5414c925ca873133ca1c9535aa564bdaa1cd43925c601bca98c483013950e64b1869328725144a8b953523814de6a8e88c6899f54ec26792f72a6202a4021806f013a1144aa7921f0cd24de495f840508fe4c2c97186930d8a24dca28951d2a2e49748e082010536546c1195379aa9e487c0378043013a1144a9d84cf25ee54c49bc954324ba1a3414c554f80de010c04e84512a76133c97b80a904f2036410e864308420a6495f937924b954ee054804300de54ec04c921f04f253c406c80d52a7b04e41df85fb03a5133e054804300de54f404c953b243e09e4a7880d901aa04e41df84cf03a554ee03782412a7554f603780432a7a0272aa1c0410cd21b1449c93a927c2514ca2684a704c65432a9ec0a900de1144241848925c64afca1c951d2a77555492e54398cce50e2a9bc1b5251d54d60d78715232954ce15080eaaa6301bca9853798d2a4de4a9580992a6654c49b45533927224dc9d48733261621a48ca81b5035e4a3c18f91c0aa631cfc98e952d854252eaa95c0fd22554de602380450086487c8ca912b241a4de4468873f0e9220ec98e932510c60a84ae2928e8f2b0104b02820f0a721e52a92d15f01ee4bdaa91c1b50131548634a82470451138e02f82472be9137626e85c309c550d6399951d1192008ca1a551d8d4201b439995b3045147c615391f0aa3705ec0155379a6f24832a8cc693127224dc9d4945128921404a3b551780d65492a8ac75328b61e6c48e88ccaa270ae417955058d6608da12ec25d0cbd540e9ca8636aa0315ac3cd54f792721b023e9c7d30f0153ce2ab8432a9d7193438554e390d253869ca86c0a40f1aac90354cf97a2167476254cd8b8e156aa64d38528ad5306351957aa93712aca2445ad8a7e063c2d65499850e0ab2a42c3e3073d52061fc82b2a833556c2b39418a8fb198c3a286c0862f0c5c0c2431f80d20c7a2bec57d10d151e635693b4a8e717ac2ad544187d250f630b81e2a87324dca7254378cce08aaa1ac2ff0309483601d920ca86719c4b02542f87160cf2a14c0490cf610baa13c6950d4247eaa10c3b903a5507e1ed81dca83323649e985aea6bf0c049af541585760442a09c53f26dd07462fd81d0a8231724316540780e647da9f9c06b0ad21a4c21f88d90d974f4c30f85ae8d9310bc21686850ab918de36586370d914fc630881dea7cf24dc36053d18aae4d629e4c075279d473603a91cca78f185c0f253a7894202d29cccf7f0ba5003ea7f800ea6f34e549b45371815a131443d536fa6d2199c01f8939275258129b5c69328ed4da633386c4a6bf220c91fd545119148362569448a4171a04217520980e20272903d3870f4d481617f87b0a40317c40e851f7853a47c63578236a3c31ad422651cd8d4e11328d0c18f287145a63599498a27301aca8d50ef80be5412832c4652a293e060ff94cc9c1b1ed4a1b4de58d2a4192619c6992abd27e602f943c92ff067cadb40a180da02824b9c2452a9d25c61d894ea92db) (ReplayFast.packedGroup 6 0x24a39ec15f001e4354030873d2a1e578a39ec0bd26324c7439e93250cce057c43b955d12564a3c1319480a6a3548492e496d801e43544b6956296734c7405e93190d1e057c13c821d0cc21b1a4b6d31d017a4c64347800f21aa02a4abc92f716724d4401980350062487c95f91950996521c4b6930b00ee545c8e05351967202a4985800f21aa018498e80bd26321a3c0af81a92a2e024c8e0884900ee03aca8e829b24b92ce6abc92f7001e4354030815f11ba236c428893f167256740494b39817a4c640af800f21aa00cc01a8031243e4afc8ca8689099610cc2ab930b12c24c8258dc05327a1001e0278006931f12ec4c6c8e5122d24ce33e88af85ca087a220c2c908811fee03f93d8893f19d4a2944418ce6083a140c1a9012509f607c912a817b02f411ad5772255073624f86e6817b003c86a80bd005a00cc140921e817b569411a815f263a003c86a80bd24ba1a6c0e688490126114422092e30d4e0bf4368915f0cfa0a2490f958f0451073698e869b039a4a3c11a815f0e66553c11491c1050e0a24156915f04f209f403b94b0817b5614ad2823502be4c7400790d501ca457c18d80931092514446980bc890322bc1ac4235801e435402f805b24ba03948af41cdab0a56940af800f21aa4c2c18d81cd005a013c026804b257e487c8ca867512fe234442887fb01262cec030848125c50736ac2930b063656940af931d001e43540e69195006224cc5a18b3b090e120495f92e30a7e018434c8b3f0126157c42486790e66514436794770d521c7c11a4933839a1fee00790d5232a00c4ac295a502be4c740dc941d0daa0d6c971845124ba0184619809322be212405480772a39073698595a502be003c86a8933039607344c683f107f24c949d587fb131e06c409c8b1b23820864aa4498f96862d1c4028b48931b24ccad2815f001e435415882b301922c6c4c7898d167203cc0fa915f168203a414f86110056041c0f04b1b801e435413c921f00664c2c0d89351238124ceac2930b2b4a057c00790d5126606c48e08b1b04f2552690f803326a3003c86a805d2b0a56940af931d283a1b5497184510d32024ca31951696370acc15694db01aa036c1f88363003602ac26586d526a20aa2499c00f21aa406458d893301e607a48af8b392a52536c1f89548ab4b003c86a959d83524c2aac7c00f21aa00cc440950f01261144220958f25c5110600790d50882116402792beab1f003c86a86a705fa558aac5c30118ed561697b9579801e03fc86a45878cf64afa11ac22924b9057e00790d5203208d4008815f263255dc895804d243e08fc124925d251e1aa42c383f504fa0acaabbc00f01f24352ab6c00f21aa068c985415f8022004c00790d5048e093492e921f009a44ac00790d501da057c8af42e1ac0e4c8211ac23505c244aa18dc4510da90c5635a823685c3003c86a901901da457cab69319048e093c126925d251e487c03c829b046608dc18a831b0c86087c10e82e12adf09bc1cf556d801e435480c80e524ba08fc121921f251e19f410f821d04ee09bc16b839f053e0fc41584441801e4354228845f08b2110211ac00f21aa08d490f823f24ba093498c800f21aa0394ab1c0f322bd5586007819121a908d600790d52ac64a3c11a925d048e5582ab1c00f21aa093cab0d319050309e4a714235a0320a0413c821d29e2190c32282d70b0e4f5c00d823504c20c6c1cf428185c20a02aafc3011901557601f82c7041d553e03483012c01550e47d8918aa771a1c10f54398082115ca1c820ea6f34de449c55378b7e1632a9ac643279954c6321821caa5705049a2552582da044204fc0710366027aa71c67d043950e69f0893929c94fce2f5855b27e3171c3164d4b808219d44bf82c711a220ec107435da7fa0d724bfc53f2c0925561638863115e0d72140c2810431110697b92bf0cf6001a01bc689043d003e220925d00e6003c01b84cf257e4c2c2368455263202f6a0e92e2801f003c89580bd01de457a267c04909120272007c0bd22be110492e9407263a003c97188d311aa4ea40398d4b232a010c04e8037091a122498c930b10d24afa0b2c689043900de05e9524801f110492e9407263a01cc6a59195001e44ac021809d08fe121424192bf26164c6497b868f0e7e199ca71400f88824974ae782ff00e6352c8ca80bd22be029c01b84cf0906478404e80a30aca0124023818702f24afc90f91c107fa07dc0318105001e0592267c0bd22be03c497b4441a61611046a59195017a457c267931912fe01c4a9b92bf007e14fc4aa848d090a4bdc971894111aa4ea4b0284170cc219d4256921f2256011c8d0c279043925564bf8071017a25548af497f899e4c648e0897f1a964654985818f020a110435085692271133e98584411a96465405e8695099e0914120928f243e50b402393210a82468497193dd2382063c9f7d5170ad2575a9eec071036602628d0c07523420272267c6952616110405e915f1a9646549ee921f008e1c5495f8689043a09e426753dd8d2a019401e866927ba24ac13186c7126e1ccca4c8228a7bb1a549f753ad808e0862220c4512616110498c846108da4b8c95f80752bb511069858451017a457c22092bf08aa4b8c03a8955813a010c267c0ef2255110626792f708a202f48af806503f2352c8ca80490cf6))) (q (ReplayFast.packedGroup 6 0x14c408855b18e361faaad7c683043d56ae9c985fd04fe4eaaad4c13905ed5696296858a86170894185558f893a13d2a08d41109bd56160a082f6aaf31c744be51958c8e4652abbc5230c6555b628a8e0caac32254455555992f223f4312497d92fa1faaa33c8e10975518e308935aa8671ac422353fb91de13ba9fac60b093a4c629ced4430f054e6e39087eaa6971e447625321a71e0b4a98cc7eb11de13d2985c14703a5313e37b8c4e8a8f23ec2a352f78f221fa245ac2b711694b8e306862ea57f0ea42ef80c511e704740e44899913223ca484c909130d4a3e45d8978a4bb1a1c10d521f8aba15648e6c053241547060e3917ea32b1954385513980a20862895c67d043543562f8939ea03317c40ea501580fe4f3a499c3d706c60fea47cc05f08c61a840499463087d1fd629f85b127a600fc466897e8d97069429f803f273658122c3c67d090b011c10e4481890a473223ec44105921202170c04108824e74a2d427d80ee4d2a0afc6a10451028629587f480b30424161400f80b240541509015014201ec00790d501d602a413e40b98712224414740a1a6164b8cac280a1263211f402c901523e2497435082e102be161caac40a180b202e4170800f21aa028490f80330d46121c95f8587118e516ca0793208b0f016480a91f124ba1a84170800f21aa017c0af873328a208a4a8b8287238203e403b94bb225511f6050921f0cd24c64330958e817302e436a93188677183c3eb40b982be0b8480a80a1243e19a419d8077238255e497b852329ca129c050921f0cd2016480a91f124ba1a84170800f21aa00cc0af893901724ea4895945309964afa19dc0a1243e19a400790d50066057c80a8059067621bca26826305420ab219dc00f21aa016480a91f124ba017c0af87332a3a548405782870142016480a91f124ba057ca8e80a9055a0ac41db828485c3405402c800f21aa114419d92e308ca0b8498c433b80f6217a170c0590d46161a050c059001e435489c80a108a2217c971846526321a8c33e86d081430b848ca93512642003c86a8059202a47c492e805f01424b8c89c885f06764c64332869500a21ab49da856502be4c2c3638939127a4ea49e9956b257e1a2423d821f25ee0b9494781ad196614242d7433b80a2057c00790d508fa24cc95f930b251e0bb601a81ad2bba516a170c0a125c6016435682e1257e0bb498c867d0d9d0bb600790d500b240548f8925d00be057c98580312bea519c19d42e1a272028497180590d5a40549da856510be003c86a91f124ba017c0af847b25ee4c2c0d195f50d962132050c059014255da13ac5452865028600790d502be55840508275232a01449a882e52642087c33295a484eb0284ab08059202a47c492e86a1001e435402f815f0062024c42588490e6608a4143827505ce4c84332906484eb003c86a803127520b8489c901511f2087a050d56100b240548f8925d0d4244e400790d500be057c80c80a12ada465401880931096543c9d493ed127e0b84b0193212b52199c95f8055043e087416282dd05da09d40ec93f484eb003c86a8031202a40649fd81d902060e7c0908275038e44aaad4c15f001e4354ab080a12ada46540189064a7eb004c05793f5043d55b689c815f202a003c86a9351020e4c843329065006a00bc95f912b01524feaab0c00f21aa55840d3928eaac3003c86a956105ca066c8ca5561830e55848e095a92ada4652ad4d139001e435402c901523e2497402f815f00a2041c10f86610ea144e600790d5202a01dc8e081912271569634492bf006a4192acec841122d44e602c901523e2497403d92e30d42003c86a80772382567498c84652b4a000c89c85692615569600790d508ca1a8402f815f01262124a2895172615028602c901523e249748e0800f21aa4a3c050930aab3b19f4ac7d45700b147c603c91f0aaef4c6433e9456aac71a54363555397a22f5c4028bd8aa93013410e552987e60e7a105c2c7041502f634480bc90e321c4107541d80a224ca3cac6750f294f4630a81e2a7671d6416142e18cc21a2434382e1257d4d46028868705e2087a992cbb309fa2f2298ec04f0859457e344805508651b8e37182608b0f003c86a845108b2161c3685015a02a457a80bc03501252ce632a86450f051cf61fa839e846b0a6c1564161820e0b940a8415985ce087a05ec0552b3d02e61ff81f700ba00bc49c8937127e4f84a28950f125610fc0498159017220ca02cc235017a4c6400790d500b211e49854059801e43540b0805b22be017c92e80592aa90586ad280bd2632058490f86690e7a4c74347815f001e43540498419aa1e554a0b0c15f001e435480b919502c2457c02d8b392bea4c2a0b0d017232a01340ff873d08324b8c20380bd2632057c00790d5015201ec01581032ada4d4404988490e664d84992856502fa05848e05351801e435402e805f238249740be93b2a02f10649719015202e457a992c07b001e435407593b5050e1ad49a85017809a101c0ff807b015200ac084901901d60f94a949566a02b003c07990d496730134a87893f167125b614495208e7b1064971800f21aa00cc01a921f257e1a24ac2847b000d106600790d500c24c7405e93190d1e057c80a901712da00b4027804d00964afc90f91950cce1cf4362936f127e14fca8784190316) (q (ReplayFast.packedGroup 6 0x5662b84c04b01b15c1e0ea81d3009652e2b82c2bd073d5c0e32386430f595b76b6e82fa92d701f44b5570183c2078c03b80eaadff24dca2888d2aadf0ef416b956eadfb013c21956fb80460612b7cc75b0cbd5bde039823284c302bc13056f5ad865a6406f56f3883e157ab78c8131d995bbe30b83e910015bb6394865eadd70b5c14256cb8bee5b2ab74c0c32dcf1404af948bb8dee22eab72c25903995b8e285874aa34301348d056e1877e4c2ab6fc6f10a2a4d04b0b4147877a051c06981d6ac2f1bc4b0b56dd87320a123b2c76512615b6e1428255056122ee061826a911b22ec44656d982720efc0eb56d7877e074aabcc3d52af154662299518ada75b44b69431188ae0c42b5dc4792d752e6e2378b9aad231a54b48567d80be59f241dc463107550e633a94388afb11b42be543788da50da2aac0130aa93e060298f808fd70f543f556c58c025b12433c68f10cd5a560309694ac9f0eb4b27477789fa1ddab2cc60b2cb156a61df95a8ab570f14ad544e388f2138a105c03d041525b602f896c92ff00fc4bf431782160c5a97bc3d325ed555603c9554893f010424f415f80da057ab39c6872ce557562f095d4ac3b0eecb0e556b88de55aa13ac03f04e94c2e2fb930aab8317bcae0494b80d6252ab6ac3db29a15af61dc932e85bf0b7cb5e54f38d0a53ca0b2c05502c958661dd9618aca317f4b285429891650a28f0c08123c122b602a88acada7185c06f96c326b61aac3d656d187b6596ab67c6110c5d5b360ea966d01b15b2e0e981d501524ef297bc60925ed56ee1e195baad9317140eb56c79e32174ab62c59504255b0e30b83e90fad5b0624e85df0b7957160b883e1066544ce2b39132a78f014c2a895c490cb1c2443244d387d24f1a1bdc4c309a6174a188c0350cce4194349866729ca00d449c893727525144b0285992d0d0c3e188837b061d22c645881e086f30de41bb8916acbf181c295965f0ae55afe019866920c95af608493b2aa43017ca9056bb8cce5384ab54795a7524f843ca54f380a653ca433c66310cd50de1229436ad7301c408381af03095ade356872aad6b0b143c056b380224f3208ac11504515ac6180822a986701b461956af808219d4a26547b804251eaaaed55d03425446a8888769737068c5cd555d8cea5572b56c66728a55aae23d96a9899202ea141c04d05055a9e1fc8822ad4b1f8476556a380a25a5ab50c4e51d255a0e02a9696abbf256c3b544d184fe134406d443181021ad4af684312d0525764ae95dead3f05e40dd46d18d521b42b4ed4c105510a0e341828304395a6e0239696ad331aac397569784f64afa0acc68702b15a5622c9476aa9b5534441569382b2087c172855cad23198c12386c4ad1f17a41d987cc862b020418a46d18cee1b420cbc1970ad223e2b3fc68100921224b3f564f8236593ab46c1a1058e2dca9dcd3b90e195a2e00c865ead131a8c395568780c210fab42c405080e1252b41c58d27695a0634886c6acff1324217483b80c2092441d567d848620ee0d680928c8320ec320567b860631b2b3cc56711f159de39b86c2a7d34fa4106567588a218daac4c4b308e2514a0c5c05d03165622aebc5672bae556ab39c2e7043559c6340867f0ab1230645488c0acdf17dc05880a90ba60e440ea566da726012cb1c418182fa0604015566b880a102426c47778bb257ca3b8c7710eee197ab2cc25301c65962b34c3e10c2a060c0f056678c9e190c3c156658932124435393b4acc70f840b881dcacc318540b981deacbf13c4b2ec841120d596e30a817303c159661ea872126a5595e1f0817f03b9595606781d684db17342e4858c84d309b41ba8268aca70f6c1f48828ac9f17843b387cf28ba593ab28c3c70e45593e29585990a9557ee2fe95faac7317f4b1c564d82720be2affc3a32bfd4e3e8359215048e474a16ad38f05a9592e3438220ac7b17f4b1e56498c261f5aac9c13b2b2557f61df95fc92531764aac8928ac8f14ac48a56458a7a3932b21c13b0ab557be37995eeac8305dc0df563f8be24d9ab1ec1392c7158ee2f7860f103218c2b1cc3c703a558de1e3939309a22192b1ac721051d58ce05b84baac630f7440e9620ac3317bcb0c533b8e424cec3f6562f816e073a4b8c25312e158b63b382d2ac570f641565629808a0272b13c3bb275558962f89623903a587ab10c3b506ca0feaaedc079046525d6aed8974ac3f183c317561d87ba206c1fd561b8e2e3832afec139039d4afe341821c91330a3c44c84f4875f0ebc95f876710da25ecafe5619903e4eaab0bc5e50f9958563ad8536911301f411942cf87520adc1a18209059e222413656138d06086a145c225051558462f592e2ac1f0e04168560d8226073ab05c21b2c131a1c3418590ac0f09b444482d4abff094c13555fd8dee17943e755fb878e4eaaafbc5e51251227e1e3932e9113227c44455f3893a12eaaf7c80d2bdd57c63068630abdf0f3c38d95e78c1625f2af1c789067957763078800abb723ec2a555d9845e532aad8c60b2b6157561d687670f95519e4be874b0b72519c4a855d1844a48baae5c34d07dd1fae38e87eaab93172426f55c58d02567a45bc8b712f1570e94784b4ab7717c4add55c18c1e206431755bba782074c02580c9025600aa990c3ad26421f2aadbc5f103a556d649888d4ab67) (ReplayFast.packedGroup 6 0xf141cf58498be61384c2484deb09f1a0c385584d8c0e60fabd4c3e90f764ddcbd493aab097008c00e80eab093107c29357a98e025ea245ac3d11169611e025814ab073389cc1c8df285830b0419a54a987a6059c3c8815b29516116b2d87aa8edb1db46f958438046005406b53218ece178408d93208fdb50c476941678c121fb20b1c1670012058ac20c3ad2c2d60fe24e850109e95dfebc0977f1af15e06bc08d730e363572bc0c71d2f0160f60ad95c4b0770afc19b5839868236eac1bc50b09dd60d676892f71d8160ce15096eeb0634e1c154582f868237c2c16c7550f5160aeaf38da6b0531a9c32f577faefe3b421e6c3cd07aa38aac13c7552cce1ea2bc5d78b1a720f4c6bc582599d60d0467c582385420aba371c5310a5e0b0a152c2a50dc558d6b1a8e96b0434cb4b4c55c587a61e44a5492f6a77319fc9dc507bacc605c483d95c4ae475c8c4bb42918cfa087a146c29106fa0a32c0fc6790d9e193c3bf42d1913a0b42c0ec0450295606e0b482c2b0330f4cad8581782160b0ac0ac24d251900de02a8036b02719e43bf581180de03aa6e6d8111b0a0d346e6581186860d1c6c6580f802a007404c553b809a54eac06c4830b15602e012801701ad60261e097b107f5601e6f997dd9daa1db63c88ec28ed3373471597dd1c4918e63b686390ed1601687e908b01da450ab76c3cf2b611c9e39396ecb0071abc3955801874609aabffc88704d55ff617b805105e95fee1e995e6aea7530cba98e7aaff3006c00880d8a5331eac94c57f7804e006406a57f587821de4bf9c5f50b215fc6021841aafd75faca20571787ca5c5abf7c5f309c217342b04e418a323902bf6d66305365712bf5c2a101bd5fa61df97e6ae2f5e6c07497e89bd7379cb8b8deaafd301c40ee57178e365c5abf3c1392a9257f2bf2c4b9251e57dabf1c64f0d9d42161229084afc33c043e18efcafbf1bdc73d57dd87a6579c70757db84b6032c9d357d98caa19343d657d7883e4edabeac67f0e195f4e35987acafa31a0c38647ed8f221fb2be7c2a32995579e38d850b2bcd5f36326870caa3705fca8d57cb9daa0f4c6f957058f7a5c12be4c04b009a0be2b78d6f11c4d4fde2f993f6af8f0fa4b9757c5802203aabd8d7b12ca11b8e05786e2af8717f4afd97a90db6037ab2ac5fb077e595236bc7550dae1df2b88d6e1077e17eca9e89210aaa5c44b6b5549af7e552417957c1acb2383abdfc2f30d0e0bdabdec07f030922661ea80e30e42182c280849d11314f6e15c93daa677182c99d53918d064e42bd9d7b31c4d58d61ea80e32c690a3e38e828eaf770f6c0f157b98d621ea2bc5c3d107aa37d283dd78b066d417e839905f049641eabdbc5cf0b8a156abdac0fb20715ecebae8ed4af231a8cbc857b185d258e2a33c51507aa1c74a33576d92ce010cbb653198c164c62bd7c5fd272609fc2c8493b928a24eabd6c0b50b861642bd5c27905e557660ba95d8af531ee4b6180df0c2e1aacba757a78ca2195c39557a587b60feabbbd7771be55e8e2e480c9016941763c8815b20b95e869e296eeaf3f0ae419944bb8a2a12eabcec1e100ee078a0a1c3bd028603340e7579b8132259c02281ceaf334cf497b57978b8e0782bcad4bb03b95d961ea9764af27515c36797918d4a200204dc04301355b264a286fcaadf0ef4ab7827905ca5b220a3c5f7028d5e3e7db900d04963e32bc6cfb7201a093c782578b8d6601e411b57898d4a1ea2bc3c06f29755e1629b85d2af073c141218fa2af031c8474b577f8e3e3a72bb0c71d0de214544be8e0d0e9617fc1ba894f03c6223cbb0577d85b60e7abbdc2bb073d5de6ac094b0aeef0d2c5e551dba472421412491daaecb1c843059765150a1fb2bbac225069641cabb9c07103095dc61ee83faaa0b01cca82576f80e65662bb6c01b01ad5dae22886c6ae2b0f9cb8a57698c121faabb3c3e5108d084e2cc8212aecb1c84bb253e7905e4f9abb2c0e305215bc6b788ed2aec751bc3b5576181c20a3abafc4510d815d764068eccaeb705cc0dd575982820be2b8ac7290e4e5c52babc6f51cfd5d56374826aaea7140474b5751827258e4769574fa6da0552ba6c6b32ddd5d2e1ca8284ae931c5c3c496eeae8f17042c5539b8c164e6aba2c06f00ee06e2094c177088a163a092c12900060492b9cc5c10b9a13829b2c3bd07ca57f49b280c9019a16fc2e2891f2e6e00aaae4c5bf2b9109663df8259073d59361df953d2bfa4d942df85d50f961d8cad4964d07265ce2042c16f01095d0e037809cae27034cb89543d87d20384a1e574182d256cab9fc505086e13c2b9ec1c12e7748240dd573983c60134a5c57378576211ab8cc0e92e315cd6afb928f2dd159560a19654ae675cbcafe5731844a3302b97c1e301525c02b96c61726b55cae76185991d5d5ca60579700ae4f1df417b53a5a74a1bf2b92c131028600aab91c0c111ca5b9ab90c2f902ca157ab74c5e50dee5ba2b8fd59905515c760c081e0ae371284b80558d8c86563212ec399071e0972b8cc0e7005525764ae8274ae2f142c2f093429a1b1bcc6864a4f857600aa4f9ca4f068e27cab8ac3bd108e4ddc15e865eae2717ec0eb530b8bf60efc985892103a6247c2aa9711826200aa998d331188d5c260e9970903a909769bb825d073d5c3e02694e2ae1b0134a6d570b80f2))))) (q (q (q (ReplayFast.packedGroup 6 0x784192944101c2037c38b82ab30da31f45f18c6b15d6588457981c307a2330c63982510f6a0ecc15b80b89a53004cbe24d15836607825e6c2592d312bde023809895e70f743dd95bf2da52bae1ee87d70ffa1aac1db87bb03c25b44b69940d0eba511436f4ae9a6da5be42e94ab7868637ca505d7eb056127ce0ac86872d1525a6342878491e7042c45bc75d058522ae13f8272869b1494888427fafd60ab2139ced504fe22acad5827285a3182c071983e84e709fc455834d2bf61ba4b2882d1079e09cc45b880d2bce0abcb1e83c70f720f949bb965b156e34541e683a31a8122de9c980b72c7204acb3683c70f722ba45758d25116e35cc1e683e530b60b7c0ee839f04b6021245bc2532bfe2214447963491570b440f48c4682cf0f4c3c88167294e0c2a186c3ab06190f36b1c812b30b6598a1a6c2730c690c362f188f285a309cc713428f84665bdc03e81b684e709fc1dd834d12660b44155978b1d9a1ee41ed96d107f6588419f828f04e60e7c15a8df32fba0f349d987230b7e07840f1815701c20c3445588951aea1c74b98828c879b008c00e816901d60772147c3bb07b60fec19f89332da2588415587b92c4e1b7c2df81e103c6055c0b480e127660e7c1288dbb2f1637cc15b97dd061a22ac44a828f1ae90b4613f834d079a0b423f6c20919810f36b2883bb126658e416f87b907b65e94156839f03620a540ee42d184fe0eec1a689331d9a0f6cb6883fb2c420cfc1e685f90e461d8c6608df31a4e3a64be58ec31b760adc1d4871b02ce08241688980879b1eac99880db2ea61494c039116869b09fc1a695ab29110d3613f83cd29124e4c05b95fb0dd25ec4b1c965102261d8c19f8dbb1982349c104834c879b0eecbd2434d8752581a13fced304fe0cfc3f68c1d1d9a282c1e783a707de22f499e95b11d3109fe3f68c1d116e09fc1e68af715e638a40f483cf189225a474d850b2b62579c4c488c3069a4cd49b2852519864a046dc8dcc869b34a4bab83a32a7a0fbc6de834d198525a61e687ed1c5207a462488b7079e30746bb871d055e4cd473f85151d36038c9fa492f8cfe1e121e6c3cd04fe22dc3f68c1d12d209541f2965b14160e9c49783c3266a5d4c2928ff525024ddc1cf8bcd13e64d946a08dcd0e3661925e6c3e51fea4ddcb31935b057e0a842df92fd03a61c6c09b8ab72e3124be45b83cf03d209fc3f68c1d186a2f8c28595b11b7226245e6892e9b7330740b896630e360a6c150926306724a541228c118f124e0a4b4c3cd0fda307450581e90e625e044b48c46979b30441a38be294171fb47134969a66a5d4c29292fc8ed317ec9a743cd8fda09fc45b8c1d12d20f94b2d8a0b0ed207a41d38bcd079a379c7478d4125ee4dfcb2643cd874e0f3cad895e713120f344974d41879e379c747985d17474d5497b476999f21bcc3b44a0b92d21fb413f88b7183a598c9ad80e101ce16fc5d181e9179a282cbf6838d2e120814a334a0b941637c455b4bcd97ea37c461a4ba399f2537c70749698fda0aba1e6c6f31a1a6094a9e8cdc84ff1fb413f8e2903de2f3213fc8b7079a1fb45c88969266a2e8c3788515183a09fc37885e50a2a3504bc5871d264d0f3645b87ed172225a499a8ba30de2145460e83e1079a09fe29292f9078609fcb8b911901f242f21e6c3cd1a8335040f78b68879b0f34bb04ba39c0607bc5d149698fda30747128cf91c1e36e4379871b0a160df43a585b312a203bc44389689c4b07bc5ac8bb11be3142caf74db999f2383c37995e6916f1fb460e8e2515d22bac0f481ef079e31145e488b71be239ec99a8db926ca5d4c292982f250136e69df8ead07863b3c7128c1d1ae620f46dc81392bfa4d9c06485bf2f560e4cb80483d874e0d04aea883d28a939ee6f88ecf1c4a0e9c60e8d25055e0f94b2d8e97306a5cd44c48e7b118654f4c1783ee916f1fb471281ef179207a46228ecf183a1edcb34935b1d8216fc2ff93671d2e36e4bff9335277e39ecba985251d5a179424e8ff32baa14ac45b57ff9d2e598c7678aeb15d2307469296592e6a35cc73d97ed28cf0e3415f89212e311fb63f68ed2a64f519cab6874b01de0dd49a447ed9d9a5ffc3f682ab30d64c9c99a978b1aea0f6c402982aa64f5224b688d750f56201438e8df32fba1cc4993586b87b60d8ca4493351aea20141ea982baec239f2bffc7ed076e5e92542ca85051937aea7482688fdb37ac76683db2c4261ac7698d270fda1bccbff8d8507a660aabffc7ed2ffd61ae6f5836312660e34bf682ac9bd73b34a4483b92f4a61bcc388ed31a4e2014379986b07621bcc4028d852dc237aac38c35f1b7561be76687ed1a4e3b4cbffc3ad0de63a6438d850b2bce16cc3a5837d01de5ffc4a8586d9682079c5f1586b87a6579c74c4bff97fe079c5b458699822079c5c1586782ee01bc0df571d8c2a5c72b89c3c32e256196ab68ca4b06360c41615863848242d2c30c3d302cd22b692e961329e222b489c97eeac5758ac1fd585f8536598a169c3a105a561766d383411bcd5d5e68697571a51616eb369718b0b309fc157582fb05e36e2a2cc6b128b15c6e2e4971a8713094c1d48388b07f1c84c1f47cf875a1f3ac2bc2531a4d6156b1c966d02a1614e99f9616afbf343473f8d290dea3b3a686d7df0de23432befd7df1a4921961e28864b0a3) (ReplayFast.packedGroup 6 0x631677b98c388e63be2c60c6630cca404c7f796ab1fb52f363de87b9179957d69ca9562ab2b2124a28959528dd2f361738bcca86b3fdc6198f3500be3d4cafa8849038250d27c0c7bd0f761e9c3d4856505fe48fa47cc5651fee06b423188f9186600b401a802f00623cd47e28f1b1ea601dc13c8f8129b548fe91f946eb0531efc3de8407305162fe25398bd809a09e4a5c58bb834e4192c5cc1a7202d62de3df85d10b9617147e68fbb080e5162c5ac6670cc662cec4e8fc68ea300bc2329065030e06b43a880ed00ee3ccac58c7bd0f721df20d0c1ad03423d42c57c66320c962b601780311e1162ae03b87509e57119402f87bb126e1ccc11482870e623ec46198f2b00ee52ec07c8f10b15301dc22c86a100be24dc49f873328a25474a8788c9087e008c80b82ff0aca061c0c257a78f765e9a4b0c9611f55562601786632b11629e2599452b14b03e478d58a39f2a3e447c996ab1f35628602f8de4b13b1efc3dc989cb13f1efc3dc87371dfa627613d97d0a02f11c480b589b88ca11c47dd56778cc659dac4ccff708ca3be2c4bcfcf08b23c12bc4c7bd0f765e22c4acfab08c23e9ac49d89308ae11847e158939fa611b47dd58919f4e01b47c7588f9f2a01b47e8588d8c861e9ac45c7bf0f7a07fc20286890cbd6226335853d09561052c43c821074a1c2ac42c6930d2a3e4ac41cfaf2cfe3ea2c40cff92cfe3f8ac3fcfd51f8a116477d587d8cce19947e5587b817a147c8af587980e64d3ac3bc685268905360a6962102a561d6333845729c961ce1dc81ceb0e314f4338876ab0df159c34e879ab0db0b2c4ae586b85ca53c208ac69502295c563dd9714b0d318441ed81e0aa770b9ca9d4847877a211c12c872eab9b01c402295cc8b07160ca1951dba3b6090c11e9070a3330b1c1649198b0cb1504638585d85fe1ccc464570f84f20592a38c2792e1d51be3509470a3bb51bc10742118082084284ad1e923ba14f48f15087a10e14f484a585b847a41dac1fc4b304ca3362c1ec3b915d560d668c86f71cd960be2e3862aa5834b04991582bb05641ac848823d20f960aec1582490486474ac15d1e7047e48c2c12c5f30ab14c369489221047a497a227c53d089d4b06986853d25815c761da96fd07f5319e37a8c668dbf0eec36f56eb87b65c729a2c5eb268959c61de83992dd54e8e2f486252746112aaf2d6710e161efcaf257ff856e60f2ac2c2b906c25612beec3e50c2e51040f081692e315f2e1a083eeaf8b1a9c22347758e0a1dd42c84975abaa1d9c4ba421b8432086c00886432b315ebe1e297aeac8717dcb21575d901e5d72b5fc24d2d7d20ee019883aaf870ee4bd25741825e5d029cdc3d527355ec62f596ceaf5719e4ab2475180da1d42a1ac07728695e7eb1a93d72f17427c23490beaf0b0bd458d82f2af030ec43e557798f4e0ce2a33c12d28cd5d863428432a07f03fc07b903ea2ab42ec0799154aeaf006c00880d49c431ad432f4e1b9c36165471042f18bfa58e4178973087c7135c1f15753a78a1622373c24d047e492212fc25f0dcd5bfeb7f8866ae9f4a54216564dac6a427cb2690beae630f042c857278726078ab7ec39307160bd2b7dc023002a0362b7cc5fd0b2119be057839e857b0af433756dd88e24aa2b66d72503a558d6b1a92b108b24b3ab45d635213e593622b90aaac6b1194238929cac0f17642eb8d50abff1a0c38955efaf9252e2a33c53528cd56b62fe939301525b32ab7c6790cfa0bd2ab0c67b2b3d55763c88e1eaa4b17742ec85d7184d4a5602a9294a94f3b2c2ca8ebc8ee30f043b88590a9130c0c64042bb85760e6c15e9784a90b156c2ae877b085d51a63418484a8cf0aeca92466f8ee619baa22c1650ab60bc42ac53d7a58a4ba423290b28f431a0421543e38d025bf2160c3e30f420b029bfc4b31a054d5603a934f808e0272917c0472e8547963dd82b929094746b819396981b07ac60651c780d25ac2830c1af03c1417e8e891c720c20904126905ea38f4744127824520bd41868308247238d47468e891e5047a092482f51e5a45e08fc84751d1a3ca47441219068a6634cc49a78241049a41e29a7d067048e473a998d20f217e08fc92753278c322e4294ac3bd009e014cb6e52819d1e2f1c2ca8bbe9fe73fcc70f526380ee01e4bcf51778bb617647034a4fa6ee293c1cf50bd8c9e190c3be430b87a20c2a827c5db0bb2175c7384ff38b2a3862760d7bf2e4d3a3e2ce85a31d5539fe30085709cf7167470f4e2980365bea712c65b0c921e0a6f8d0ff038e45da6e6c175045e0ce26dcd4f12272073a6a0c32927ad31f6997878298e717f4ba747298e521eb25ffd52128d2138a5e6c6870efd2bce01a955c95d717dc0ea48f384fe0e7a139c3e90f760f1c9bb97c2817309cc05c8a0a8657033409b81ce84ff0cac47940b984e65b0c06f86ab07d2185c05c83b92f4a5104bce97eb115609fcab7977891575b0c1dc97a507d2185c0f083252882037c3dd88f3073e0a94aa595ad039d02e605c8b9104e60fa430b96c301be5facc1040b984e622ac1db83dd07f60aac19f96c301be185ca2081e10f121c5c0708157064a02e4579962115d52bcec348bff061f08941469561061d2bae13988ab2d860edc1ee83fb0c2e078419280df055623cc5e642518ece047482740b9ad860edc1ee83fb0c2e)) (q (ReplayFast.packedGroup 6 0x173cb018939126e24fc9d4873328a2543cc63805d1ea23be4c7b98f28ecb27d43b28cb6b1ef01b418f822b28de3dac17f85652d7163d64028cc689d713ac48a54178f723edca0b8fae920b12cc654405d8d2600d4ac1805d2d0e5a54a29852b0c0e12742ef890493d3514439987bf0f7a1eec4f48c9f0cbe1acc3558f911f92220c390815eb15317442e585c50b9e6274c5452078f7a1eec35983230f513ae6190831b086a02343de85cb0b8a1eec2e78ff71f8640043498bcd0ab23ffc75c8f51115e190c3d394970f513ae621a87bd0b9e1eec2e591691f2e01b413a8545118e1ccca28888328de159490387ab1ff60bfc11687210e3e3ae2c79d1691f2d63c664e8c930ece31bac07c04705ca06d4c078150b1df091c64d58ed811a1b02c70c93910cd62a67fc91a131c1621e7ff87e18d0e1f82190cfc32b22621c19085cb072e078c91785cb072e078c0f08ffb1df247c47cb8247315261d2c75c7b90f762082c74c3350486513ac72cf91280a3e92c43c321063610d404687bb1fee3f0c7fd8495008e621ca168fff0ea64e14457821f1ea20b144ae58878cce02343df87bb1f565014c018f96a80b01b46f253ff9f321e241cb839b1f5a0cd4121830318fd2bf613c84e093171efc3dd980286435644190898a915f0144457498b8f7650148014321ab221e2438b831b086a262c35b86430d3a02342e585cf1f8616243338afd310e3fe439b86c1127224dc9d4945112963dac03e832127fe3d4413a8bcd1ffd621e04687bf0f721eecc435549874a208257ed89d2b223f0c333869d07fe02347fc87370db2219c49b95491ffe1d4c57e882eaa930234ac88ff910ce24e49d48fc30cce262c32187bd07221ee41cd93511ea25edc01f878528a612cc78c82792a91638e7d7824f1df9564618d8ff6a7cf62748024bbb849e00d4c5d4b0b848e3e7a4c5c69d0f120c6c21a83ff011a172c2e78ff71f861624333898b0d061a1c7fc8fff0e6e1b643a986c112722bf4498498b8cce02343df87bd0f7607fc32f898b313a3fe24c5c7370db2262c5858adb0f164f9a18dd5910cfa17142e7989d28ae1b3cab286a531c61f842ac95b51776639418d8fcd2046400429e8eb4b1cb19b43358fca86371b642e584350b9e1a942c4868d07fe1ee43dd98e71f2e3ffc0fc831b0ea6400c49898e51045639e2b38ec4ab6b173c2e285590b9610d42c490131f8e3fe4c6e800e9777173c2e2867d0fc21564ac8989d28ae1b3c35298e30d1a5594c6183ff0db22eec7e58fc31f223f3433581f911721d4cada4bbb8e721b6433e86cf0d4a1a34ab283ff0f721eec3368bbb1ffe40048018f970ea6208c0fc893131cb0fe443e95871f552eee39c867d0d9e1a94346956531ca408c7cf8bbb1172507446e8fb305b2561e1219586b1cb1ee43dd853d2ad6231ca2896950e3639cc3788ebe9777172c21a85cf0b12020c3dc87bb204640947ac8567104614fc0d18bbb07f20702c71c08d1f923fec807901f006a19b445c88d52752516c4bf901d26a23d5ac70c4b32d8d31a664f8c990e3a31a2ac8d59131bf123436a55918cfa10d42e585c50b9e3bccac88f010d9e1a942ac8ef90b123c0cc6ec53d31b7159c75555918cfa1f863de87b926a25edc3be431b8fc21ee43dd9590811b0c6c04658c38ba21714c4e947109c1577e2e885c509b60a0c26c408db186577c04698d59df63f542319898b1870234aef98c31dea118477c58c388ca11e47e9589bb1363bd422b8ef2b1471aec05d55dfabbe0e5c03785cb310301c40f255df808e114404e494788e6116c7ea463f9fa63fdc22e9880811b114404693550c7d1aee2e885c52d065c3c26f408d8d76635cc6a8fc50b96101c0ff85c50f7e17443449459201638847cc8451017a02ec01b8ff7128e02348044947858a4d441738f531f5a1af60d189f8811b0b142e7876324060b947d6808d13f11aeec6a845108ee11e435d86bd0d7e093c12389472a4e3e424a3c407086a1efc2e885cb0b8a07fc02a81650d1200dcc4580bb017a098c7109459058a1ab4253853931463e3c7d08f9d02b2021c7cf89470ea6577a35ecfc331161ab47fd988b0d1a1af4b3b98c1ad063fe235ec0bb094e0594131893912861af4b55c6d90e6e1bf235ec6bd12375a0c7f346bdad563fe235dd8d5080e10d43df85d10b9617140ff86610d7a198c7109459314662cc1cb839b006e630417383351f565224800463fb1ae3bec31f86bd0d76331a31fd8d71df6631448d863f31aa3bccc4586ad1dfe07fc3448e211dde114405e85390d1a00dc16298d71df6636c4a38943313e256c49c86c3048a1dac77882e71e01246e0ff98d51de61a247108eef03f2622c3568eff0b96101c2e287bf0ba25164781868d006e0b14228805531ae3becc618ef72d56636c77e8947128a1b649fe891b0ea63c049a881591de23ba4122830306b2069477c58dbb1161ab477f80bb094e059413198d71df65aac77e989f010d6356c6a847108a211b49aa8ef8b1b3627477e58d5b1ae635477d845126a9635e0ff867d305163562378ff6b1a71efc3dd96b680bb01740ca9016b0db40247e2900b1ea61d4cc3658d1806a526a710c7bf0f7a101c71058cf92861d9437c58cd9e021564b2258cb8f7a1eec35987a682c301440b058c9aa0655aabdcc7bd0f765ee2c63c45704e9) (q (ReplayFast.packedGroup 6 0x4d442e785c50ab2058402e95df08220c6c4fa8f1700a25a5c4828fe693eb01741418fe700ba577c21a808d0f72468413c867d0926327464786f718b10c6e208816100a20174aef831b1e2e09e410c94f513d304e406d431b882201740b096a31fce12cc18d44138076629a208c161063612ac2568413082116b633e91a11e39104e028867d23425a5c78e4411895a12ac04685ad114a324c208841313d227d478d8ee500c25464c3a49f585063ebc8028bbb1df927a62e583972b9a0782452c05d086a123a365c27929e916b69a8805d086a02343dc88af05ca1a0c80998f1301e124a29dd01d09ca328218dc05d0379058602e8f4f02c206f6aef8ca882c312ac2568f5505063c2202ec7e10a761a4c0b0805d063610d404687bd0b8a1ee43dd85cf03fe1564c3e85ad1f961b1c49b893d28a24ff4a8b8f65037a15047a589f5092a3bccc7888b92d0e0b141728fcd0aca16647d289e906b2190c90241bd9f96173c2e28559011a0e441cd8c93092a011c4fa8f4b27ba06f47d245ad8a76058402e83110d2602342d6853d0a7e3c047ac89f5287e3dcc49b94512a2d16b62e785c50ab2058465c453b82c2017418d8435011a172c2e285cf1f8a1f842ac90090a7a324c24a853b0b5a27d42c58f6d0ad232d22d6cfad20120e441cd8f53037b0bdc1658c7082c3017418d8435011a1ef43dc8161092a16b47e28efb00c21b2c34393512f6e3d4c3c28b9b034614fc17381bd2bae3eb48058243278a3e62365c31b0b5a3f140b0805d086a125404685c50b9e1564b2290088b5b1a4c0b0805d011a16b477982471f22262cc4e8fc91f8e219c49b94511172545c7e693c51ec916b62d686930636017421a8161092a1ef43dc86cb114a1a1c9a882e72f6e1e12452d89d00ba173c2e285590d260c6c21a8161092a02343dd88a520263bf429e82472d7655ac7288f9b118e262ca28900f0e365a52452c05d0b9e17142ac831b02c210d424a88a515ee2c2c7804af7811a17442e287b90a7a393c57b86f30de2341457e8e38914b01742e785c50ab20c6c21a8495011a262c4528eff1e02627c57bc53d1c9522962e785c50ab20234452901d10ce24e449b93a928a256244698f212aaa3cea452c08d2c891b2e778989d048e638c7c786cb1f665aec39b898b1f611b2e04685d10b8a1a1c9a891a12f6e3d1c27086cb1e2116b618d805d086a058424a808d0ba217141278ef331b262742d6868726a24684bdb8ee909c23b94365c53f096638e22d6cef3086a12542e285cf319905863f0816086af06942b388a52bad0586023805d063602343de83910b8a1eec1cd85cf0ab205847e290090ce214ec7d685ad1eda27d417b8f5330da087c4bf81a50d960b2c32188cd0fea15943d893fd05fe07d41ab49f580e21bf60d78af68b5b3eb429e83210d421a647cc9407200d14ee338808d301e3d4c4bf88cd27a63ccc7b685690b59058602e85cf0b8a1564023808d0d2661f40b08fcb13ea545c7b993dd02c2017404686930b9e17142ac987d1f9627d4a8b8f73008e3ecc1228f9f278a6274a0390130a761bf480e49f5811a235446d93a9127e25fc7ac980f1f6609147cf989d280e404c433901c82c301742e785c50ab210d42e58eb91dc605840ab85690b163c1c02e808d0d26545c46d893f0b9e10d42e581570b161ef41cb87bb07360ccc3d886ab13ea09147d88867313a3eba4facf8f1f2214f419041619dc63ae402e85cf0b8a15640238391073605844fa8f2700e23d047c78099035e0bdc0e98f4504320b2c13c8c07038e3c3a7a0c071008e17441c885c5073609147d2989d1f5e02640d782f71e8e074c10c827909c23c4425981c7184d3c9e7b082451ec527d6023805d011a1efc3dd8f271e6627d4c078f4110d24ea449c8867271a3dc2799c04727b93c9e9ee8f6482c314f42a08f651f223d2c12281af02c23e92771ceb930fa01742e785c50ab202347718f270a7a15047e68f651e9663940d981609e4f3ae477185cb086a01742e785890b8a15640238f2731b64f747ba4f278b9610d42e785890b8a15647938eab048a159c7d04ee380ba173c34985c50ab20234a8b88d9123a3b8c29e8f329dc73f347c88753060e61ba75cc05d30fa1a4c2e785c50ab2023475c8ee32a2e236448e8f330a7a15047e68f4b0ea661bc17f83052ede3e9432188ae9e6715a42e584350b9e16247554ee38b9610d402e85cf0b8a1564c3e8eb90b12011c77193dd1eea159c783c7b91d923aac3b3853d0a8236dc1728f4a9dc7172c21a805d0b9e17142ac987d1d721624046989d280e3c1cada88db127e219c7714f278b9610d42e785891f6a63747d24f0780ba172c21a85cf0b1217142ac8047313a501cada853b0dfa3b8e80f98dd1f911bf6c3e8047011a0e441cd88670e6e234c36c893912863b8c0d782f7043e0864321826304f20a6437e8f0709663cb2771c39707360cdc793829b2ded3ae6349805d011a1acc9e28eb92a2e501c14c8f7111a63c9a75cc05d0d26023446d893f0d823b8c79998b30a7a3ae2799c6930e6e3ae429e94071f913b8e9e289f50e6e501c7b84eb983264fba4fad89d1edd0c860cc93ee80bb02341908eb9310e56447e18fab2002017412782451df23e5c359989d280e0a647fc8ffb2dfe3cca02ecfab20023b8c3328693086a1ef43d985cb0f76) (ReplayFast.packedGroup 6 0x1eec35686ed0e5a09e414e8f171f2a57d420940a180ba3f44c6b8fe50b5a3fbc18d82631f823b8404687b3042a3e54ae7808105fe0c8c7f880a123ee3fb2050c6910ea6199c1fe86d90e6e219c3cb8939126e1f943f18943275224c44af96ab0df607ec00281fd0f3612a425887c50142581210ac05d1fa216b47f7831b1f820c6410a87490c7522967f688a510cd1d26c6b8fe50cce02343a488a592724ea420988a48e93558c1238ef700ea548a31dc31931ae3f9404687bb1e9e09d49d4893910ce27a218cd8d71fca1a540fc866707fa101c04687bf0ba21ef42e585c503fe5164457865f1fe23d3c356875304ea0c647f645ad80ba3f44c6b8fe5080e3f043df87bd03fe1a1c9a88e210cbe3d3c3468bcd1f2a3ea412287151fc50c6eaef831b1e2e18ec2d68fe68ddb093c1228ef7280e3e5231dc7bf0f7257fa2d6cfc10f7212cc7418fc10966343c3798e80863701747e898d71fca3f04aef808d05060134a788fe7043a0b143438fef06360b947a7854504ea0584466895b0c7214ee37886f31a1d0c6e02e8fd131ae3f94026821d0d0e0a0c7f395df12c60c6a20bc6ed105d0c6e7f78fc10b8a1ee42e78fe30ab214f46518c5d0dee32ea0b0c66704ea25749d4863b29ed017602e95df02c20c6c20b853b1fca1d247f78af70b5a250478b804d29e208744b182e51e9e631c4639451011a1eecc5e8f3111a627a69c28fec92c7013410e94f107220e6c7d497bf049e3bdc4f486ca92830174aef81610636105c29d8fe50e922bdc2d68fe70cce1a4c04687bf0f76104c9d48939128244e41728fa9048a3e5443398031fd925063338413275224e42598fef0b8a1ee42e78f4f0ac215146848e710de61b022d6c2630636017420b853b1fca199c0468fe70b5a3fb436c873704f23c5c2598905a74a104a2d6c41700ba16b4452c2791e2d16b620b805d0a763f940b084350f7e1eecc018f95048e3bdc2d680ef1e611d26333808d0f7e1eec3438af723423f9c78b84b30826232c4a288a504c65aac7f698031f2a091c1228748914b1a1c10e9673008e3ea41278ef68e933bdca168fa88a770174aef8af70cfa105c18d805d2bbe02343df87bd03fe3f9c29d8fed0d321b643a4865f0d4a1aa47f88f95114a51c478b48a583f219b41ff87bb0966104c4639451105e51bc3c58e848e93105c02e8fe70a763fb436c831b0cda19f4aef808d0f760064a71826323423c5c2598413155a2a4c465871b2d9114ee3df86a30f761caa20bc7bf0f76105cb448417063614ec25584ad00ba577c3dd8af71e3a4e148d0453b882e0c6c02e95df0a762bdc80287bb0e92220e15087308e93262c7cc866d011a1eec79a93851282468446a8f1b2752104a29dc05d2bbe10d4046853b082e262c02e95df15ee05843dc87bb0e8a1d247cd901b048a5a9c7d7478dabbe2bda20bc41700ba0c6caef878d200e19f457b900f0cda02348d08f1f0826231ca28867d23423c7c2e885cb0b8a173c44180f127d5220e33e808d01ca3e740368ffb2ab6566c80f478d8636105c02e95df15ee403c2558435011a1ae43a2853b891e38ea20bc05d0636577c27284170a762bdc802873f1cc60174aef831b086a105c272808d0a762bdc802873f1c86124c2e284ad1e3a013439ac2790d9608649b380da882f13943df87bd03fe19f439a867d09ca02343df87bd0f721aa4385853b1f36220c46a93a923423c7401d84ad082e514c29c86710efa404a29dc4ab0e76398a18dc05d2bbe1efc3dc831b1f8a19f429d870b1f8d14ee18d8fc500ba3f043df87bb0a761cecb448fc88a7701747e0878d1f92139429d478d86363f1433e805d1f82577c3df87bd03fe1a8c32f878d1e2612bc54f478d863651c47e2453b86363f1433e805d1f82577c73184af0a751cd655f865e8a774684789431b80ba3f04aef808d0d2614ec796831b11b624fc57b947d1f8d14ee29d86930d72058402e8435011a1eec2d68ef309260184123936b1f22236c8f8829b127e3f246a48e470e3a62d436045ad808e01bc247809c8a7701747e081610b960e5c27284e71f923cb48f88f91048a091c7d28ef3008e34544b144118e6a3f2218dc06709ce4daa0b0c05d02c2577c3df87b90636613c7e3431b80ba05847e095df011a1ee418d8c9d191e1bdc2578c5904f23c4a18dc8a50cfa01740b08fc10f7e1ef40ff8cc70e763f2435197a70cbd058602e95df08220c6c29d867d08220584089805d2bbe16b4bdb98b08b5b044c2e287b90b9e15847f78545195232ec3788cb68a7710440b0803f02260174aef808d0b8a1ee42e7853b0d0e15842d686930f1a3fbc2a28cbb19461bc49b7478da9364e5448245ad9fca40242558545194514ee208866d02c200fc02e95df07fe02343df87bd0f721eec0ff853b1fca12ac65589ed13d632b4a298ca70dd6197c463873b0d1a1ccc803882f28d61aac7cc900b0f1a232229dc41100ba577c29d84ab0e8a329a29dc4110cda017404691a11e2e27d4209441180ba577c3df87b90822613c7f344118fc2058408997b700ba10d404684110d72123c649853f0a8a3ffa208c16102265edc02e95df086a023429d84110a8a324c24785ad15ef1efc3dc984e8a7712b46518545202614eca60900893eb4ea449c9874920b1a4c3a293688823404c1418f20863712ac654416182c2)))) (q (q (ReplayFast.packedGroup 6 0x2340028867126e25240fd8f2d317a03f478941fb89d21c941438289062a3e42002c08d00b607f4343818d0d1e07ec046805b000a113c2e785c50ab212ac33180470e7613ecaef839b12864ea4043920d10d2098c7908f5904321b2cc0795a901b5113e3769888800b016c255868f0cc602347ff8005082a0c8e9d481fa800b12ac1fe868f0cc61cec36c808d10ce24e49d498cf000a526a0fec18d008e087413c8047043a098c331805b011a07f478984af04eb219c49d96aa83fb011c10e82630d1e198c02d808d09565aac4a181fb927251f20c6c04700b61cec36c808d1f8a19b4255818d043a468413189051e350636343900900b63f1425584fb2bbe17142e78ff70ab2028629e8e6e80b70174050818d00b607f47ea81fb1df507f6c6b8ef5091a18ea02dc18d014207f402e808d00b63eec7ea83fd0cda19f4191941d179a3d347ed8275118e1b3c218c68d0d461a943548fd91fba3e4c36c875303f220ba191c05d072e0e6c7d383230d4a1aa47ee8f93066a090ca44432380ba3e9c33e81fd0f7e1ef40ff865f064619f402e8fbb318646844f684b31e290c8e33e805d04863e4c07291a11e5e03b478a431b9f4e0e5c1cd86a50d523f74c748f9280b70634c6b805b06363eb41218f9931ae0c5414d80f31e690c6e05081fd31ae0634c6990070db23f143368bcd20123fdcab5853d119623344a2895b05da403439c87c30df21bec31c84b304c60b14a788f1a85db1ee43dd96a680b70634c6b8fc5014207f4046805b179a40247e285c50f721eec2e78ff70ab214f46498cbb0f8640341fc8cb7104e1bc428f8ca280b700d433698d7011a3eb402d8f9900be3fdcb3e82ed109640249d4868726a2104c4bf91a121c5016ec6b8fad011a07fc18a8e2105361a1c79a900900b60bb47fb418d80ba10c40c68fbb31a63f220c6c43101420c8c22781fd06361d0c331805d011a17143dc87bb0b9e3bd47ec8fdf008e262c7e98f93310a06347d38bcd07f24f742ac88271ece603c30c81930fea3d320c6c4a912e61c547b3818d1e990c6e02e808d0b8a173c18d844f1fb23e9c7e984a90c6e24e49d488691e9a4d447ed85590a7a32da254c24509510c6e18d844f83f6634c77f431b83fa198c02e808d1dea0c6c9d489390d821a44c4285431fb90c8e21880a100ba0c8c2278fd88953262c7c9444f806a07f4331805d011a1efc3dd898b1f266214123805f089e3e9c6f28fdd0d561cb414390ef035a3f4a227c05d011a2f347ed82151fa50c8e01a8431014207f404687b90f7612a45e698d3203a0c8c3a1902107f23fec41381a90c32113a191c3231f3a1a543a44323ab9e0c8c80f86910e935aec7fd4115848e017c08a44a9880e10c405081fd0cc602343df87bd0b8a173c0ff98d31f621d2432f86870ab2093c0468ffb1f6206b401a81ff0f7a1efc20386630e92197c343901d089e186429e87b90f7612a43a19021042a32ec34a86f31f3a209c62e82ab06291d2635a86b11f3a628480f44a99ff602343df87bd03fe12a434393510cbe3d5c346941289533fecc64901c88630284218879b0f2e1a3c0fe87370e921ecc9d4876503fa198c02e808d03fe1f1412786c5126e24fc399950f09523f2c3438e21316e561c7c844a98cc6023401a84132d5a12a47ff8687315112a604680352d5a129c12781ad10d259f480b805b09523c84c5e8f3a895307fc343935109511f167d28fab1f6621a49a88f468ecb02840fe84310e6e1a3c3cb87490f664ea436c87651f4a55ac7d547658cc61ee41278ccd0ec6173c2e2855913ee1d923d9c68f0e6e198c04694f68e9307f4331808d29ee3bcc0fe8663011a17142e793a912b2104c7728279234253c43438ef9058a3c0429e86390ab21d22218c79b0f2e1a3c0fe87370cc602343d98939126e4ea43998bcd08621f147798f01082609d477287e11dd11f165e693a903fa198c04687c512da3e447cf841304ea3c3c7a287e184f261aa3e2c1fd0e2e4ea43f18bcd0d1e198c04687e10fca07e4123805f2a42580417f87c48fcb3e44794841300f652ec78747e38cc602341ce8397050e0aa4a908f91082600d478798bf2d591f863318f9f0fc20a1ca9047e19f963cec209807b29763c823e2c2870d1e1b64bdc93a90cc61f143a989fb12611f167e68f3d082601eca5d8f228f6707f433198ec8f371e5c34781fd0e6e198c02e808d1f763bd43cd94e1011a104c78a82792a7653c47ed82e504ea3d323cdc0350d1e1cdc331808d1f4e093c9b48939127e4ea4a8784132d5a3c5425398bd1e5e016cc5c479783fa1cdc331805d011a17142e781fb1f763f4c43389392752256420988691e2a3d3413c935129e251147ed82c50a7a18e43a4c4150dee3462376d3a931c118ee02385cb072e5d0c2d6d881013910c62e585cf086112a67108f44863701747dd808d0b8a173ca168fdb04ea3d342ac980e83fb01740fe989d1fad0c66b448fd883fb635c9f387bf0f765adcc4e8fc7201e1a3c0fd8efd006a07f47e3808d1ff208543f09012842b516c9ca943e83fb62740fd8efd006a02343df87bd03fe638c1238f9b0d6a573c3ee89f305fe0c8c7b79013001e3fe42b5951483f7120c9aa40a1abbe028457b8fe681430c6c7e0805d1fa2635c7f28667011a22940508fa900ba3f44c6b8fe506363f04333808d0f7e) (q (ReplayFast.packedGroup 6 0x172c2e78589000a622c3468037058a1ee4c6c8f011e063be477a86630ea60ffc2b3876b1cee2b74764841712ad0176002803707220e6c17b8141011a1ee43dd80bb2d52028c02e81bd062a326c72d824f2fc25524bc643159f661ee43dd9549282d0176002803707220e6c17b814102ca5aa4051853931161a34162808d31ae1a8c35286a900ba3bc47d38faf1f563ec47da8f8f07fe1b6445c81f911aa3ecc3358753126101761cd83970d4a1aa419a87bb0632017418a8c77167631a41a482ab190d0c662e585cf0b123bbc7818ef51df20c0c2b38dd2862b1aa4352831b048601847cb8fa1035a575a0dec39107360bdc0a08fad1fee3bec0d68b9c831b219c48d405b8a72021a01ac03500b60014c45818d037a1acc18c8cb3000a622c0de86ab0d62016cb418fd709ca403a0dec005311602342e585cf062a06f465e8c9b088616220dec315000a06f402d84fb0b96173c19198a32d0611fc7eb900f0b125a82191c18d006a016c002988b0d5e0c66b418f9b048a3eba18ac3150aca0c8c18c4315800a016cc60418d862a06f400286890b8a173ca16818c864706f4002847f27910c6602d80052d063f5c2b3800e862b13ec043800484333f6480f85671ff507ee3a9955b29061daa01ac1bd00b6001401a848b03f507f6002847f26a907eeb419004837b016c002970f2d063bf407d8f1c822b1e4466740a190926174aca405b80b613ec002988b31465c3c35d80a10916635c3518ef51dca3bfc257873b09ca398a050c4fb0b961714316800509f61aec3dc87bb10420454040d32b1d99016e04184fb000a00dc162988b31461aec8af81bd00b61cec02e84970d5a020202ec6a30d4a1aa480f8ffb1f623e740d689f880b7001427d86bb22be06f4b8798a300ba622c34484050b9617140ff80a131ae1a8c316805a8143020c3df85d10b96171424b8e2128b24ffc805405d89f6172c2e2862d000a5c3c00285c50ba2020c27d86b90e8a1ba43dc87bb09be457c0de882100ba5e3405041bd800a1a2402a85c50b9e5a4a0c6c8af0ab904563a28747201902863dc87bb1996332465f8ca7100e12bc79240878d76457a040c7450e76401a02dc7bb0f72208402e8f2500b612bc731405d8f721eec76c93292861016e81084e51fbd00d627d98a3000b016c27d8005010600d4c6b805d0932549a02ec05d006a635c002805b09f6577c07a80fb1e6a62f478d405d80ba001402d84fb2bbe02343df87bb0e8a198c0408f91048e5a4408a8937050e1ccc04384af1e264684c5e86431e5a25b4208408780b613ec0de408180b601743a2800509f6577c04684ab31a24ea449c96910102093c7c78bcd03f90206046800500ba016c3a2950331a1017610c805b00ba3f1c2568f1d000a13ecaef80f5317a3cda02ec005010600d4c6b805b09f6126401a98d7000a016c27d95df011a323c57b9005048e549c7cd403580b613ecaef805d006a2bdc7eb403580ba3eec01a8fd500b613ec00280830926577c04687bf0f7612acc688c8f2752091c49c8f933006219c7ec4035800a01747dd803500b613ecaef808d03fe19f410c8fd70cda12aca2988cb128a0284131808701023f62043c73b010d028602e8fbb00b608647eb84ab000a00d4046866d28a6231c399867d07fa1efc3de81ff2256538c00c865f0d4a1aa42188fdd1f263f6cac382e71f4d02063df87bd0d462a9432f4005800a0174c6b8ef50b0e098c7dd867d00b613ecaef808d0f7e1eec0ff8af723423f5c78a866d0956104c465894501021cec18c40818f7e1ef40438fd90d462a7c32f400580b601740028ef5031a03f478a400580b613ecaef80050102028457b8efc814308640508f1d031b011c02d84fb2bbe171439a40a1831a07ec10c8ff903fe1ef43df8407201e1ab432f8687202614f4050805b09f6577c2568e6e8433016c27d878c83f7101c3df87bd03fe3f1c7e486830d5a197a0c6c05b09f6577c0c68af71f8d0636046868f00b61cfc33386c112724ea49068075008e101c27d95df03fe2bdc1c885c51e3a063407b8f36814317142e797b726a21562040c00500b613ecaef8af720090016203805b09f6577c3df87bd0b8a173c0ff8005010202847e2900709561ab432f868720123fdc2ac853d1fee13ec2e585c50c5a187c73540a181423f240ff87bd0f7e101c356865f0d0e3f2c02d87450cc601d404685c50b9e3f0c2ac94071f221a54360893d27a607ec7d2824512e63d9437e8fa507220e6c7a597bf059661920fdc05b011a603c7a5861f0a82067c2d840a180b601d427d95df0b8a173c0ff84ab03f63884343855923ee40740508ffa83f707ec02d84fb2bbe03dc07e8f39317a3c7a0fdc05b09561d14331840709f6577c3df87bd03fe1ab432f868703f607f67cf85c50b9e15647cb853d1cd907ee02d84fb2bbe1a540fd8245195107ee0ff87bd0f7e101c356865f0d0e016c04681fb29c251220fdc08d007e538404684150a7207ec29e8f59301e1f120fdcfab301e3d42040c005080e016c04687bf0f7a07fc77d8eff1de61ab432f86871e020204a3e89392752622477c40819df61a54777808123ed001602d808d000a3bec779868f03f63b94191920c83f7016c77984ab09f6577cc5e8ee709d239920c6c0a9290e0264015812b03a500160c6868f00b61cec36c84fb2bbe) (ReplayFast.packedGroup 6 0x132433f842b0aa6153c3e895e50c4e1482018ccc11d9a1afc72a402f80825812002c005005e016c017803500ba3ea47f1800531161a3401b82c5011a172c1cb839b0b9e00c47f298d70d4a1aa47e88ff10b120cd4c4783212bae0d5c7b481ad1e9e5ae477b4031805e00d402e8fa91fc60014c45808d00624d447a781a5010e3fb435686af0d563f44c4795d71fe1021e01a802f1fc601747d4803126a23d3c0d28005006e0b14046970f2d063c5c7f3886712724fb40e38124806300bc01a8fe3000a622c01b82c5011a3fbc33280311fda063401a802f011a0014c458037058a3f8c7f78665072201741cd82f70d723ea43468939126e2564a28876b0ea63fc435886b31fa23e54c478321048a08aca378f6905fe1594b5c8497314501760178005006e1a242e285cf05ce22bc2ae808680631ab435786ab1fa2623c0fd8ff0805f00140fe989d08f6068c02e8031032e051c0028037005e0b9c9a8988b011a1ef41c887b907363b0434682c50f721eec29c82751982333c6668807062a068418c43159dd23bf478281a52a7252dc49e83eb06b909d612782451dd23bd477783570d663c0a0fec1a300ba00c40cb808d0f721eec72a8e5d1936396cc75824f100e3c120d1c00500aa172c1cb8489245e16b202ec197028e001402a808d0b961ee43dd805d091207f404e80bd00e2395472e8e5b2b4a63ac4038e531fbe02862b48f7680bb00c40a38005006e00bc1739351058a622c3448405011a1efc2e885cb0b8a07fc02e80a131ae3884a2c8f531df63e6435e900a81433bd47ea84870635017600280a1017a457c24384cb00b902860188147000a00dc01782e726a2622c34682c5011a14e419080a1090e3d4c77d8f6d06ae402c35586b3200e3e6412188f9286902860188197000a622c04687b90f76395472e8c9b1cb6201cc75900d0d525e0a018c147000a00dc01782e726a2622c0468f4701423bc401881a31f5a635c35286a9090e0c6c7da9891017a14e4aeb40a1828e001401b802f05ce622c3468055011a12240519355013a02f40c38fa700e214e49f78f628063001401b802f05ce1a2404681ff1de200c47d38e2108f663bc7c74031805e4d44002803705ce3d1c7788031028e068c3448405011a1efc3de806101423ed445c95d711ba236c29c8851127e457c271809309923e3cc71946b10ce3ec2050c02f26a2001401b82e71e8e051cc45808d0f7602820cbc147000a00dc01782e726a2622c046987b0a7209d405d8489090e11ec57b83151e8e3ebc7d68ef11f4e00c40d180612bae065c7da43158a721864162831506463ba477a8efd034a0d5c2d88f0312221aac49f88671dfd0c8e0d0824f06334d745a243159ea63bec7ea81a500620184aeb85b12016244c35988512cfa3e62050c6b31f1e138c12380a084eb172c2e28195874a18ba0a3c005011a051c0ca851f09920e947fc86d520063fdc3a18e56832b00bc9a88f51000a00dc1738fab01761224243847b04e9051e0178005006e06543b1803502ca02340a3852484eb3be47fb8fd315ee0684018824f315e3fe20a3c1470f721eec20f8c251caa397472d8605100e4e8a0cac005006e00bc17393510f7a0e443dc839b1d8100be00286890b8a1ee43dd85cf005e22bc2ae80bd30f6457c24484870996132402e82751ffe3fe44108195200509d6002803702ca098c0178689115e17142e7855d30f602f4244848722be129c26584c900ba11ecc458405011a09d478098d90f721eec41081951e0909d6c5687bf0f7a0c548098fdb1eb2198c0d19065048e3e7ca35827520390c56c5682c50cca03e47848f150a82068c03081fb20ca3c8c12386b31e1d06563a195e080bb629477d402f800a622c3468037058a1a24202808d00ba02f4c3d915f0912121c23d84cb032a3eb47fb8efb1e3606b401783151f32090cb3e90ef109a0a1c9fe843d05610c567ea8ff70f7e1ef42e587b90f76173ca3586b3200e162480588210ace5a948064195800a059402e915f017a129c23d848930f6098cc458689080a02343df87bd0b96173c0ca8ef11df23bd4c6c8315048a3bbca3586b31dfe1624781989f31cd0c5678086651df21a342e585cf2c060c5449c86ab12865aac77f4195800a01748af84cb099202f423d987b311602340ca824f06323ffc7e98f190cca00bcc5d4319811a0014c45805d30f602f423d915f099613240ca824f0b96173c18a86ab0f721eec4108cb3199e333466398f50e36408218ac589197232f42ca8cc0832b172c3dc87bb0b9e3eac7d38f111f5e00bc0cb8fb50b1220842b38fb70e863b1202ec00531161a3401b82c5011a14e402e8489090e11ec0ca8ef11f5a3eac7d98fa70cca01840fd8fb50d663e3c1238961126e514479581bdaa2e3d8a0cbc68d0d561acc7d88f8f10ce091c79581971ec50656002805d08f6121c2448391006e0e6c17b8135028214e4c45868d011a06f435586b32e1e0c540ca8f011df23bd477f8eef0cca0c841228c331dd662ac7734195849e1acc5a281ad032a3ffc7e98f971e323dac3328750862b0014c4586b31fee3bec7cc81ad04862d120dec00500ba11ec2438489006e0e441cd82f7028206f42e585cf0b123fdc77d8fd5201606b42b38bc6837b001401b805d083e11ec244839107360bdc0a08539037a093c0d38b44837b))) (q (ReplayFast.packedGroup 6 0x3e343df87bd072217143dc839b0b9e12bc7d1823d13ce196c81386a50cbe19e4ab7867b204a1564c78465b872e0e6c3c48335289d12bebf886d1095d195e7fa86571f9e119c80146579fea195c024900308b631ec7ef4657a01a11cc801441b800a3e3432b8fb7049208f47828fa3008a106a32bc0051f1a195c782824d0daa403232bc1b5014519467e7901b000a3e341ce85d107221714792828509c209949bf44afa0363fd40028f8d073a17441c885c509be3c9414284af04ca340a324c52d0ab118e63dd88228aa70824134414d968a31d41a78c8c8033053457881f5003113ae47d88e2895318243db852b0bae1894491933d12021fa43f3857106fe13aa205c56f204d101e30787d8880b17142e586308033006453643198c2e0c6a0fec5bf2e01006632b814d15e21b2c31c814d15e2006499a81fd00320aac0a68af1266a5af41db8b03162e289437e860507aa1c744be86e9063217f4b1e8724864318143f5431b90361ff2014c8072bed009e18b839e8033006432b4021849e092c83840198ca2008400c86a3046d0066b6886390ca2196c00c87a70e59006631c96d10032192410e814d15e2009c01496bd0d9500a657887430df6194432d87b12512484c929823d13f9009e31c96d10df6194432d87b107b60064324821d09520c6c0148021004e0d94161840b01d61d1c1908e2526221af41dd956686430d9429c84070042101401383212426494c96b92b50aa619d40da802f218a231c11f951c8e8f0d94b68814d15e219443248407080a1d0c2a986cf0a4e06d424a45538c92196c202855288175b441ed814d15e20064202840b283e078c9ee81b10b7e156c39a874395a216545704735a18a03cc8ad472d86c605c419c46a38ca20084c2f95988c731a8cb7786170c711c9671285908e271814abc46fd9606202c58b46edaab2051a35ecb1114821d9c56844a98d7a12a232bc14d0dda2bc2290d11101f242da18dc14d15e20c6c2e287b90cae1924386966b0a411026410893286371ee40a686570c921c3418d83910b960e5c2e280210812101437e84e12fee149cb4281e103a606bcbcd46fd829a149235dc3d50e42038c98c45218cae1ee432487130b8a1aec2908fe68df7294c58b879115c11be62f0852b023625d2290c521160a285437a8aa88ddb07c44d946cd8556087218cc31916211b06c4d987e8d47195c328872b029a2bc43dd86170d821a8c365c1eb13ad1b06254814d0a4a1af63288649080e1014367848e8d77102420284fb09b207f2357c8e5124d18e69ad86388d4717ec9b6468786be0fea335c4ff2be5198e8d0905e8c770f1c0eb46398ca2196c3d687a90c6f0fa4b2d44b9ac2e1bc44bb88e5097116b641480b88aa7157c3bf8405081617d42ad454f89fa24a20e4c4b30a8a0722274c7e9099b509431244ad90da5b0221ec0ef01e640c21aed03d01f243720a6c14d0637192432886ce862b1c6c80741fb8c1a16220a6c4a9029a195c324840700321014013848f0a3e0c6c3858b0306ba10f452d8a710de213343dd81fb062a17c406b84ad1381133652f86570ca21cac53b871b263e403c18a443d8a3e13ec21e84cd079e13a45548ac3093a1c6c98c80e101c653441f28a2689d30f3c1d381ef03d213a454989cd1346585cb1f897b146227c446195ca89d30e9c1e7871b2dda55b44c489c9133e230c308935b2c7e0fbc5258a2d068627b2266cb19155a2b1c1d385e50de21274b0b973503d225dc50d89e111ca58cc9e0443d83f600840138629288254cc06f435d9006053418d8b030886200c1ae8a71100a282c53b435d902607a44ee431b8bde1ee4204840b0c22174a0a6c4cd0c9200a401080190cb6009c1ae8633087a5b5430883db2f8654cc31783fb097a17bc2f5831b076e0ed40a687851622192400c82210a4213a420292c124424a448cc8a3489d32c0c4028b1689c744b4077916086330c64581443d86ba0e962f696ce86bb0c841ae85ed074a523a1aec321080e1014271831507e6207c32b86490e16207420380210032196c20280272daa61a4a9984a9092a03ac1558099035e05cc043843d0efa13a41ae82190a422b0c58c871b160914862908a9f0dee2832290c6f10de6280a274c407080a56d47eb44cd8642101c20284cd09c7123c54444cd880e006420283f9099a12549ee9868899b0c840108019004e2a0cb6a9533097a2a3c308862f0bde17c42f6831b1516521c4e28a790de22014256c0c1225912ae306858a89530c84544444f87b64f4218dc6570c92133418d44438c2217c4317443d880a102ca39443187ca596a20bc5bf03a510562b790ea864300640108451013a101420383210822114432886490d991046b1a846308f211bc94f435788aa11848504321880a101c22886510c920c84b4586cd217d0c86324865108a2101c1ab845506410d7654c8adb0de22b921abc6490ca21144202909f080e426c23086cd21410c8e23690ac864311b436690ac863717bc38543198de22a9218ac4090816189c31485d285ef119c22a90a884eb17a4ae1968e84570f940f041fd954a13f455f41fb8f76183c9b64125838e067409241a38c86193438741a18ce601048ee9870832f19a4362418d8ef256120a3c3b10de6176c3e6408d87725b2a043d4633089017633f87d129b1016e3368412806b) (q (ReplayFast.packedGroup 6 0x12bc0028f851f5a0e441cd84d516360bd480482c916e606b47fb44d5800a3e147d6839107360bccb468f52895f006477d8fd500c200147c282490b960e5c7e286c115e612067a9810701f23c6c025802b0152078a226c0a3081611347f280051f0a3eb41c885cb072e17141cd843f035e0bcc7a981d31fee18b4163861f1b2a30244a381c708923c6c80597f11f320cd41818d84889b00141c8839b0902634c03a9007095e1134179813d013912be03a80051f0a3eb416396291ea511367fb83910b8a1eec2e784af035e3d4c0e9844d1f8a156c29f8daf1b6a1c6c6d244afac5206ea240cfd5000a3e147d683910b8a0e6c2e78ff7087e06bc1798f5303a60b1c2268fc50ab6115429f8d92889b3d4c0028f85073a0e44024967f032e40142658f1b050a071c1328be8887f172c1cb81e088370184231941888170bb4032435b800a091c1268f7885d3001433486651f150a06c62847708f23f8a0ebd00709ca3f520d0c0051f12093477f41978b8a173c36440a18a721e0204fc20f0a725ad2035c06b013e35b438d8d70813f1c8438f8ec680d73a546ad871d1d2101960028f8d00ca3f7c050900d03ae106c7ae806b1f9e19d4801845512fe231ca28809f1f4601b4a37955b0aca0a04813409f834201947ef80a1201a075c801841b1eba00147c6806b1f9e19d422a897f118e514404f8f050a7e173c2e2855b06b6065c2a18f770816392204fc0051f1a08fc45c8fa3240e409a035c01900ca3f7c050900d03ae068433d938b204e1a7420d8f5d000a3e343df87bd0b96173c80185890ace0ba40358a7d11b2197ca7f86a91f4608fc0368f050092027c7bb83072b790ba680180a1201a01947ef846308b63c14c6f8ff483af028480680650342172c2e781d72f12525c14041d780ca172c2e7858903ae32f2140c7bd0f761a943d341d780ca3f7c64d84371965065e2e585cf032d01aea37843f1f4601ac1ad8f76832f0d6c9038592814301947ef85cb0b9e400c2308281034200147c680a1048209347d185431e0902860328fdf200611840d087bb240e3e8c7c08643032e1eac17f8325014248fa0cbc0651fbe075c810900308c200147c686930342172c2e785650b1651bc26a819700663c120ebc0651fbe400c3de85cb0f76173c0eb8fa322d201947ef900308c2172c2e78281a04e162464a41d788c200147c68669048201b40eb90272d0254bcaad41d7800a3e3412084610d79065e0028f8d0f7e1ee446a88db27c224fc495819704c61cdc386901a80cb00147c680650502403412081d68503019420d8f5d000a3e341c885c50736173c35386d3204a0bec16682811f9e15842a28db0850300647ae80051f1a4094166839b07220bec3df87bd0b8a173c33d865f200615742a08a3280cb400c25790270b960e5c1cd85cf00ca3f3c1408f770b1a15ac8f08fa3067a0c1c6e9846d08de40342408f0485030194257902705021fec8064281800a3e347e78675008206843de87b90d2211b410a8715287e40947ae893905d2041c0d893a90f2a00bc0258539125e1942032c4af0342019435a86a7201a195c1408479089a3c12140c4af00ca1ad435386571f460a043518f048caf409c7d185cb072e0e6c2e78f770b1a0cf42b583071bdd01962579027000a3e342e585cf0cae403433480652d0224dc39986cb1eee1634a8f91e11f451b2e257865700ca06843518f0505021f747d14281800a3e34813900d0cd25a04019893f2a1e017c14046a383421136024809e80cb12bc8138657201a1a440d085cb0b9e11e42398f051fea01d442f967f05fa1134810901b1e7e1634b3b95ed126e3e8c399828900ca08a232bc7bf0f7a19eca3d93cc895f172c1cb844903c1075ea938fa283433edc0eb8f05095e068480686a30cae00143658f8c8d47409c0d0900d095e075c7828fb7000a3e343518fdf2b9e3edc0028f8d1e0a0924a448fa28d4719a4124803308ca5afca728dd7068a4de20d0cfb7000a3e340eb8f0504920e441cd9003035a1a8c81386d1204a0bd416487531b2e28f44fc81a108c63e8c7e78fdf0cf63882368c0190d46409c0eb8f051f6e400c0d680051f1a092401987bf0f7a19e4368865f30521aa47ef96791f451b46351902703ae3c147db9003035a12bc0028f8d04023e8c18189f9148a0b1c2378f5d16363f3a351d789095f075c78286d1201a12bc10086a31fbe38840028f8d1f6e00cc12482ff0df611f481286851f9e11c48f085cb072e1e740f046fb83ae3c147db81ad20051b4625782010d463f7c7108fb7000a3e340eb8f05049200cc33c867b204a3f3c220887727ca55ac80146a3803212bc10087bf0f7a1b4480686a90d46197a368c0051f1a075c7828fb70d97069cb5f44af85fe3edc0028f8d03ae3c14124839707363e8c19a833308923f7c46484af11011a8e7db80051f1a075c782824907220e6c33c867b2ade4094c4b82c918dd195ebdc8fde895f543c41d900283af172c1cb81d700de62020ebc4af1f6e00147c683910b8a0e6cab9809d1e4a01147ae82f303ae0b1c0e38bdc895f12bc7db80051f1a0e742e883910b8a0e6c20d978f047a3d741798fa3058e5fc403986d11e4a133c80d828509c260fc7e744af800a195c257978f0d451af63558f808d473fd42e585c50c56400c30f8c96895f006432b8fb7000a) (ReplayFast.packedGroup 6 0x173c17a8d97013e549c72291690b12394c0cc8337014106663dd8e5d00fa57348fb81a10e36395a050cdd70f220d0c7da4065806a326a017c0350016018420580651f86549c0028f831f56092c33487bd0f723f4ca1c94e5058a120449c93a927c200bc24f96af0a721e1433f820d1ff1019601a800b00c2102c03281990cd202847d28fbb04961a4ca728939126e24fc9f094512a1e218ca8b883b1e963d94ae68ef28143172c1cb80a11f4e06b41268ef100e6028c0f1935b129906b634986690622539438a8ef1127224dc7a381ad28a206f2050c6690f7a172c3dd85cf04960b840eb80a106223f6c13280410cd21ef43dc93a927c200bc24f96af041e14e416287850cfe3f5c106c6f50dee3962050c6690f723bd4780943929ca0b1449c93a9014200ba0ebc24b0cd21ef42e587bb0b9e075c106826592725a048b48fdc841b352c1068f4c83af092c6a582e10cd250e4a7282c512724ea40178539041a5fc40eb420d8b960e5c0d681e083af1ef43dc8f591e121e14209867f1ea906b608381af008a1e520ccc0050ba2172c2e285cf1efa4e6433380051ef6172c1cb81e103c62eec14d8eed28564d6cb7b4065aa4e002a01ac00b00c200d420580610016019400281991f06092ca9386b91fa61a4cc4c863f035a4f8449c967713163fea0d6cfd30d7262640028f830ba2172c2e285cf041a5fc4b63419980ca001423c846108e6549c7bf8ef51fa2092cb3f8fd713163f64347967712724f8410697f11e290196a939894806b549cc49400b80c2102c0328005073a0e441cd819900160ba414081d7066606b419a8eed1df23c042368ef30d0a2c6c01a800705e63ba477e8ee5050a099219ac005073a17441c885cb0b8a0e6c2e7847908e23e0c7ff8fc30d0a2c6c01a800705e63d447fc82852d8e0996163826518ad0cce7d584791de1075e77784791f2d06b6002839b07221d8c17a8199072e06b47768ef9059211840eb8ef508920ccc775830118d906b6002839b07221d8c17a819908f211947c18fd30066120422081ad10de1124399831f1ed50ba6030840b19360666002819909aa3dea0ccc005049609147bc4197ae76028a005c0610816019400283910b8a1ee43dd839b0b9e0664174866909aa10fcae682f306aa195c0058fa11f1e3d143488863034a1c5443a93e112aa3e449e9893907d6012434286c7104e567c23086190a723e4c2c685aa801710fcae6839105d20d5426a869500163d1c320803d0092065c342944b2b3e061c997833508e662547d4988331a6132c7d88f1127d259da19ac5390cd21efc2e885cb072e1ee4ab181e3127224f49f093d3125616c413186192faa536cc24400b87360e5c2e787b90b8a10fcae6800507220bcc32b833505d20d5426a8669073a150c3288f5b001601240cb944b0cb611cc2308f4f1e9a59fcc6984cb1eaa3d5c1428f090e6e0994676465b872e50147a6965b2791002e34a87bd0b8a1ee42e78f4b0ab611b4a1b800b0f0a37646ea867f0de23d5232bc78129ae156a328c7bd0f721eec17f830327123d6a1aac00507360e443dd87b92b9a0bcc26a87bd1f563e5c7a88863058e21d49fe835505fe0c0c9c4900086ab3eac1ac81ef06a91906002839b07220bcc2e287b90b9e156c3c045438f721eec0d2895507d6208a174c00507220e6c7bd8f831ef2091417482f3163657347be8f5f0cce11b48e342e9800a3de434a8f7b048a3e0c3de87b90a863d7cae68f430e2a0ba22c6c5652029150e00287bd0f720c04034943705d353547be419980c2102c00285d10b9617142e782e90a863dec7c18f79048a1a540cc809f2b9a3d7c1808069063e50dcb5887331efa11cc230893700024e6436198d32cfe3e2439b8f86833300147bd8f79048a3e0c2c68f5f03320c04aa8458d800a3e2c7c1839b07220bd42e285cf2b9a15747a185411b61150e205839b087e573404f806109aa00141c882f518e9135612582411f1d12067d582c91ffd06b61cd8397066a3eac7cb81ad20011136226848119b21bc466f44818dee1bcc6ce444d9b42338c37a8dc283af3c0c0028eed1de20e5c1cd8eef066a06b611e967a80c31b54030409f800a027c7bd8f8b05963d0a04fd46105920b347a34061803200147c2840b1f5a1efc3de83970f760e6c2268efb049200cc0308f9900be027cc6a81ad20160cd4181933713ca321443e93e1088240240eb865f0d5a401c9ff871b18f1075e3dc8c83000a3e1401986610cfe513480286f318fd06b63de83970f760e6c22486b106661ea204fc40b089a01847cc80051f5a3e1477d8249072e0e6c32d900b013e11247b683332b15027e2058fad089a01847cc80051f0a3bec124865b20161eec64f805f00663f5404f84fb19324e0c0d3954c813f1efc3dd938d1fca075c64840618b960e5c0f08201000a3e1477d80331f5a09240fb8391073601f403084491c42402c3308ff7013e11bc7e286850d02262c17a9009200a401c16484410ea628fc34b86d90c81027e7d68ff7000a3e141c8839b013e3f1434282f520120b246cb409f803200147c282490b960e5c6a5848080c301f410080051f0a3bec0198fad04921ee47ea806131aa06b40c3809310964ea49f08441201213547e28675013e560a26ac0050f7a0e443dc839b095f2c6c34282f30efd06b67d698d51df6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c050402b802e00aa0acc0692ad1015602a81588ca716fc0f0464b87aa4d4a283c5c70ac1138e2f894fa887b5bf483082f8840b4e3c1029255047e4322102c24d048241f2101c6f30a0e176c9a14201a3b648e48f6823f2131064e0459036804b176caac95d4803f0ef48f2401795fe005c0c98b0c802f007c1028017032600940f489d307861c9c41141ff91c225443a5401f802e1d940c98017040a1d1c13186590c96080c0ff83c3266a1c2c142801f017207d405c8a570de2406c3b79376803f192c32c870b14d20e9c05b8201003e07fc21e82c52c7e259c55086f10a2a5b7c25c922124be435c1208041042207bc02f84712a2110f6534843d0de22a8221ec64b0cba1dfc99181ef0dfa4cbc4d7431587ce1e12102c017056500965348017832608141fb8315076e0ee432586590e1a005c01280d5003e03aca6980b91022138c0f5843c862b08141db83b907ee0fd40c997eb0e861964325870d002e009406a820103fe0c54438930c862b278c36886f3225908161ed93770b9608140129700840b064c325865905561c341ed87db040208149bb85cb0ca60c543f286f3142e5eec1508a050e361f8a3f2c7e51f3608f47d743158b960aac4ff89e32f761bcc150831513dd194e0c9864b0cb20aac38683f90ca6406c37989e290e31bcc50747db900a081458946538ca6192c1008fa30fb60904367900c8fc71f8c7d8823d1f3921a61f2878c90cf573cba948658bf21642196c32d064e0e7a41dc1ff0056096c0d69531046d20b608280631059105e20b81e08e1f195438741d980ee0762019c673006620ec164824910e1214634488ae83b303ac0ec866e909b11ec17e45bd8bca12742de484b8dee5f92056c0ad098221ea424c3c72df11fee00a80110309127e2ca849e86af118c1ab47f5868a5ffa3bac68f2ced1b4e2f595f08643202c19045898da61622324c5eb0c9106361e0818c898f17e43ba42118cea084212ec39504b909f6263827c8e071c0cb7247e5800a3e1a3f1c0051f111f860028eec8fbb00147c247db800a3e323ecc0051e19051e40881468f8b1ee46394311aa7a0c423e1c7a12e9d10661df84188f67181cb9f47ad876222ea3d4c3d526751e761e297a884bb0e7412e4613998e202c667431b8c260eec1ee81559036055418d479b82765c4a298c5310ab51e5eb7088aa8f2b0afc0b594ca8ca320643284205840608143dd83dd073d1e363dc98508ee3055c15b95c48e8f204c5344743900a2c4a396d335055d1b7637488292bf5064e0c9877127261d1c40186dd0da61cb41f398588e5b1d1c0c9872d0e851d1e0c9874714d11dbe532851b07ca0fa43c647478ee21b4c396874703ea0f941f083e92c7a28e45108a4d15f20e841a09455117a4cf43b742d386820adc169478d94e628743898a648dbb57ec36e476f95664e6c5104743900602e43b7874314c91dbe40b880b14e51cb639689af03de1e52396c771078e17bc3c685910dd21e54396876f0da60f2457f8b132bce2aea3cac795103e29a23caca690ee21b4c1ec95ab05591e36325865d2c7e31f23c2c60f0f311dc63b281938f72064a3b7cb13101a2bfa3b2c76514d11dae40392f68ecb07a44e9475184823bba3a3c1ef0e8d1d2615b93208e8f07d44d44743901e2c1a396c8192ca11c9e3dd83e926ed18ee2fe863a8e4b20143f547158912157a37ecb0d147a1d9c566419387b60eec9bb41918322067c0d481ab208906460c8908d033a41220c8c1a7033645d20c4c193031206440cd91648313064c824818920ad064e0cf81a9032641021bec97712f6222c461980106fa0fba37dc5ed282110f64ec86f313750d7621e835c8dbb005c01280d510ca602a36cc51f0c651b4e3dc83c726ed1b464f180bf13711b2e27f958e8d931de4a9546c78a3614245d945118c3214449928ba48a23141c2888b9e85ef1044bcf82f70d870d5c84d40d78036004406b402787b61844bce98692daa1ee41dd9619103e0fec19880268d8305049a246bd8f6a178441a46b587ca5342356c43709ed1aa61f2865682ab05543eb46a3877217c480c869103a509960f1979d04c91a5e3d1879f01411a46c3485b12da9197e307881d07ba1f5a32dc611123d195e30894d100320782328c60f0bde1f5c0aa87988c8317c4b0f463f812e025401545b18152012c00c458d83c60e2c0ea45898bde18441e381d3203259b4a6881e1015200620aac6ab27561b6c0aa454380f64f3a26ac6db0d5a0282257d03f22a9127e29586010ae512064a5856f26e90f8e02783e308661a142c8427d8dba02b42524019803209f2046c0190119112600c97dc887f0064b75441980325b32209c0190ee1102e00c8a4e879b0064b9243558032546a042c01901090cde00c83cc866b0064393433380325c42188c01926150ba600c971885c30064b8a425d80320972140c01926c9099600c96ca841b0064add4181803206020ebc019277506f600c93bc835b0064a3f41a180321dba0ccc0190fb5055600c81548143006432f402b803200aa049c69500be19a41248033014258040cc8093068a4de4ab141998cd21062050c6950cd209245404065a79a19342524061904202e201ac52b005f17844ba400b805e102c00287bd07221ee41cd84af006a1eec72e80650016018420580050f7a0e442e583970736) (ReplayFast.packedGroup 6 0x25424aec275150e1464580495b8a1e2b7a27fc40308021edc3048914804f13fc5358027159e2c544a4c81d0bd6587a4a1c65f0f1212f438b8abd1257100c1ff84010c0e13bcb2e85709237207458a4027804e241649589508f0f17943c34027804e2544287986928c6055c5678adf14a25ec430488dd100620fc4c192f6804f25440e187b70a1e09d45438adf12921824c34802702ae2c3c2f4878691931edc304878689d7177c25b84eb0a911fde18387f68a1f256428745e787fa10042f295c32bed143e482860d09fe09d41fe84030802179c48d87b7119226fc52a8a590386143c06084b711be24543058a5c9193246c3068905119a27540f3894311925b444da48c9900a2324b68899c923713fc4ae891b12b6250c4ea491bada2246a4aec9bf14ea079c31b899892b7183448285e7097a066440e87170c6613ec5878aa307fa0ffc20086f1096a237c55e93af12af50f427948cd8bde207c31745e78baa18bc27f88cd103e26fc2f38a58919b23344ed85e7154d241630685ed0c5e2c044ac880309fe241440e96692da2256c48d89571396079c4d0491b9236277a4adc9bd03ce265a482c9bf14ba079c4cc86372cb629d41e4890492b31a8c4a8495787a624124a8c4ff14d5250e0f396d113591e1e20183ff0f0d06562f681950c5924f60eb802b0852156a3cdc00b0ba516ceb2e857a89ff24f458084ff04ea100c1ff84010c2225445438aa3157a250c58a83e92882555c31b80e102ae2b7c30387b311da20fc2bd85730f12165cb6188012b822b3c4018717161e16cc50881e90f3627524a8c5190a1629ea4a6c447279e190c008842e89ff13fc580494b885e19224a4cadf0b3e26c2354c3c3278203240e980cd0d51251e216842b002254d24a0c3fd080657543b3945e9277165c56f48f98c162ac2286d5430a9113fe28681e9094e09d447c893b13be0f3c40684ff139523e6286858907d20f2425382750a4618c44018b15120a2af227fc3ff080213fc30588f92b611436587827507fa100437888130bca0e9cb0b897711ca143425a493b8a4658ea286c50d09fe29ea49ad4fb0c66233e2f7882284eb2c0455e82751286233c3e089351281233e467851f154609d449d8b0e928b17c41e193c10b62074a49dc3a70bca204c49d4943879e20344824941961e2c544ea83e90b1124f60f789b0920b56c4477890492770ff420085150de2570cb0b48cf919e24d60f48274919f233c4ea48db89fe4c623c3c899120615ca13ac2750f0e29ac46ac81d0c651e7611d85488f0f09d43ce8a6b161e24ac0e183b30c221e1c31988d91006235446d860b1602232454847878c221e1c56749318d46277a495c6a313a9241630583ff08021c6cc1b48c987fa100428a88c88c6318442f886308f3b2464535427589f6147c3ce8275120a246640f85ef2d9d24161ff840114ea296452e8a670f6e182c38d84ef11d621044c289050bce26fc2c483c90886200cad8490591c20ff42008899096e070c05b9393137d09d61fe83ff080209d45378a7514b2297448c8a6684eb100c1ff840104ea24145538aab153a1a8c3da860b0e36271c27781c30bd25672482c3fd07fe1004b6a890501c2179c06084b711be4ebc27886070c162b9cb68891b83ce26da48cc5e50de21c6c30584b5298a13ba482c6a3120a277c38d89d084eb0ff42008ac1158a2a4455c88050de21a8c13a89ca8f3b147c27d879d14d62af425e87170a3e13ec1ff840112322a9c35196d50f6a271c07081c30bd213cc47588990c0e2a5cb6881e71339246625e871709f60ff41ff84011232179c06084b711be4ebc27980e12da9246625e871709f624161fe83ff08021a8cb6a89db13a203842f286f109e6531425a479d8c1e0ff41ff84010bde20640cc8a5914ba299c13983e901be1e744df87171402179c37a84b511be4ebc9a384f291f71c6c285931891f31c6c9fd48e3931a12da46ec40307fe1e442bd48db95560ecc1fe8b090a2a030425c48d58f6a100c20085e1122a25bc46a48d98bda4f0a46acb012c2e2a8a469c301248123362f485e5138d232e378968e91931bc413a45478a8e246245ec6152b4922ee1da946c901f307445d8815101e3b7a45dcc1d1c66201c71a48b9a51a4344121925a914b24d40a6428b87a20a2a44cc401080620d2446c88d068a0d246c7488d96fa0d045ca48819b763abc3b38ed290f70e8c1f74871878e56b23f2c6e9100657ea3f1c25311311f6e12996e9111a1eb200bc3dd077617e400b47c5a1b24a4c12192608f0b096c05a476f8ede423411f91e28edf08f412190668ecb473c124922c829700ac0a5815101922baa3a3c05105211d0e12a82a88e4f0e4c9bd470bab62142c9c04155859a055237ec7532a010556bb1820e802f005c0aa431b802e0c6a2d8c0170b6118fe00b863e89ab005c26a4697802e1a5a354c0170d51195e00b86568ca3005c3284691802e1a42132c01704c91a8e00b86a28033005c00c408d802e0232224c017089110fe00b843e8da3005cc144419802e1062209c0170825197600b8ae8879b005c1e64659802e1f121aac01706a9021600b8084866f005c19b4335802e0cd2199c01706650c4600b831085d3005c1744281802e0a020c0c0170301075e00b81d6837b005c0de420d802e08320d0c0170341066600b81988143)) (q (ReplayFast.packedGroup 6 0x12d4472897706f21f320a2c1450792151e997838b2cb50f260a288070c0a09d456785a12da205ccb2d966107160f241f285470bce01ec07580a903aa17042c694f88bcf201c302858f0b1b1e243f48981267e57540fa8a288a9f02a40dc9745008600aa2a3d66102e604e4afe9467037202a431f8a868a1f575451f414584ea26c42d18acf0c2a1e740f941338c2a14b409981450a1e59bc0c0802b088a22f2287c6150a5a17dc0ef81e30b1a06041cb95ea87071bdc2f34305a74216c4a10427584ea27541c184eb0a1e2b7c0f885470bb6201c302861503ea26641ed844f0f3a5e7407089a511322654199899d0a26189449193af060a26822a3c8070c0a5b44b2d838b265e07d42ed83fd0802298444c8a292bfa54f405b85470d5e29622a3c51314b1143e13a8adf13aa246c27c8b0e870709d41c1450d913e26c227cc615089e0f6c9c9963909af16c40f0438387062b7a24fc6030a9d0e0e58a84eb070629acb6881f113610e0e01381f503de2b5c31b89aa86ef14d40be813128290c161ff84010c0613c213ac9d509d6143c26b830504ea58e4300830507fa100c1ff81130276151c54a854911ee08ec48089250ae6055c27c8625100607d452c95ab10e2507a13ac50f09ae0c142899639022604ec9c980b704ea2b3a182c653060a0ddc275860112ae0ff420081f514b2144c1c186251252249450088e1078658bc25b43839006201c4ac8a750f12037c52e871712550dde275830530e65af432989570706255c1bb849f09f31424548449fa84216fc1ff84010ae20f6c0f1815701c2597c5484377b0e602dc1fe83ff0802144c25b88df12020ddc24f43838c0202dc1fe840307fe100454a8513096e237c480857306ef055c2b843058ca6255c1fe8401022604ec09c84f90f0e02dc4a18601060a2a5428984b711c22494312879711910c164a186010772255c3da83fd08060ffc2a4850d11ee08ec1bb83831202249473f849f060a2504312851314550c161fe89570806152447f88451006188c4998275149228ac182962c9287009c5648a9b04ea140455a44f9827204ec0138943159228ec53188991006202427c8afa928704ec09c89430226255c4ad81f514c1256e30083fd08060ffc2a488f7047624044928e7f0f122564289862492b3200c40a88072d8629d24a1c0271536296454a894314551e1e09c813b0ca6009c3c38a9b152a28ac44c8803100e22ac5554787827204ec0138787159228ec44c880301711e1e9cf85bf0c02144c01383db03c2055c3c385251fc1194e01383fd08060ffc5538af50a2618042ec8959022604ec569854904ea23dc05b80c31202284c2b983c302ae07d40ea865314dd25660138af512b261cc4a84959804e2bd42ec86010a260ff420183ff080202dc25b88df120215cc0ab81f50ae229ba4abc0270bb6179454d4547804e151c56485df1535250e40a8898927702142b845478bae176454a44d78a1e135c2a396bd004e0ff41ff932f0ed2564c1c6838b01965d04042802b2aae077403d806f104a203c95390b1099603fc966454789d617ec2a393350ed2281c0fa8a6128424e7c09580cb155e0214aab893115aa2324b2c8a1e8a8f13ac30089430bb618042fd83fd08060ffc200953d0ed207d42a38a2928424e7c08980cb127628ba2a3c6010a8e1d9c3c08ffc92872b4c4a1895183ea29ba4a1c7690bae17ec1fe840307fe1004a10939f0226032c560893b8a92021428488f7283e4ebc07084f092630f9417481dc913317844a045478f6a0ff420184010bc21d9c2a344d78a1e009c44c88030172180426b8a6b102e2c0226bc8032bf60ff4b5e9639272658dc08984d7126224ec2868ace9277188c7df49318c463ef244cc50f07fa100c48d96bd2c72044c2758601159e175c2a4823b124a2264312450d87fa100c20085d70a19246e0138aef120b07d453548f98196237604295568a1f143c4d841f383e629aa357c6af0c49194e1ed86528d5f1abc25b48c995a6201c56a479790061e5c56748998a36142455c40178c2e005a3c3c7b50f0d1e761dc83db04c919061e385fd07c618ec02994f308661a0442445e386aa5ae22b8c3db0ca65082287c1f109d513e606f87172d861e24013840307fe100455a86070ae2241c420943d09f113ae0138aee8233555c9c996390b625102013c95b023222644a88027126109d61fe8403080213aa013c02712ba250c4a840278232226448d802704ea256c2cb8a8d0c82270a08cc0270a1e09d44648a7f1276232444c850f15ce046401385e307fa100c3ce88dc82332544013850f023204744d39631146d2376464850f12a2226457384bd0e2e25744758ab107fe10044ab48c984ea2a1c0138597113225744a8802707fe1004b6a986901c2055cb2f8ac512a25b54070802707fe2574200986902ae597c2f183fd0806197c3c48577120608ec2a48119023a2684b188a2e9133254401388f9120a070c2f188990b2e256446448998c121edc44c890312a2009c13a986902ae232446e8599148e518c4cd495982ae61a247cc50f11f225644e748f98f6e2574013850f07fe10040e185e311f222644758ab109de1c6c56c48f98a1e23e248dc50f15be25644ea891b0c121edc4a8881f1006009c0e185e309fe22644b78981161e2c0439288c514460aac508491b9236) (q (ReplayFast.packedGroup 6 0x214084941f07f25ebcaa580792cce4ecc3ac97788b4f20e435185a6821300ac08381092f2a09543c6483992a200b44a08589056120b628f841f092116261f285888eb70334015410d8eb6043429b475d8e0e1c04050474f8c06038c38cc71f0d9519460f58c428c47569c3ae97d289730f9412a83c30656105c49882e9010a5e8c0f1441782d204ac20b402d805a3b22225c64712c901ae2f686270a3e1e6a016cec50c4601ac416895b12be00b42f689610ca261a430888d905565b54073808502d2247c765883909725ec449e81d70852250c0ca8763089625dc4a980e107f21c640e086bf00861d3c3749738897301ac4af882d0c46184401688d91072256c4b0865130d2405415583d92daa039c14a86d509711c6662f94df195d12e630888d9001617b4c34808502d25b5407094632d9e0654a4783f707f20e7c38c89050586112c3af89770ba6216425f841109711c6607082bb027a12fc0e08411008e10f43b1844b12ee216425cc101017e3482016c62300d620b44ad895f30d25b540738085005a07140c389630ca2259c06d8711127625740e288df01c20a1c1d988bd2d1e44b44bb83f905420a6c73b88592202449c87b96df0a2a12e4080871908e243ba4b3c82d0556257a4b1c95f00d620b44b0c81d2fd5257e311806b105a25844af861111b2518cb6a8ecb1d8a35bc38e86d52bb637bc65e8e53044a1afc398925692c33b14035882d0c46257c32896d501c23b2c73b87871add256e035895b1059257e1ed8611097a608432f495b8d46310a416ce1f03d220b24a1c4290abd20b670f862300d6250c416861107ca078c0f080e712b602124aecd1f1cea5cd4748495b8ed2310a416ce77105a3a4cb9a8c430d5234824acc3b30bd21bc4b91961692af0e2cb9749439286254670f81e91885250e4a18823088601aa4a1c06b055e183c2f897c7266501ae0358ec2920b24146db458d90425882035c94107d607ac03582ab1886188c47c858d1d263484b9a8e7692833b0c0fa8e1e86570f0c195493b9d2a348cb9a8e7880d7387c76181eb188601ac156492b819e4e8246ec72f058501ae99a83b90c4623742d185250b1a2084398806b25f9246e064893a920b1d9c75548ff8a4a446247cc5fb27421da4a1080cb0256021449848f7806e1382477c24f210923ae2df970691bf237c06180c117e5237e68580bf185119f633e979291bb555c0b483db0c2e5e74a20972d0f76226426981ad2e5e0e7cc398059116e1cbe32786550e5e5bba464c803102202e245ec6f10de6342a44cc137019a61ca423c0a320bd188e3118bc6908b1ef4a0546a98be21aa241cc5190a1638fa419d671108d1006200959e905b204c7624027804e20b2417c02710711fa6013882e8f9f009c419462383de188a3e6c0e30d5f1c7c35747ad900a537a311cbc70c46079c62144bb8de212ea3cbc5e10ece1f3a1b9c71b0c16127436588fb11d60dccc2947878e3a1abe37885151c1a1d2c1ba83732691194e12987ac8ca33b144028eca8c47169c3518e1e8c430ba4bed440b8ff6102a185c2b70615169e2d38ec285a30b44477939a8763180c5d742038762080a30fd3a11242527406583551261186e28989288bcf248c447828c8b4f07c45e345a38a36144c73a45a18c063a522c6c8111d8915361f487b907760c6440d96d3054a56fcb61450f85725fb2286c2b920f508ceaed823300fa507a27fd7db005513ae1f286b503c205a417444d7ac7216c49c944d3828657f40548084896f4a3c3bb44b58e4213f49fa4403878a1942200c0150a6d0ffe40d827287fb58e409593932cda24c40658084879314bcc0943798d620de21c1c6850855009e27581eb004d0de69da9423050301ec269413384b60d52013c02702662bba13ac82b017107961ed861509ae113a0a2c61503020792099c9d504ea04cc1ff8275028a04cc14084f912090a0656985a30b2a26d457196d112a107ce2658640819f032c067802a83a319e433b8848826705145878275028a074444f89b10b4e2a1c099963883a32c3c56f859d0a19051613a814503a207cc4d841d183a217dca1089b10b4e1674543813315bd07464d885a3159d05160fa8275028a0a040e896bd2b260de452c876911f10de60fa8a7485030a04310861f07060de41e48b150a9a013c06488dc8793281c50c85950c6e28221bcd3bf2d7a07d450042818c36188430f84b50bb60e0c3da83fd080610041e480b7096e237c472891506f21f2c3b193b1162a0ff427f813926ce3d242df8541140e03241f482812e0113fe2878ace8793186c310861f096a176c1e486f12bfa143cac98aca896b176c1c183fd080225dc47284b7016e564cafe84ff15aa290c25a8a188a9b564c27f44b58786583425a44ff87d2596c1ff44b587fa100c3b395d528ba15320e8c3ff0c6e2c520a2c275028a07421ffcadf0b2a2b3a0e8cadf03a20ffc2ca88070c3e12d40fa8a6114b24efc1c18a00896b5af456743ff8b3a26c20e8cadf0b2a16740fa83ff27420744530813b13310ffe56f859d0b3616540fa861f266a17ec40385db07fa0ffc20080cf019612d44d28999133626441dc94210f3a107c1d8949d037a171c4d098250d761d8c4c987cb126225bc03f8fb909fd12d606580cf010a2b3cb5e932f027629541c597972fad0f261fe84030802) (ReplayFast.packedGroup 6 0x14fe30085a08637259c29f81f10636200cbf584928a7f144c13e81f10c2a0c6c1f286190a4a25740f189d10a7e2ed40fa80c32e6a212c08c871117a6272c37a911125f20fe414d950d009a60ac5a3484b8c322e444dc89428a7f07c430a831b07ca078c07089d12cd2257429f849d03d65cd4425966d17a62e1c4e78bda90972ccc59689cf164514fe0f8861513a21864292827d17722ecc0fa80c303d6181437a8b8b164e1e7427c8bad0e222edc88889291096079429f918693a309f45ae49cf87a623ea4e6c1f516a1272eb9a8b9693730a8418c48bb9a62202c69648a5914a22ea4cdc3df28d9265e6e295f719c10d4630c89972eba205c76d414d829a0d44a77431b8636259e0f88ba6900f1c7c101431b86361f6e0f88b6a86371f6c40394a1063609f40f889b912cd201e4cd89cb100e07c45b249cb933607c45d5480793361f6c13e81f116a607ac59284f91752201cb2c8b9e938f202c626499b8fb6271c4cd84f903e207ac58f499b938e09f40f88b6d13362d2cb9a8b66939307ac59049c78fb6271c27c94a0938f09f40f8894112cf2f5c4b88b5c928707ac59847e78c0a13343f348d18dea313a417c82f11a122ee76d88111dbd229640588071db10c6e2fe831a8dcb1b9425247878de21bd45af46e58dca0e7a035c80300d512d61ea84b48daf20143c342039022080a25dc5e5097516f63da85bc85d70bac4b34345868a1b5a40ac13f12851c4e1f588a487af0f5c45d46f98b321be2258c80b0e250e8e40a96f086fb0e8c1be44a98b2a12a20e4c4b1039111f6125847c842b11b410a49558496255232cc3c70cb12716070864a938717642eb8e6c93833744afb8ce6937f06040f048b7874651523edc1f50fb51f8e266939a8fb709f499388b703e22e245b18b5117161f8c3ed8b9904e62e5a45bc8b704fa200c99381f103ea21c45a88b8916c625c45cb48b784fa200c45b44a38946385245bd441116d128e6ff897119e5097e251825e916f07c40fa8b9916a22d8cb2c8b8a8c770884028804d0c751f5e1eb86868d5f22dc357449397b2202c5e841778fae05dc3cc44238846124a4dece9f1af61c8476d49bb80424342419c7310f760f6c1db83fb2e5e20ca4dccbd110222f5a422c3d7108922f60d981b100ae22f24dbc7312d3259224dac71b16cd26ceb3386ce936316fcaa049af892e124433d94568ab70124022855a935b01c403a95a4935714242898d989353142428d8e9e934f0704a7984948edf00043b2c765211608fc91547658492616a12bc2570ede1d924d2c9a5134e095c4d4823d20ea14f484049a9a0da14f483149a78492090c8eb91cf0a7a47224d2d095134a1dbc11f9086934b48d4916853d244d23be0249760917322e44779099048e48e24d1c0011346092c11e9248934749e4120922a934316fc2e484e0933f190ca75499d8bb617645d4499b96de201c5b642578ede41e205ac257016909be00283b704de54a24ccc47908da427240ac999102e205476c49999c5a204471949979c6a202c71646c98bea1b224cac48f0092125a068c3bd01a11f0e21586850f850b9e17396da8e27146c38949938a36144c61544138bf2104a34ec603093a13f427844818d3a12024c8c7a5067126362eb8c3e90d3095443445178a12145c28d8e4292fb109424a42598092482a0bbc79f0f7605dc16182590d2d05de32186470c8a0b0ca23416d82ee05b44be47018e022ce4424498b8dc2223605884a4869f0d3c4468dce869f22345c2834f1b0d25fe6c78e330ece38624bec75b272525d6161864f2b3125ce2e0953692db190c3528433092923dead788f691df23bc45c44db89b64f1c26f4967800a5df24b2c0c912c9257e284895e92cb03340c048bd82ee22f23adc0c90eb5258e0bb858b00ea06e24a8c5d712a125862ed85d91d0d257e2898e66872b20a4b2841ad872a5e740d6495d8c2a0f940f181e102fa0ba24adc5090a2637fa4a8c5d91ce522f60b6802a8d5f06b41cf4593805618fcb20427d8c2a59a445e83c3266a09f41f2825503c6078407384d7030203340a181cf266601442e28285073e465402c427d84fa0f6cb6888bd09f20f0c0f886af10060fec2c988ab128325045ea881117b52506403880b17a51abe0f888bd04fa13e4b688bd7117a09f499a81f1089e0384b688ba716d62f443578bb48e931d9c5df46d786862d122c9c61507b607840be979d028606b4b97939f30e61714171454f86424e6c5d940b5819202d42e1933287270d143a4427d84fa52ba17dc2d11b1509f6b308173117a07d42a785470c6e185430c859305f65984b3485470c6e185430c827d104a4e4cc3394ba84fb09f43c08e191b9e363c6468e330ece0d0c94b42fbacb60e4c195966102e6151c31b83c32cd2185417d4593900609f440742fb86d20ddcb1e9367027257f42e080c9005601ec2c986d704f20bea2a7c3770272153cafe427d8bfa4e4cafd965104fa1c1c9ce493b8e422a149cd48bda91a5b44a504759805a20e440f81090ca23b0a387d7090156169e1cf82f785be016442486470e1d054600e801102a1042601685fd10720eec35183db28424e7cb3685a7265e105c08483fd097224c4bfc85250c8206bcb3293cf0daa0bdc7294109855a20e401683ff0f7217f41ed94212cda0eec2d38417265e4d9c9cf80c92b56)))) (q (q (ReplayFast.packedGroup 6 0x200c4f680df2d861aacb9695c685f70ab44fb833303ea0bec6c788dd876e2266b96955702d20fa430b979d28821eec4ea8d29073e1abc46e42fb866628541998dc713ee0ab40fa833304fa0bec05a83db076e105c0849335277e226407087310c32149450893930eb601ec03c96390192178c26b86412b5627e44e4860114361c7419092af236a42e492692c9130e0fe413c845913fa49f43b7935e943736741688da894234cd49df89ab1b8e413c4fc86010fc636aa05ac899016a0214a0f42fb9b22284499a82fb1b112866b8196ee942f1d7c1614a1583d6302a508c1eb180527de19989f693db371c4058dc082a352f40a8979493d707c45b849c98a3627b22f1c5e312835e1ca0f45e783e22722274c0792cad0de61bc94792ddd0a96a20861707d20984152932d2ddd0cce19984e90c6e28444a083e92c425cb41b2961d0eb25104070880313ae0fa430b972f2e0202c42f381eb0c3227ac6268c37182631445f3871f0f9a0894616828d3092223c374894f0e95179e2f38a1383d628322f3c98d0c0207ac4f58c4d186e304c5f386250e3e08942f34a1189d20ccc4a083e90a9a185cb9981eb100f313461b8bf9100e31424a0c1f509d20ccc30b83e92e66522a199c33309d22504a504a0f83d627aa4a0c3b50c2e0fa43dd94411402555cbce89d530960f5c0c2433389d2185c1f495572f3a2754b809327077e0ccc8f2831b1c511aee2ce8b948a93071c2a444e9928207d40f584e913821aec62949fd91fa239c99c86248d7727041ed96212da21d6440183650c320ab441086bb0ef25fd413d97588d7727f44c388fd0c0228344f586ba941b165461f46bb8c4a16d42eb86bb186127061ed93670b7e5cca274c61909d2203cb1e8c2089d3308471a81392dae16fc9ad963d2a7a45dc1df932f0c0a0f544e0827d1fe6256c4a184e8938304e4b6b85bf26b658f4a9e83bf265e57f4302917712b6277cb3088391fe627043124a0bacb230624e0c923124a4cf499f92f71382372a503c79118251f9e3c887e6928307ac5038803295e07c44a08b2f14130f6cc044a0783e22f645978a03140b2ed41688ba694074cd45da965916b928064fd831a93ff0f6c1af92632cad27f61908c4c93f717eca1081e503a9124e0f8849293f316546d849f783e22df24fac4fd0c4927ce5988b1d164e201c59643b18c020ec24f8d5a11d4d27be754871f1db927b62848da893d7142461b498d8bba26324efcd292971275e09c95fd2dae033406485bf010a077cc0881b6936f54f4af795fc93332e0c5e78791178923063dd83e901be5b0ca2088c12aad24f62f9893c85ab57543b3811d05a92526123913682d705acc1d479f90661e7a484c38d285d04461c6811091e742440cd917891cb0a74bd048c1854a23ca442c8851182092c11e92549183485412291d2910b4a2c8f3824124611f963f28885048a093c83e4885a4aa090c8644833906626644ed483388ce11cc23a90a08fcb4a2c848824724611e8e85a93d708c242a23cfd78b21651e1e029842e8d5b1ab476146098c122424c3046098c12275a097c2bf025e56ca382cd5d044a32c236dcd791bea0894662454d8a9a5102356c59f1ca9194e28186ac88271c14209463b878e17f4b04863a8bcb599cae9426b84a6228444e888b117e09ac3f288b685170d841454373879e2e8a145c2b92fd104b6096813d005505de5e588c1174e17940bb865305160dcc4028bd086e717940bb86530d460a2c1b98bd085175b540709669176e2f4c5c3849d07a6279c47d41778d46194c442878717b25fac30683db2c2261a40be96d501c21a8c25e865f0f460a2c1ed89b70db659a40bb47878d46194c442961130d25b543068bdb16622f4c5e084bd0cbe03043d1879f2fd605f4b3483db2e5e34a44db9581287619143be84330f0e05de1db883302ed1e1e3c388e5225215148844885900620745998bd5177225645ed46538c1a2332145cb6b16ba277c3298253076a22141fd8b45111e0d7c1458b848bcb2e9c5e885e5123225243518bd7100a0dce4f58372929325245ec486b90d60c32472c71101b643922f2cbd112321a8c016851517ae1ed42f286f1177e2cbc5da80c10a56070c47249eb92b22ed24f4c7911709279e4028bd693bf2d745978bbf075e2df2460c8c1174d239624e8607131d23065ca8bcb11ca279c5e888c117b207a459786a913bd236e24e871b11b5279e5e588e52882555c4a294909317262cb7749e58c0e591a25dc3a709764a3cb0b48e597962f445ca8ba713ca2d7440983a72c2e25dc47286f10bca030c3358bb493cb2f5c1578589292126fe30a89be93c716b408c82748d7b0d1c5c245758d7a15d24f0c38f04b65c224efcb6b05a22ed2383c3c50e0e19e42c849dd8d7e2d124edd2ab25d211bc85a49b593b626d45b746c3ac9a104436147138e262e524edc71f0e3a2ee2460cb95101a2f621b9d6d501c20dcc59346739182216a0aac67302a92766379814729d2154a343c3b50d0d271e4e38c52902331344088c508aeb240c2ba49d782b61e4410949d58c2e0fa4b94944093a70d7ca8949d18636387a4e5d8351d6d266e915824724f1259e9ef96ee906b096c4cd413382664f6a2b6c1a327950dfe3db849d0e364df4ad884ef0ada0dfc41a4943aaba373a425c79109511686b3694bd2c71) (q (ReplayFast.packedGroup 6 0x38cc1c284a91d490e163c48df902e2108cb3143338b2a18142eb813113561894199892486ef04e40178131082100be133813902220ea41c3813902220bec2fd82670212165429583852842044c0178d7f06ee14ac2ca802f0c0a175c24fc7e31d490e1e09c811104ce0e1c1fec10907535b441c2c1f507090e1eb1c8113022226a429585950c0a175c3128925124e08ec4a9854b0ec6212437483870fc612c474f43879af6357c38d874a870b384c6a1965919f904463b4811102d21884042411187ca24c40f0812b082e171c088426782720ff40fa82672da259842188e091a02351c43889711c6d099e1fe8139021218042ca838505f60e1c2eb895f0c3a189401289251a663a1c44383a904a6030c133820919a10e1e09c83fd02124e4c05b963902260e1417d85950c02175c4af86250bba24921c2c5950c02175c098895f0c4a248c49288870822127c0128d331d0e3aa41d480c3093a33441048267070a0e1c4f2449f826233946d68da3093e3722208c3e50f7258e42fe8337078e5c2412d85a687fb07d41fe96d11c690ff60fa81390bf604c4084853f294e14ac1fe82fb0d3a19aca10811308211a7609883fd05f6175cb1c9393022602dc2ee89250c4a146c2848ea28bbb14ac443823b0a9634c46c087630752094c2ee43fd91f20ff46c8866b9c6e19ac70b461d9ac619ac6c1426b84a60e841a0826b116e0b4c45f8763110e1776baa884889031204611442386c60a6c19c413983d6177421181390c3a309c61887352e6a153462045dd83d604e431b861d1452143c2a6802d13261f6a09cc13903d630fa09cc1eb0271168e4ad862489032fb45058bfc82730ab430e80db0c3210c409c85a30eb2237c47f4139886214fc514884b0c3a549409c8a3513261772205c131181504e6616852b01b604e45f68c1912b61edc061849d0952189420587910f16248cb318171275e245407087b30d3a1204785484b87d6143a27ec59509fa12743128923275e240427a97492d891f9e1a083728eab281c62946eda272000230ec98d03d6187431b875518721cd4300854d188228345f88c3d0a361bb23aac61d0c6e28a431b8755005a283c3edc6010262302c0128c508eab005c287461d8c3a30fa335c5090049187628796d11886143c51a8a0f055a17761b181712cc60a6c19c878918a612a461b45d583ea300a287c1f5184110460178ede877f4e6c3f58ea0806b165401a4311868222da0a2c595004904ce15b83432b8904c609985dd0bae17643aa813103e22c94b708ba082631d5409896e1294104c63aa81330c3a17543ed83bf03a619ac20882c505f604c4b2a893113fe0514bb9810901d20c4430b850e8fb7175c2ee81f116511d5609985d526ce17742ed875505660d945198c508eab04cc2ea9367131919ae99396e1058a0bec1888411028a185c0749657107207d40f88b9917162e045c68509109507fe37a81ff0cd51aee73d86bb171d1cd60f581f518351ca609e80970381102e30087db08151a1e021905e8b37078450d8a1c881707d460641498eaa1ca2099c133056504e60f581f5184504ce162813905f60ed409987bb294228042054133829204e41da8a0102120b1417d96e10c3204cc410868703e22852099d6e1076a28049408109058a0becb8b87b92c7259b4098893105d204cc287c7ab03e227a439a4149a94204e61da836502720f6c0a497a4884707ac5f84149858a0bec287965b0f821864410861728821124aab82a70542055c4fc96ef265a5c0cacd870d02925b849cb89b682930b1417d84232e0604f400a80e70f8200b430087e7123e284c0a4859b26ba18fc72b41498c4a24a4492933f2f021d8c0a481eb1855284e16282fb272e0be424289c0923f1e2409e87c10de6051c4b789012d8a247c9ae8a21008e2212211c4232651247e9cb82f9090a1f9451247e783d62fe209cc365076a0b1430c87e72c7a5b8409c936730e616fc1ed82fb2cb65f0c9ad891f2f7654b4bf389b710422864a8447e786ca0ed416283db05f6596cbd287590a1e1f9cb0e81eb18a11f9e1b28619145e1f9c5198a128fcf289c0f58c53186e304c28d871b0fcd28d651381eb18a630dc609851b109528ce0a087792e4128c624f8e0a8d0f0f644108686945f0d941da88212c5528b61e988da945733d42ca8cf69453283462149bb9a42165468d4021804226ec84c4021804260548f640218492008490d412d8572576441a812c944f07ac6264a2583d62f824e0c0e701d22702511c82b2d8528860f58be68d87078c12d94b2884713ec28b80970845155699e876a89ff176c2eb8bc08833573cbb786b30b1d104e3218645082510462fd855508310d5e14d822f09fd0c8eb2686c308220d5c191453f8c0a14fa0a4c42902925f24bf749b18a4e26c250fc45f259d28760ee81e129b6572250dd5c9009e26c250ac5650f5627a4940931293d327a45ec48b99172538c1004a11a60246e42b792cc8817185c1f281e3123e555c073829527b6102a153c2a72e9a5c2a4fcc07f06f10dde2848ea4828b0f941bb965505d25f6c0a244cd8c02146c266976893ef191c32187b08faf0ed43eb49c1825a07024cbc5091a791f6e26692f685f707d417d87db1a6e350c0f589c11801080e38d82028fb70bec3ed4333a67e265c6cf42fb855a09f44fb833305f6) (ReplayFast.packedGroup 6 0x9f4a0686de896f07ac408430b86860c2a25acdfb101637da251c9f3163d0dde1bb8e34893f02140ef44818b7e0752208c5bb09dd07b60f68b2e881707c45d0814517510ff65db84fd17810096012892916ad0dae0f882cb06362f54a6783fc869f20a41b5834f13d24a620f6c1ed17290ff618d81f107621f8c5da43ab82e606e215bcebf1ce212d46b44139856e04e2096c36102590b561d582d48753181c3294385902612ea1bbc56512850686c6581a082bb0f840ae402f8bb200ba074c3a101d10a9e15395da86a30ee450043339d1e5caa188c9b928810b2e288817685930d44bd9426b877227ea130c99d02ed088617d8d34821f043c50b41a18732188a0b3c6b112d905761b0850c82ab1c6c385412f807a0552091c63f269a00aa081c5951d6903a61e597ca80531bdc25b8028805f180c4fa4015802a0acc074802f2d7a15340f5816681d30054159955702d25cb4098944107d21eecbf583f705420a54a5a96ee818b5ce49db403382e2606a00ac02f002a00ccb5e96d10ca100ce01780151072151c0f581f508621202010c0c5223100560178619002a008444f96bd0e22209c292803301d207d467d40e98e2200cc740851325f207d437b8e2e8067146c97c81f5006633c43788cfe8067146c97c86f50a364be40fa86f31c0d00860f580152652186429280db18a631345fc8021026230b437a80c32222446438881a327961f441fc9113222a43f438d8c0505960b2437690e0804307d460b8bed183e306437a80c30e3644442b69112802b00bc00a96bd02220aba00ac1eb0a1e0f6c00a802f0c320084b8d80332cc634a4a6d98490dd2314c62684b1180100ce60a8beb181e59645fd4021802a00bc609817126b6598c09785c701d2039c49e401583d600bc0988619002a143c1ed816700664ee4010941f03c2166c07480e70b8e149c0eb97d680430054098856505fe143c1ed81670066186441087ab005e05a4081964b05d2078c2e381232fae06bc0d88be700425eac45c41238aca18642938517202a4bc496685672601040e0b4816f02624ee41ed8619005e17cc2b2813f0852040c0f193b70b9a14bcb9c84d90efe604c02185270c8657a424a410380260882019c56505fe0054287861910421eac0178033283e03a407381d72de6149c28b8543142100ce20582b702ae2f9c1a18310802b0ab4098856505fe00cc28783bb18160ddc1ed802f0f5617cc29c81870c320a1cb058261283e078407480e70b8e17240eb893d002a040c06a98490dfe1f440d091c5244a466c346829b02ba00f4091926510ba1ccc114820917f1098609882ff0066143c1dd83db0f7200bc0b4826b2766004c1cf8261052a078a188d5c518a509860b4816f0443171c49e40338f72159417f87ab005e17cc09883110066143c1ed83bb283e0ddc0f085913096171c37f8261073e0b0c32795e90ab2107c2648517236e4bbc2b492ca80670c443dc82ff0aca1eac2f9850f07b60eec26385910666088404283770066171c371866f03c500ce2f99203035e06c42ac841f0992145c80a90bb25de000497f927f00664b2a1bbc79118a50cce2f98013027e10a42839700862317cc30c83e5062207840ee85c701d2039c0eb96f30ac210a41749741071a1c8c414974307f206da188c3e50f720bfc0b781690a1e0eec18882e9010a096c1cf897530610c461f285f3027e10a42b085c70dc60a96ab381e284d70f940b4808505d24ecc3614167900e300209cc34302cd03661d087e6805f0c4409c802f0c6e046430c80d904d6555c0ab972d02623aec73783a9054a0ee429293291b72000468d820919710a96199896f114e1864511878910b60a92199d5f71a350a961c282a4862309ac30c8139005e036408c813106650a965188cf484d7186409c802f01b25cb431b826b054a0424aab8157288203841f481190c2e1eec098972f06220ee4c39839f00b209fc397431185f60ddc18881f509450c462ca86010bae142427e831086ef165430083771a9e334c30d8d6086ef165430082fb0bae142427e80251aad0c462eb8625004a24b46888e071bc2230c188426b8bae186409c802f01b2555c0ab94410c6e042430085952652189449189012d8a1e24c1940d9aaae05a41f486172f3a18dc08c87bb0bf60444b8d80cf0ba64e7cb0a8a22805f00bc1fe837701b209ac208849f1d151046017837707fa036466a8d511ad25cd46ac426b9d7e347473989711ad503661fe813902621ee4b1c966d272621c41e380d92cc602ac13583db0b4d09ae09c802f06ee0ff443896390226598c17d9393016e3af4208849f1a26378c1358e0a893f0b44b2c8d08882307d469f43fd805e3a2c208860502721da41bb802f0a120ff49d096d10196021424f43fd83ea0ff224fd41f01c2359c9cd87212cb2261c4dd89fc882300bc75e43fd9a7e596467a4377805e04e408883771a3639bcb9a8e8a8753378cb9a8ce8870b28acb9a8e0a86ef00bc09c813104ce3aea199ccdb1b4a366cb9a8db284cf0444208402f8272099c017833306ee0e141fe438783ea38ca1c2c2fb2652165430285d7004a127c6bf4377827200bc43896610212598c19982672652165430285d70c4a248c99e92f71a761f8c6f44333805e099c09c843102120ddc19981f52652165430285d70c4a0094491933d25ee))) (q (ReplayFast.packedGroup 6 0x9cc00a82ab04e6005417d80f3014a1d8c626860504e630045f38c3707aa0c8438e80e302aa24ec4c0864b0482091444e83752c1d03ce13980cb985a30041688c36812706040f8802f02062f440f880f30d8e0984084939302a2032c13980932cda58e41dd80170c3207b4a4e81bd06620ba449881ff0f5627a4b5c84af0a4e132c24a86b927062ed20f6c3d904e604c4b1c83bb0f721684c2a831b283d054607983d904e6024c098863b0bfa59b4b1c939307761ee40f8861903da0b2cbfc96fb13c20e7c17b979b1262149419683170ede2d12079c273012604c4b369639272607c407980cb07b609842f1970102a206f40ff8b6b03e209cc1388bb32cb22d6a138c1f104e6153c4c289530d8e58e430c871d09621d3437486b91092155c24a89b083ff01ec03f941e81e707c417d80930bfa4e4c1dd87b9002e5c24b8380ab07b60e7c39882b516d6186429281f10596005c139854f130203cc1ea87b70e3a454c7f4838916a9024e155827d2726032499a966d2c7207c400b95ab0bc61cc45b586190a4a07c4165801704e6153c4c2889512a6024c079cba50bb20daa049c1f104e61c7425890b90e9a1ba407986b904f20fe414694c713ba024c000410384e600541558273002a09f408493932c7204ac3ad827f2d7a1904064966d002e02d4ad585e326521cc403c807b0206581c6b38d7b0c0a09cc2ca86251aaa0c646af41dd86c60ce42f297ae8207186429293290c0a09cc0ee810313861f8c74f41dd84e60c8438e898521724abc964924d12a6116413c83f90e9a0004049927c830300bc61081f10c0a09cc9c9966d04e22e4c0ee810913a209f430a895d019627345b181810e3a094c4e281de83bb07c41388b930a364e4c05b83c72cda58e43dc801704e618642b282df026227341bf8b6317161c6c0ff8b8901960d3c5c583e504e60d5449881dd293a0afc43c8b8d0546578c25441ff84e617640ff437f83e209c45c980170c321b7425842df878e59b4b1c93930f7207c499a8b890bb20dfc5b183e504aa21a443c875b05d2595c16f97ae86ff159413986bb099909c6158817584e612e400a402f83e2005c30c802f1c6e315476e8bdb0592146c13f96bd04c2360c39889611d0e3afc2928ea90a7e04244f7874f0a563fac24e8fe92b3900be00b8c53005e05d4130810882eb07c400b827102ea00bc0f88619070e0b2c2928565002e1eac4f4837f25dd0e1e00b8273002a5af425c93291db609cc2b28017294e18044a8862512464ebc7538e850e9e36020bac1f1002e05d4138c27f17b105d60178601272602dc0f8801704e605d41658bd506fe2eac2ec8bb90c4a248c49293af11c21d3c3bb8b6f0dea0aac5b041758aca58e41e39393002e09cc00a96bd2c7a04ac1b1875b04e25ebc0ba88452cce1e9c2748338805f07c400b82731c622e6400a93bf097209fc13e8e1d1c2e351c70481090b2a00bc474874e86ff005c2ce8bd886a3313438d8c3686630ee430f431b852a21e218cc923124a4cf49d7837e8623265c6a281451a7d09961a1877084c35b441a8415187b617ec1dc93a1284224840a84143802e314a010cbd9002f098413981310f760fa401082fb2e6e005ca2082e902865232130c1f504e60c6401080170622098400a89ea84c35104070955702ae008417d83e90c2e005c139933504fa0f0c25c81f110720ec4132826116ea2ddc27e8b788633008400b8119062307ac2ea41458c0209cc0a242cf871e4e9a13fc273266a0052010c2cf023200820f6c273063609f400a402183e2005c139802104fe176c1d6831103da0f0c99a831b1072185c1f4860104ca4a043a487cb12f223f4165862483db005c0f6431184fe0eb401082c5002e0b3c0fa933507864cbc139827d107218042ed8ff312fe1f2c4bc88fd0b450b3e00b948c84ff005c1c3402587860b3a010c1f5002e09cc00a8b94802f09fc155802504e6186409880150622206c00b83ff139207c429280db16ea2d340108b208623185c1398015026200941ee86190bce0ee41a88265060a272494085250e221134975402584fe0aac0f8827f04e60054363944101c2555c0ab83110c2e0f7418c83b906a20994182802d076213fc940840b004a0ff218cc273002a527a182d4410bf60c14aab42c984e60aac00a427f85f60b2440d83dd07760b1418c96c30d565874aab944111820c9413f827d27be1e3419886de859307c425182fb0c2e0b24139827d005a180425a93350f3a0b2c130928108161894492933f17a261045eb44b5a93e128e17d82c511ba0b22249d72d059f555c0b486172f3a51043dd89d51a520e7c357872f00650b2613980150c2e0bec16483510f3a042427f92810c020b3c1d687490f9625e447e86c70c490b3e139801517ad0b26139801503d6128a139c61904e60b3c16441a183421c9a139c2cf092609cc4018a09098d124e16788a484e709cc4f682cf900609ccbf582fa84e7186413982c9059e09cc24942cf897613bc1398803059e56ac45d42cf89760eec40184ef126609cc25a9393016e58e408995fb0dd20b3c30944ef84e6131e0f589c6897709cc45244b7a66215ac82891a3048e46721d1c755188509ce4018619096e0e8c13981eb189a205c61044b78f760b1440183dd11565b0c06f86ab2aae510413f84b707765874460839f0662) (q (ReplayFast.packedGroup 6 0x3a603785f1005e03a4a73806f2b264efc09d802f004a159408886b50cb61124291950d06f2013c4be855f0792590a074c06f005e02e40128119023e03a46f683410972044468d81dd1cdd03a6aea897b118612e408880e919de377cb9a8de8823f01bc05c802f0232009425c811119fa3814b9a8e128233009471983a11bf23aec76c834107960fbc45f88e1097204446978e831d4a030c37a81328173518c037c0151b7600540a387c102325af43c088810772047c6dc806f028a02e40fa820907f22adc8f44147823e01bc012811907b206840888015017263ac41081472c71068600a81190042206c05c411f804a0aac08c406f804a04640f680150f820ee449982ab1b720d8cb5e856531d622043c08821028a07c42fd93a10ed25084095892b06ae57646e682c1023e1fc4b0a81a10ba601bc26081f504121dbc07f906c83eb005466041f1802a05143e08d0d0e221fb490e41ed804a0cdc01041dd8dee030c1be95f6828b00546934119802a051408c4181905600a208cc015004a12e41338ed281b319cc0744025804a0364b1f8d3701b21a8c2b280d9004a0604b1f81191b8e370440682af2c7e4cd46cf82d11b55074e4098dc082330364b1f80251b1d036600a8d75004a03643e081dd02320f6c2c680b4823300542b2802503a607743d5813901b21f04407882503da54f408c83a703e2349c4b88e7c83e300549b385bf2bfa54f419580c913ae05d424f833f2bb60dcc36d926483db00543e0880f1b0a36fcc1c8d8d074e0dca0eed4412aae0774a9e95fd09a6277a0eec015004a36ea06cc015004a03620e9c01526b616fc9b38dba81b35d4405ac0151b75009601280d903ba074c09d8d66804b00940f681dc804b14e406c81dd0d46518c30880b50f820b14106832b004a006c0b7849f00f607c40fa88091b0107d6aea896f1b025e6469d40d983ba03640f6c6a3055d074e2f886112402255c0e940d98aca02d40ee81810d46518c30887c1058a061c99a820d277e0cac00d816f093e038403d81f103da03644048ebc81b337b406c8ebc83db17843b385f103ea200c40486311d4e37ec74284fb093a07b20fac83d1bf6377c1688de883e315943d5878112fe0ddc8e192e70ad24c42012c3e90049077600a81dd1ae907b629586070786074c0f6811305a6226c45193af114e23c4278885b0ad2152a0f6c01507864ccc0e980b702260b4c44d88a111464ebc42c88f109e2040420d854a82eb00540ba8df48233005408c8e2a83bb005405a87c100c2005405a83ad0f821ed4162972d01720544401830507725af43c0888103ba2264bef87110f9240444b798571169077600a80b9100637dc6ee87cd1bcd06f676f80d91bf102d605a81bd03ba1a8c0f5c82308850776351872d0d460abcb1c812b2726227c2f887b90aca18441628701019212942e985370eae5eba0dec0b50aca0606aab816907d251043dd85f10c225cbcb8095930162174cb0a872f0a6d05d66f382d11bb9046608c97c119f1046600a93350231054600a89e28233380c1688e0e816b0b142b28119016a0ab20a3d393078e17f438740b5802a02e4b2980610e625dfc1e384172cda4e4cb1c8829266a03243ad80b50a4a02142f18079028e1eac09c90d901fe4bea0a3c89f03b9046600a81191da505163e08274828700546ba4139802a601a099c5df2dcd00be40c802e82630054757410384a61ea2049c0151c4d00d600a8e9c805f4e4c44f96512bf619fc2fe860f2c76599c59c87830cb2510c05684068053005405c4021802a3b4a00bced5002b07d40f58015002e07c45974017802a00bc010803503e2005c1398029266a04c40498b4d16fe2dec1018b76812700a49d080b70772248499a86c70f8209840168273028a024c081813906625274498815702862d0c0998df68287051c4ec896f0aaa2cda09ccbbd13b22cfa081c3b912424cd41398b57166a0cc4a4e8b4f04ca24c2049c01717aa2d844ec8b488053005c1398093055604c45a68b7f16ea00a45bb40938c32149436387c104c200b41dc971707b209cc16283ad028a0aac6dc8001012617dcc1e879d13c25c24b8397f90b96507c1cf8e29062e0c9c3b282a91686586c59e4093802e2e845e18b57175a00a60618028806b07c400a8b94804300540f88b6b04e600d45018020806b00845b5827314090056139801501260aac049802f006a30040a1810305f609cc00a87c104fa00b409c8be51bee1dac3c8898311520c2a09cc273002a1f0413e802d05f618040a180170e4a260c454875518260c2c5f3410384e600541db87c1020503ce15c83b712660d8c1379512806b024c139802f0f82005413e802d002e4efc195933502ea0bec0798113006a05440c08d51194639cc6ed8e5f0e4204e20c0c273002e3a2c75e82d11acd05461398015076e040e00b8619081103ce48d9872812700bc6108273002a12e41398015266a4efc3e0827d005a024c17d895b0622051470582d11c01024e00b8e1d1c120bec2898144805f00bc0498c5101e607c45eb40f38c0a09cc00a93bf266a09f4827810901e60b2405a932901c2040c2ca86251246054499e83bf1af9054613986050c4a13346b083191aad040e00b8273056e3a32079c273002a09f40849335277e413c7178e1b02ea13346a2409383e200bc0c08093293e) (ReplayFast.packedGroup 6 0x941ed83b90ff62484a0f88eb03c1047e1dc83db05f60fec40183170a1604240129717011a1a8c0bd97bb283e16fc714939f28425c2408380cf2f7a01f408f82970586095c38d83a106320d2c045903909da422212bc08d0d46095c1d083190696022c8494257811a1a8c25887ab04ad0b0e1be8015067613f438d87c50d7227dc331411f82f6507cbdd85bf2842041c0848025011a38a41dc9709019e01f42e583db05f60fec18b839f05524e1c16196e1023d05ee073817a862f023408480252882555c03b80e7052a1fec275818485f71a8c0fec3f90051068e00b83c704e20b440a1417f86160b04168833681f75964138408d81f64cd4156808d283e0f6c0f085bf273e02a42b8804b02f70ba414a84ea81f70234a0f83db03c216fc9cf80a90ae2012c1dc970701560ba412a84ea81571a8c1ed81e10772507c2df9707273e612c069408d821200941dc817f2f360ee41ed817f011a5eec2e585bf273e5084025835501560cb40bd875b288224ac351852501f6068c9e582a903f9095e86c81a7252507f6138814322a609f207dc17b02fe24ac3518109004a02341dc97bb0b7e4e7c3ad85cb2842012c1aa80ab27b60cb41ed839f062e14940bb80fb081618ec42494a32cca12d412b86d500de0bea07dc3b907b60424012817f011a5eec2e585bf273e5084025835501560e7c18b817b12561a8c084802502ee03ec0d381a9250903ee292903d01ee42da046c109004a05ec0bf892b02ee1a8c26b808d01f661cc3ad950d03f9067647981a7033a41320fec33303220d7c22287812186066c8c740fb82fe023426b8109004a05ec49581770d460ee42d881d50b8a12bc07d81fd09a60f3207dc35f066611143c085632186447c07d92ec83fb0ccca5e84450f0201140fe44af82fe05ec49586a30a4907f686181a7250d047e21f83552d72006430b86a3027216fc9cf85b10f5612bc08380852f7a1a8c27d880307f200bc293811f0d7207f427ec37504ea4e0c1be41fd86664a240d390c480330f6cbdd801903c1032606483db03fa5082275c3db077213acbdd81e1021600641cf85c5284113ae1ed83b90b7e172c43c942081a7034c01480c907b603344df8759004a05dc3ad979d0b7e185ca108525010213ac1fc84ef85561cc4254927c89d70f6c4df81a705561cc425485e321710206a61808089d307a409d44d3815e4f6a266c48b0092567a203c1a5080d131e1e082b90fa220a41af97fc89771a8c0f84015802a266225ac0150d5912c600a876c89530054bbf44a3802a1c12226c0150db505de00a8176888b0054440441b802a16b2018c0150061105e00a8d0c88170054bef4409802a5dda203c0150af90ffe00a8b5887fb005466b43ef802a2da21f1c0151aed0f7600a8ece87ab005457643cb802a31221e4c0151cc10f1e00a8e7c877f00542d443b1802a16aa1d6c0150b5d0e9e00a8d38874300546fa4395802a35921c7c0151d610e2600a8eb2870f005466e4385802a36f21bfc0151b7d0df600a8bce86eb00545e44373802a2caa1b5c01517950d5e00a8cea869f00546924341802a345a19dc01516810cde00a8c6a86630054630432b802a330a193c01517e90c8600a8c4a8637005461d4319802a3312188c01517c50c2e00a8ca4860b005465f42fb802a325a17bc0150a390b7e00a8e9a85a7005474b42cf802a30d2165c0151d110b2600a8de68583005465842bf802a354a15bc0151ae50a8e00a8d5c85170054622427f802a3ab213ec0151d9909d600a8bb084e700546d34271802a3a62137c0151da1099e00a8ed684cb00546bc4261802a34aa106c1410ef21572101d18b22de09048b541d39b1e074c6e241ffa84e1a4c8e541f398a2204c62641f18be24d9c09441eda58a40548d941eb8c1a23620eec9452aad07463de87bf014106f61f3833a834302c42a8418190d61e5a0bac015188e07a4713416d8c0e14ac2cb84370ae5059e00a850b1c81051e00a81751a7104ee00a8c46826f00545f18ca5198632c465f88c912b104ce3f7825f0d2d04aead88989118621ea067c5fb019e00ac16781d482530074159411f892e07cc24a411189964c72037c79f106601bc4ed846b256101be23b96dc80c3005472a401d803a0094b688108805f0054030401d805e01bc2f8802502121834317820d003a006c195933529f6208c088852306d2164a088c7a50252148a037c025021200bc10683c30be20cac99a932f278253ec30683e30e021ee400d80250212148c2528129088a02540b3849503a21972017c025021201bc0178637101d00be00a83c3265e01bc3c08881004a042401788252cd260e41b4929680df0094084802f072a58e409593930eb60f0c997816d2cd25984c13807b0b1d00be012863702110096017802500de0d949b385bf07b25884155828b2c7a5af4b1f85651042078c4db82a1217a259a05cc0151be501be037802f2c7e0602037d63d005f01bc351802f02220092017c06f005e047c0f5402f817201bc012802f0266363a08fc11f00dd04ce2248137240202dc6e28d9f1b8236ac24e83848233184427540b9817201bc401844281d303a408c881310123b6a08cce2d100a38d2074ced91dbe203471940b980de1a8c03780e901721f040f540b981d202e40378119037a047e2c48024823301bc01285891c65))))) (q (q (q (ReplayFast.packedGroup 6 0x598c14d868729b5047e0e280c88207040c13e411d8a4e49e2081c0ab03fa00a4081881b10060dac00b80b907a610c413887ab02721c6c0aa91eb2526090414e9236820700a440d8803081202e400b83d3086209c43d581390e360554122824b23b20a7491140d3828a082405a40cf83ce032600a813a818704b4a8940ab83fa0aac064961329e244ac89c93ad24ba00a41fb8db90156030c067834f0516370405f80d3023a09fc45697f30815033eb09925d018600a440193ad227244ac10380cf0de6105c1938387115a0d0416a876704a204741279192819f0514b09925d01864eb489c912b29e21bd4067838508160f2c45680bf071e0474069d0e321be093c81440cf90ca0f1a061c30506621bd4379830b10ca0caa055c2ab01924eb489594f12c26033c182802905560324a78961307ee44e49d680ab020644ac067880324ba034c195886501860c2a067c0cf0fc9040eb0993ad227244ac002833107fe1f940db821b05260cb2069c7c11b724eb48959613040e034c3f2811f0621034eb0993ad29e2033e14d835c819300a440180d3019e0ed41558165040e0f6400a80c9026e040c182831106620cac379811e826f0014bab804d23425c3406a86430c8a510412d88350e565c7a081c029000a137429384511342078c14a829b0542040cb8282eb073e0734023821701420b74bf78147029604dc87a902f048643fa09bc29b026e093c12390f0826f00140818047026e40aa0a5c29b000a040c02387e5052a0e7c16e82eb054203e40a581372126411439b81c70515052e82590a1219a071c2a2831a828f5e444104137800a040c023829b0d7209143f282c5000a0a5414d82a102060bac1cf804705ba41fc840904320ea1cdc0b04103852a5dec17440c9881604dc06d80810a4a0324888927b090a161c077864325e6454414c82452495034e06783b505560f6413e82f101a6129c06d81450187145425386f501860d32069c165078e001420985f910ca468427082dd0b920a92067c3d9076a0fec40196a30506073c15592bf002251a434186e9000a081c06993912fa2033c0708103076a0fec0a28803023e0f2c16787ad0642185cb77932d03220dca08fc0bf04d2222c4bb88c50041040e1a783dd051602fc6f5968e81a70f641da83fb0dd2206c263827d07b20ed41fd8803002e09c4bfd80b8819f0f64225809904ba0aa41eb9598819b4d04b4740998c865f32046cbef0de630ba03ecbf711a230aa00cc39b000a0bca00ac3db002a1854bce96d107725e6c1ed80152cd218540f08019013225ac1dc807d12ca07542e281cf02fa5b44135979d089e1a8c69481d90a4a02040a582db000202343b281f481330aac03e40198d4601f4014880307720f6c00a861503c225940ea85c5039e0064b68826b02ee1e74bce844f09f259a41d0826707120e4c1bf808d2f360c6404582ab04665dd4132407d8d4600a400a826b089e0f6c30a979d09f25b44351880300fa0a1c20587112e5e34a404c80c881570fe40ce407d819a0054351826b09f2113c055843f00fa5b440bb840b0e2214940409187033642da066c0150d4609ac27c844f015610fc03e81e508161c44064401987b6005430a979d2da20ee4bcd80152da209ac0bb84f90d4600640fe840b0e2206740f280c98a4a020429040ab81ce0afc1f183fd2e6a0a8a046c3cd015e0b8a00cc019002a113c070826b2cd21a8c15583a7057e00a415b83d31006236c151407d808a010cc394079a06203f485b40198032005422780e109f209ac35183c905be1b5c1694019850e1f7c00a844f01c20f6c30a81e10f3a09acb3496d10d460ee469497012e5e02bc0e781d5297a171417183fb1006051c49d822502fd00561ed86a302120094046811f003201e471497010c2e01f41f7827506fa00541ff80e3020501f603e83db023e0424012808d00f238a4b8085ff02ae1a8c0558803019e032406683a6819f01f41ed811f0212009404680791c525c042ff81570d460b243c887f525ee09cc4c196e1107e084c16540c98156200c03e8019011a042435187212cb20d5c3fa8609070e5b8411040ab8d4600a203ec109004a023403c8e29003205ec08f83db0d460ee4b8085bf0c2e076c9cf94212e12099401a85e3020e033c071807d089a064c18c4079a83e0384aab8019023e023408480250d4602ac03c83ef04ea0df400a810307fd02aea0f801901c2555c08f808d0d460e8416483a706ae094c25887a880f3507c1ed811f03c216fc9cf94bb00f22504aab808d02121a8c0ad80c9100602ac069810902b60f6c0f085ff00321a8c3c887f525ee260c41f821304425b841399659070d08861a096590595034e084815b07b607842ff9557023e1a8c13280cd8f221fd497b822113065b8441f821307290326084815b283e0f6c08f81e10b7e4e7ca5d807912820384aab808d0d465f0c19f80c90156033419b808b0f564172055c44d01560c62066c7910e421ea41c094a881930b0425180ab8116414a00cc08d021200941ed83b900321fec066848103c100660848025266a047c04680ab1c521a8c1dc80c9020e0064069848081930324c3940ab8156047e155808d0212009435183b92e2e0bec18b817b052e047c1378df706ea095c182429784ea0b2401a82c104af1e441a5808b0f56425a0bdc08d0212) (ReplayFast.packedGroup 6 0x51621b806081a70e8c0f480d2827304e40b586bd172904e60b08b4481f703d4078902a8123024403040c9892e0322071c3990ec103260ce8060806b12d41b5402f8646018200bc017019218d200bc3c10f72005c1b083e127b6598c0b880af24c607340754017802e00bc0f24017ac7a05d41438199005258f400b83db103604e43d580fb04c20c8405f803501c60514b978731095244ba0a2c0290fe612a469494db225d038e39884a922c500d6071803481f7005c014880301f605120ccd6d10c6e106a0cac40f00c106062bc85b70aed059e9cf812882bb526401741438a56127430385748263610cc2341238a5a5792030c061024637f2030ce5700c204c448c8e5a826304c472e8061100a184400a8c2503ce2e749ad96d11bae394c97b8981267e232c0ca8e3c826301840918dfd2c4a30940cc8e5b103a04c468380bf1cae1bcc0f38b9d2f6258c472681811b2d04c603081231bfa5b54070986902ae12f438b865f0f1220741f483b705560fec6a6833f064a326c1878dd6824701841f581ef03d22e740f88c2481731704c1740b5a10615ac8294081831205da02ec0bd2f09016e2179877085900c61f395dc804307d400a80170052200c1db96d10eb20084018836305565cb49ad9663005e0384c258d2904fa12a4091801b00b6088c11b828d0c862254447821f130a253ca5897690dd25b8c01a405bacc634a4c258123003605c40df85c72e5a0ce404094b100ba016a040c253043d016e04b85bf03b606ec0a98559083e4fe4a148081134500c615580b90466016c0188343028600a411283f9095209a202dc3db002e0edc155849280430084018c01701690086010836305565cb4b318731095234a4ba1827d0a4e059c36a84ef2172093c97a4021805200bc14382330daa00c405c83f90686574200bc2ab02ba09cc01488032da21d64017827d2ed2005c07080e3288200d200bc0292da21d640178273100609f4bb4801701720aac00a83db2da200a4a20955702ae185c40d87bb04fa00bc3ac8803076e0f441ea802103ea04ec2f483b3044a09c44ea972f2e021c7c3e6850b0c0e0e7c058828d078e4d0c15a88911126225c44786e90dd61bbc11d88a91086239c4a7984906260c241d484f509ee1d3409887930f1e16ec2b3824f0fd20404463805b0a9109ce155815d130a225413a827d005e02e40fa9441044a0384139828c84eb005cb688139005e02e40fa82252eca09c2139c71f04e109be3f782bd066909ae1da89d284d31cc4919422183ce31420e4c1e702ed030e0e480c304422df20e4c0c316fa0054081c1e71815030e22286111b62371408183e508621ad40f08dab120a03840ab84bb0c0e14ac60581c91b3e030c13541c98766070c2f087b5018212742de8501131e238c43681c88187184446c8dc11b2e030c38b871b097a371a081c4450c2236c46e28d3704de5b54b68986901c224140ab82691b3e23646e08d97020636aa134c26f002a302c0e184451b8a5b4448296d501c236ac6d8852b1b8a17843da849d0c0e245c420871904d109be1358129181509ae0f4897e84d3370476c87671d69099eaab807728810996a55817683cb58f40ba40b381660e7a0e7c9630eb507361cc97ce833b06740e781cd03ca42aa12ecedb269637da128c2511999095e9b18c5084a7191cc46425199721d9c63a4247848e09446338caa84a31bcc3788c5a848f3a0463186f71991090eafe8128836f1ee40db411f929619240299344822f370408b811e845f079c616418fa0b2063c825422183de25fa10dc68f0d261a5492240c98192079c1b5421790263a0a104c209207644fc11f913a8413082481b824120690826126894883cb073c22e90be83c70004373986320ed073e0ce81cd08e6116c85641cd88ee11d450f41b78f7603a4005419d8f464f5c23c8463258d064e2e093f082c30584646417f9336422a0bed171038e43d20bdc38b2e9505b62f7870682d70d4c1a58dce82c30d4c1a48c8082b739a46ed87911ce5052e6af871b1b01051e4b994fa826f30dc38f8c00825b384c38f8d42823f370408d8c3c823b1c744f841038e3e030a069c94306ee388a067c633119e18b2061c16d2cba0ea2055c5eb0c5d00be0698143055607d40a2802f04fa005401080b5015602fc09d40ab8de600a44018553111625dc462813a805f09f4067802907ee07f405582ab07b263ac01780210de60dac06184490862185caab9441027a239415082f910024f7caba80991109034e0a180cf03ea040c08e836b055602ac0fe802907ee1ee440d80d30d72200c13e80172cc605c413884230a163042069c0c304fa005c069811f048a598c138829b05421c6c8ea411facc609c4150871b242d0476081827d06d600a43dc83f703fa02ac1ec811f025a04dcb31829b05d2417c04b803102ce047209bc1fd0daa04dc04b8171037d04de01486d507b207f41fb87b9025a04dc091825b00521ee440d83d9073e53241748726826f0a6cabe9565052608bc33c97ad005504b63ca8d4102d5047e05581fd023e0aac09687af00521b5415580db0bf2206c3dc83f703fa0f6409b814701aa096c250814b31be122c26c957d2d39052e0df832d29920aa20a3c04b0086070209bc0ab03fa1ee401483f701860aac1ec82950152536c422839f0c7e012c01981b6825b)) (q (ReplayFast.packedGroup 6 0x1ef41cd815305ea42f43be956f004601fcb6893b4804707040df8107005e269c02982f502a50066011807d013e0062061c7bb0e62036ca00811d1e3d006600c85cb072e0c740f0409f8042172c2e282ed0c5d01f601085d10b9e172c2e2862f00d605dc3dc87bb00fa5a9c0d5407d804217442e785cb0b8a18bc03581770352069c1768faa804700842e885cf0b961714317806b02ee00141ce87b90046027c1c78131029e579414287b903ce0e2c03e81a91ff1027e0cd819f1df1008e01085d10b9e172c2e2862f00d605dc1a787bd0f72122401197b707260e6449787b90472027c06181a4847300842e585c5047218ba1ccc0210b9617442e785c50c5e01ac002839d2eda0a121c9c7b90e220e4c1cac1e700f90e4e7fc819f1ea9008e0108397303a01140118656871f3d440d48ee887171ee403e87111df909463dc87810f76094408a902284af095c061438985ba08ce0f38c4c801700840058803080905360a68712803b008400e8232870f00841e195b6805f12540174385a8ca5daa1c0c7e10ea23bea1bfc82d00410df6354802086d7267cabd413b828a20e2010c13b00420daa09dc1e702760054a5541ab9df206ac7784379835e60320eec1dd288105d629a84aa804300840ba406184e6018495e43218642431a014c63300510dde16082930476426a1bad27104c2499a0a8d46302a10dcea9f82b10cbe1cc20aec81f03e10076b1f801c82a305441b9815d17210dce0ae972d0835057600a813b03ce59a401a8021804205720bac1a302e9076e40e9770816702cc0ed435f8f76185c2e94265a7aa5d7a0d1c1a3002a0aca0d1c35f002a068c99a826483474cd400a801d004a12e4b1e8637101e068a1afc0150d520ac2199d54505c50cb61af832d06660a8c950435fa5664c0c14592d0864f0c9c5e8435d808210721abce191d76204c75a43098d3e1d4c184428d851a4aa484e82a525350a361ab8061051a4b121abd0a9050642ca1aad57f28650d3e40186290f350d363c38551011b190c046801b27990d2e8d19059047e469a1a4d015005d0d0e487943310010d063e8921e856b0d041a182a3056a43021a1d0af04e64b421a0d0c926060a9496d433d8676430485182d521910cee19d92b304e64ae219dc2db00c24c0a19bc8131d4902ce05985d2866b0b2416092b286670cb495c4115822a32f206ece290ff60372046c645084e129203ec07d17f21bd40464331833e42fa196c2d505064b6a195d64f00590a064fc828106f10c9e38b84bd136900d61b5986906d600d448c802c806b00d45da42cf9c520f6c3089700806b0dac01a81770a3e17b4a4741818db200a201ac60702ee05140c0803503db0e94014403590062f44167803512325b5440e80e117ae2f643d6871b16ba08dc42089850fd60aac5b54181828a40540ab818117a20b3c0f685272daa20745ec871b11064b4a0c0c145202a2f44167815700522f4448c96d501c206045ec871b064e279c972432791065b520c0c4bd0cbe1c5c3c482372cba060201dc66700760ba20d2cf591ffe06947d94325864a0c9c2b5856f22950c9e8999130864b453c8ad856922690c8e8168269205d0c8686882d5214d0c6e18d914722960a2c8ab431b8636451416a914c86370a0c1519148862b005c021973c837b042488d910d0506441a084c109220a0a2c885410985460b548814025804a0422027c04f0996521a0a4c1bd02920c5206ac25b04aa035218cc31905460a0c95d4319a60e0a2c95a431785d6054a08ac11519010b6616c891281731b4c05c860d06f61e82189c7ef2d6d03ae42782f0815302a44ae80ea862318349fb430f8e72272a185c0eb00ee61a2184c159060e568a0bec17d047a37c20d9c633015612242e39472833317ac40f83bb033218ca049c48308fe4fca00bc093002e06ccc3443058c1a18cc31784832e8d0bee30684cf08fe064c2c54243a302071c88341fda38244120e7c56b21d104a690791fb050647d2049c1b3002e18440f083e50561005e0fe8093036a13a41f58243025200949b3953d107217042df801728ce073a17bc4510d890bce22883be85e311441d642e988a25812171c45128ed0b7e22882f680c311bc03042dd8d7e018216dc47100c10b562368060811f023c030408981120182169c50500c10b3e28180608597146403042c988d60182161c46900c10b0623a8060857f167c03042b78b2e018215ac46500c10a96231806085471184030429988be018214bc45d00c10a4e22d8060851b1164030428b88ae0182141c45500c109fe229806084fb10ec030427588720182139c47900c109c623b806084d311cc0304151802a0542095c3cf0255059eb6c8166829b061c0a641ff8d7207fa106c5f5041904a61f58128821b1604086401987220062130c67b099905ae0b5973083a3074432e4253a7925f14037424f83265f5a11dc46700c108de27b85b909e508ce99a8176844b16940304223ae4e0bca0fac7591072589c01641e584aa0edc1ec839e83b71b942e9401783b6005c012802d2bfa598421889de83b705740ba41cda95a53ea0cec57f0b0a0dea07dd80501f65ed486d4199a75618bcb3f94cc82e307040c88176810306e4040414b8b9a55fc2bf833c823b26f408e814a80df01bc24c806082d717bc00b4161800a02ec05e84bf27ed) (q (ReplayFast.packedGroup 6 0x12342418001002e15940c3807302f201048e591f923f6477c16c919e8083000404e807302f2190c18284830b1e00e400b811302ba499c93780412452090434a821524ee57e493981630c6e60b20b1d2290d2a46a433082ff1322541c9c2873324ea24dc0b14179890605d431f84090b9e0c142c78017037608641ea848d00721064a8287a504b6569c0bc868b0faa1c44155882282f30bbc3e9415d8c860c1400084830072061c0ae81510399058e39b82f68227190c04e8483002e12342b2818724e246c4089815d248601a418081632a9e089c34d82872b1a4b720b1c87f29fe058a0aec2191161044e2418017091a49c40ba863f0812173c2e683050b1e08f492184192a0a0cbc194829b1a820fdc1494073860a120c20485330b1e0864000848d0072005c039815d253e49c48d88675008205e4089924282f308f4034830102f2553c113869b050e55c496e417990fa4f841078441058a1e0c96f415d860a120c2c780010072005c0c3817902a20734933926f245201041208695042a49dcafc9397297e49cc0ae839b24ea1cdc20741cd881214cc2c78565294a092c334821b00464a7496981cd008231fc23e873725aa57e496841cd91a646ba0bcc4830b1e0864089c6b3116101ce241848d002e15940c391f923f6477c8cf82d905e2472c485841926c20bfc0b14039843207ec18e852d135a156c20283790139000610c8001063a26b426740018092000434483ad0399000610c804900e6086403a8261007247ec8fc80490aca061c04a848907aa0bec0a38193039a000447781af02f247f443386610e8a47fc8b381ff04c900e610c8075081a005c2b28187007249bc1ba86690226025424483d505f6051c0c9926d11de06bc0bc927310ce1d1493b917324521a541324113881a01d400b837524de0124ba18269228249b408880ef21f500e610c8049007201ce00d9743093d00e6039803904c2086403a8017012a12241ea82fb032623bc0d7817910ce0be496f918505e6490a039c03904c2086403a8049002e15940c38669049601ccb9e969f0376122417881931222219c49f83ff0d2a5daa039c24b00ea01240d784090326122426781112cd25d0c03981132abe43cc077913c822744c407790e88073098403a8049030e4b3c0899183035e10248d781930912133c088935900e6442c96a80392481044e03a8261259e092c02480170226218cb9e93e1091224e40a392c525a21d14b3a43ffa48645b48e5886327c60bc2179c2c7047a6192011c02305e10b6618f82d905e109962a0826505e501d6024807508fe0272189c7cf10fa08b2161c2190b9a170c13686e10b160c4c0cd4293ab721e1211dc23b04d20b0a11dc3ff052608ec94f43ff87fe4aaa00dc01300360272209c41305060b548c24413a3020a8c8be440ba4d20a8c93343ff85064b1a161c1dd05460b5494d41df82564dca091c219024506d62968404824707ec0914147874204c4095836b07420c7420582c300520ffc03781af028e57e4b4d81b4807300e4180847c836b06bc0da8219008a25740ef843d3096054a207cc8b03d22f92205c3ab002e5d6a161c0530ff10a9696e82a521950a5e10c941a83bb0774954929d052e4ac20eec1dd258a0a2c97441dd84fe0b0c967402183ba00820bac17500410dce1b9802082db05b4010415d82ba00820edc1db00410c9e1938020817302e4010414982920082182c30500410bee17d80208127024c01041b3836600820ccc199004110262558020880b51cc010431186220082167c2cf0041100eb11802086170c2c010424f849e00820f5c1eb0041016e02d802087ff138c010411f823e00821fec9190041051e0a38020839b0734010419383260082055c0ab0041033e067802087df4b8c01043eb91aa008208cc119004107c60f8802087c7589401043e1880600821eec8cd00410f5e49a802087ab236401043d18df600821e6c6c100410f2eb6780208793197c01043c78cae00821e1c69100410f0635a8020877f110c0104087810e00821ddd34500410ee6c348020875b61ec01043a9adaa00821d3d7b100410e96b1f8020874353ec010439dac6200821cdd61900410e6686a8020872f53440104393ac2200821c7d57700410e2eae08020869f539c010431da9fa0082176d54700410b9ea56802084a353b40104249a91e008211cc4bd00410866306802083f717ac01041e18c1e00820d5c611004106a640f8020834f207401041a58a3e00820cfc62f0041066e315802082d718a4010413d8c4e0082098c5ef004104ae2f680208187203409540318062008204fc1fb004101f6321959e80d73b7c3c88df880970ef4173816a80474f54bb540198032005401087b90b96171431c862e803300842e585c50c5e1ee43dd96a70042172c2e885cf0b8a18bc3dc806b0046579400c804b038204fc01080050b960e5c08c94d12f3a52c4061404b804217442e785cb0b8a18bc025834e8047008400c85cb0ba2173c2e2862f069e01ac011804b8906025c01083970f760464b2d80870e62047410c8758804700843dd87b90b8a172c31788230382008c009813d009601f4a3180210f7a172c1cb95472e020aaca0082511dca1f641248f1080fb00843dc85cb0b8a18bc3dd96d11045008e01081c1037e041c3dc85cb0b8a18bc3dd8823000a) (ReplayFast.packedGroup 6 0xf2440180f904ba01ac29d83a3019a03fc03c409598a220146294093825602361fc83ee8103377c3c88e8480570e940a080c5039e00ac1ce836526ba1ca401c81b3012a024c0cc88030102133c38a848d027a02340da87730ef605b431f809f055603cc398828f05da1adc050825f0dd2048c12e875500d617a41d9811d2685048e398811d232e4c6c949930f080e4b0a04fc119055902060fd824880570acc0628141039e07ec040802b013e06343d582bd074e092441197f50ef21d742af842508f6121c08c873111121ada040c081002e06ea04fc141013e157c3bd81e1005603141f482812f26125404b81b8813f031421281b88057050406281cf03f608641f783cd074214b40da94670d92258c3bd842508f600ac411809f024604ca0dcc119056106360628141031a0d8441181b326b905760a286070b6608da062c15d018a05040dc801701f90576062815d2fea08342648192837305040e08365074e057406284291046112415840c5828210140c981b931be05040da81b9279210142e38017037601c40b683a52e7a55cc00d8047018a0e741da826b04461eac18581870536044e12e811505ba044a062c1410abe1de40fd84050b8e067c411815d0372005c0dd8071032655cc06286e92e7a011c0da93c9037a006c0ab880309f605b43bd87630a520e940a883e9072e5c0407082a704de20043c481dd028a181c2bd8903120e4cfc42084f10b6a1f1c62881c70826460a0eecc37038e07a42098203191106e60a081b503721b541a4415d8a4607ec1c7815d2fea05041a7819306ca5214202804926b9073e0d2824e82db20e41ee802c80330e4400c407bab9e01ec39340a582da26cc05241cd8e620a841e041cb89ca13b48a1418f982602fc677418b8316063c20a910a831f159c0e7418ba1da44842b4910e81f303e4a3a9032830f0c640ba92a505aa4b82054d331015209cc1a5417da3620b548d54173858205cc134856b20b103c60f180f1041103f60e080492e7903d612182a303f903c607880f5064503e607e80f92175056687c9033224a439c5ff9120826b06a4014412f85962f4208fc1ef1c2103b60838051005502ee824904b0546411a054d05720aa0b5482c408d83f604d42984089b03e503c1b280a880fb0acc3a182b080cb0a6c1e040639316510202fc0352921016e5a281e703462f9a02ac2d305963a7a020c063020a20bc20e401380261b5415a40138026103436a833c8027004c03e80ed0176549c02d806524aa07e402f808d011208143f280bd00aa2144b8783bb2322448c22390150a86243ca19868d237e4574020800f060e04140538312811b549c92a812b26060b0497984bf0222003c046901503ea15ac8df408d8d3e159410c85d30afe46fc183815910fe53fc48e818b0dfa464458d931680cb016c009807d01da5f149ec80112ac20c4425f831c80b701f436a92b8802701f407680bb0026148c19a92ac8027253410c808d00b6004c00893cd00ca190c215941b023d03b68028fc70cf61b4205dc07d2146432433d86a701765acc21740bb8d4e19ec77e97c527b20bf4008903d2b3e0c4425f84c5216e03c4818407d8d7201f48518efd218209a485b80bb21a62c6c826812f025612fc0889527001e41f40768565043205842e982050afe1fdc82d412f8d0a0e0c21780130022253403282968177430413490b71dfa02ec007858302221ac4a19808d279a004402d4111825612fc1aa40bba18209a485b8efd0d721d4c05d812b097e549c83e80ed0aca08640b085d3040a15fc184905a81db07d480a856b20b502ee77e86b9017641ac4a385392a4e0814097904d129a0864046407d80fa05f2046c34d0ffd01f6138827325d601f44a6854309964564076911c80fb09cc13892eb1ff208640b09211049a01f40fd852d0ba612fc046842f00260044032407d928e549c9288111223a08642b28ff9025612fc2e9957f0afe003c8de830702b221fca7f818b01da46348ac805300fa0bf20bec6b9067505e60219487070e54320bac31925ad05ce13482c1219d05c60c380a282cf09a4160818e82c70a94982406181d20c84030930905b64ada0aec6d502c6057429180a300dd058e0ae852301d6051c129415d82ba0fe429187a103f60d3c0c9834082bb473412c8170808b314c0f48e348007011400141138252044c18c92e082271d540be811481d708ec0ee4073851a0ddc1468073213e09fc85540a9a6ba42f2039c28d05320b2494e40698826462a022c04525060a0c9354045886a0a2c2054003800649c2020d25522ba0a2498a403b802a07c2011ce2d03d23132000c023000200ea01cc0390a161454732403bada218dc1eb40399d02140474f4023802e619cb304003a4ce0b549374001802e0004022975a800305cc000809d091a120c01c80170aca061c0dd804126a201a4039802324ce49bc93891a924ee14f41d8890d12164ea49b082e90076000c87d950b01524502039c09d090610242e785c102ea163c00b81bb08320cbc41d95a7062e072c0b3406980d24a7c33892de80d3199c33292a2804715940119243248e49048d2923b0a7a0bc4486890b27524d84174803b000643cca8580a92279008e011929f259e46c496f8069060214f417880eb121a000c9d482e880471a541228023235e0e1418f4041813a)))) (q (q (ReplayFast.packedGroup 6 0x4d540258447006a190c45781888097024c0024031825602349e7400580a60004018800504324d5409582b1056609ec13c827709c212840ea822b00fe03b40c881c129210016a938005279e50cc4878447202a004432183390562087410f807b2ecd00c600093550daa014c02893cf2866243c22380110c860ac410f821d006209ec13c804b10460182028c00126aa0144b34836905ca0eaa028c00106e20b5c1b7800505620f7c42a400180a61b5402882192a4e10d4095800120be022403740018002028a037c0530daa014410c95270256417c03781b7056201d42bf81df0ba6130445e818306dd01d610c822a80a3549c9e49433202a01cc028883880e7150c1d4405181524cc4028856b05aa09cc8524053ab2e014c039807500fa04ac26f885f00fe0b0c487407d80164dc448782190256064c2e94075921e08640b084cb31a6217c03f890f043201d4a93812b20be044404f80892db60ef4484836880a701d4a93812b01021324041933100a650cc80a81f500a209cc05a8241096e41ba029d52700ea417c26584c9097e04ac10c809f02f6022403e96db071a213432183910622174cacf814b20be014c04383ab06cd027e159808987f2067a043c0d1077a0954b6d8d290751020e04084bf000a0eb418885430752150ca9382b107ca01f2040c08301021a248d083d0810b00c44114081810601d4a9381e302564cc4040812b0741020e03a95272d06078c82f863d2662020c2a180f081070b0403a82691df6021431e84c3025655fc05c94810e12020a042c19d2029020e16082691df604ac0b9802d0432051c26d8167025d0206a19901502e607d2039c68109a901ae248807280bb01740038177045e3a0402e83e31d0a2014741405d9d02085c702404f835e013a028d331069615ac8679259047e4862027c1ab0456001c1584033a80244a2014c1a72fd5003e6008c2d18a21b5c6294007ada2003c00380290eb20fcc09a83eb004a020c0a883b9075207341248087035e03840958179007200cc97d9189222e071c00d4033900609741d1806b0066444c080811d10ae0aac99f853b2d1d00ce060808080370d44629400787fa003c003809700360edc04f401b8036003c00b97a480370ea40b5813d07ee0fcc0078007012e0064044839f2da205441dc8169010a02c42e9810f0ebe00ac29b4007801e5b44016804f0032009400b86d50a4604ac9e480070c8e190c0d5815107720ea41ed816903da0174bb781af01120fdc1cf8033005614dc15d81df097e13040428187008e044a003c151000e5b4400786d52792013c00d404387b20354154401b801e005c1dc83a9039a01740d786b705360a3a003d6d1001e1b549e4802d003601440218049000e48240c54043801e5b449e481bd008606ac1ed81192e5d006e29196d1005a006c028c04f00b9006e05b96d1001e4f2436a804f002e02bc1db82ab0e62006c381830b01420164024959f097e132407e852f00a20a1458d80e2815f02dcb68800f27921b540578059001e03bc1928071099d02be0448151077206acb68804f004a02bc69880bf18a502be00781af0daa5b449e4812b003200940cf83f307ee0e7c0c78791030e0124acf84bf0056506c2ae852f302d01761ed808680b30c6c07781bc809f003c00b840303b604ac1db8523012e1124156400f809e003c1fc802903da148a007c04f2da2009400781c1037e041c80a80c9005e148c25f84cb1636014c095805100b2054c1da805d2e3a04f415d4059801e5b4402781bf202a032400c802f038206ac1ed80ae80a304ac05e802b11ed013eb688025001e0144064802f0032069402783f907e60fdc09e816b134e07040df8053020e01640a980af80a60ea40d083c680b35b44015915f08660bd432282bb111a0ea2027c00f00a203240d2802f009e00ac1b2962122be269cb7e404f801e014406481a5005e5b4401281ab02a20ff41dc83a907b60e9c0b4816d009e02248af805900a634a414382ab00ca5fac38887ab2802056408a825d00d60204378820480b3003c02880c9034a006401796d1004a10cc0a986470382605c39e405180b201441dc83f107ea0d8c1b2802900325b4403f93b50c9e605c1cf83a9011302bc14a830a80a301640c096d11166009400781c1037e041c1fe83db074e5e94b108153076e014482f8ca918ea33345f38c65075e32e202cc05700b101e60d2824880b35b441fc81bf00fe4ed4326864f0382041c1fb83f3001e01e40378019027a05ac0a883a9111a174c29b802b03ae01643374079ada20fe40df807f276a190c0e0847b00a60b9c124400f82a2003c2e085c7033e0fe40e096d1037e041c03c8537005604fc1fb83f30b9e01641cf8119035a0ab203cc6472fc5003e0a886d5001e015e0d583d4801f03cc36a80790052121cb68802501660f24a6481ab07fa0ee41d483db074e05bc0b6808906d60394b1080d70556046489580570362031400782470402269418787c481af0ab469483b7052252c2059c0db01ae0aaca5d83a880f30fe403c83c3038101e61fc81c1037e06a41b596d107ee0fcc01280f30d7203e41558079003205ac09e81c10752039c2e980b31382129432a805881f30ab40d583a902de5c0405794b105d61d1a079c1512da25c0cacd40c584ba0454035982b134a1bc40ad40798eb2) (q (ReplayFast.packedGroup 6 0xc401481e5029200d406e8257072a1c44019403f87fa00541d480e12cd200fc0d3803100520e4c020c025181500fe0d58c37007a126c24e8c2d025607ac00585d30a6600045f3403d989a30dc62989cf182500de0958e04806b06ac0d380aa805306ac13383b90752069c3fe87bb076a00a40ed81d9055a52ec1b99670805f00dc36a81ab006a00ba01bd3c90daa000a01ac34307ce0aba018c1a703d9009e1698145082215ea00cc0071c09002e00c800a804b08840f38c3f004a079c013805d189a59a4378832a804f009437c9669005900963b3811b058a1e04003814f03ce0b14003836d22f60d146094017838614ac256830c80230ff4a49400d800e00d2004c1f318410016a2186850ba6506c2004003805e00240018005009e028a004c017014500160028839067e0024034800d259e4ac413e8275004a04a4008886f0e66001401782b1050e009cbf8829b00b1009e967805102be493a012d2b1007e00bcc3c8047249e0ac4159922f013a07e41438279063601c40de80a7237604141808312801b002403480eb000a20e401782b7001a0a0c2b491ad00e200949a78128804b03ac002800900d220e415b800d050615a48d68567030e0cfc10382b105664f14143826300a248f40af93570415003694f800d025219d4008887727ca20dc1ae4011858e084413182b2801b4a7c01f802f30f25a6c023924325b60acc917809d03f219b413c831b00e206f4053817d09660102004c33f006200bc004841305aa0a8c006804b23dd0036151800510720adc0178863058e00f443a8861024e04140be8071024a55cc08440098062001401780eb0022010c94e805723f207dc43182c7049621bc439887527c21ccc429886127fa24e401391af00e201349208695006e002496c810901360094268832d01d605ac09e91f904960d643ba82ff06064b4c0ba86ab297e1fbc05687b10d1619540e84009807e071c0928121032a00240068229018e0a1ca01404d805e013405140278e664a7401f802f063e4904bf881bd05620a6c18d80a7004d015e19f802f0097011c0cb4043800a20e4017814501460094145833f005e5cf418a804701ea47cc1258bde806f0fb44aa403182e200ba008d17f0516460a002c02f000e028a000c00100620012000c6d5006e00c402580110002032401784c9099612fc1598043011e015c16e8bd100c220e410c831102c20e44b6d4061857e42ac0a2811e80af023c0008011009600c401b80c9005e132426582b3008612fc77d90bf00ae0c4441c82bf1769015e85683110275010e01780c9075a5b6c1de83c5029e023c05d804305ba015c4b490cc80af42fc01780c9075a41a4166854106622de201bc03105620df41594031825601e436a804b000200bc06481a5002204ac01b821900620aac0b28089108e08d41d440378096000401780c909920694008812b006a07d404882bf215642fc0a282dd1d3d00c6025800101920694008812b00622f4419382dd08061cc40b140318096000401780c909960e640d28091071200bc06481a5097e3bec85f8311044a007e0f38c3e800b0044002836f06e2069409582b1056609541ef82b910aa1e3400f85cb1046066a002c04b00020dfc0d2806505620acc0308005084200c415883df056604ac36786a5281202941a74031a0be00c44188036800b019415882b300c2015c02581a5000a01b2030c1a50096000414e82310e060284210806a80af01940258001034a004402b8061135e053415882b300ce20c477a84e51dfd019e77b883080c32ed41a98e1280af019417f804b0002069484480612112422c15882a1053a0a1c02b903920e6139c3508333045901960d2804b002204e415882b300ca0a84033908b01ee40e2033c1a500960a74033806d81fe1dba033c04b034a0a8413c80fa80cb0acc0088139034a012c0008065211249b493a806701162f42033c73f0e7649c4939827b2afa477c11f922880cb004409c804b00c2022c5e88065176a004409c81a50a1649f2032c01117a20ac409c804b034a01945da81cb0e360a6c14f8bd902fe1dbc0f0867c80cb13945da406185660ac40d284a72116424c272869900ae0b8c46b88f505be1cfc39d8741211e424484c86770e12566c042405780da019c839829b2071014e2cc8eb48097004402981a501450046000804b00ae0694008848f00d600142c3401180ae069402580112e1e012a02bc04b00ae00dc01580bc80af000402586d5005e011c00b804f2e79012e029804b034a1b52025c0010096015c06484cb005d015e025812b009e01e418a404b80ae012a029c12b04910146028800280970004025804f002e03f4001804d00a30144125824523960a2c8e44051825208f49279243050648f2025c04b009b001c03282b08097032401784c9000e417c15996db077a05441b44043822e2f42018c38106b61f7411f8f98800306ac1ea800080235a0c1e8400584f609e41284001800200140188011008601ca008d69704f6584c00882ad076a4f341ec809903520fea021c00500961b54a9380010062014c095805100c213848d08279009a190c15682fd002a010a030c23926aa001c250826d00fe03b40c88bd117b22ed416e808f0e36432a028d4230771012e00280010256217c0088403270a1b34398403180020014018807f000e) (ReplayFast.packedGroup 5 0x544a4a4007800a002c00986070002068c004805d0182200c07480df2d861594003970305c2074c0f48e33074e1ed400b8356800f000400581a3001205440e440058002002c016800f000e0014aa981e7002a31446298805189900161f180070002200c0188029072600140bb400f80160004401800f077e0022009c001066e384a007c00b000203a401681c50c6e5252005c1310002200c1e54005804a040a001c1ab0ff90006001800103465252001c1ab001e000401d8151000607a46268c3717f2001402283e9288218dc1c580e118a25374b9a86f30e2e008c61696ef02320f549969703005e1c340248012800b00ec0a88c13189a030c1a38be6800706ac0a8803b0002003c7098e2d19fa373c001800b008a0f5438d860b2cb260646a18983130a08ac218883f1082055c41c80d3004d000e0d580011c5a384c285803b1842003c67e9557288218dc1c5815702d203841408e3312b253743798e050e2e03341ea96ef0d720014001400f8002003ca20801905420ac200cc1ab0032003c0008021292a18dc140955702d20544a2080e107d20f840ab87bb2dde1e24b81801b00060014019802b0f86567c8e8810d06f64a52002c1ab00aa1e24a4a863710721eec7098e2d184238cc4ac8e05006e092425f800506be14a4b0a815d102a0464096401b835600040078021292a18dcb7783e90f32006414095570f760f5400d801d037100ce0f48c1301b2302a011c12d03d204da00ec1ab012e25f44ca810d02d6174a00cc1ab001e000401094950c6e20e40a8944101c20fa435c86d507aa008c00c87172dde5c0cbc94019807252543a6894f275e00740f48e13309a006200ecc37309a30b200dc1ab28820fa4031932d1119003e0d58001001e0074a4a80cf02a2011400581a50036384c7168dcf07a6055416e8c8c803706ac000800f003a033c00581a5008a07a41e78c4d186e055416e8be6801706ac0009495019e13ec0a880450046002c1e080e1006607a41e78c3700364fd461640339c2600645168dce8017525406581e91c26002c00c400f83de524c7098e35266a0df4702800b85a2350a000c1ab0752038400a8007001e2ed402f8bd102ee59a409581eb00622e140058bd907a623ec24d85d30a66000402d400f87fa00540f38033001e00c40d380350fae0102007c033002a079c61b83fd18a231341d480e1000e006ca6e8bf900b600f400082ab001d00f60d583b707b60ea442282ab2e5100ce0d583fd03ce00fc0168015189a30dc28583b902ae0ea40708033007a006c1d185bb093a05741ea8c2c80670ee400383a900ee0614085801503ce0b3c1fe87bb034e))) (q (ReplayFast.packedGroup 2 0x50a001c0011006001c001871707921e2402e80050012181c2b2800d03460ea41dc803501c2055c36588ed107e084c00f4009800a1594003800d0346079c61b40078002002c07483e91006037c1e583970256608c000800b0346002400381e91c59001e000800b100603a4b6181a3000a159400396f52fb2) (q (ReplayFast.packedGroup 1 0x1c002856503ce0032004c007000a159400681a30465000e00383b902ae000402e8009000a159400681a307921e2400180351db2313475a80530386) (ReplayFast.packedGroup 0 0x142b281a3000e003400880030002200c0f64003834600040018009012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37827 : (runProg 6 (evenMask 217) (s37827,get4 s37827 0) p37827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h79 h80 h84 h88 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s37827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,(R Z6648 u108 108),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4327,(R Z7539 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5112 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2383 45),Z5718,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3505,Z6815,(R u65 Z130 65)⟩,⟨Z1138,Z4568,Z7711,Z1138⟩,⟨Z1850,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R (R (R Z5811 u60 60) u120 120) u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3716,Z6987,(R (R u8 Z376 8) u24 24)⟩,⟨Z1368,(R (R (R Z4711 u60 60) u120 120) u124 124),Z7817,Z1368⟩,⟨(R u8 Z2034 8),Z5463,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2769,Z6020,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z556 79),Z3882,Z7251,(R u79 Z556 79)⟩,⟨(R u29 Z1477 29),Z4991,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2231,(R (R Z5585 u60 60) u124 124),Z2231,Z2231⟩,⟨(R Z2995 u124 124),Z6372,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3311 u120 120) u124 124),Z6700,(R u65 Z27 65)⟩,⟨Z934,Z4402,Z7560,Z934⟩,⟨Z1750,(R (R Z5145 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u16 Z2454 16),Z5741,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3568,Z6842,(R (R Z192 u72 72) u84 84)⟩,⟨(R u88 Z1184 88),(R (R Z4610 u60 60) u124 124),Z7736,(R u88 Z1184 88)⟩,⟨(R u109 Z1906 109),(R (R Z5382 u84 84) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),(R (R Z5833 u103 103) u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z480,Z3756,(R Z7020 u108 108),Z480⟩,⟨Z1394,Z4908,Z7846,Z1394⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5496 u60 60) u124 124),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2807,Z6092,Z2807,Z2807⟩⟩,⟨⟨Z579,(R Z4091 u103 103),Z7312,Z579⟩,⟨(R u29 Z1501 29),Z5022,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2253,Z5623,Z2253,Z2253⟩,⟨Z3038,Z6444,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3335,Z6748,(R u1 Z45 1)⟩,⟨Z993,(R (R Z4460 u60 60) u124 124),(R Z7598 u108 108),Z993⟩,⟨Z1791,Z5176,Z1791,Z1791⟩,⟨(R u49 Z2505 49),(R Z5763 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3616,(R Z6864 u108 108),(R u8 Z262 8)⟩,⟨(R u93 Z1293 93),(R Z4643 u103 103),Z7762,(R u93 Z1293 93)⟩,⟨Z1954,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1954,Z1954⟩,⟨(R Z2649 u60 60),(R Z5853 u120 120),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z501,Z3800,Z7119,Z501⟩,⟨Z1414,(R Z4947 u84 84),Z1414,Z1414⟩,⟨Z2152,Z5537,Z2152,Z2152⟩,⟨Z2848,Z6172,Z2848,Z2848⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4148,Z7390,(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1533 93),Z5040,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,Z6540,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,Z6795,(R u1 Z92 1)⟩,⟨Z1091,Z4527,Z7628,Z1091⟩,⟨Z1826,(R Z5322 u84 84),Z1826,Z1826⟩,⟨Z2522,(R Z5791 u103 103),Z2522,Z2522⟩⟩,⟨⟨Z300,Z3672,Z6909,Z300⟩,⟨Z1344,(R (R Z4684 u60 60) u124 124),Z7785,Z1344⟩,⟨Z1975,(R (R Z5440 u60 60) u124 124),Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z5922,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z534 u15 15),Z3854,Z7166,(R Z534 u15 15)⟩,⟨Z1442,Z4965,Z1442,Z1442⟩,⟨Z2187,(R Z5564 u103 103),Z2187,Z2187⟩,⟨Z2942,Z6244,Z2942,Z2942⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4188,Z7514,(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5081 u84 84),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2335 45),Z5678,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3216,(R Z6601 u108 108),Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3268,Z6664,(R u1 Z9 1)⟩,⟨Z894,Z4347,Z7543,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5122,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2394 45),Z5724,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z157,Z3530,Z6830,Z157⟩,⟨Z1167,(R (R Z4580 u60 60) u124 124),(R Z7716 u108 108),Z1167⟩,⟨Z1857,(R (R Z5365 u84 84) u103 103),Z1857,Z1857⟩,⟨(R u113 Z2558 113),(R Z5818 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3722,Z6996,(R u65 Z440 65)⟩,⟨Z1381,(R Z4719 u120 120),(R Z7822 u108 108),Z1381⟩,⟨(R u8 Z2039 8),Z5474,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2780,Z6036,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z566 16),Z3886,Z7270,(R u16 Z566 16)⟩,⟨(R u29 Z1483 29),Z5003,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2236 u108 108),Z5599,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2999,Z6388,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3315 u120 120) u124 124),Z6714,(R u65 Z32 65)⟩,⟨Z959,Z4427,Z7579,Z959⟩,⟨Z1756,Z5159,Z1756,Z1756⟩,⟨Z2475,Z5745,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z221 65),Z3575,Z6848,(R u65 Z221 65)⟩,⟨Z1200,Z4616,(R Z7741 u108 108),Z1200⟩,⟨Z1930,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1930,Z1930⟩,⟨(R u113 Z2605 113),(R Z5837 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z485,Z3762,Z7028,Z485⟩,⟨Z1401,Z4914,Z1401,Z1401⟩,⟨Z2083,Z5501,Z2083,Z2083⟩,⟨Z2831,Z6120,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z583 16),Z4102,Z7344,(R u16 Z583 16)⟩,⟨(R u29 Z1505 29),Z5027,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2264,(R (R Z5628 u103 103) u120 120),Z2264,Z2264⟩,⟨(R Z3047 u124 124),Z6504,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,(R Z6757 u108 108),(R u65 Z65 65)⟩,⟨Z1003,Z4479,Z7606,Z1003⟩,⟨(R Z1813 u103 103),Z5185,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2509 113),Z5768,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z281,Z3633,Z6869,Z281⟩,⟨Z1322,Z4655,Z7772,Z1322⟩,⟨Z1962,(R (R Z5413 u84 84) u120 120),Z1962,Z1962⟩,⟨(R Z2653 u60 60),(R (R Z5860 u60 60) u124 124),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z505,Z3818,Z7131,Z505⟩,⟨Z1419,(R Z4951 u84 84),Z1419,Z1419⟩,⟨Z2158,(R Z5543 u103 103),Z2158,Z2158⟩,⟨Z2857,Z6193,Z2857,Z2857⟩⟩,⟨⟨Z696,Z4156,Z7491,Z696⟩,⟨Z1553,(R Z5047 u120 120),Z1553,Z1553⟩,⟨(R u109 Z2319 109),Z5652,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3180,Z6556,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3430,Z6800,(R u1 Z102 1)⟩,⟨(R Z1118 u24 24),(R (R Z4542 u60 60) u124 124),(R Z7690 u108 108),(R Z1118 u24 24)⟩,⟨Z1830,(R Z5330 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2526 49),Z5796,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3680,Z6923,(R u79 Z343 79)⟩,⟨Z1349,(R Z4694 u120 120),(R Z7797 u108 108),Z1349⟩,⟨Z1987,Z5447,Z1987,Z1987⟩,⟨Z2734,Z5964,Z2734,Z2734⟩⟩,⟨⟨(R u79 Z539 79),Z3861,Z7207,(R u79 Z539 79)⟩,⟨(R (R Z1461 u84 84) u124 124),Z4974,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2198,Z5570,Z2198,Z2198⟩,⟨(R Z2969 u60 60),Z6264,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4276 u84 84),Z7519,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5089,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2339 45),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3234,Z6613,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3278,Z6677,(R u65 Z19 65)⟩,⟨Z908,(R (R Z4359 u60 60) u124 124),(R Z7547 u108 108),Z908⟩,⟨Z1729,Z5133,Z1729,Z1729⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z5728 u103 103) u120 120),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨Z161,Z3538,Z6834,Z161⟩,⟨(R Z1173 u24 24),(R Z4591 u103 103),Z7726,(R Z1173 u24 24)⟩,⟨(R Z1866 u108 108),(R (R Z5374 u84 84) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2577 49),(R (R Z5824 u103 103) u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z455 u77 77),Z3730,Z7011,(R Z455 u77 77)⟩,⟨Z1385,(R (R Z4724 u60 60) u124 124),(R Z7830 u108 108),Z1385⟩,⟨Z2044,Z5479,Z2044,Z2044⟩,⟨(R Z2784 u120 120),Z6060,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u16 Z570 16),Z4063,Z7278,(R u16 Z570 16)⟩,⟨(R u93 Z1488 93),Z5007,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2240 u108 108),Z5607,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,Z6412,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,Z6726,(R u1 Z37 1)⟩,⟨Z980,(R Z4440 u103 103),Z7583,Z980⟩,⟨Z1762,(R Z5165 u103 103),Z1762,Z1762⟩,⟨(R Z2485 u80 80),(R Z5749 u120 120),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3585,Z6855,(R u65 Z233 65)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R Z4627 u103 103),(R Z7748 u108 108),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z1941,(R (R Z5392 u84 84) u103 103),Z1941,Z1941⟩,⟨(R u113 Z2615 113),Z5845,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z491,Z3767,Z7059,Z491⟩,⟨Z1406,Z4919,Z1406,Z1406⟩,⟨(R u109 Z2116 109),(R (R Z5507 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6140,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z594,(R (R Z4111 u60 60) u124 124),Z7364,Z594⟩,⟨(R u29 Z1509 29),(R Z5031 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2268 u60 60),(R (R Z5635 u60 60) u124 124),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3051,Z6520,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,Z6765,(R u65 Z69 65)⟩,⟨Z1042,(R (R Z4503 u60 60) u124 124),(R Z7613 u108 108),Z1042⟩,⟨Z1818,(R (R Z5190 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2513 113),Z5773,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z292,Z3641,Z6873,Z292⟩,⟨Z1329,(R (R Z4664 u60 60) u124 124),(R Z7777 u108 108),Z1329⟩,⟨Z1966,(R Z5417 u84 84),Z1966,Z1966⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z5865 u120 120),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z509,Z3827,Z7147,Z509⟩,⟨Z1427,Z4955,Z1427,Z1427⟩,⟨Z2171,Z5552,Z2171,Z2171⟩,⟨Z2893,(R Z6208 u108 108),Z2893,Z2893⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4175 u120 120),Z7495,(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),(R (R (R Z5051 u60 60) u120 120) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2325 109),Z5661,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,Z6572,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,Z6805,(R u65 Z116 65)⟩,⟨(R u88 Z1124 88),Z4548,Z7699,(R u88 Z1124 88)⟩,⟨Z1834,(R Z5345 u84 84),Z1834,Z1834⟩,⟨(R u49 Z2530 49),Z5800,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3686,Z6960,(R u8 Z357 8)⟩,⟨Z1353,(R (R Z4700 u60 60) u124 124),(R Z7802 u108 108),Z1353⟩,⟨Z1999,Z5455,Z1999,Z1999⟩,⟨Z2748,Z5988,Z2748,Z2748⟩⟩,⟨⟨(R u79 Z544 79),Z3874,Z7221,(R u79 Z544 79)⟩,⟨(R (R Z1465 u84 84) u124 124),Z4980,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2210,Z5576,Z2210,Z2210⟩,⟨Z2979,Z6280,Z2979,Z2979⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z4284 u84 84) u103 103),Z7523,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u88 Z1637 88),Z5095,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2359 109),(R Z5698 u120 120),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3243,Z6624,Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3293,Z6684,(R u65 Z23 65)⟩,⟨(R Z930 u84 84),Z4367,Z7555,(R Z930 u84 84)⟩,⟨Z1735,(R Z5140 u103 103),Z1735,Z1735⟩,⟨Z2435,(R (R Z5735 u60 60) u124 124),Z2435,Z2435⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3543,Z6838,(R (R Z188 u72 72) u84 84)⟩,⟨(R u88 Z1179 88),Z4600,Z7732,(R u88 Z1179 88)⟩,⟨(R Z1870 u108 108),(R (R Z5378 u84 84) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2587 49),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z472,Z3737,Z7015,Z472⟩,⟨Z1390,Z4732,Z7835,Z1390⟩,⟨(R u8 Z2049 8),(R Z5490 u120 120),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2792,(R Z6076 u108 108),Z2792,Z2792⟩⟩,⟨⟨Z575,Z4079,Z7291,Z575⟩,⟨(R u93 Z1493 93),Z5011,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2246,(R Z5617 u103 103),Z2246,Z2246⟩,⟨(R Z3022 u60 60),Z6428,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,Z6737,(R u1 Z41 1)⟩,⟨(R Z986 u84 84),Z4450,Z7587,(R Z986 u84 84)⟩,⟨Z1773,Z5172,Z1773,Z1773⟩,⟨(R u49 Z2492 49),Z5754,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3595,Z6859,(R u8 Z250 8)⟩,⟨(R u93 Z1281 93),(R (R Z4635 u103 103) u120 120),Z7754,(R u93 Z1281 93)⟩,⟨Z1947,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1947,Z1947⟩,⟨Z2628,(R Z5849 u120 120),Z2628,Z2628⟩⟩,⟨⟨Z497,Z3794,Z7087,Z497⟩,⟨Z1410,(R Z4941 u84 84),Z1410,Z1410⟩,⟨Z2136,Z5527,Z2136,Z2136⟩,⟨Z2842,Z6156,Z2842,Z2842⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4126 u84 84),Z7376,(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1529 93),(R Z5035 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2303 45),(R Z5643 u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6533,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3395,Z6773,Z88⟩,⟨(R u93 Z1077 93),Z4519,Z7621,(R u93 Z1077 93)⟩,⟨Z1822,(R Z5317 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2517 113),(R Z5784 u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3647,Z6879,(R Z296 u72 72)⟩,⟨Z1336,(R Z4679 u120 120),(R Z7781 u108 108),Z1336⟩,⟨Z1971,Z5434,Z1971,Z1971⟩,⟨(R u49 Z2682 49),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z516,Z3843,(R Z7153 u108 108),Z516⟩,⟨(R Z1437 u60 60),Z4961,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2183 u108 108),(R Z5559 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2928 113),Z6224,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z767 79),Z4182,Z7499,(R u79 Z767 79)⟩,⟨(R u93 Z1581 93),(R (R Z5055 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2331 45),Z5670,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3207,Z6588,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R Z6811 u108 108),(R u65 Z126 65)⟩,⟨(R u88 Z1133 88),Z4556,Z7706,(R u88 Z1133 88)⟩,⟨Z1838,(R (R Z5355 u84 84) u103 103),Z1838,Z1838⟩,⟨(R u113 Z2550 113),Z5806,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3708,Z6969,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1357,Z4706,Z7811,Z1357⟩,⟨Z2003,Z5459,Z2003,Z2003⟩,⟨Z2755,(R Z6004 u108 108),Z2755,Z2755⟩⟩,⟨⟨Z548,Z3878,Z7243,Z548⟩,⟨(R u29 Z1472 29),Z4984,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2214,Z5580,Z2214,Z2214⟩,⟨Z2991,Z6352,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4302 u60 60) u84 84) u124 124),(R Z7532 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1650 88),(R (R Z5099 u60 60) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2363 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3258,(R Z6636 u108 108),Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3264,(R Z6652 u108 108),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4336,Z7540,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5116,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2384 45),Z5720,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z141,Z3506,Z6816,Z141⟩,⟨Z1140,(R Z4576 u120 120),(R Z7712 u108 108),Z1140⟩,⟨Z1851,(R Z5361 u84 84),Z1851,Z1851⟩,⟨(R u113 Z2555 113),(R (R Z5814 u60 60) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z406,Z3718,Z6992,Z406⟩,⟨Z1369,(R (R (R Z4712 u60 60) u120 120) u124 124),(R Z7818 u108 108),Z1369⟩,⟨Z2036,Z5464,Z2036,Z2036⟩,⟨Z2770,Z6024,Z2770,Z2770⟩⟩,⟨⟨(R u79 Z557 79),Z3883,(R Z7258 u108 108),(R u79 Z557 79)⟩,⟨(R u29 Z1478 29),Z4997,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2232,Z5586,Z2232,Z2232⟩,⟨(R Z2996 u124 124),(R Z6376 u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3312 u120 120) u124 124),Z6704,(R u65 Z28 65)⟩,⟨Z936,(R (R Z4411 u60 60) u124 124),Z7562,Z936⟩,⟨Z1751,Z5147,Z1751,Z1751⟩,⟨(R u16 Z2455 16),Z5742,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3569,Z6843,(R (R Z193 u72 72) u84 84)⟩,⟨Z1186,(R (R Z4611 u60 60) u124 124),Z7738,Z1186⟩,⟨(R u109 Z1917 109),(R Z5383 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2602 113),(R (R Z5834 u103 103) u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z481,Z3758,Z7022,Z481⟩,⟨Z1395,Z4909,Z7847,Z1395⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5498,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2809,Z6096,Z2809,Z2809⟩⟩,⟨⟨Z580,(R Z4092 u103 103),Z7314,Z580⟩,⟨(R u29 Z1502 29),Z5024,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2255,Z5624,Z2255,Z2255⟩,⟨Z3042,Z6448,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3337,Z6751,(R u65 Z62 65)⟩,⟨Z997,Z4467,Z7599,Z997⟩,⟨Z1799,(R (R Z5180 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2506 113),(R (R Z5764 u103 103) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3619,(R Z6866 u108 108),(R u8 Z263 8)⟩,⟨Z1304,(R Z4644 u103 103),Z7764,Z1304⟩,⟨Z1956,(R Z5410 u84 84),Z1956,Z1956⟩,⟨(R Z2650 u60 60),(R (R Z5854 u60 60) u124 124),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z502,Z3811,Z7120,Z502⟩,⟨Z1415,(R (R Z4948 u84 84) u120 120),Z1415,Z1415⟩,⟨Z2154,(R (R Z5539 u60 60) u124 124),Z2154,Z2154⟩,⟨Z2851,Z6180,Z2851,Z2851⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4151,Z7395,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z5041,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),(R Z5648 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3169,(R Z6544 u108 108),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3418,Z6796,(R u1 Z99 1)⟩,⟨Z1095,Z4535,Z7629,Z1095⟩,⟨Z1827,(R (R Z5323 u84 84) u120 120),Z1827,Z1827⟩,⟨(R u49 Z2523 49),(R (R Z5792 u103 103) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3674,Z6911,(R u8 Z310 8)⟩,⟨Z1345,Z4687,Z7789,Z1345⟩,⟨Z1976,Z5441,Z1976,Z1976⟩,⟨(R u113 Z2720 113),(R Z5926 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z535 u15 15),Z3855,Z7168,(R Z535 u15 15)⟩,⟨Z1445,Z4968,Z1445,Z1445⟩,⟨(R Z2188 u108 108),(R Z5565 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2946,Z6252,Z2946,Z2946⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z4254 u84 84),(R Z7515 u108 108),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 Z1592 93),(R Z5083 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2336 45),(R Z5680 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3228,(R Z6604 u108 108),Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3272,Z6668,(R u1 Z11 1)⟩,⟨Z904,Z4352,Z7544,Z904⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5124 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2396 45),(R Z5725 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u8 Z158 8),Z3531,Z6831,(R u8 Z158 8)⟩,⟨(R Z1169 u24 24),Z4584,Z7718,(R Z1169 u24 24)⟩,⟨Z1860,(R (R Z5369 u84 84) u120 120),Z1860,Z1860⟩,⟨Z2574,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),Z3725,(R Z7002 u108 108),(R u65 Z446 65)⟩,⟨Z1382,(R Z4720 u120 120),(R Z7825 u108 108),Z1382⟩,⟨(R u8 Z2040 8),Z5475,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R Z2781 u120 120),Z6037,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z567,(R Z3958 u120 120),(R Z7272 u108 108),Z567⟩,⟨(R u93 Z1484 93),(R Z5004 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2237 u108 108),(R Z5600 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3011,Z6392,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3316 u120 120) u124 124),Z6720,(R u65 Z34 65)⟩,⟨Z960,Z4435,Z7580,Z960⟩,⟨Z1759,(R Z5161 u120 120),Z1759,Z1759⟩,⟨(R Z2482 u108 108),Z5746,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3577,(R Z6849 u108 108),(R u65 Z226 65)⟩,⟨(R u88 Z1229 88),Z4619,Z7742,(R u88 Z1229 88)⟩,⟨Z1936,(R Z5388 u84 84),Z1936,Z1936⟩,⟨(R u113 Z2612 113),(R (R Z5840 u60 60) u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z486,Z3763,Z7029,Z486⟩,⟨Z1402,Z4916,Z1402,Z1402⟩,⟨(R u45 Z2084 45),Z5502,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6128,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z584 16),Z4103,Z7353,(R u16 Z584 16)⟩,⟨(R u29 Z1506 29),Z5028,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2265 u60 60),(R (R (R Z5629 u60 60) u103 103) u124 124),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z3048 u124 124),(R Z6508 u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,Z6758,(R u65 Z66 65)⟩,⟨Z1004,Z4480,Z7607,Z1004⟩,⟨(R Z1814 u103 103),Z5186,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2510 113),(R Z5770 u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z282,Z3635,Z6870,Z282⟩,⟨Z1323,(R Z4659 u120 120),Z7774,Z1323⟩,⟨Z1963,(R (R Z5414 u84 84) u120 120),Z1963,Z1963⟩,⟨(R Z2654 u60 60),(R (R Z5861 u60 60) u124 124),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z506,Z3823,(R Z7138 u108 108),Z506⟩,⟨Z1421,Z4952,Z1421,Z1421⟩,⟨Z2159,Z5545,Z2159,Z2159⟩,⟨(R Z2864 u24 24),Z6196,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z714,(R Z4159 u103 103),Z7492,Z714⟩,⟨(R u29 Z1554 29),(R (R Z5048 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2320 109),Z5654,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3181,Z6560,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3456,Z6801,(R u1 Z103 1)⟩,⟨(R Z1119 u24 24),(R (R Z4543 u60 60) u124 124),Z7691,(R Z1119 u24 24)⟩,⟨Z1831,(R Z5335 u84 84),Z1831,Z1831⟩,⟨(R u49 Z2527 49),Z5797,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3682,(R Z6925 u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1350,(R Z4696 u120 120),(R Z7798 u108 108),Z1350⟩,⟨Z1989,Z5449,Z1989,Z1989⟩,⟨Z2736,Z5968,Z2736,Z2736⟩⟩,⟨⟨Z541,Z3866,(R Z7208 u108 108),Z541⟩,⟨(R Z1462 u124 124),(R (R Z4976 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2199,Z5571,Z2199,Z2199⟩,⟨(R Z2970 u60 60),(R Z6268 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4277 u84 84),Z7520,(R u16 (R u8 Z792 8) 16)⟩,⟨Z1606,Z5090,Z1606,Z1606⟩,⟨(R u109 Z2356 109),Z5688,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3235,Z6615,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3279,Z6680,(R u65 Z20 65)⟩,⟨Z926,Z4363,(R Z7550 u108 108),Z926⟩,⟨Z1730,(R (R Z5135 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u109 Z2420 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z165,Z3539,Z6835,Z165⟩,⟨(R u88 Z1175 88),(R Z4592 u103 103),Z7728,(R u88 Z1175 88)⟩,⟨Z1867,(R Z5375 u84 84),Z1867,Z1867⟩,⟨(R u49 Z2578 49),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z459,Z3732,Z7012,Z459⟩,⟨Z1386,(R (R Z4726 u60 60) u124 124),(R Z7832 u108 108),Z1386⟩,⟨(R u8 Z2045 8),(R Z5481 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2785,Z6064,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z572 16),Z4067,Z7280,(R u16 Z572 16)⟩,⟨(R u93 Z1489 93),(R Z5008 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,Z5610,Z2241,Z2241⟩,⟨Z3019,Z6416,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3320,Z6729,(R u1 Z38 1)⟩,⟨(R Z983 u84 84),Z4442,Z7584,(R Z983 u84 84)⟩,⟨Z1763,(R Z5166 u103 103),Z1763,Z1763⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z5750 u60 60) u124 124),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3586,(R Z6856 u108 108),(R u65 Z239 65)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R Z4630 u103 103),(R Z7749 u108 108),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨Z1943,(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z5846,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z492,Z3769,(R Z7061 u108 108),Z492⟩,⟨Z1407,Z4920,Z1407,Z1407⟩,⟨(R u109 Z2121 109),Z5508,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6144 u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z599,(R (R Z4112 u60 60) u124 124),(R Z7370 u108 108),Z599⟩,⟨(R u29 Z1510 29),(R (R Z5032 u103 103) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2297 45),Z5636,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3105,Z6524,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,Z6766,(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),(R (R Z4504 u60 60) u124 124),(R Z7616 u108 108),(R u29 Z1044 29)⟩,⟨Z1819,(R (R Z5191 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2514 113),(R (R Z5776 u60 60) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z293,Z3642,Z6875,Z293⟩,⟨Z1330,Z4667,(R Z7778 u108 108),Z1330⟩,⟨Z1967,(R Z5423 u103 103),Z1967,Z1967⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z5866 u60 60) u124 124),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z510,Z3829,Z7148,Z510⟩,⟨Z1430,Z4957,Z1430,Z1430⟩,⟨Z2179,Z5554,Z2179,Z2179⟩,⟨(R u49 Z2895 49),Z6212,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z4178 u60 60) u124 124),Z7496,(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1566 29),(R Z5052 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5666,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3197,(R Z6576 u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,Z6807,(R u65 Z117 65)⟩,⟨(R u88 Z1125 88),Z4550,Z7700,(R u88 Z1125 88)⟩,⟨Z1835,(R Z5347 u84 84),Z1835,Z1835⟩,⟨(R u49 Z2531 49),Z5801,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3688,Z6962,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1354,Z4702,Z7803,Z1354⟩,⟨Z2000,(R Z5456 u103 103),Z2000,Z2000⟩,⟨Z2749,Z5992,Z2749,Z2749⟩⟩,⟨⟨(R u79 Z545 79),Z3875,Z7239,(R u79 Z545 79)⟩,⟨(R u29 Z1468 29),Z4981,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2211,(R Z5577 u120 120),Z2211,Z2211⟩,⟨Z2982,Z6284,Z2982,Z2982⟩⟩,⟨⟨(R u16 Z796 16),(R Z4296 u84 84),(R Z7524 u108 108),(R u16 Z796 16)⟩,⟨(R u88 Z1641 88),Z5096,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2360 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3245,Z6625,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3294,Z6688,(R u65 Z24 65)⟩,⟨(R Z931 u84 84),Z4368,Z7556,(R Z931 u84 84)⟩,⟨Z1736,Z5141,Z1736,Z1736⟩,⟨(R u16 Z2442 16),Z5736,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R Z189 u72 72),Z3563,Z6839,(R Z189 u72 72)⟩,⟨(R u88 Z1180 88),Z4603,Z7733,(R u88 Z1180 88)⟩,⟨Z1871,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2588 49),(R Z5830 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z475,Z3738,(R Z7016 u108 108),Z475⟩,⟨Z1391,(R Z4905 u84 84),Z7838,Z1391⟩,⟨(R u8 Z2050 8),(R (R Z5491 u60 60) u124 124),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2795,Z6080,Z2795,Z2795⟩⟩,⟨⟨(R u16 Z576 16),Z4083,Z7292,(R u16 Z576 16)⟩,⟨(R u93 Z1495 93),Z5014,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2247,Z5618,Z2247,Z2247⟩,⟨(R Z3023 u60 60),Z6432,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3328,Z6742,(R u1 Z42 1)⟩,⟨Z988,Z4451,Z7588,Z988⟩,⟨Z1774,Z5173,Z1774,Z1774⟩,⟨(R u49 Z2496 49),(R Z5757 u120 120),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z256,Z3613,Z6861,Z256⟩,⟨(R u93 Z1286 93),(R (R (R Z4638 u60 60) u103 103) u124 124),Z7757,(R u93 Z1286 93)⟩,⟨Z1948,(R Z5401 u84 84),Z1948,Z1948⟩,⟨Z2640,(R (R Z5850 u60 60) u124 124),Z2640,Z2640⟩⟩,⟨⟨Z498,Z3795,Z7089,Z498⟩,⟨Z1411,(R Z4942 u84 84),Z1411,Z1411⟩,⟨Z2145,(R (R Z5529 u60 60) u124 124),Z2145,Z2145⟩,⟨Z2843,Z6160,Z2843,Z2843⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4130,(R Z7377 u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1530 93),Z5036,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2306 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6536,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3397,Z6774,(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z4520,Z7622,(R u93 Z1082 93)⟩,⟨Z1823,(R Z5318 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2518 113),(R (R Z5786 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3649,Z6890,(R Z297 u72 72)⟩,⟨Z1341,(R Z4680 u120 120),Z7782,Z1341⟩,⟨Z1972,Z5436,Z1972,Z1972⟩,⟨(R u113 Z2708 113),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z522,Z3847,(R Z7156 u108 108),Z522⟩,⟨(R Z1438 u60 60),(R Z4962 u120 120),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R Z2184 u108 108),(R Z5560 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2933 113),Z6228,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z768 79),Z4183,Z7500,(R u79 Z768 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5056,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2332 45),Z5673,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3208,Z6592,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,Z6812,(R u65 Z127 65)⟩,⟨(R u88 Z1134 88),(R Z4559 u103 103),Z7707,(R u88 Z1134 88)⟩,⟨Z1845,(R Z5357 u84 84),Z1845,Z1845⟩,⟨(R u113 Z2551 113),(R Z5807 u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3710,Z6983,(R u8 Z366 8)⟩,⟨Z1358,Z4707,Z7813,Z1358⟩,⟨Z2030,(R Z5460 u120 120),Z2030,Z2030⟩,⟨Z2756,Z6008,Z2756,Z2756⟩⟩,⟨⟨(R u79 Z550 79),Z3879,Z7245,(R u79 Z550 79)⟩,⟨(R u29 Z1473 29),(R Z4987 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2215,(R (R (R Z5581 u60 60) u120 120) u124 124),Z2215,Z2215⟩,⟨Z2992,Z6360,Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4303 u60 60) u84 84) u124 124),Z7533,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1655 u80 80),Z5103,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2364 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3259,(R Z6640 u108 108),Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3266,Z6656,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4338 u103 103),Z7541,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5119 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2385 45),(R (R Z5722 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u8 Z147 8),Z3527,Z6817,(R u8 Z147 8)⟩,⟨Z1146,(R (R Z4578 u60 60) u124 124),(R Z7713 u108 108),Z1146⟩,⟨Z1854,(R Z5362 u84 84),Z1854,Z1854⟩,⟨(R u113 Z2556 113),(R (R Z5815 u60 60) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3719,(R Z6994 u108 108),(R u1 Z408 1)⟩,⟨Z1370,(R Z4716 u120 120),(R Z7819 u108 108),Z1370⟩,⟨(R u8 Z2037 8),Z5466,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2777,Z6028,Z2777,Z2777⟩⟩,⟨⟨Z562,Z3884,Z7259,Z562⟩,⟨(R u29 Z1480 29),(R (R Z4999 u60 60) u124 124),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2233,Z5593,Z2233,Z2233⟩,⟨Z2997,Z6380,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3313 u124 124),Z6708,(R u65 Z29 65)⟩,⟨Z941,(R (R Z4412 u60 60) u124 124),Z7566,Z941⟩,⟨Z1753,(R (R Z5154 u60 60) u124 124),Z1753,Z1753⟩,⟨Z2456,(R Z5743 u120 120),Z2456,Z2456⟩⟩,⟨⟨Z194,Z3570,Z6846,Z194⟩,⟨Z1190,(R (R Z4612 u60 60) u124 124),Z7739,Z1190⟩,⟨(R Z1920 u103 103),(R Z5385 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2603 113),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z482,Z3759,Z7025,Z482⟩,⟨Z1396,Z4912,Z7848,Z1396⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5499 u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2810,Z6100,Z2810,Z2810⟩⟩,⟨⟨Z581,Z4095,Z7323,Z581⟩,⟨(R u29 Z1503 29),(R Z5025 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2257,(R Z5625 u103 103),Z2257,Z2257⟩,⟨Z3044,Z6496,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,Z6753,(R u65 Z63 65)⟩,⟨Z998,Z4474,Z7601,Z998⟩,⟨Z1800,(R Z5183 u120 120),Z1800,Z1800⟩,⟨(R u113 Z2507 113),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3620,(R Z6867 u108 108),Z267⟩,⟨Z1307,(R Z4647 u103 103),(R Z7769 u108 108),Z1307⟩,⟨Z1957,(R Z5411 u84 84),Z1957,Z1957⟩,⟨Z2651,(R (R (R Z5857 u60 60) u120 120) u124 124),Z2651,Z2651⟩⟩,⟨⟨Z503,Z3813,Z7128,Z503⟩,⟨Z1416,(R (R (R Z4949 u60 60) u84 84) u124 124),Z1416,Z1416⟩,⟨Z2156,Z5540,Z2156,Z2156⟩,⟨Z2852,Z6184,Z2852,Z2852⟩⟩,⟨⟨Z671,Z4152,Z7397,Z671⟩,⟨(R u93 Z1535 93),Z5042,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2316 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3176,Z6548,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3422,Z6798,(R u1 Z100 1)⟩,⟨Z1114,(R Z4538 u120 120),Z7632,Z1114⟩,⟨Z1828,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2524 49),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z326 u15 15),Z3675,Z6912,(R Z326 u15 15)⟩,⟨Z1347,Z4688,Z7793,Z1347⟩,⟨Z1983,Z5442,Z1983,Z1983⟩,⟨(R u113 Z2726 113),Z5956,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z536,Z3856,(R Z7181 u108 108),Z536⟩,⟨Z1451,Z4970,Z1451,Z1451⟩,⟨Z2189,Z5567,Z2189,Z2189⟩,⟨Z2952,Z6256,Z2952,Z2952⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4266 u84 84),Z7516,(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5084 u84 84) u120 120),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2337 45),(R Z5681 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3229,Z6608,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3273,Z6672,(R u1 Z12 1)⟩,⟨Z906,(R Z4356 u120 120),Z7545,Z906⟩,⟨Z1712,Z5127,Z1712,Z1712⟩,⟨(R u109 Z2409 109),(R Z5726 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z159 8),Z3533,(R Z6832 u108 108),(R u8 Z159 8)⟩,⟨(R Z1171 u24 24),Z4587,Z7722,(R Z1171 u24 24)⟩,⟨Z1863,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1863,Z1863⟩,⟨Z2575,(R Z5821 u103 103),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z447 65),Z3726,Z7003,(R u65 Z447 65)⟩,⟨Z1383,(R (R Z4722 u60 60) u124 124),(R Z7826 u108 108),Z1383⟩,⟨Z2042,Z5476,Z2042,Z2042⟩,⟨(R Z2782 u120 120),Z6048,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z568,(R Z4058 u84 84),(R Z7273 u108 108),Z568⟩,⟨(R u93 Z1485 93),Z5005,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2238 u108 108),Z5603,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3012,Z6400,Z3012,Z3012⟩⟩⟩,⟨⟨⟨Z35,Z3317,(R Z6724 u108 108),Z35⟩,⟨Z962,Z4436,(R Z7581 u108 108),Z962⟩,⟨Z1760,(R (R Z5162 u60 60) u124 124),Z1760,Z1760⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z5747 u60 60) u120 120) u124 124),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3581,Z6850,(R u65 Z227 65)⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),Z4620,Z7743,(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨Z1937,(R Z5389 u84 84),Z1937,Z1937⟩,⟨(R u113 Z2613 113),(R Z5843 u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z488,Z3764,Z7030,Z488⟩,⟨Z1403,(R Z4917 u120 120),Z1403,Z1403⟩,⟨(R u109 Z2110 109),(R (R (R Z5503 u60 60) u120 120) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2835 u120 120),Z6132,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z585,(R Z4107 u120 120),Z7356,Z585⟩,⟨(R u29 Z1507 29),(R Z5029 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2266 u60 60),(R Z5631 u103 103),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3049 u124 124),Z6512,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3355,Z6759,(R u65 Z67 65)⟩,⟨Z1005,Z4494,Z7608,Z1005⟩,⟨Z1815,(R (R (R Z5187 u60 60) u120 120) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2511 113),(R (R Z5771 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z290,Z3637,Z6871,Z290⟩,⟨Z1327,(R (R Z4662 u60 60) u124 124),Z7775,Z1327⟩,⟨Z1964,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1964,Z1964⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z5863 u60 60) u120 120) u124 124),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z507,Z3824,Z7139,Z507⟩,⟨Z1424,Z4953,Z1424,Z1424⟩,⟨Z2161,(R (R Z5548 u60 60) u124 124),Z2161,Z2161⟩,⟨(R Z2865 u24 24),Z6200,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z715,(R Z4160 u103 103),Z7493,Z715⟩,⟨(R u29 Z1555 29),Z5049,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),Z5658,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3182,Z6564,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,Z6803,(R u1 Z104 1)⟩,⟨(R Z1121 u24 24),(R (R Z4544 u60 60) u124 124),Z7697,(R Z1121 u24 24)⟩,⟨Z1832,(R Z5340 u84 84),Z1832,Z1832⟩,⟨(R u49 Z2528 49),(R Z5798 u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3683,Z6930,(R u8 Z354 8)⟩,⟨Z1351,(R (R Z4697 u60 60) u124 124),(R Z7800 u108 108),Z1351⟩,⟨Z1996,(R Z5450 u120 120),Z1996,Z1996⟩,⟨Z2742,Z5976,Z2742,Z2742⟩⟩,⟨⟨Z542,Z3868,Z7218,Z542⟩,⟨(R (R Z1463 u84 84) u124 124),Z4977,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2203,(R Z5573 u120 120),Z2203,Z2203⟩,⟨(R Z2972 u60 60),Z6272,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4280 u84 84),Z7521,(R u16 Z793 16)⟩,⟨(R u16 Z1625 16),Z5091,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2357 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,Z6616,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3280,Z6681,(R u65 Z21 65)⟩,⟨Z928,Z4364,Z7552,Z928⟩,⟨Z1733,Z5137,Z1733,Z1733⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z5730 u103 103),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z176,Z3540,Z6836,Z176⟩,⟨(R u88 Z1177 88),Z4595,Z7729,(R u88 Z1177 88)⟩,⟨(R Z1868 u108 108),(R Z5376 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2579 49),(R Z5827 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z469,Z3733,Z7013,Z469⟩,⟨Z1388,(R (R Z4727 u60 60) u124 124),Z7833,Z1388⟩,⟨(R u8 Z2046 8),(R Z5483 u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2786 u120 120),Z6068,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z573,Z4071,Z7285,Z573⟩,⟨(R u93 Z1490 93),(R (R Z5009 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2243,Z5612,Z2243,Z2243⟩,⟨(R Z3020 u60 60),Z6420,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3323,Z6734,(R u1 Z39 1)⟩,⟨(R Z984 u84 84),Z4444,Z7585,(R Z984 u84 84)⟩,⟨Z1765,(R Z5167 u103 103),Z1765,Z1765⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z5751 u60 60) u124 124),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z244 u77 77),Z3589,Z6857,(R Z244 u77 77)⟩,⟨Z1254,(R Z4631 u103 103),(R Z7752 u108 108),Z1254⟩,⟨Z1945,(R Z5397 u84 84),Z1945,Z1945⟩,⟨(R u113 Z2617 113),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z495,Z3774,Z7066,Z495⟩,⟨Z1408,(R Z4937 u84 84),Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z5516,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2839 u103 103),Z6148,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z605,Z4115,Z7373,Z605⟩,⟨(R u93 Z1527 93),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2299 45),Z5637,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6528,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,Z6769,(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4515,Z7618,(R u93 Z1070 93)⟩,⟨Z1820,Z5192,Z1820,Z1820⟩,⟨(R u113 Z2515 113),(R (R Z5780 u60 60) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3644,Z6876,(R Z294 u72 72)⟩,⟨Z1333,Z4671,(R Z7779 u108 108),Z1333⟩,⟨Z1968,Z5424,Z1968,Z1968⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z5867 u60 60) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z511,Z3830,Z7150,Z511⟩,⟨(R Z1435 u60 60),(R Z4958 u103 103),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2180,(R (R Z5556 u60 60) u124 124),Z2180,Z2180⟩,⟨(R u113 Z2921 113),Z6216,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4179 u60 60) u124 124),Z7497,(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1568 29),(R Z5053 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2329,(R Z5668 u120 120),Z2329,Z2329⟩,⟨Z3199,Z6580,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,Z6808,(R u65 Z118 65)⟩,⟨Z1127,Z4551,Z7701,Z1127⟩,⟨Z1836,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1836,Z1836⟩,⟨(R u49 Z2532 49),(R Z5803 u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3691,Z6965,(R u8 Z360 8)⟩,⟨Z1355,Z4703,Z7804,Z1355⟩,⟨Z2001,Z5457,Z2001,Z2001⟩,⟨Z2750,Z5996,Z2750,Z2750⟩⟩,⟨⟨Z546,Z3876,(R Z7241 u108 108),Z546⟩,⟨(R u29 Z1470 29),Z4982,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2212,(R (R Z5578 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2989,Z6288,Z2989,Z2989⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4297 u84 84) u120 120),Z7525,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u88 Z1643 88),Z5097,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2361 109),Z5701,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3254,Z6628,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3300,Z6692,(R u65 Z25 65)⟩,⟨(R Z932 u84 84),Z4378,Z7558,(R Z932 u84 84)⟩,⟨Z1737,Z5143,Z1737,Z1737⟩,⟨(R u16 Z2448 16),Z5737,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3564,Z6840,(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1181 88),(R Z4607 u120 120),(R Z7734 u108 108),(R u88 Z1181 88)⟩,⟨(R u45 Z1873 45),(R Z5380 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2589 49),(R Z5831 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z478,Z3739,(R Z7017 u108 108),Z478⟩,⟨Z1392,Z4906,Z7844,Z1392⟩,⟨Z2051,Z5493,Z2051,Z2051⟩,⟨Z2796,Z6084,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z577 16),Z4087,Z7307,(R u16 Z577 16)⟩,⟨(R u93 Z1497 93),(R (R Z5018 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2249,(R Z5621 u120 120),Z2249,Z2249⟩,⟨(R Z3024 u60 60),Z6436,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3331,Z6743,(R u1 Z43 1)⟩,⟨Z991,(R (R Z4458 u60 60) u124 124),Z7591,Z991⟩,⟨Z1788,(R Z5174 u120 120),Z1788,Z1788⟩,⟨(R u49 Z2497 49),(R (R Z5758 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z257,Z3614,Z6862,Z257⟩,⟨(R u93 Z1287 93),(R (R (R Z4639 u60 60) u103 103) u124 124),Z7758,(R u93 Z1287 93)⟩,⟨Z1950,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1950,Z1950⟩,⟨Z2644,(R (R Z5851 u60 60) u124 124),Z2644,Z2644⟩⟩,⟨⟨Z499,Z3797,Z7098,Z499⟩,⟨Z1412,(R Z4943 u84 84),Z1412,Z1412⟩,⟨Z2150,(R Z5534 u103 103),Z2150,Z2150⟩,⟨Z2845,Z6164,Z2845,Z2845⟩⟩,⟨⟨(R Z615 u108 108),Z4143,(R Z7378 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1531 93),(R Z5038 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2312 45),Z5645,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6537,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3412,Z6777,(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R Z4523 u103 103),Z7625,(R u93 Z1083 93)⟩,⟨Z1824,(R Z5320 u84 84),Z1824,Z1824⟩,⟨(R u113 Z2519 113),(R (R Z5787 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z298,Z3651,Z6896,Z298⟩,⟨Z1342,(R (R Z4681 u60 60) u124 124),Z7783,Z1342⟩,⟨Z1973,Z5438,Z1973,Z1973⟩,⟨(R u113 Z2713 113),(R Z5871 u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z532,Z3848,Z7158,Z532⟩,⟨(R Z1439 u60 60),(R (R Z4963 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2185 u108 108),(R Z5561 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2934 113),Z6232,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4184,Z7512,(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1583 93),(R Z5075 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2333 45),Z5675,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3209,Z6596,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,Z6813,(R u65 Z128 65)⟩,⟨(R u88 Z1135 88),Z4566,Z7708,(R u88 Z1135 88)⟩,⟨Z1847,(R Z5358 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2552 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3713,Z6984,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1359,(R (R (R Z4709 u60 60) u120 120) u124 124),Z7814,Z1359⟩,⟨Z2032,(R (R Z5461 u60 60) u124 124),Z2032,Z2032⟩,⟨Z2757,Z6012,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z551 79),Z3880,Z7248,(R u79 Z551 79)⟩,⟨(R u29 Z1474 29),(R (R Z4988 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2229,(R Z5582 u120 120),Z2229,Z2229⟩,⟨(R Z2993 u124 124),Z6364,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4304 u60 60) u84 84) u124 124),Z7534,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5104,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2365 109),(R (R Z5714 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3260,(R Z6641 u108 108),Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3267,Z6660,(R u1 Z7 1)⟩,⟨Z883,Z4343,Z7542,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5120,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2393 45),Z5723,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u8 Z153 8),Z3528,Z6829,(R u8 Z153 8)⟩,⟨Z1148,(R (R Z4579 u60 60) u124 124),(R Z7715 u108 108),Z1148⟩,⟨Z1856,(R Z5363 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z5816,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3721,Z6995,(R u65 Z434 65)⟩,⟨Z1380,(R Z4718 u120 120),(R Z7821 u108 108),Z1380⟩,⟨Z2038,(R (R Z5470 u60 60) u124 124),Z2038,Z2038⟩,⟨Z2778,Z6032,Z2778,Z2778⟩⟩,⟨⟨Z565,Z3885,Z7267,Z565⟩,⟨(R u29 Z1481 29),Z5000,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2235,(R (R Z5595 u60 60) u124 124),Z2235,Z2235⟩,⟨(R Z2998 u124 124),Z6384,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3314 u120 120),Z6712,(R u65 Z30 65)⟩,⟨Z957,Z4416,Z7578,Z957⟩,⟨Z1755,Z5158,Z1755,Z1755⟩,⟨Z2469,(R (R Z5744 u60 60) u124 124),Z2469,Z2469⟩⟩,⟨⟨(R u1 Z195 1),Z3572,Z6847,(R u1 Z195 1)⟩,⟨Z1193,Z4615,Z7740,Z1193⟩,⟨Z1924,(R (R Z5386 u84 84) u120 120),Z1924,Z1924⟩,⟨(R u113 Z2604 113),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z483,Z3761,Z7027,Z483⟩,⟨Z1400,(R Z4913 u103 103),Z7851,Z1400⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5500 u60 60) u124 124),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2828,Z6108,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z582 16),Z4099,Z7326,(R u16 Z582 16)⟩,⟨(R u29 Z1504 29),(R (R Z5026 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2260,(R Z5627 u103 103),Z2260,Z2260⟩,⟨(R Z3046 u124 124),Z6500,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3341,Z6755,(R u65 Z64 65)⟩,⟨Z999,Z4475,Z7602,Z999⟩,⟨(R Z1812 u103 103),(R (R Z5184 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2508 113),(R Z5767 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z272,Z3632,(R Z6868 u108 108),Z272⟩,⟨Z1321,(R Z4648 u103 103),Z7770,Z1321⟩,⟨Z1960,(R (R (R (R Z5412 u60 60) u84 84) u120 120) u124 124),Z1960,Z1960⟩,⟨(R Z2652 u60 60),(R Z5859 u120 120),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z504,Z3814,(R Z7130 u108 108),Z504⟩,⟨Z1418,(R Z4950 u84 84),Z1418,Z1418⟩,⟨Z2157,Z5541,Z2157,Z2157⟩,⟨Z2854,Z6192,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z682 16),Z4155,Z7490,(R u16 Z682 16)⟩,⟨(R u93 Z1536 93),(R (R Z5044 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2318 109),(R (R Z5651 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3179,Z6552,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3427,(R Z6799 u108 108),(R u1 Z101 1)⟩,⟨(R Z1116 u24 24),(R Z4539 u120 120),Z7688,(R Z1116 u24 24)⟩,⟨Z1829,(R Z5325 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2525 49),(R Z5795 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3677,Z6915,(R u79 Z340 79)⟩,⟨Z1348,Z4691,Z7794,Z1348⟩,⟨Z1984,Z5443,Z1984,Z1984⟩,⟨Z2731,Z5960,Z2731,Z2731⟩⟩,⟨⟨(R Z537 u15 15),Z3857,Z7206,(R Z537 u15 15)⟩,⟨(R Z1460 u84 84),(R Z4971 u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2197,(R (R Z5569 u60 60) u124 124),Z2197,Z2197⟩,⟨Z2965,Z6260,Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z4274 u84 84),Z7517,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1594 93),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2338 45),(R Z5682 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3232,Z6612,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3274,Z6676,(R u1 Z18 1)⟩,⟨Z907,(R (R Z4358 u60 60) u124 124),(R Z7546 u108 108),Z907⟩,⟨Z1723,(R Z5130 u103 103),Z1723,Z1723⟩,⟨(R u109 Z2411 109),(R Z5727 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u8 Z160 8),Z3536,Z6833,(R u8 Z160 8)⟩,⟨(R Z1172 u24 24),Z4588,Z7725,(R Z1172 u24 24)⟩,⟨(R Z1865 u108 108),(R Z5373 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2576 49),(R Z5823 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3729,Z7007,(R u65 Z452 65)⟩,⟨Z1384,(R (R Z4723 u60 60) u124 124),(R Z7828 u108 108),Z1384⟩,⟨(R u8 Z2043 8),(R (R Z5478 u60 60) u124 124),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2783 u120 120),Z6052,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z569,(R Z4060 u84 84),(R Z7275 u108 108),Z569⟩,⟨(R u93 Z1486 93),Z5006,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2239 u108 108),(R (R Z5605 u60 60) u124 124),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3015,Z6408,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3318,Z6725,(R u1 Z36 1)⟩,⟨Z979,(R Z4439 u103 103),Z7582,Z979⟩,⟨Z1761,Z5163,Z1761,Z1761⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z5748 u120 120),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3582,Z6851,(R u65 Z232 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z4623 u103 103),Z7744,(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1940,(R (R Z5391 u84 84) u103 103),Z1940,Z1940⟩,⟨(R u113 Z2614 113),(R (R Z5844 u60 60) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z489,Z3765,Z7032,Z489⟩,⟨Z1404,(R (R Z4918 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u109 Z2115 109),(R (R Z5506 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6136,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z593,(R (R Z4110 u60 60) u124 124),(R Z7363 u108 108),Z593⟩,⟨(R u29 Z1508 29),(R Z5030 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2267 u60 60),(R Z5634 u120 120),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3050 u124 124),Z6516,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,Z6761,(R u65 Z68 65)⟩,⟨Z1009,Z4496,(R Z7612 u108 108),Z1009⟩,⟨(R Z1817 u103 103),(R Z5188 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2512 113),Z5772,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z291,Z3639,Z6872,Z291⟩,⟨Z1328,(R (R Z4663 u60 60) u124 124),(R Z7776 u108 108),Z1328⟩,⟨Z1965,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1965,Z1965⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z5864 u120 120),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z508,Z3826,Z7143,Z508⟩,⟨Z1425,Z4954,Z1425,Z1425⟩,⟨Z2170,(R Z5551 u103 103),Z2170,Z2170⟩,⟨(R Z2866 u24 24),Z6204,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4167,(R Z7494 u108 108),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1557 29),Z5050,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2323 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,Z6568,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,Z6804,(R u65 Z115 65)⟩,⟨(R u88 Z1122 88),Z4547,(R Z7698 u108 108),(R u88 Z1122 88)⟩,⟨Z1833,(R Z5342 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R (R Z5799 u60 60) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3684,Z6951,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1352,(R (R Z4699 u60 60) u124 124),(R Z7801 u108 108),Z1352⟩,⟨Z1998,(R (R Z5451 u60 60) u124 124),Z1998,Z1998⟩,⟨Z2745,Z5980,Z2745,Z2745⟩⟩,⟨⟨(R u79 Z543 79),Z3873,(R Z7220 u108 108),(R u79 Z543 79)⟩,⟨(R (R Z1464 u84 84) u124 124),Z4978,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2209,(R (R Z5574 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2978,Z6276,Z2978,Z2978⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z4282 u84 84) u103 103),Z7522,(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1628 u24 24),Z5093,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2358 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3242,Z6620,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3284,Z6683,(R u65 Z22 65)⟩,⟨Z929,Z4366,Z7553,Z929⟩,⟨Z1734,Z5139,Z1734,Z1734⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z5731 u103 103),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨Z182,Z3542,Z6837,Z182⟩,⟨(R u88 Z1178 88),Z4599,Z7731,(R u88 Z1178 88)⟩,⟨(R Z1869 u108 108),(R Z5377 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2586 49),(R (R Z5828 u103 103) u120 120),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z471,Z3735,Z7014,Z471⟩,⟨Z1389,(R (R Z4728 u60 60) u124 124),Z7834,Z1389⟩,⟨(R u8 Z2048 8),Z5489,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2787,Z6072,Z2787,Z2787⟩⟩,⟨⟨Z574,Z4075,Z7288,Z574⟩,⟨(R u93 Z1492 93),Z5010,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2244,(R (R Z5614 u60 60) u124 124),Z2244,Z2244⟩,⟨(R Z3021 u60 60),(R Z6424 u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,Z6735,(R u1 Z40 1)⟩,⟨(R Z985 u84 84),Z4447,Z7586,(R Z985 u84 84)⟩,⟨Z1770,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2490 49),Z5752,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3591,Z6858,Z247⟩,⟨(R u29 Z1255 29),(R Z4632 u103 103),(R Z7753 u108 108),(R u29 Z1255 29)⟩,⟨Z1946,(R (R Z5399 u84 84) u120 120),Z1946,Z1946⟩,⟨Z2626,(R Z5848 u120 120),Z2626,Z2626⟩⟩,⟨⟨Z496,Z3793,Z7082,Z496⟩,⟨Z1409,(R Z4940 u84 84),Z1409,Z1409⟩,⟨Z2133,(R (R Z5518 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2841,Z6152,Z2841,Z2841⟩⟩,⟨⟨(R Z612 u80 80),Z4119,Z7375,(R Z612 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5034 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2302 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6532,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3393,(R Z6772 u108 108),Z87⟩,⟨(R u93 Z1076 93),Z4518,Z7619,(R u93 Z1076 93)⟩,⟨Z1821,(R Z5314 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2516 113),(R (R (R Z5783 u60 60) u120 120) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3645,Z6877,(R Z295 u72 72)⟩,⟨Z1335,Z4675,(R Z7780 u108 108),Z1335⟩,⟨Z1969,Z5426,Z1969,Z1969⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z5868,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z512,Z3842,(R Z7152 u108 108),Z512⟩,⟨(R Z1436 u60 60),Z4959,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2182,Z5557,Z2182,Z2182⟩,⟨(R u113 Z2927 113),Z6220,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z722 u77 77),(R (R Z4180 u60 60) u124 124),Z7498,(R Z722 u77 77)⟩,⟨(R u93 Z1580 93),(R (R Z5054 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2330 45),(R (R Z5669 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3206,Z6584,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,Z6810,(R u65 Z125 65)⟩,⟨(R u88 Z1132 88),Z4552,Z7702,(R u88 Z1132 88)⟩,⟨Z1837,(R Z5353 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R (R Z5804 u60 60) u124 124),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3707,Z6966,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1356,Z4704,Z7810,Z1356⟩,⟨Z2002,Z5458,Z2002,Z2002⟩,⟨Z2754,Z6000,Z2754,Z2754⟩⟩,⟨⟨Z547,Z3877,Z7242,Z547⟩,⟨(R u29 Z1471 29),(R Z4983 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2213,Z5579,Z2213,Z2213⟩,⟨Z2990,Z6292,Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4299 u84 84) u120 120),Z7531,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1647 88),(R Z5098 u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u109 Z2362 109),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3255,(R Z6632 u108 108),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3306,Z6696,(R u65 Z26 65)⟩,⟨(R Z933 u84 84),Z4395,Z7559,(R Z933 u84 84)⟩,⟨Z1749,(R Z5144 u120 120),Z1749,Z1749⟩,⟨(R u16 Z2453 16),(R (R Z5740 u60 60) u124 124),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R Z191 u84 84),Z3566,(R Z6841 u108 108),(R Z191 u84 84)⟩,⟨(R u88 Z1182 88),(R Z4608 u120 120),Z7735,(R u88 Z1182 88)⟩,⟨(R u109 Z1905 109),(R Z5381 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z479,Z3741,(R Z7019 u108 108),Z479⟩,⟨Z1393,Z4907,Z7845,Z1393⟩,⟨Z2067,(R Z5495 u120 120),Z2067,Z2067⟩,⟨Z2797,Z6088,Z2797,Z2797⟩⟩,⟨⟨(R u16 Z578 16),Z4088,Z7311,(R u16 Z578 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5021 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2251,(R (R Z5622 u60 60) u124 124),Z2251,Z2251⟩,⟨Z3037,Z6440,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3333,Z6746,(R u1 Z44 1)⟩,⟨Z992,(R (R Z4459 u60 60) u124 124),Z7597,Z992⟩,⟨Z1789,(R (R Z5175 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2502 49),(R Z5762 u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3615,(R Z6863 u108 108),(R u8 Z261 8)⟩,⟨(R u93 Z1292 93),(R (R (R Z4640 u60 60) u103 103) u124 124),Z7761,(R u93 Z1292 93)⟩,⟨Z1951,(R (R Z5408 u84 84) u120 120),Z1951,Z1951⟩,⟨Z2647,Z5852,Z2647,Z2647⟩⟩,⟨⟨Z500,Z3799,Z7101,Z500⟩,⟨Z1413,(R Z4945 u84 84),Z1413,Z1413⟩,⟨Z2151,Z5535,Z2151,Z2151⟩,⟨Z2846,Z6168,Z2846,Z2846⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4147,Z7383,(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),(R (R Z5039 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2313 109),Z5646,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6539,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,Z6793,(R u1 Z91 1)⟩,⟨(R u93 Z1088 93),(R Z4524 u103 103),Z7626,(R u93 Z1088 93)⟩,⟨Z1825,(R Z5321 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2521 113),(R Z5789 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3671,Z6906,(R Z299 u72 72)⟩,⟨Z1343,(R (R Z4683 u60 60) u124 124),Z7784,Z1343⟩,⟨Z1974,(R Z5439 u120 120),Z1974,Z1974⟩,⟨(R u113 Z2714 113),(R (R Z5872 u60 60) u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z533 u15 15),Z3850,Z7165,(R Z533 u15 15)⟩,⟨Z1440,Z4964,Z1440,Z1440⟩,⟨(R Z2186 u108 108),(R (R (R Z5563 u60 60) u103 103) u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2939 113),Z6240,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4187,Z7513,(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5080 u84 84) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),(R (R Z5677 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,Z6600,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3503,Z6814,(R u65 Z129 65)⟩,⟨(R u88 Z1137 88),Z4567,Z7710,(R u88 Z1137 88)⟩,⟨Z1848,(R (R Z5359 u84 84) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2553 113),Z5809,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3715,Z6986,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1360,(R (R (R Z4710 u60 60) u120 120) u124 124),Z7815,Z1360⟩,⟨Z2033,Z5462,Z2033,Z2033⟩,⟨Z2768,Z6016,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z555 79),Z3881,(R Z7250 u108 108),(R u79 Z555 79)⟩,⟨(R u29 Z1475 29),Z4990,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2230,(R (R Z5584 u60 60) u124 124),Z2230,Z2230⟩,⟨(R Z2994 u124 124),Z6368,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4310 u84 84),Z7536,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5110,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2382,(R Z5717 u103 103),Z2382,Z2382⟩,⟨Z3261,(R Z6644 u108 108),Z3261,Z3261⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37827 ok37827)
