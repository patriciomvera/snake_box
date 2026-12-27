import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s41259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443416757) (lf 108861583835156) (lf 57349)) (node (lf 10268876937) (lf 918817891968114712) (lf 10268876937) (lf 10268876937)) (node (lf 135801968418983) (lf 954849992890810398) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544308438262509879364) (lf 85221547401228) (lf 12544308438262509879364) (lf 12544308438262509879364))) (node (node (lf 1122313) (lf 3285391) (lf 127555160834096) (lf 1122313)) (node (lf 100617059377319) (lf 900815593925050414) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058221) (lf 783718704742776862) (lf 12685058221) (lf 12685058221)) (node (lf 1810643) (lf 1071941933398343700) (lf 1810643) (lf 1810643))) (node (node (lf 25840603766799) (lf 3424567) (lf 8560181064089500958776) (lf 25840603766799)) (node (lf 130304007577771) (lf 9371630615761105649680) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172895966150788) (lf 900818892795478068) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 1071953478740197424) (lf 1876163) (lf 1876163))) (node (node (lf 117110136283283) (lf 3162467) (lf 117110136283283) (lf 117110136283283)) (node (lf 864788446912544936) (lf 139647641436176) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130306155323595) (lf 7527172397661583638574) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638241449) (lf 7305739390291907379208) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 1204363) (lf 17114783927) (lf 9002947938064399990804) (lf 1204363)) (node (lf 990895282651873420) (lf 109962102800456) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1405158271937331224) (lf 819749700650844204) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 134704470204565) (lf 891797947497889800) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 92918464454789) (lf 3293453) (lf 129755526299716) (lf 92918464454789)) (node (lf 128104447402149) (lf 1008913531129298998) (lf 128104447402149) (lf 128104447402149)) (node (lf 8523341855) (lf 9371729702649489375262) (lf 8523341855) (lf 8523341855)) (node (lf 1843421) (lf 11006861348) (lf 1843421) (lf 1843421))) (node (node (lf 711647915559436422) (lf 3506497) (lf 936857582734803014) (lf 711647915559436422)) (node (lf 1433647) (lf 6715326490739862650896) (lf 1433647) (lf 1433647)) (node (lf 57729796874311) (lf 13691584588) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 1044943975603830854) (lf 7047258149) (lf 7047258149))) (node (node (lf 17044108140563) (lf 3178869) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339638579237) (lf 86871619387416) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707800064226900869260) (lf 7896125296833490157620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726061) (lf 666609719254876172) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 4630814725) (lf 2007273) (lf 7305739397988488773654) (lf 4630814725)) (node (lf 319523) (lf 900827138461597726) (lf 319523) (lf 319523)) (node (lf 12416622745) (lf 864790094971142196) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 936833944040112140) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 11476770955) (lf 3522847) (lf 130857453863016) (lf 11476770955)) (node (lf 128105521160329) (lf 963880277192015939) (lf 128105521160329) (lf 128105521160329)) (node (lf 11806492703664705601584) (lf 7822284265248361283614) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 778271) (lf 16509747227) (lf 778271) (lf 778271))) (node (node (lf 10035244958226898321416) (lf 3440973) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131404458762415) (lf 7527046280379342618640) (lf 131404458762415) (lf 131404458762415)) (node (lf 13490512009) (lf 98967589650476) (lf 13490512009) (lf 13490512009)) (node (lf 15369543845) (lf 1108016360619688046) (lf 15369543845) (lf 15369543845))) (node (node (lf 87421443301511) (lf 3473791) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702591025317) (lf 6715398552731947221016) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920488879407022094) (lf 116560447045686) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1144045712696983726) (lf 8707691942095406694412) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 1543626759) (lf 115457138711704186634747998) (lf 127554355527716) (lf 1543626759)) (node (lf 99517145063557) (lf 1376419) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548459) (lf 12886179904) (lf 1548459) (lf 1548459)) (node (lf 1745097) (lf 891797947900542990) (lf 1745097) (lf 1745097))) (node (node (lf 86321394720901) (lf 3522861) (lf 7305739412282139934768) (lf 86321394720901)) (node (lf 1417261) (lf 14362894422) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 123155906297886) (lf 1663171) (lf 1663171)) (node (lf 15101321425) (lf 792724804284579878) (lf 15101321425) (lf 15101321425))) (node (node (lf 936845489248256136) (lf 3490135) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 35737416622097) (lf 7379517363785671557136) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758980235) (lf 117659287601196) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 8559964864919107715080) (lf 16577847527) (lf 16577847527))) (node (node (lf 7896026205551422750854) (lf 954842291477438480) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 9371810764144247308312) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159329734800) (lf 116561655005256) (lf 123159329734800) (lf 123159329734800)) (node (lf 64329148440629) (lf 9530507278) (lf 64329148440629) (lf 64329148440629))))) (node (node (node (node (lf 155659) (lf 2023543) (lf 135249863294996) (lf 155659)) (node (lf 1269787) (lf 1143997876692082712) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 94569275555884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262509764628) (lf 107762542403652) (lf 12544308438262509764628) (lf 12544308438262509764628))) (node (node (lf 9739988966106397196292) (lf 3482023) (lf 11812208688) (lf 9739988966106397196292)) (node (lf 127005875314855) (lf 13087653934) (lf 127005875314855) (lf 127005875314855)) (node (lf 1548461) (lf 1144006674933071902) (lf 1548461) (lf 1548461)) (node (lf 1827019) (lf 738675561106538518) (lf 1827019) (lf 1827019))) (node (node (lf 2080497675) (lf 3211577) (lf 936849886153408568) (lf 2080497675)) (node (lf 97318390243469) (lf 783712106733486096) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 1144013272673927220) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 891813891691561016) (lf 1892547) (lf 1892547))) (node (node (lf 99516071190661) (lf 3211625) (lf 99516071190661) (lf 99516071190661)) (node (lf 864788446778294416) (lf 783712107270357016) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 130305886871693) (lf 116559910174766) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 7305793433487435923464) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1597587) (lf 140204310421719) (lf 91269531746326) (lf 1597587)) (node (lf 10551960965571011592206) (lf 116558702215235) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 101717107974297) (lf 963864888726962220) (lf 101717107974297) (lf 101717107974297)) (node (lf 47834326425623) (lf 1107970729612066824) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 92919001391241) (lf 3195157) (lf 114362497499206) (lf 92919001391241)) (node (lf 101716168335497) (lf 900827140743299136) (lf 101716168335497) (lf 101716168335497)) (node (lf 17114341567) (lf 7896017198347805163550) (lf 17114341567) (lf 17114341567)) (node (lf 1810637) (lf 12349300792) (lf 1810637) (lf 1810637))) (node (node (lf 783713206178758790) (lf 3195205) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 25841409253391) (lf 9371657637358869921808) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120437257) (lf 15033761888) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 1107994370387132486) (lf 7852564549) (lf 7852564549))) (node (node (lf 47830836387863) (lf 3162487) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325255864357) (lf 819747501359153176) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747527) (lf 123157382692916) (lf 7449747527) (lf 7449747527)) (node (lf 130307497500845) (lf 108861046964236) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 13221568645) (lf 135256306679992) (lf 7674728322658879438870) (lf 13221568645)) (node (lf 1466531) (lf 1008913529518686238) (lf 1466531) (lf 1466531)) (node (lf 12416524441) (lf 963869286773473332) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 1098963530625744908) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 7453250302387237781643) (lf 3260709) (lf 135255768875116) (lf 7453250302387237781643)) (node (lf 8560118005452542083208) (lf 954875276826345539) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 869299194305118384) (lf 7527172388865490616350) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321375) (lf 1269888) (lf 15101321375) (lf 15101321375))) (node (node (lf 97316511015053) (lf 3408207) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015105872015) (lf 6715398548333900709904) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912455598217) (lf 100067101294636) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 81372987424776) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615985488019) (lf 85771571191824) (lf 100615985488019) (lf 100615985488019)) (node (lf 6936804533563976614036) (lf 95667712540696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448785) (lf 123157516910646) (lf 5436448785) (lf 5436448785)) (node (lf 1990771) (lf 6789077437138304417806) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4765048839) (lf 140203773386943) (lf 11006902308) (lf 4765048839)) (node (lf 125906229502117) (lf 810742501865848876) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564827) (lf 13423050824) (lf 1564827) (lf 1564827)) (node (lf 1843353) (lf 1071941932995690510) (lf 1843353) (lf 1843353))) (node (node (lf 112710479126669) (lf 3522863) (lf 7305793455477668479024) (lf 112710479126669)) (node (lf 26941055082509) (lf 15033983072) (lf 26941055082509) (lf 26941055082509)) (node (lf 55531042086981) (lf 810742502201393196) (lf 55531042086981) (lf 55531042086981)) (node (lf 942181) (lf 1044926383417786406) (lf 942181) (lf 942181))) (node (node (lf 12013707411) (lf 3440987) (lf 12013707411) (lf 12013707411)) (node (lf 1369129474381414416) (lf 7379562399781945344016) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 42336231399437) (lf 7896017207143898185774) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 108860778528776) (lf 16577781927) (lf 16577781927))) (node (node (lf 31337759301641) (lf 9663963152) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407855638) (lf 116558433779736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7718215763) (lf 7896161338824648720460) (lf 7718215763) (lf 7718215763)) (node (lf 13724904574675183108148) (lf 792711608333107214) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1138821) (lf 69826975031351) (lf 7674674278363839266836) (lf 1138821)) (node (lf 1302683) (lf 13087604892) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651826838) (lf 105564391833664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470319301) (lf 698134917183275016) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 9740205143287027277830) (lf 3227913) (lf 127555697705016) (lf 9740205143287027277830)) (node (lf 6715398561535624495238) (lf 954862082686738484) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362592303) (lf 7822194193255813709854) (lf 4362592303) (lf 4362592303)) (node (lf 1663131) (lf 882790749182656534) (lf 1663131) (lf 1663131))) (node (node (lf 87420906365067) (lf 3473723) (lf 8781541999571487998020) (lf 87420906365067)) (node (lf 130304812884133) (lf 900805697045331984) (lf 130304812884133) (lf 130304812884133)) (node (lf 963880284776317062) (lf 1144014372185554998) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 891820486613844036) (lf 1925283) (lf 1925283))) (node (node (lf 117110136348821) (lf 3342697) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 918820096091717656) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301325) (lf 139649654702126) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 7674737322161552801800) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1409359877) (lf 140204310192311) (lf 108861718052886) (lf 1409359877)) (node (lf 105014031999119) (lf 1278019) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953526455) (lf 819750800162471982) (lf 12953526455) (lf 12953526455)) (node (lf 12617996332616565440534) (lf 10403020812) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 7379382255801213173892) (lf 3277079) (lf 134153707094086) (lf 7379382255801213173892)) (node (lf 97318121808009) (lf 1008913531800387648) (lf 97318121808009) (lf 97318121808009)) (node (lf 12819226783) (lf 7379517371482252951582) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 13288128539) (lf 6510338135) (lf 6510338135))) (node (node (lf 44531361898509) (lf 3342661) (lf 44531361898509) (lf 44531361898509)) (node (lf 91277957943850287122169894) (lf 900812294115098640) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455614661) (lf 7527055302971760164908) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 1098992668690514000) (lf 16443580645) (lf 16443580645))) (node (node (lf 47830836371475) (lf 3449251) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025198314593337364) (lf 11275534360) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5033746447) (lf 105565330604086) (lf 5033746447) (lf 5033746447)) (node (lf 8523735147) (lf 130851279847436) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 11074183301) (lf 16443613405) (lf 8560226081394077073430) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 1144001175226966046) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516147) (lf 918834390011314230) (lf 516147) (lf 516147)) (node (lf 14430150809) (lf 675618017685717006) (lf 14430150809) (lf 14430150809))) (node (node (lf 9887652990688889487364) (lf 3211559) (lf 135256305746036) (lf 9887652990688889487364)) (node (lf 3154485291) (lf 13690830915) (lf 3154485291) (lf 3154485291)) (node (lf 106115624272048) (lf 7896125284738862252062) (lf 106115624272048) (lf 106115624272048)) (node (lf 1144037465621446814) (lf 828752501791981604) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 114910844559503) (lf 3391829) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959783715651750) (lf 7895990169053459496976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15638077641) (lf 109962706092076) (lf 15638077641) (lf 15638077641)) (node (lf 7449927719) (lf 7305577260705321746440) (lf 7449927719) (lf 7449927719))) (node (node (lf 118208171532423) (lf 774698305241579536) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857884217955877012) (lf 98966247473176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395977) (lf 7896125303430559924288) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 91268994875406) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13355786375) (lf 140203706269886) (lf 114360350015526) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 918828892922937388) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 855787295240175770) (lf 1144026466008154188) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761939) (lf 10403086356) (lf 761939) (lf 761939))) (node (node (lf 112711552966797) (lf 3309873) (lf 891809491833110576) (lf 112711552966797)) (node (lf 59926403915789) (lf 17047249022) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681115941660810297348) (lf 954857690277511212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 1107976778201088038) (lf 942187) (lf 942187))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783081) (lf 109960827043856) (lf 106114751783081) (lf 106114751783081)) (node (lf 59928551661581) (lf 7527091332868290822190) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059760200) (lf 135249057988616) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1261038683667218440) (lf 1143993478645571600) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 101717107957911) (lf 123155503644696) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309215443) (lf 123158993305676) (lf 16309215443) (lf 16309215443)) (node (lf 16443662517) (lf 936826796409225230) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1138823) (lf 16577880279) (lf 9076680871163843870740) (lf 1138823)) (node (lf 121506572181645) (lf 107214061928494) (lf 121506572181645) (lf 121506572181645)) (node (lf 31339772813337) (lf 1376412) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443416773) (lf 10402988040) (lf 16443416773) (lf 16443416773))) (node (node (lf 110510650499207) (lf 3457291) (lf 12349079608) (lf 110510650499207)) (node (lf 8486322024707295297670) (lf 864791194952532022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309023) (lf 7527055295275178770462) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 1071941933532561430) (lf 6510321741) (lf 6510321741))) (node (node (lf 96217938927759) (lf 3375425) (lf 8781587035567761784900) (lf 96217938927759)) (node (lf 8707655931444491223180) (lf 756691608480759824) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1646665) (lf 12886278208) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1071964473856475204) (lf 1876069) (lf 1876069))) (node (node (lf 7822230218758660702340) (lf 3309933) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16308953267) (lf 6420178589958019465240) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 7527136372163099492404) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930162339885) (lf 8781587002582412951560) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 2483134469) (lf 2023669) (lf 134150485868566) (lf 2483134469)) (node (lf 999903581552459926) (lf 774708756708950046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115288703145) (lf 963865988238589998) (lf 106115288703145) (lf 106115288703145)) (node (lf 14967038151) (lf 792718755963994124) (lf 14967038151) (lf 14967038151))) (node (node (lf 7379454317793767399556) (lf 3408159) (lf 130855843250256) (lf 7379454317793767399556)) (node (lf 128104447385737) (lf 13087801408) (lf 128104447385737) (lf 128104447385737)) (node (lf 70922862534705) (lf 8264961087021922041886) (lf 70922862534705) (lf 70922862534705)) (node (lf 778327) (lf 15570526312) (lf 778327) (lf 778327))) (node (node (lf 26939175837705) (lf 3342663) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318524510351) (lf 6420241635954756255760) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027399367) (lf 7084360466799689891884) (lf 14027399367) (lf 14027399367)) (node (lf 15906676933) (lf 1099005862830047336) (lf 15906676933) (lf 15906676933))) (node (node (lf 84022336846697872777953286) (lf 3359103) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 7895981166252251250712) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920488879407054918) (lf 9371846809433940754486) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523735087) (lf 7674584201973245181964) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1006706695) (lf 15839494332) (lf 96768029491236) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 100066832859171) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 417835) (lf 1144014371380248630) (lf 417835) (lf 417835)) (node (lf 1761481) (lf 747682759824424974) (lf 1761481) (lf 1761481))) (node (node (lf 95117487743115) (lf 3326247) (lf 8707691955289546227748) (lf 95117487743115)) (node (lf 15772000427) (lf 14227767363) (lf 15772000427) (lf 15772000427)) (node (lf 614467) (lf 9371900839435329765406) (lf 614467) (lf 614467)) (node (lf 1585337444088922204) (lf 1062939682415673380) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 114910844559497) (lf 3359063) (lf 114910844559497) (lf 114910844559497)) (node (lf 8781505959233624260750) (lf 7084360451406527102992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560226109437932765320) (lf 9371864818334892130348) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927463) (lf 82472499068936) (lf 16040927463) (lf 16040927463))) (node (node (lf 7895918115861830975622) (lf 900809545336029200) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638441930791) (lf 100065759117336) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085556881) (lf 9371909865326282195008) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880243) (lf 114358739402766) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208417415) (lf 3162371) (lf 101166881374256) (lf 11208417415)) (node (lf 1368103) (lf 11544059948) (lf 1368103) (lf 1368103)) (node (lf 12953559221) (lf 1144031963566293078) (lf 12953559221) (lf 12953559221)) (node (lf 680011) (lf 891797948303196180) (lf 680011) (lf 680011))) (node (node (lf 7527046286980976582794) (lf 3473717) (lf 8560172056890246201400) (lf 7527046286980976582794)) (node (lf 90673421238059478307651596) (lf 6420151563962208682000) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172896167502018) (lf 918829992770109486) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 936845489918836784) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86321931657363) (lf 3473761) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318390276241) (lf 116557896908816) (lf 97318390276241) (lf 97318390276241)) (node (lf 100344827939109294114947084) (lf 7822284274044454305838) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 197919140266056) (lf 7305703361494888349704) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 10268893333) (lf 783715955561054232) (lf 10268893333) (lf 10268893333)) (node (lf 101717107859607) (lf 810734804814692382) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 139652204838996) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 7305586274501646270484) (lf 2007253) (lf 2007253)))))) (node (node (node (node (node (lf 90119) (lf 16443547861) (lf 114359142055956) (lf 90119)) (node (lf 12416393365) (lf 10939990040) (lf 12416393365) (lf 12416393365)) (node (lf 135801968418967) (lf 963857192145567774) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544200348022960848916) (lf 85221681618958) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 13745036271623) (lf 3293443) (lf 129754184122416) (lf 13745036271623)) (node (lf 96218610196615) (lf 900827139535339566) (lf 96218610196615) (lf 96218610196615)) (node (lf 12685058205) (lf 864783498035593246) (lf 12685058205) (lf 12685058205)) (node (lf 1810635) (lf 81372450611220) (lf 1810635) (lf 1810635))) (node (node (lf 2080514063) (lf 3506487) (lf 891813889879621688) (lf 2080514063)) (node (lf 130303739125925) (lf 711654512695427088) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630279) (lf 954862088324022324) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1098975076504469552) (lf 1876131) (lf 1876131))) (node (node (lf 86321931657349) (lf 3195235) (lf 86321931657349) (lf 86321931657349)) (node (lf 797232803100295312) (lf 711654513232298008) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912724082829) (lf 109962840309806) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638012073) (lf 7674674271766769500168) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 1335435) (lf 16577781975) (lf 9076734914359372414996) (lf 1335435)) (node (lf 8117414155484147122316) (lf 109961632350275) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1405158271937314840) (lf 864785696924631084) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 9003002017000365523092) (lf 936833943771676680) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 110510650499205) (lf 3162383) (lf 130855037943876) (lf 110510650499205)) (node (lf 101716705222823) (lf 12215148598) (lf 101716705222823) (lf 101716705222823)) (node (lf 12953575607) (lf 6715425577628246376478) (lf 12953575607) (lf 12953575607)) (node (lf 15101304989) (lf 11141341222) (lf 15101304989) (lf 15101304989))) (node (node (lf 783705509597364358) (lf 3522881) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941189316623) (lf 7084261372214724771856) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120453641) (lf 14228455508) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 1062958374113345606) (lf 7852630117) (lf 7852630117))) (node (node (lf 30238247673875) (lf 3195253) (lf 30238247673875) (lf 30238247673875)) (node (lf 64325255864371) (lf 9371657641756916432920) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854109071898132620) (lf 112162266251316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 90169349013516) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 9463472261) (lf 16443580601) (lf 7674674279463350894614) (lf 9463472261)) (node (lf 1351843) (lf 918821190502998046) (lf 1351843) (lf 1351843)) (node (lf 106115288604825) (lf 900818891990171700) (lf 106115288604825) (lf 106115288604825)) (node (lf 135804116164759) (lf 1044920335097200652) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 13624254603) (lf 3178789) (lf 135255500439656) (lf 13624254603)) (node (lf 6789194545579406164104) (lf 13422362691) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11806492703664705568816) (lf 7896071241543333707806) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8523603999) (lf 16510050422) (lf 8523603999) (lf 8523603999))) (node (node (lf 10035389090457605750796) (lf 3457357) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 131403519221903) (lf 7822194185559232315408) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147913) (lf 9371756731943835041836) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 76974940848136) (lf 1892455) (lf 1892455))) (node (node (lf 100615985504407) (lf 3506559) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025301) (lf 7084333434206809341976) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 9371900852629469298742) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 828739305840508940) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 2617368583) (lf 115457138711704186634616894) (lf 129753378816036) (lf 2617368583)) (node (lf 125906229469349) (lf 1597608) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548443) (lf 1144019868938387520) (lf 1548443) (lf 1548443)) (node (lf 14295834777) (lf 936833944174329870) (lf 14295834777) (lf 14295834777))) (node (node (lf 95117487743109) (lf 3359023) (lf 7674674293757002055728) (lf 95117487743109)) (node (lf 26941055131685) (lf 1144031961552699459) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728707) (lf 9371954882630858309662) (lf 1728707) (lf 1728707)) (node (lf 15101305041) (lf 882796796832153638) (lf 15101305041) (lf 15101305041))) (node (node (lf 936845489248239752) (lf 3539287) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737416605713) (lf 7527091316375616405520) (lf 35737416605713) (lf 35737416605713)) (node (lf 1053954476615417994) (lf 123156845821996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 96766150443016) (lf 16040911047) (lf 16040911047))) (node (node (lf 1253401) (lf 963849490866397200) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 109961363914776) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159329702032) (lf 117661166649416) (lf 123159329702032) (lf 123159329702032)) (node (lf 1675403390463279156) (lf 8781388847497343172622) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 548875) (lf 69826975260759) (lf 9933160468) (lf 548875)) (node (lf 253979) (lf 89620802142238) (lf 253979) (lf 253979)) (node (lf 9076653869361651925158) (lf 95668787183662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916741) (lf 129752774959212) (lf 14295916741) (lf 14295916741))) (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 107764488110136) (lf 79791760533807327459983364)) (node (lf 127004935774343) (lf 819754099167117364) (lf 127004935774343) (lf 127004935774343)) (node (lf 1548445) (lf 6420241643651337650206) (lf 1548445) (lf 1548445)) (node (lf 1826971) (lf 747682760361295894) (lf 1826971) (lf 1826971))) (node (node (lf 25840603750407) (lf 3277113) (lf 1044936277210497080) (lf 25840603750407)) (node (lf 130304007577765) (lf 810733704497758224) (lf 130304007577765) (lf 130304007577765)) (node (lf 118210990497927) (lf 864791195288076342) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 936849887965347896) (lf 1892515) (lf 1892515))) (node (node (lf 117110136316053) (lf 3228009) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 819740904289386520) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 9371900848231422787630) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726091) (lf 7674728314962298044424) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 7158066364012550996100) (lf 140204310421687) (lf 96767089967126) (lf 7158066364012550996100)) (node (lf 10551960982613777399830) (lf 117658213859395) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12416639157) (lf 11544002604) (lf 12416639157) (lf 12416639157)) (node (lf 52232641372183) (lf 698136016963354636) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 110512261177481) (lf 3227925) (lf 127556637229126) (lf 110512261177481)) (node (lf 128105521160359) (lf 918839882200670272) (lf 128105521160359) (lf 128105521160359)) (node (lf 12819292335) (lf 98966650126366) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 13153894427) (lf 14832738461) (lf 14832738461))) (node (node (lf 1187857) (lf 3227973) (lf 1187857) (lf 1187857)) (node (lf 34637770711055) (lf 774711504548495376) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259970569) (lf 17047027838) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 1044949473161969744) (lf 7852564517) (lf 7852564517))) (node (node (lf 30238247673863) (lf 3211639) (lf 30238247673863) (lf 30238247673863)) (node (lf 64325255864341) (lf 864783497632940056) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436399631) (lf 139650057355316) (lf 5436399631) (lf 5436399631)) (node (lf 15906480301) (lf 114358605185036) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 10000375941) (lf 1040507) (lf 8560172038198548529174) (lf 10000375941)) (node (lf 1351717) (lf 10940039198) (lf 1351717) (lf 1351717)) (node (lf 516157) (lf 12080873524) (lf 516157) (lf 516157)) (node (lf 15101255893) (lf 1107970729880502284) (lf 15101255893) (lf 15101255893))) (node (node (lf 1155085) (lf 3309861) (lf 15838740588) (lf 1155085)) (node (lf 8560118009301034123400) (lf 963882476215304259) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 869299194305118384) (lf 7896107270340352737310) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114587351) (lf 1048699) (lf 17114587351) (lf 17114587351))) (node (node (lf 114908697059469) (lf 3457359) (lf 114908697059469) (lf 114908697059469)) (node (lf 131404458746023) (lf 7379481334988652527632) (lf 131404458746023) (lf 131404458746023)) (node (lf 15638012101) (lf 9371765739143089799212) (lf 15638012101) (lf 15638012101)) (node (lf 7047274535) (lf 6051198663690790535176) (lf 7047274535) (lf 7047274535))) (node (node (lf 118208171532435) (lf 711647910458277904) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 6715425574329711493144) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223433) (lf 139650191573046) (lf 6510223433) (lf 6510223433)) (node (lf 7986913395) (lf 7305586271203111387150) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 9597689991) (lf 140204243271902) (lf 96768163708966) (lf 9597689991)) (node (lf 125905692565637) (lf 810742495423397932) (lf 125905692565637) (lf 125905692565637)) (node (lf 1466539) (lf 954875281658249292) (lf 1466539) (lf 1466539)) (node (lf 1646745) (lf 1098963530759962638) (lf 1646745) (lf 1646745))) (node (node (lf 112711552868493) (lf 3178801) (lf 7674728336952530599984) (lf 112711552868493)) (node (lf 59926672416805) (lf 1144037459110920259) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734412128261) (lf 864785697729937452) (lf 46734412128261) (lf 46734412128261)) (node (lf 827459) (lf 1062940781927301158) (lf 827459) (lf 827459))) (node (node (lf 14161191059) (lf 3473755) (lf 14161191059) (lf 14161191059)) (node (lf 97318524526761) (lf 7527136352371890192400) (lf 97318524526761) (lf 97318524526761)) (node (lf 59928820162629) (lf 98967723868206) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 114358336749576) (lf 15503777959) (lf 15503777959))) (node (node (lf 31337759285257) (lf 10939924496) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104703966975552176150) (lf 8265105198911463276568) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430150867) (lf 116561923440716) (lf 14430150867) (lf 14430150867)) (node (lf 1675403389523623988) (lf 7674674275065304383502) (lf 1675403389523623988) (lf 1675403389523623988))))) (node (node (node (node (lf 1204357) (lf 13798732086116386390102) (lf 7305793440084505690132) (lf 1204357)) (node (lf 1269907) (lf 94568940011564) (lf 1269907) (lf 1269907)) (node (lf 9076653868811560468630) (lf 109962438344776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804037) (lf 698136016694919176) (lf 14832804037) (lf 14832804037))) (node (node (lf 9740205143287027277828) (lf 3260681) (lf 129754720993336) (lf 9740205143287027277828)) (node (lf 8486322024707362447522) (lf 1008913530995081268) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592287) (lf 94568603549726) (lf 4362592287) (lf 4362592287)) (node (lf 999920077649821850) (lf 891797948437413910) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 96216999387275) (lf 3506491) (lf 9076689904751377694788) (lf 96216999387275)) (node (lf 130303739076749) (lf 954848892573876240) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035937878814244998) (lf 900825489865244736) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 936856485035114564) (lf 1990851) (lf 1990851))) (node (node (lf 6641530511650192507012) (lf 3195245) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 954848893110747160) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 7527091336166825705524) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469458493610) (lf 8560181037701221892104) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 2483101701) (lf 135805189939383) (lf 114359276273686) (lf 2483101701)) (node (lf 122606218043535) (lf 1597596) (lf 122606218043535) (lf 122606218043535)) (node (lf 101717107875993) (lf 864786796436258862) (lf 101717107875993) (lf 101717107875993)) (node (lf 12618104422856248672278) (lf 9396248588) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 7379454313395251101828) (lf 3424537) (lf 135253218738246) (lf 7379454313395251101828)) (node (lf 128104984289445) (lf 12885426211) (lf 128104984289445) (lf 128104984289445)) (node (lf 17114325167) (lf 7527091324072197799966) (lf 17114325167) (lf 17114325167)) (node (lf 794719) (lf 13288824902) (lf 794719) (lf 794719))) (node (node (lf 26939175854089) (lf 3162439) (lf 26939175854089) (lf 26939175854089)) (node (lf 91277957943850287122169870) (lf 954855489643642896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13490512069) (lf 7822203208151649861676) (lf 13490512069) (lf 13490512069)) (node (lf 15638241477) (lf 1107999867945271376) (lf 15638241477) (lf 15638241477))) (node (node (lf 47832446984211) (lf 3187075) (lf 47832446984211) (lf 47832446984211)) (node (lf 93091568007182266614972436) (lf 1144006674530418712) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7449862215) (lf 9371810780636921724982) (lf 7449862215) (lf 7449862215)) (node (lf 69826438324271) (lf 135249326424076) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 13221666949) (lf 16376496348) (lf 9002947939163911618582) (lf 13221666949)) (node (lf 10773348927599370608674) (lf 94569275613228) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 516139) (lf 954863187030343734) (lf 516139) (lf 516139)) (node (lf 15101255881) (lf 10403037198) (lf 15101255881) (lf 15101255881))) (node (node (lf 9887797105876965343236) (lf 3227943) (lf 16375611508) (lf 9887797105876965343236)) (node (lf 3020251147) (lf 13691805772) (lf 3020251147) (lf 3020251147)) (node (lf 106115490054320) (lf 112160789856286) (lf 106115490054320) (lf 106115490054320)) (node (lf 1843297) (lf 882795697320525860) (lf 1843297) (lf 1843297))) (node (node (lf 97316510998665) (lf 3424597) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781442908838841073806) (lf 95667175669776) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027399305) (lf 7822338316140471222316) (lf 14027399305) (lf 14027399305)) (node (lf 7986798663) (lf 7674512142180183867400) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782210711) (lf 878296495001272336) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 7084369463003828371480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 44535388905489) (lf 112163071557696) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662547) (lf 96766553096206) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10134610055) (lf 1148553160883421374) (lf 130853024677926) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 918841537910636588) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575925) (lf 963886878959517780) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 738675560972320788) (lf 761931) (lf 761931))) (node (node (lf 6346382602072256233604) (lf 3375413) (lf 9076734929752535203888) (lf 6346382602072256233604)) (node (lf 90671650296583557193433100) (lf 702645114417381392) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681115943859833552900) (lf 11544100908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876611) (lf 828759098861748272) (lf 876611) (lf 876611))) (node (node (lf 1220629) (lf 3375457) (lf 1220629) (lf 1220629)) (node (lf 97318524493969) (lf 7822338300747308433424) (lf 97318524493969) (lf 97318524493969)) (node (lf 100344827939109294114947140) (lf 100067235512366) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 197919140266084) (lf 9127854088) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1261038683667202056) (lf 89620667891736) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 135802102669491) (lf 139648178307096) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134419) (lf 139651667968076) (lf 14430134419) (lf 14430134419)) (node (lf 16443662549) (lf 82473304375316) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1204359) (lf 16577880247) (lf 7674737328758622568468) (lf 1204359)) (node (lf 846763051944411276) (lf 98966986522676) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35737953558553) (lf 139649252294782) (lf 35737953558553) (lf 35737953558553)) (node (lf 14295802005) (lf 738675560167014408) (lf 14295802005) (lf 14295802005))) (node (node (lf 92919001325703) (lf 3178765) (lf 108864805060676) (lf 92919001325703)) (node (lf 97318121824421) (lf 918834384642531382) (lf 97318121824421) (lf 97318121824421)) (node (lf 8523341879) (lf 7895990176750040891422) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 1098963531296833558) (lf 6241820749) (lf 6241820749))) (node (node (lf 96217938911371) (lf 3408193) (lf 936856483223175236) (lf 96217938911371)) (node (lf 8707709976289488486540) (lf 6346391609265000529936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453701) (lf 918844286421270600) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 1098986071620747332) (lf 7315726437) (lf 7315726437))) (node (node (lf 7822230220957683957892) (lf 3285391) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16308920467) (lf 6641539518842936737816) (lf 16308920467) (lf 16308920467)) (node (lf 130306960629901) (lf 105565196386356) (lf 130306960629901) (lf 130306960629901)) (node (lf 1639370194860933196) (lf 936823497874341896) (lf 1639370194860933196) (lf 1639370194860933196)))) (node (node (node (lf 4630618117) (lf 16577896633) (lf 135249997512726) (lf 4630618117)) (node (lf 999903581552459918) (lf 878296495940796446) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288703129) (lf 11678220334) (lf 106115288703129) (lf 106115288703129)) (node (lf 16577650887) (lf 828747552983023628) (lf 16577650887) (lf 16577650887))) (node (node (lf 1006739467) (lf 3440927) (lf 135253889826896) (lf 1006739467)) (node (lf 101716705222793) (lf 1144019866924638272) (lf 101716705222793) (lf 101716705222793)) (node (lf 11806208975238779568176) (lf 100066161770526) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523604055) (lf 15838961772) (lf 8523604055) (lf 8523604055))) (node (node (lf 44531361882121) (lf 3457353) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015240155303) (lf 6641602564839673528336) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035271) (lf 7527082324569524437036) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 1108013062084804712) (lf 15906676901) (lf 15906676901))) (node (node (lf 84023517546404981246148614) (lf 3383707) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322573461) (lf 94568200896536) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322848423588385046542) (lf 7896125297933001785398) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 140203773485231) (lf 738667313292935180) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1543577607) (lf 134156258083004) (lf 107763145932836) (lf 1543577607)) (node (lf 99517413531813) (lf 109962438402120) (lf 99517413531813) (lf 99517413531813)) (node (lf 94905178124558540946620442) (lf 918839887569453120) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1761433) (lf 792718756098211854) (lf 1761433) (lf 1761433))) (node (node (lf 112709673787531) (lf 3375405) (lf 7674638259462424887334) (lf 112709673787531)) (node (lf 11745452171) (lf 1144030862041055299) (lf 11745452171) (lf 11745452171)) (node (lf 680003) (lf 8265105202209998159902) (lf 680003) (lf 680003)) (node (lf 12987084341976450695248) (lf 1071946881670430756) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 792713258540826760) (lf 3408215) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1450033) (lf 98965710602256) (lf 1450033) (lf 1450033)) (node (lf 630859) (lf 7896161321232462676012) (lf 630859) (lf 630859)) (node (lf 16577798375) (lf 7231799291609604079624) (lf 16577798375) (lf 16577798375))) (node (node (lf 7896026205551489900690) (lf 900827137522073616) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772698647) (lf 7527136356769936703512) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085524113) (lf 123158187999296) (lf 123709085524113) (lf 123709085524113)) (node (lf 16309182643) (lf 127552879132686) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 107763951239216) (lf 13355901063)) (node (lf 10846928735012479320070) (lf 13087637548) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953559213) (lf 15033663584) (lf 12953559213) (lf 12953559213)) (node (lf 679963) (lf 936833944576983060) (lf 679963) (lf 679963))) (node (node (lf 7527046286980775231620) (lf 3506485) (lf 9076680890955053170744) (lf 7527046286980775231620)) (node (lf 90673421238059478307602444) (lf 6641512492847125954576) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7822338331541218279556) (lf 11678318638) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 1044931880975925296) (lf 1892581) (lf 1892581))) (node (node (lf 99516071190675) (lf 3490145) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766673) (lf 9371900831738748370960) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939107644646129676) (lf 7896071250339426730030) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 197919140249672) (lf 7674638242969750470664) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 10268893321) (lf 810737553325326360) (lf 10268893321) (lf 10268893321)) (node (lf 135802102669479) (lf 819742004069449758) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 123159664394326) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007221) (lf 7674521155976508391444) (lf 2007221) (lf 2007221)))))) (node (node (node (node (node (lf 286727) (lf 16443547829) (lf 127553281785876) (lf 286727)) (node (lf 12416393353) (lf 10201096216) (lf 12416393353) (lf 12416393353)) (node (lf 105015642742935) (lf 10604478494) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308438262509879316) (lf 90170356359204) (lf 12544308438262509879316) (lf 12544308438262509879316))) (node (node (lf 40133315338247) (lf 3350935) (lf 130853695766576) (lf 40133315338247)) (node (lf 127005338443943) (lf 11677319203) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548469) (lf 900812295054622750) (lf 1548469) (lf 1548469)) (node (lf 1810587) (lf 81372451397652) (lf 1810587) (lf 1810587))) (node (node (lf 3154255887) (lf 3522871) (lf 8560226100085774745656) (lf 3154255887)) (node (lf 130303739125901) (lf 92369446895632) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839069255) (lf 963869287578779700) (lf 5839069255) (lf 5839069255)) (node (lf 1925351) (lf 1107982275759226928) (lf 1925351) (lf 1925351))) (node (node (lf 99516339658901) (lf 3309923) (lf 99516339658901) (lf 99516339658901)) (node (lf 864788446912544912) (lf 92369446961176) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886871749) (lf 7822338317239982850094) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 8560117987306438590472) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 1597579) (lf 16577781943) (lf 1044916486001197076) (lf 1597579)) (node (lf 1302559) (lf 112163273539660) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 918828892453175340) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 1062934733338279944) (lf 1761367) (lf 1761367))) (node (node (lf 92919001325701) (lf 3457297) (lf 135253084520516) (lf 92919001325701)) (node (lf 97318121824393) (lf 13087719478) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575599) (lf 7084360459103108497438) (lf 12953575599) (lf 12953575599)) (node (lf 1810645) (lf 11812429872) (lf 1810645) (lf 1810645))) (node (node (lf 783713206245908618) (lf 3547567) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 61026184060967) (lf 7379409277394614468624) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259986953) (lf 1144030864859971668) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 1071965573368102982) (lf 7315693637) (lf 7315693637))) (node (node (lf 17044108140551) (lf 3228021) (lf 17044108140551) (lf 17044108140551)) (node (lf 33538930286629) (lf 783718704340123672) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707854107422429315212) (lf 116560312827956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 96766418878476) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 10000343173) (lf 2007225) (lf 828744803398647830) (lf 10000343173)) (node (lf 1368227) (lf 954849988058832926) (lf 1368227) (lf 1368227)) (node (lf 12953526441) (lf 918833290499686452) (lf 12953526441) (lf 12953526441)) (node (lf 122609976533143) (lf 1062934733606715404) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 11476787339) (lf 3195173) (lf 15570305128) (lf 11476787339)) (node (lf 8560118009301034123428) (lf 13423370312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 11806492703664571351088) (lf 8265006123018195828766) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15101321431) (lf 16509788278) (lf 15101321431) (lf 15101321431))) (node (node (lf 10035389090457605734408) (lf 3539277) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 96218744414351) (lf 94567664025616) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027399365) (lf 7527091331768779194412) (lf 14027399365) (lf 14027399365)) (node (lf 7449944167) (lf 6789032397843495747592) (lf 7449944167) (lf 7449944167))) (node (node (lf 118208171548823) (lf 3539327) (lf 118208171548823) (lf 118208171548823)) (node (lf 103915996881045) (lf 7527055291976643887128) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448841) (lf 117659958689846) (lf 5436448841) (lf 5436448841)) (node (lf 139654017663150) (lf 936825696897597452) (lf 139654017663150) (lf 139654017663150)))) (node (node (node (lf 2617434119) (lf 115457138711704186097745982) (lf 130852890460196) (lf 2617434119)) (node (lf 125905424130181) (lf 783720904101576748) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564851) (lf 918844285615964232) (lf 1564851) (lf 1564851)) (node (lf 1745049) (lf 1044920335231418382) (lf 1745049) (lf 1745049))) (node (node (lf 112709673787525) (lf 3457327) (lf 8560118009296671146032) (lf 112709673787525)) (node (lf 59926403964965) (lf 15033720928) (lf 59926403964965) (lf 59926403964965)) (node (lf 1613893) (lf 139648580960286) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 891803996086911014) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (node (lf 1369121227842879504) (lf 100065222246416) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1679437) (lf 139649520484396) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 101164197019656) (lf 16040911015) (lf 16040911015))) (node (node (lf 13745439023113) (lf 1008895936393117712) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633159703) (lf 7822338305145354944536) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229187940496) (lf 123158724870216) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1675403390463148084) (lf 7674593210272011567118) (lf 1675403390463148084) (lf 1675403390463148084))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826975260727) (lf 7231952420594004721684) (lf 77978150488493595035746308)) (node (lf 221195) (lf 86871888125982) (lf 221195) (lf 221195)) (node (lf 9076653869361651925142) (lf 98967322066996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443416787) (lf 130852286586990) (lf 16443416787) (lf 16443416787))) (node (node (lf 9740205138888510980100) (lf 3178761) (lf 108863999754296) (lf 9740205138888510980100)) (node (lf 100617059360903) (lf 864790095440904244) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564735) (lf 6641602572536254922782) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 792718756635082774) (lf 1728715) (lf 1728715))) (node (node (lf 3154370575) (lf 3359035) (lf 7674737355146901635140) (lf 3154370575)) (node (lf 103915728511117) (lf 819740903752515600) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023044231) (lf 900819992307105846) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990891) (lf 1071957876786708536) (lf 1990891) (lf 1990891))) (node (node (lf 99516339626117) (lf 3260777) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 864776900563173400) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 117659421818926) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 8560172030501967134728) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1089541) (lf 140204310323415) (lf 101165136543766) (lf 1089541)) (node (lf 10551960982613777399822) (lf 123155772080195) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288719529) (lf 1144008873822109740) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426780905495) (lf 698139315498287116) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 110512261243017) (lf 3277077) (lf 129755660517446) (lf 110512261243017)) (node (lf 128104447402121) (lf 954868679756505152) (lf 128104447402121) (lf 128104447402121)) (node (lf 12819292319) (lf 9371756724247253647390) (lf 12819292319) (lf 12819292319)) (node (lf 1810589) (lf 13154607172) (lf 1810589) (lf 1810589))) (node (node (lf 9346855575561) (lf 3260741) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049777679) (lf 783718703803252752) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 6641611587432091074604) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 1062963871671484496) (lf 6778560549) (lf 6778560549))) (node (node (lf 47832447000599) (lf 3252619) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987297813) (lf 900812294651969560) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747471) (lf 7527136373262611120182) (lf 7449747471) (lf 7449747471)) (node (lf 1067481769849749676) (lf 127552744914956) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 11074117765) (lf 1007731) (lf 7674737329858134196246) (lf 11074117765)) (node (lf 29140078338053) (lf 10603749406) (lf 29140078338053) (lf 29140078338053)) (node (lf 499763) (lf 1144013271868620852) (lf 499763) (lf 499763)) (node (lf 14430150857) (lf 698139315632504846) (lf 14430150857) (lf 14430150857))) (node (node (lf 24740152582155) (lf 3326245) (lf 135255903092846) (lf 24740152582155)) (node (lf 8560118009301034107016) (lf 1008918473160097859) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115624304824) (lf 109961766567966) (lf 106115624304824) (lf 106115624304824)) (node (lf 14967038111) (lf 747687708499165220) (lf 14967038111) (lf 14967038111))) (node (node (lf 97316511015049) (lf 3539279) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403384938639) (lf 7527055287578597376016) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490495625) (lf 105564659515436) (lf 13490495625) (lf 13490495625)) (node (lf 7986864231) (lf 6789068426640514777096) (lf 7986864231) (lf 7986864231))) (node (node (lf 118209782145171) (lf 878288798419763216) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759956) (lf 7527082313574408159256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436416017) (lf 109964048269376) (lf 5436416017) (lf 5436416017)) (node (lf 7986896979) (lf 7674521152677973508110) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 10134560903) (lf 140204243271870) (lf 107763280150566) (lf 10134560903)) (node (lf 125906229436549) (lf 900814494413422636) (lf 125906229436549) (lf 125906229436549)) (node (lf 1466523) (lf 963882480913006668) (lf 1466523) (lf 1466523)) (node (lf 1008923978503880856) (lf 1107970730014720014) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 95118293049477) (lf 3211569) (lf 882802292578353200) (lf 95118293049477)) (node (lf 59926672416781) (lf 17046986878) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926090784102505085681668) (lf 900814494748966956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827427) (lf 1071947981182058534) (lf 827427) (lf 827427))) (node (node (lf 12013723795) (lf 3490139) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 7822284257551779889168) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388872717) (lf 9371756733043346669614) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 127552476479496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1261021641035644936) (lf 9664225296) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 93696104730989123407757334) (lf 117657945423896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309199059) (lf 9371900864724097204300) (lf 16309199059) (lf 16309199059)) (node (lf 2007283) (lf 7674737325460087685134) (lf 2007283) (lf 2007283))))) (node (node (node (node (lf 1335429) (lf 13798700558169410289718) (lf 7674728321559367811092) (lf 1335429)) (node (lf 1269899) (lf 107213927710764) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 116559508111444) (lf 1515577) (lf 1515577)) (node (lf 16443482325) (lf 698139315229851656) (lf 16443482325) (lf 16443482325))) (node (node (lf 84122371432583) (lf 3293449) (lf 130854232637496) (lf 84122371432583)) (node (lf 8486285992611741450374) (lf 12080144436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523358271) (lf 9371720695450234617886) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 936833944711200790) (lf 1810525) (lf 1810525))) (node (node (lf 87420906365063) (lf 3522875) (lf 891820486949388356) (lf 87420906365063)) (node (lf 6936768500368374268044) (lf 10470162448) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466154191170060422) (lf 954868685393788992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 1044942876092203076) (lf 1990819) (lf 1990819))) (node (node (lf 7822122132367603810436) (lf 3244397) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16308936883) (lf 963856092365504536) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 100067638165556) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 891787501600555016) (lf 1941613) (lf 1941613)))) (node (node (node (lf 4630585349) (lf 9372058511608756486326) (lf 127553416003606) (lf 4630585349)) (node (lf 855771350710796430) (lf 139648916750462) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12416639145) (lf 918829991964803118) (lf 12416639145) (lf 12416639145)) (node (lf 14430134471) (lf 738675560435449868) (lf 14430134471) (lf 14430134471))) (node (node (lf 7379454317793297612932) (lf 3522841) (lf 13288603718) (lf 7379454317793297612932)) (node (lf 101716168319113) (lf 12886237248) (lf 101716168319113) (lf 101716168319113)) (node (lf 17114325151) (lf 7822239229252087496734) (lf 17114325151) (lf 17114325151)) (node (lf 8523620447) (lf 13288562758) (lf 8523620447) (lf 8523620447))) (node (node (lf 44531361898505) (lf 3211591) (lf 44531361898505) (lf 44531361898505)) (node (lf 91277957943849737030778894) (lf 963862688898400272) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128106595147973) (lf 95669054717996) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 1062977065811017832) (lf 15638241445) (lf 15638241445))) (node (node (lf 47830836371463) (lf 3219847) (lf 47830836371463) (lf 47830836371463)) (node (lf 93091568025198314593222676) (lf 6641602569237720039448) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6375923727) (lf 7896107283534492270646) (lf 6375923727) (lf 6375923727)) (node (lf 8523735143) (lf 9396289548) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 13221798021) (lf 16376496316) (lf 9076734915458884042774) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 107213927809068) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 516123) (lf 963870386285101110) (lf 516123) (lf 516123)) (node (lf 1843415) (lf 9530466318) (lf 1843415) (lf 1843415))) (node (node (lf 81000834017446539126980612) (lf 3260711) (lf 16509829238) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 1144026463994478659) (lf 11745468587) (lf 11745468587)) (node (lf 565315) (lf 9371864810638310735902) (lf 565315) (lf 565315)) (node (lf 12987084341976450695248) (lf 891802896575283236) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 114908697043081) (lf 3473749) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959783715651726) (lf 9371729694952907980816) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035209) (lf 7896125292435443646508) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798631) (lf 8559955857719852957704) (lf 7986798631) (lf 7986798631))) (node (node (lf 118209782145159) (lf 783715955024183312) (lf 118209782145159) (lf 118209782145159)) (node (lf 1499191) (lf 7527091320773662916632) (lf 1499191) (lf 1499191)) (node (lf 53331750395921) (lf 116561118134336) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 107761669537806) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11208351879) (lf 70927023611969) (lf 135251071254566) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 954857684640227372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575917) (lf 14228357204) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 747682760227078164) (lf 778323) (lf 778323))) (node (node (lf 7526974222789667537028) (lf 3391797) (lf 7305793459875714990136) (lf 7526974222789667537028)) (node (lf 90673421238059478307651620) (lf 5829855753602429288464) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 117111747322053) (lf 864786797241565230) (lf 117111747322053) (lf 117111747322053)) (node (lf 942147) (lf 882802294390292528) (lf 942147) (lf 942147))) (node (node (lf 46732801155093) (lf 3408225) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783057) (lf 112159850332176) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344237589254090412032012) (lf 9371765740242601426990) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621353597059760200) (lf 6789194527430081380360) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84122774184073) (lf 85772108062744) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091751) (lf 774706007795662878) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309182611) (lf 117661971955796) (lf 16309182611) (lf 16309182611)) (node (lf 16443662517) (lf 6789077440436839301140) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1335431) (lf 17114783975) (lf 8560181044298291658772) (lf 1335431)) (node (lf 990878240020267148) (lf 100066498150454) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953542169) (lf 783720903631814700) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443416725) (lf 747682759421771784) (lf 16443416725) (lf 16443416725))) (node (node (lf 110512261111943) (lf 3195149) (lf 114362363281476) (lf 110512261111943)) (node (lf 101716168335525) (lf 954863182198366262) (lf 101716168335525) (lf 101716168335525)) (node (lf 4228243487) (lf 8264925058224903012382) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 1107970730551590934) (lf 15101305045) (lf 15101305045))) (node (node (lf 96217938911367) (lf 3440961) (lf 8560226107782356140102) (lf 96217938911367)) (node (lf 8707709974640019669132) (lf 6420178585559972954128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259987013) (lf 963880282695057480) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 1107993270875504708) (lf 7852597349) (lf 7852597349))) (node (node (lf 7822230220957885309060) (lf 3482023) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8929043885775664726162) (lf 7084261376612771282968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 109963242962996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429720636300764741676) (lf 78074720927756) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 2483200005) (lf 2023657) (lf 10067378198) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 819741998096760862) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526453) (lf 1144009973333737518) (lf 12953526453) (lf 12953526453)) (node (lf 14430036119) (lf 882790748511567884) (lf 14430036119) (lf 14430036119))) (node (node (lf 80396297311661228071944203) (lf 3473695) (lf 13959692368) (lf 80396297311661228071944203)) (node (lf 128105521225897) (lf 918844280247222339) (lf 128105521225897) (lf 128105521225897)) (node (lf 96718788228421268288241712) (lf 9371765731446508404766) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6376054815) (lf 15838699628) (lf 6376054815) (lf 6376054815))) (node (node (lf 44533509398541) (lf 3375437) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524477583) (lf 6715389541134645952528) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614601) (lf 7822230229749414133804) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 1071986464089030764) (lf 16443547845) (lf 16443547845))) (node (node (lf 87421443301523) (lf 3408255) (lf 87421443301523) (lf 87421443301523)) (node (lf 103916265447589) (lf 9371720692151699734552) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322920481182422974478) (lf 112162400469046) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 140203773452463) (lf 6789194529629104635916) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 2617319431) (lf 2089087) (lf 108862657576996) (lf 2617319431)) (node (lf 95119098552453) (lf 109962437656643) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564861) (lf 954868684588482624) (lf 1564861) (lf 1564861)) (node (lf 1843413) (lf 828747553117241358) (lf 1843413) (lf 1843413))) (node (node (lf 95118293049483) (lf 3391789) (lf 7674674288259443916838) (lf 95118293049483)) (node (lf 15772016811) (lf 1008923977362178134) (lf 15772016811) (lf 15772016811)) (node (lf 1614019) (lf 117658348077086) (lf 1614019) (lf 1614019)) (node (lf 1585337444088922192) (lf 1098968479434702884) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 936828446616682632) (lf 3424599) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737416622125) (lf 9371756716550672252944) (lf 35737416622125) (lf 35737416622125)) (node (lf 614411) (lf 116559775957036) (lf 614411) (lf 614411)) (node (lf 15638257863) (lf 7305586267904576503816) (lf 15638257863) (lf 15638257863))) (node (node (lf 7896026202252887867526) (lf 918813493921603600) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424767508519) (lf 7896071238244798824472) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 139650862661696) (lf 123159329734856) (lf 123159329734856)) (node (lf 1108019665060905138) (lf 130851414065166) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 13356032135) (lf 3195139) (lf 108863462883376) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 810743601377476654) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953559197) (lf 17046929534) (lf 12953559197) (lf 12953559197)) (node (lf 104576584825608356753915930) (lf 1044920335634071572) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7527046286980976582788) (lf 3522869) (lf 882806690624864312) (lf 7527046286980976582788)) (node (lf 97318390292645) (lf 7526956208386795044880) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412634141899923931268) (lf 819754099502661684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 1062946279485440048) (lf 1925349) (lf 1925349))) (node (node (lf 99516339626131) (lf 3514795) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751733905) (lf 117657408552976) (lf 106114751733905) (lf 106114751733905)) (node (lf 100344827939109294114897932) (lf 105564793733166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257865) (lf 792708309798223880) (lf 15638257865) (lf 15638257865))) (node (node (lf 12416393367) (lf 819744752580083736) (lf 12416393367) (lf 12416393367)) (node (lf 135802102669463) (lf 864778000343236638) (lf 135802102669463) (lf 135802102669463)) (node (lf 46734814781461) (lf 139652339056726) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547861) (lf 101165002326036) (lf 16443547861) (lf 16443547861)))))) (node (node (node (node (node (lf 548871) (lf 16443416757) (lf 130851816718356) (lf 548871)) (node (lf 828746454143238280) (lf 13087473688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968320663) (lf 1144001177240715294) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308434414017740820) (lf 96767426125872) (lf 12544308434414017740820) (lf 12544308434414017740820))) (node (node (lf 40133852274697) (lf 3449251) (lf 135251742343216) (lf 40133852274697)) (node (lf 100616656707719) (lf 11678277678) (lf 100616656707719) (lf 100616656707719)) (node (lf 12684992669) (lf 11275583518) (lf 12684992669) (lf 12684992669)) (node (lf 1827027) (lf 10403102742) (lf 1827027) (lf 1827027))) (node (node (lf 25840603750411) (lf 3178809) (lf 9076734934150581715000) (lf 25840603750411)) (node (lf 103915728511141) (lf 774704907478728720) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821732469624815622) (lf 12080971828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 882806692436803640) (lf 1990887) (lf 1990887))) (node (node (lf 117108525703317) (lf 3178857) (lf 117108525703317) (lf 117108525703317)) (node (lf 864788446912512144) (lf 774704908015599640) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 112713566560397) (lf 112161863598126) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 828737106817253384) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1335443) (lf 16577650871) (lf 90170020102166) (lf 1335443)) (node (lf 10551816850382935736334) (lf 116559172567124) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 101717107974313) (lf 954857689472204844) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426781003847) (lf 1071941932593037320) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 110512261111941) (lf 3522833) (lf 13154385988) (lf 110512261111941)) (node (lf 128104984289447) (lf 1144014369366499382) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953575583) (lf 7527082316872943042590) (lf 12953575583) (lf 12953575583)) (node (lf 14832803997) (lf 12348489755) (lf 14832803997) (lf 14832803997))) (node (node (lf 783713206245908614) (lf 3178821) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61026184060943) (lf 86871082516496) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874309) (lf 14362673238) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 1098987171132375110) (lf 7315693605) (lf 7315693605))) (node (node (lf 30238650343447) (lf 3277173) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638464533) (lf 810740302104395800) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 117659824472116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 107761535320076) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 11074084997) (lf 1908921) (lf 7305793441184017317910) (lf 11074084997)) (node (lf 1400995) (lf 1008893184392585246) (lf 1400995) (lf 1400995)) (node (lf 12953526425) (lf 954862087518715956) (lf 12953526425) (lf 12953526425)) (node (lf 135804116066455) (lf 1071941932861472780) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 13624270987) (lf 3227941) (lf 130857722298476) (lf 13624270987)) (node (lf 8560081976655523119240) (lf 1144024264971190339) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691389105) (lf 105563719991326) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114603743) (lf 1048603) (lf 17114603743) (lf 17114603743))) (node (node (lf 79724190736521) (lf 3359055) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403384971407) (lf 9371720687753653223440) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035269) (lf 7822239236948668891180) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986815079) (lf 78074452492296) (lf 7986815079) (lf 7986815079))) (node (node (lf 100615582834823) (lf 3178881) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702322458773) (lf 7895990173451506008088) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223437) (lf 9371909859828724056118) (lf 6510223437) (lf 6510223437)) (node (lf 139654017630382) (lf 82472901722126) (lf 139654017630382) (lf 139654017630382)))) (node (node (node (lf 4764917767) (lf 115457101795695841518534718) (lf 135250937036836) (lf 4764917767)) (node (lf 99517413499013) (lf 878297596391964716) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564843) (lf 954873082634993736) (lf 1564843) (lf 1564843)) (node (lf 1843401) (lf 1062934733740933134) (lf 1843401) (lf 1843401))) (node (node (lf 95118293082253) (lf 3506479) (lf 8707691961886615994416) (lf 95118293082253)) (node (lf 33538393350181) (lf 15033172035) (lf 33538393350181) (lf 33538393350181)) (node (lf 46734412161093) (lf 783720904437121068) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 936839992360697894) (lf 843877) (lf 843877))) (node (node (lf 10134659219) (lf 3391835) (lf 10134659219) (lf 10134659219)) (node (lf 1369129474381430800) (lf 9371765723749927010320) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 44535388921925) (lf 6715425586424339398702) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781959) (lf 107761266884616) (lf 16577781959) (lf 16577781959))) (node (node (lf 31337759301653) (lf 1008885487811190800) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407855654) (lf 112160387203096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167571) (lf 139651399532616) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 7674638246268285353998) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1106053) (lf 69826975162455) (lf 7305739396888977145876) (lf 1106053)) (node (lf 1286299) (lf 11275624604) (lf 1286299) (lf 1286299)) (node (lf 9076626847213796245654) (lf 100066833694774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916693) (lf 135250333098102) (lf 14295916693) (lf 14295916693))) (node (node (lf 9740205143286557491204) (lf 3211529) (lf 114361557975096) (lf 9740205143286557491204)) (node (lf 127005875364007) (lf 918833285130903604) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592311) (lf 7527046288075924013086) (lf 4362592311) (lf 4362592311)) (node (lf 1728667) (lf 828747553654112278) (lf 1728667) (lf 1728667))) (node (node (lf 81604190059559036492267526) (lf 3391803) (lf 8560181070686570725444) (lf 81604190059559036492267526)) (node (lf 130304007577741) (lf 864776900026302480) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575462789314) (lf 12215189558) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 891820488761327684) (lf 1925315) (lf 1925315))) (node (node (lf 117108525670533) (lf 3309929) (lf 117108525670533) (lf 117108525670533)) (node (lf 7717953587) (lf 900805697582202904) (lf 7717953587) (lf 7717953587)) (node (lf 114912724033677) (lf 123156980039726) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 882780302345797640) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 872488965) (lf 140204310323383) (lf 107762206408726) (lf 872488965)) (node (lf 86441664369572064459407374) (lf 1335452) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115288719513) (lf 810743600907714606) (lf 106115288719513) (lf 106115288719513)) (node (lf 12618104422856248672326) (lf 698140415009931276) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 6198790635083801870468) (lf 3162391) (lf 130855172161606) (lf 6198790635083801870468)) (node (lf 101716705222821) (lf 1008911876090257472) (lf 101716705222821) (lf 101716705222821)) (node (lf 17114325175) (lf 7084369466302363254814) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 13154345028) (lf 1826911) (lf 1826911))) (node (node (lf 26939175854093) (lf 3293509) (lf 26939175854093) (lf 26939175854093)) (node (lf 91276186993368266130636814) (lf 864783497096069136) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12101424440460528091144) (lf 6715398563727063498796) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906709733) (lf 1071971070926241872) (lf 15906709733) (lf 15906709733))) (node (node (lf 30238650327059) (lf 3342711) (lf 30238650327059) (lf 30238650327059)) (node (lf 93089501971846011145191444) (lf 963862689435271192) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449698375) (lf 7896071254737473241142) (lf 7449698375) (lf 7449698375)) (node (lf 1957999) (lf 129751768203276) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13221601413) (lf 1007723) (lf 8560181045397803286550) (lf 13221601413)) (node (lf 55528894341157) (lf 13087522846) (lf 55528894341157) (lf 55528894341157)) (node (lf 499755) (lf 864791194482769974) (lf 499755) (lf 499755)) (node (lf 1761493) (lf 698140415144149006) (lf 1761493) (lf 1761493))) (node (node (lf 42334217707533) (lf 3162407) (lf 15972958318) (lf 42334217707533)) (node (lf 1400875) (lf 13691543628) (lf 1400875) (lf 1400875)) (node (lf 106115624304816) (lf 7822338308443889827870) (lf 106115624304816) (lf 106115624304816)) (node (lf 17114587295) (lf 792723704772952100) (lf 17114587295) (lf 17114587295))) (node (node (lf 114908697059465) (lf 3375445) (lf 114908697059465) (lf 114908697059465)) (node (lf 7010555477762724118670) (lf 7822203192758487072784) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595131529) (lf 7527172396562072010796) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927751) (lf 7231790284410349322248) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615985488007) (lf 774708755769425936) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002839869819446395028) (lf 7896017195049270280216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223377) (lf 7822338327135587500096) (lf 6510223377) (lf 6510223377)) (node (lf 111830139851395719213236274) (lf 90169483231246) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 11208302727) (lf 140204243140798) (lf 108862791794726) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 900827139401121836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1400987) (lf 13691486284) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 698140415546802196) (lf 778333) (lf 778333))) (node (node (lf 112710479093893) (lf 3244337) (lf 7674737344151785357360) (lf 112710479093893)) (node (lf 59927477723173) (lf 17046683715) (lf 59927477723173) (lf 59927477723173)) (node (lf 97926681079912863791333380) (lf 918828893258481708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 1098969578946330662) (lf 843843) (lf 843843))) (node (node (lf 14161207443) (lf 3539291) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526737) (lf 105562780467216) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928820162573) (lf 7084369475098456277038) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 130851011411976) (lf 1908841) (lf 1908841))) (node (node (lf 1261038683667218452) (lf 13087408144) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 101717107957927) (lf 9371909843336049639448) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916691) (lf 117661435084876) (lf 14295916691) (lf 14295916691)) (node (lf 16443662549) (lf 9076734911060837531662) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1597573) (lf 17114783987) (lf 8560172037099036901396) (lf 1597573)) (node (lf 103914386137229) (lf 95668451639342) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953558581) (lf 117659019739222) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832803989) (lf 698140414741495816) (lf 14832803989) (lf 14832803989))) (node (node (lf 92918464454791) (lf 3326217) (lf 135252279214136) (lf 92918464454791)) (node (lf 8486322021408760414342) (lf 13087703092) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228309039) (lf 7084333437505344225310) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 1044920335768289302) (lf 6510321749) (lf 6510321749))) (node (node (lf 96216999387271) (lf 3350935) (lf 8560226106682844512324) (lf 96216999387271)) (node (lf 8707709976289488486564) (lf 1144000076923781136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575395639430) (lf 963875884648546368) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 1062957274601717828) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7822230220957885309074) (lf 3260781) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 10470227992) (lf 12282388627) (lf 12282388627)) (node (lf 121509793800333) (lf 9371765743541136310324) (lf 121509793800333) (lf 121509793800333)) (node (lf 59930564993069) (lf 8560226073697495678984) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 1409392645) (lf 16577896681) (lf 130851950936086) (lf 1409392645)) (node (lf 999886538786652302) (lf 139648446742595) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12416639129) (lf 954858788983832622) (lf 12416639129) (lf 12416639129)) (node (lf 14430134423) (lf 747682759690207244) (lf 14430134423) (lf 14430134423))) (node (node (lf 7379454317793767399558) (lf 3359007) (lf 127557308317776) (lf 7379454317793767399558)) (node (lf 128105521160357) (lf 12885450816) (lf 128105521160357) (lf 128105521160357)) (node (lf 1581121) (lf 7896026205547059920926) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 13959913552) (lf 6510338079) (lf 6510338079))) (node (node (lf 44533509398543) (lf 3293511) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318524510375) (lf 11275468816) (lf 97318524510375) (lf 97318524510375)) (node (lf 110514274869385) (lf 9371729710346070769708) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 1071984265065775208) (lf 16443613413) (lf 16443613413))) (node (node (lf 47832447049751) (lf 3416479) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740197) (lf 7527046284777389129752) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449665551) (lf 109963377180726) (lf 7449665551) (lf 7449665551)) (node (lf 69826438291503) (lf 6789140486433576091660) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1105927) (lf 16376365244) (lf 1044917585512824854) (lf 1105927)) (node (lf 10773348927598900822020) (lf 95668787241006) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1007679) (lf 12215091254) (lf 1007679) (lf 1007679)) (node (lf 15101255833) (lf 738675560569667598) (lf 15101255833) (lf 15101255833))) (node (node (lf 86321394720907) (lf 3309863) (lf 6789194542823244169252) (lf 86321394720907)) (node (lf 11611234443) (lf 1008922871206674499) (lf 11611234443) (lf 11611234443)) (node (lf 581699) (lf 116558836432926) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 1044925283906158628) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 114910844559501) (lf 3490133) (lf 114910844559501) (lf 114910844559501)) (node (lf 8781505959783715618958) (lf 6715425569931664982032) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15638012041) (lf 112161729380396) (lf 15638012041) (lf 15638012041)) (node (lf 6912794663) (lf 9002677715489687502856) (lf 6912794663) (lf 6912794663))) (node (node (lf 6715326495144419672198) (lf 864770297789153296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 7896026202248525037592) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750363153) (lf 117660629778496) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880275) (lf 108861181181966) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13355835527) (lf 211114890362944) (lf 11141120038) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074925) (lf 14362574934) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 882790749048438804) (lf 778315) (lf 778315))) (node (node (lf 7527046280383705464964) (lf 3424565) (lf 7674728341350577111096) (lf 7527046280383705464964)) (node (lf 90673421184014633310388236) (lf 756688309945827344) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 125907840344261) (lf 900815594260594734) (lf 125907840344261) (lf 125907840344261)) (node (lf 942115) (lf 891809493645049904) (lf 942115) (lf 942115))) (node (node (lf 83418980840614172431630340) (lf 3440993) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751766697) (lf 9371864802941729341456) (lf 106114751766697) (lf 106114751766697)) (node (lf 100344827885064449117683724) (lf 7527136368864564609070) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1621353597059760200) (lf 7231916385199915925512) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 101715094462613) (lf 711652308504789016) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505339063) (lf 783713207050420254) (lf 135802505339063) (lf 135802505339063)) (node (lf 8929188018558074372242) (lf 123159530176596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007269) (lf 7231799298206673846292) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 1597575) (lf 17114783959) (lf 8560226080294565445652) (lf 1597575)) (node (lf 990895282651873428) (lf 105563585798208) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1405154423445291032) (lf 810742501396086828) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 134705007206597) (lf 882790748243132424) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 84122371432581) (lf 3244301) (lf 127556503011396) (lf 84122371432581)) (node (lf 92919941079177) (lf 1008906378532118582) (lf 92919941079177) (lf 92919941079177)) (node (lf 8523341871) (lf 95668115193886) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 11007123492) (lf 15101305037) (lf 15101305037))) (node (node (lf 6420178585566483398790) (lf 3473729) (lf 8781587036667273412678) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 6641539514444890226704) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 40136939708425) (lf 13423149128) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 936857584546742342) (lf 7047258181) (lf 7047258181))) (node (node (lf 1237015) (lf 3539315) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8264852997332330070040) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 7822338320538517733428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 7674512144379207122956) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 4630683653) (lf 2023609) (lf 7231952421693516349462) (lf 4630683653)) (node (lf 303139) (lf 900806791725080606) (lf 303139) (lf 303139)) (node (lf 12416622761) (lf 819754098697355316) (lf 12416622761) (lf 12416622761)) (node (lf 16577650839) (lf 891797947766325260) (lf 16577650839) (lf 16577650839))) (node (node (lf 9597722763) (lf 3490079) (lf 129757942218856) (lf 9597722763)) (node (lf 128104984289417) (lf 918844288233209928) (lf 128104984289417) (lf 128104984289417)) (node (lf 11806492703664705601592) (lf 7527136360068471586846) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1040479) (lf 15973179502) (lf 1040479) (lf 1040479))) (node (node (lf 44533509398537) (lf 3391821) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403519221927) (lf 7379472327789397770256) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638012103) (lf 7896017206044386557996) (lf 15638012103) (lf 15638012103)) (node (lf 16443547813) (lf 1099008061853302892) (lf 16443547813) (lf 16443547813))) (node (node (lf 100615582834835) (lf 3441023) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973625493) (lf 6641611576436974796824) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920488879407054862) (lf 9371864823832450269238) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139654017663206) (lf 7305739392490930634764) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 4764803079) (lf 70927023792239) (lf 114360215797796) (lf 4764803079)) (node (lf 125905692598437) (lf 112163273637964) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548467) (lf 963875883843240000) (lf 1548467) (lf 1548467)) (node (lf 15101239449) (lf 882790748645785614) (lf 15101239449) (lf 15101239449))) (node (node (lf 112710479093899) (lf 3457325) (lf 7305793449980110340134) (lf 112710479093899)) (node (lf 8633859947400709554314) (lf 14362001475) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630403) (lf 9371909846634584522782) (lf 1630403) (lf 1630403)) (node (lf 1585337444088905808) (lf 1107975678689460260) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 7674638247921714299016) (lf 3473751) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 26941189365777) (lf 7084369458605781860368) (lf 26941189365777) (lf 26941189365777)) (node (lf 15772262603) (lf 9371900847131911159852) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 7674521149379438624776) (lf 15638257831) (lf 15638257831))) (node (node (lf 7896026205551489900678) (lf 918841536031588368) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424767508503) (lf 105563317338136) (lf 65424767508503) (lf 65424767508503)) (node (lf 114912656949392) (lf 112163608428616) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007157) (lf 135249460641806) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 114361021104176) (lf 7305658333200028598407)) (node (lf 10847144912192639614982) (lf 819750800632234030) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1581245) (lf 774711505488019486) (lf 1581245) (lf 1581245)) (node (lf 1827037) (lf 1062934734143586324) (lf 1827037) (lf 1827037))) (node (node (lf 1171471) (lf 3359031) (lf 7674737348549831868472) (lf 1171471)) (node (lf 97318390292621) (lf 83572547584016) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670170696942895236) (lf 864790095776448564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 1071953475719790619) (lf 1990885) (lf 1990885))) (node (node (lf 117108525670547) (lf 3539297) (lf 117108525670547) (lf 117108525670547)) (node (lf 7084346957107568115856) (lf 123154966773776) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 114912724082885) (lf 9371810776238875213870) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257833) (lf 7231952413996934955016) (lf 15638257833) (lf 15638257833))) (node (node (lf 101715094446217) (lf 864780748853870616) (lf 101715094446217) (lf 101715094446217)) (node (lf 100617327796375) (lf 918821195871780894) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 139653010145376) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 107762072190996) (lf 16443547829) (lf 16443547829)))))))
set_option maxRecDepth 524288 in
private def p41259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3446189b310f148ae11f919304b148a624884bca44f25d436c522589aa13ba911c8c3244326cc499521f8006035290ec23f04a9486e1a787c2a433135438f852709dd485e44f88c6a42b1f4c3495213874e1c8401e8256920f107c46789b3120d48464038856a41f059c0ca520d847212d425887c4a417156c34c857481fb1b3c25a887081f303e400880fca29b12b48a65203a4061b62418c6cb106221ba904c20b0932069c115520784161274086822ca40b1b6c901c4c1240325ec4be89208473084411c51ff89521b1c437876108fe1a8442c8789033947f636391f88afb0b541b683548aef15dc339857ca3f71a943fc885aa3f312a443851f78c6647d644388ba89a71aa442c419d90ae21643e887370e2d065e0cb80130339134612180470e7e0f0415a82748173134c22e84d0816f02e400780b6a3e7014c27d51e78042006c366812090ff003443f887ca2fb1e3c2b150298186160c07b4ba5902e21bc34387dc931b1b6c43288b3937225ca442c36d22f922064d888b28a2f12cc43941278e6613e2042c73505421e12041c24507f20aac14b400580b6017402f8059025602140418139110a145c7eb903120fa41bc02b833d048a22043a187690eca42bc0028291080a049a485c72104a9049e0938233038621cc5d287b91765001602b91ef21560014000829b05464174485908c9103015c8f790ab048a001400091e7052a0a64846829b080e417485987210e8e220228bc1390256016c02e805900ae137c4c68e871f8e40a4815833d0ed6049c28b91a70d9a12b411c51e7848a47ca8e4c4df2391263626f8139027604ac02e805900ae26348f3907f1fb241c48fb876b23ea469a8fbd1f71fa20d0c83951f7867e0cf47ee498d910a04e409d8083010a04ac02e805900ae001400091e720fe3f64838833d048a1dac8f791a7052a42dc1fc829b0e8a423c82f890b8e4222063bb8989131a21fc44088c51216095421082e1096e0e128fac12703a6145a8f9c2a307f20a5a8f8c4af10d9187e31d85148c23184430f8692a3df09143af82a7052947b63a28778a3d70e6423851e98722102a8f2c053033124268e88908a3bf059c0ee51b39336242a442c13900b6017402c805707aa22148f28fc7205240ac19e91a6910b0f5409c813b010a017402f805900ae001400090a91fae41f4837833d048a0a6414886fb0e0a1d0c3b2875f053642bc855905d0e4222143bb91b3131221fc462825505c20bc48ef90aca3cf015c28851e5a3ca017402b813b20e2144626f8510a3cb0f5409c813b00b2015c8d391e520fe0cf47ec51e58ed6015c8f1c5392385478626e824300aa00aa8efc58d0f59477629a91caa3b716342ef51d9a3aa1dda454c9b51151475e7348692a3ab47444c451d38e82015427e492f92e224ba8e8c9b51189473e20b8ba68a2318f429c8510a39b14ec8e5c75d2385472631e85390a2946360b48470919b01441e38198910b1d1438f8005000246343bb80cf1322095419dc8851199032610a80c8866f0cec19b8470a38f033c61551c589be14428e1c4df0a2547063b58350a36b137c8da51afa312396a445c8c10db6222c4bf48b7a35e22da8dfc7af06a946f62dd91bb911222f28a2c73b0f59252e8a2894aa3731e243df51b785321d943b48872a36b1dac28951b3a136469c83651b1848a0a62894c6a3225146be4dd8972a35b063c0bf802a843f1a9c10f51ab89be145a8d4c4df0ed6145a8cbc20f232d469e122876b0531469623e84cea34724ac44fc9ad113d468623f84cea31b1d148c65195841e46524a3c9bb128d24b60bb892d115b266c4564995935a265247ec88b11f9467e4da8928a33b1dac14b519b800e0004392879d09de26544d6892a92b326ec4ac48899112252a46ec9b711b925864be8960910f221c4ae519992c225f44815187841e461a8cbc6ab232b11f41105193925e25c446551918d5216928c7c47b22e544ae355912aa30f1ab48c3518d800e000438f84ef23171ddc49489b51311462610882150241461e2458220a30b1d843df518385aa0d428c0c7070e1a1efa8bfc6fb0dfa1efa8bec47b099144d621d9134a2f711341f45179882611ac1ac517781de08828bac247049211c28b9c2d5063545c607f8358a2df1584349516d89121eac42d516b80e604828a7c48f229d45a644488a50285459e12d84810629459608e823aa2c705bc11c51618762246c47ac9b711e9276e27084e30d2527664ed89d90055457e1c683b0a2bb179c302515b8bce18ca8acc39122af0b542408470a2ab120c0c284c2964b04345925153844208742418198a2a30ccc22c83e8a29f0e341f4514d8422070c11c514b8e7a13fa8a4c8c30f8f26cc46747c58f8a1c143e3514782023f4a092c1250032049a4c0c9c5097a248e445892291d3222c474487b90f6260437c5141a28221928a2c99d1381450e1999141938223964ce88e491c726ec471513f82ce00aa89ec211047544ee48c9139937622da89bc9c3117f25f445f49b9937626e221cc439226b11e4264513389020c5a898c6f9130e26cc4c0512f898244b64dc89bb123144ae10780f12253121c11044c58d661b6a10fc20f030e087a261c20f043d112e262844b0985449e10586b7092608aa36fc55f0b391b7636f866f0db9449620d848f0985448e3c9846f0d25) (q (ReplayFast.packedGroup 6 0x90c93e4637848a48fa12ac72704a9138e2718636a50b1b1c942517d89c245f2903c6c1240d47ce26e91f2910b1294442451180f61442093c4dd024d472603d91c8810b1d7c0425129841e44a20b8c21302e10b7e12382de852b091414a4293848a0a4a2b1c4e10ac5086e107821a843b083c10e4223841e088a13bc24304ed09d6121827484e3090c1384273848609ca148c245052113ee26e84fa8a031374280451589be14521cec249073917de27185f684df090c1374237842208da11ec211047908d6108823489fb137427e44f989ba13e2323c7670c8d020e03c80828603091c18051ef80ea47ba418c4af1061469e03e91a6a3a713748e9516d8d5245b299ec58f09f94cee235846708154ce60de802aa66f0a940a680b2863f0444015427f8e96090498e827e86330c64230831ea66b1dac2a091c2a65b14dc8e149a985760534057496d8cfa116c996896c90fb053495b46f79312261c4da89b310fa26a400686f710294cce01080f2a66301c4997c76323854b3e39c92cea2b312ac8ac532d92fa244a995c39f03314ca64ba86d687f701bc15483fa91b3245c46c53278ac2168a1f7c3ef08e113be01d80cf09dd48e6120832524714c96024854d08214c8e0ee93218042048a28bc6cb0a2d4c7e25b8422931b1ad44c6531da46e1dda98dc01102450a5e1228297052a0fbc19b52878d564a1a1fdc24507f54a463b39290a63325d44a8c9b712a14c5e1cf8176a62b0a8c8ce51a980f646a2989d2150d2605bc2fb44f189aa13c2988c24104fd4b6e120874b25b50c063c68300a61f04b4046526980f209142039268a33b09148ce52a984824aa24aec67d12ba26c44b4519d87f24672986c74b25794c2e38f93098e8a1dd2983c13901194c1638e928087f71da41fd5275912e49d43ba5303a4ea225a978c1ff25e14c069208088a53301ec94c460f8c1e1a4a323c4df00f6191c28a48b180ca22c2289c75d09be01c428944218972108297fc7590f094bf615f8784932726d44c952fb80921ccc91886650169228e4d988a2a5f30bb4392857125b14bde4678364a5eb008409452f384024bc602280b4a57f1ccc95f52ef8d8e1b92976c2ed0ae2035295fc61b257d24364dd890d08b54af612092bca5d71cbc04952e98e1a1f0a681c5ff1a054b9e1ed92c0a5cb080402280b0a5c7137c3ae85430a254b86122919ca5bf209c20744ff89ba13fa96ec6a7043923ae37e87c2919f23ac46748af936622ba376c6ed0dce4b6e1ed827ea59f137402792ce8eab09043aa52d98f0e1e7296bc16503754a663ae84df0a7e4a628f7c33d23dd4b56384870b00554b4e1908122a5a3135c1f2875325824ac69588936a59f166427e52cd8b2e161c349461f89be1d6c29f861e86030ce418080c505bd4b2e40b8716a59314d43c24983936a260c37c5253848a0a5a3aac75524a5024e3c487ac81230244000809287f70fec14b52c789aa00d427851df8f121f0a0fbc1f723bd4b1617087aca57f137495f49ad85ba11c2494c9ad12514b0e3ae84df0a7e144a95fc053257d4b06120875704fd020e3af8082a57f152c27f5243848207a41ed924301214af6191827ca5770c8409452b98096483a95bc205057602da95ac9870ee9264625a86cf0471241e4c888d891ab0f6c1d5890711a94ace007801f0e7a186427f430d8c36065217fc30d05fe11c2958c97111ad4abe344859ca55b0c3c2cc80f6a55748844c352a9864a09f2917c4df0a6e48ba953c07d23694a963e8873d0e2d4a8e39e86192461452e26e914aa5430f9446a4991922e26443b94fb9806600bc7dc47538ea618b4283529fa502017c4c7929d811e22564b88894882307ec03680b4881f103c2328410a537010c0a3926ca42708fc90948d58482235294cc63d0a294a5e009800f03ad4a5600781d89337090413e9241011d23563a5806504fd143e26f850e916309040b281e707b609fc0dd88d5133622c2949c2c10aae02da1e9c0770a250f3e1e9845f079d467603e919ca52318ec287528f8cfe077e257886e83b7077c00d81daa51b20848f8528ba1a641a41d6900aa513124c35b9202a50f008406f9152a50b117443848df933a237a941c5c917cd238649288e0a5031d243bb527f85a20cca93ec74104ed0fde05f80f28477118c22e86c904750fce1fb83f308e10a6625684b1053149ee2558408a4f31c54015527782ce07628a0c3331096450293ac917132149ce2e48df084ab08fc01c82f104a949c60b38198a4df02fc091526d817e03da8b1c21122c61a4a92fc17f24bd49ae12292698ed20a622bec4a50af9499e1bb9265888a02e2931c377099d245622d8925122949861f489bf120326c4480525f8d4e130a110c20f0441497622284c8a4b702fc07a5259842a083c07a45ed8bda1f724d1c9b51345495e05f8120a4ab091c16b802aa4a70f7413f5251894a1322927c01d0e2d493626b80690a0d1fa63f488c9134f266c4d3524b872211c2924c46308de0c52923c0530329491612287650e2d490e13f92418f8e223231bc16f0c6e17da91fc2a90eca01bc14a523d8c1648c291dc08d118b23144d6c9b5111d262e4c588ef935a23ba91cc77504fa48de3e3898691d726cc4754933811a24cc4d9888ca46b006c0108120a4670b541a749539362254a918c4dd0a9a48be02484fea45b) (ReplayFast.packedGroup 6 0x4caaa2ec6cd2279516e0b080f8a8b31f541ce44238972108aa2bc74100aa4f0aa2ac0510e7e0f1c13a54538b8e2fc2a28c95b0c5d513e02784faa6f314cc9bc544d806a512e0469449912a263c9a654478e424a02a22c72127cd510e3a080550a0151069bf8090a87f02349bfc89526fd50f63a48525006650ee3909424a8731e4416f5437806a023aa1ac693286705ac2fb54318e421d148ec93e6a6131c84984542fa4ea4c3e0178059261d467614e919ca85b18f429991fea8570abc1e08274a853015427f5427805e1d1409d9425a4ea0232a11c6390c6a1a4a456c8ad04ad46a631e91a8a84314c44d8541f8e3e504aa0ec61b23e5506e3a08545136150663969225243a1594170926ca82f1ccc2a389b0a82b01549e2536180a64d824d8c04f1361504e27892250d36179ca08c579281f250c489540d85d20d929e2c2a127894aa63a892a8a8170adc39a9409877e09d2a03c07d23b950163a88984a8030ea4a0054038e5a48929fbc75d27ed4fee3a8802f025a4feaa00c72b04ad4d5639693548f27157c3c949098722103220fc909083d22b64568176a7ff1d4413e4d0d881e0f6c68653fd8ea2017409a93fb865a4fe6046924104f94fde29d83d2a7eb054409143bd8eba1e1219bc26f052e1bec13a8273076e0bf419b847107ea0a42137c307077a09ba9f9c76b05294fc617e8470a7df01bc05a53ed8a421dd268dc56d1a354fae8c59224a7d301ac0a380bf27494b9e035814725cd4f9e01c82e924394f9601f83a704ad4f8e2ab8047057210429f0c06507b64c429efc63d26bd4f764a98964a7b71cfc13a53d9a75e26229ebc391095610324c5c36513161de29eac0eb0b414f4e1918cf6a7a30ae4023806f27894f3e39a8272a79b1dac99653cb92620cec12b53c98e964e9a9e3d1d912154f163af87352787494c14a827522b209ca9e0c74104e94efe0d0800ca77b1d0413953bb861209ca9dcc04704dd4ede90993b58e4247629d9d1d113121dca9d8c06f054a02ba9d7d1d104ad4eb603892e2919315942ef48ad915a23229d5c0490a9e02ca9d4c61d03314e9e02087210eea26248cf91d1244a48742b282e125354e263908776a657010427882570bf24caa2d3c74b271116862d086830b4d4df63e393a524fa00849be53a58eae01a43e392d304f949de1a6876523610c7e0b3831f24ed4a7e1a6929e8c2f26248cf85c92431183e30b860e837305940f381b8a68f1fb438b4fcfa68e3f3a182c305273b1e349ce53a3921e25d28f2c16723c917b61cc85eca7430b7438b539f8c4214029cec0c105bd4e6e25384cea7331d648ef51a38e4a02ec01d82ed01aa468c91253978d564db29cac56b24314d9e19082e107054d1e9b39346a7270c3c1c153918d42214a9c7c46104414e361f881dca5b7019496d538b886a076a9c4d23726191dee3bd930ca70f12d49c2c6cf22794d9e2a093668b3b1a7c2ce5383930e4a029c0c78912f94dfe4c787788ef71f1c3bd537d87aa07720c0c18102e14d2638e87769b6b00ec9a44ccb8e5213c2658ccb11996069c6da4cb1835a06a4658537b835a141a9bcc61b09fd4dde38f89baa6eb0ab405a537388ba104a9b8c0490e6613f29b7c6890dc94d1e9a3905ea6db11f4261536b894e08d29b4c2a500de4a929b3cfcf20be4d7c9a3477b930e1de63bd86e70ef14d963648236a6c7059401b80bb10fd4d86310914aa6bf01c48e2535d80e246da9adc6cf04794d662b080c8a6af3b543495179895645e29aac56d24494d4e3978784a46f48dc9a65351a69a1c7c01f8989233e13c2986c06326194d3e3a5827ca69b1c7c3ba534b8ec61452958d2b124f94d262b69218a68f16ac82e53458e7213f29a1c781107a21043ee8716a68312ac205533f81ae00aa99ec4ad266f1b2489e53138ada00ec38f918b24314bee03692e783f602c2968c6a304393f8e2d585a91fc54a9619f929f8eca0a5291cc71f2501482e38d8772a3ff1dac28a51b78eba14528bbc10710fd45964ed9312852f0a8c14b499b80ba266a8a9c525253d453e107915293771d2c91c49b78e361dd2277c4d509dd26d62a592fa936709148db49b189ba4cf24d4c075266d267e03589a8933b0164986498580ba4af2376c0650dd925f626e92a492f701a4968475389ae1d4a4b8c06925cd242e11f890a92df47fc8fe496b8b8e482a113c20b044d08b6105822c92d31aac8bb4253847e094a12cc23f04b1094611f825084af08fc12b44ed89aa13b2279c4d509e5259e20b914e845f082c117422b841608aa114c20b045109ee120827a8a0f135c283427d848209f2492c4b122c9219e425886690c7212c431486190962182432c84b10c9241649289049183249446048b5924a22d2453c925114d255e4be897a922f25f44ab4897922e225a441c971110524de4b88936914325c445040bd933a02f24a1c99d128524ee4ce893a914b267445248f7936223da487c9b7121d21e64db8878927f26dc49f49119376244247fc9bb11fd22764da889c801b26cc00647cf933e1f3a37cc9850df119f64b7867c92cb25a433e491392d619f2488c9650cf9243e4b3867c88b7244c22d48999222116a43cc90f08b502f644c80bc801b21e400648839106003296ec20f25b94b063b1850ea5270814949527d80d24b021e9c4df07a50a661228298a47f))) (q (ReplayFast.packedGroup 6 0x1a8442c51438f72450c43355438be605c2aa0c4a5070554fe22384cca9a711fc35094d310ad54f62239514aa7711fc42c55278d86128440895268c8f191c8ff840aaa7312843618864aa6f12a42665535894a0dd4264553381960bcaa98c185043554be39d827291d30ccc47485bea26b129489a552d8fae17daa4ec6a3293a4bbaa95c7d928f954a623c84ccaa4f06dc4339137045d46fe07f91beaa4b546c1995523887a1332a90c0790521527e222949eaa3f1cec138551d904221baa8dc8bf11cd546623e94a2aa2f05cc10d551588fa1332a89c73f0e76216a48bc0e9232d23ee1b884ce91e70ec447988fb121a245c33d8604a26b0dd489a551189162162a87c48b043d542646e88f52a11543622883b0aa17156c2bc550985f211641d855078e6e024aa82c28d24f5540e24a8862aa031764a4a54ff9386255ca7ec5c70da918cea4c8632a9f710b426454f988f6533aa6ec6a109121b1c257885910de21c43d094dc81b3038c06c54f7a53e103a06cc0d9005553d61bc825b058553ce1c883cca9e31a242d154ef8ace1802a76c59f29d71ce427f54e9850e1022a73c48929cb1a8442b54e381d6058aa70c55b0ae5537e1f489011175535e24394d6a9bb1d840ce54db93722192a6cc5ef02e1535e3519492a9ab039c10d831b062a060ca6a54a78d82529aa6ac73b04e9534e25486c7099a20ec43754d1895211ec26794cfa30e1ab41878858a99b096c1e554b388f60db4a5954cb81ce461aa62c55b0b7d53060c583cca97f01d401554bb888e02e2a58c9570da9526e15a949aa94f043411751bba37616faa52c4a308621322a51c4a308621332a50c47f2969444625894a08ecf1d9c28743b3a912444423d86a12926315c2ec911108f61a84a4983b3297231bc34d8c748767444423d837b0bb2176c2e183b3296a5304267848d294637ac6f08d8919ae156c08691bd0caa37d2a51d11108f652ea1d9d11108f60dec26785f90d42444423d837b298e17642ed85c30766215c42c87df0f2a528a268c6bf0ab6252a1d9c4a7094a444423d86a1292617642ed85c3297e0ecc6698ccd10b2156c27387950ae624f44ac94b10caa33721d9c6c322220dec05c847b298e129425384670d4252242ec85db0b860ecc065814b09a2529c08694a4a94f156c2df8949127e21643ca857889a31f146c3810d1fb90ece3619493294e0c5418d879509a20ecc2ad94c48767212c2df89490766531632a94c489a303fc0ad84d110ad0ece125841511ea24fc487857309ce17f42fd8857078236741c683b2a9931ee443251bd8d8206dc28291bd045d252e432894b0b7d531e25484cea98b37cc6de8ddf1b0e37bc66984990d7e1ee42828811021a219c4a585c0a987064426154c1894e133c0a89336a2231b8c88854bf8f7230eaa5ec43d017144468888479296f1fec42b54a39bce37cc6fc855b0d36139c2b9894112a618240b984c318f94446a4485d90bb61a8423f885710b21cdc3d6870f0e221c143c4896f294652d4a5b8db71b9635cc3dc87f91b8213e427386550a1e37142829110a96f176c2ec94890d4211fc42b88590e6e1eb4387871112de528c3ca85c3296e379c2ad87f90fbe37e434d84e70caa15cc6fe89410bce254c30054b788fe1a8442b88590e6e17643d6870f0e2225bca44870d0e0a52f432a88350bb6143c27c94b529461e2442280b906fa349c40890cd296e1ee42828d8909ce444aa5ec47f29771a84a5cc7f910ad52de3dc8d82a96b0dd4a59c4a5099d52be3068692a9471f7c6de8ddf1b46355c6f9838d294652bc47989590cba37aca5886551bdd52c635f85051022179c31754af88ee0ec46378173295b1a8c9b654ab9022218aa54c65d17d1529e1058c04a94b111467d54a3882a02e41be8d20a943046499b44438886527e1be80b8a93b12a4351847d0442055c267494da2fe4bfa474c8e91299526e02380b4a93325844e154978e7e09c2a4ac5630d25524e0738220a923014c9a2548f833e2024206548d85020d3aa45c6a323295226251843108fe1332a43c6a30441521603d91c4a753128c21784cc95f31cb49f34af595f2043457a535d8a864d72964c7332591107ea0083a9083d226602c813301110f8e0f593e5118a02421f0c16703f2012c9d442e78096066c10782190d250b8e11f84d7111e22348e887c72442487493e850705ce0b8c1f183e10366226443f855d017944fe039913ea90704fc04854818eae09f2a3fd3e7027248eaa3ec169073951ee13b80f1032d4bd603a9276919b187446641e180e64bd40f054798e4200cc447888d23a21f1c4858257269e11dc1689474a8ef00cc09c923b288900160478005012151d63a5805d269e4c441c684970666239444c54738e964e22a38c08d112a263c9404d13897202e4689546f8d8e21baa36c077265d51ae3ac87350f09332e2ff8ccaa8d322544c793ec9227467c02e8241006a1c7c43f84f1244a157434d85bf1112244a94fc075253d519e44a898f28cb1d2c3bb43298e4200cc3a58059111e22348e887c71216095c4ce934f26220e3423b832906562434974c8db05f145de38392e88b2f013c2cb84fc8373223445787c7111e09049f083db02ca1bbc13d91770371518e2968778a8c30e9c12854298e8250a2a2fc72b075a02244628256a8170144a05532b8e5a) (q (ReplayFast.packedGroup 6 0x9c675f86850d22085410991e10b4a0f040288047005a118c237831b1432289471e8e111c5a1c944e98e37052a1d0c3af82711c8528961768cf2943301440238215042647840168a1905da289470f8e77027228e477183250ea201741b288cf04f928e610a821323c20a741508f071e2a07ac3a28a39136e4c0c0024a3988d211b428c85250a5a3c3c78991a723fe1dac8e4863b08192896176820f0ae2309250cc051008e085410991e1005a38f47088e2d0e4a274c71b82a11c861d1413849d3842a0844192875100ba09f446b8895025238ac2db88990b5a38fc0f28e410a2238ba1e0c46308de0c6c1098469042a0f044e982430496478450a8a25005656b450c82ed2b4a391c71b8351064a2a2250cc4df08de083c2348e451e7a3c5c7918a3906a23bac1928a1894731d3c01d829f0542389479a81390a3e017ca2549d38782118c237831b042611a410a8a392b5e568c4e98351048a56a24e9d5a3042608541088a672b7228ec79e8ed9064a0c9c01c8eeb1cce091408f802b0256274cad38f349477299c10a82110252084c10a8efd048a00ac26e8a3aab73299c10a82111c8e56de19381291c55568eadb95a31c8956be51c83c108c611bc18d8691042611a434282150b4a1374015824506a2382c77e8a672b6e56bc72255b785d20bb476c4efd9dfa0c9c1918eec9dfb1a4434586850d1e396419291d69c170854108812894730f04231846f06361a4410984690d0a08541088efd1c723c0476795b705e2169426e802b048a0d447708a67065a04a472d43c188c611bc18d869104261a1410a821107823bf471c8a251d9e0bc4adb85a509ba00ac122870b14723b845298e0b04aa3bdc461875700d21f1c13e83210252043472d55b79d9e0bc4109821514e215bc2b88ef91dea137401582450e0613f42a48547058e294a512ce391dfa1a44109820f0d0a085412191e10056169477a8571144956d677183231cbd56be71b8e2b1c6a0c8c1758a66942b084c10a95ae87830f04231846f0636285434882130d0a0854ad682eb05da38d412191e100561694ada8f3f15a556d617684df1c7e085410982eb1c6a478471e8e372b6a01a43ab8f2d1c2200d428f95b2ab6b1c3c384921b88de11a490d55b3842a08440949189064204ac9fc55b1a4820232ad7c27304861c0401555ad88c611bc18d8213042a29e4ad4ca7b005529ce24984be94e3084c10a8a7114e600aa79fcf3f0ade15ac71e4f3f9c8215c47894a3b842229cc51d810d1cbe15c47154f2d829e46221e0c213042a39141e0802b04863b64174846308de0c6c53c4e0ba38614dc29a82c68783118c237831b142a3bac72287af042a084426e84df1e2e3c8c01d875700d20f0476c82e90e5a487470588c287833bac26f8f2300d21d5c26e8f1700761c0410a821104e609dc1e08f350572389409c851f011a2234705c7c7257a09f495d8e6687833bac26f8f2300d21d5c26e8f170076382c2378209041e11a428e871f07823cb4497893709e248946da85070d3615a42f386b9121e25242df80ff06460d3c50c4f2d80d21d5c10a821111ae263c986827d27da399c1908f2d1cff053c08f43c189ba3c5c26f8f230a3a1dbc7758069007638941658139077e0f040468e7f1e7e223c8cf8cca942b084c10a82450056137426f87012b52391478b8f230076285476c8273053e0a847128f35027214acad5c05f0e92512a50ac20f05d22852ad3c4dd1e2e1cb4174803b09be3c8c52a82ad1c4a147cad349d393a6137c79184dd1e2e14744858a6f14aa232c05588951c4a017c04655a9ab4a0bac53d55a780be51faad2c70109be1374ad282ed14f55696109820f1c7a38fc71a872504e60a7414f82a11c76384472180350a56017c3a487751312263c8cf889509e2023c2fc81e303d606547164a67842608545338a650055568e1758e34ab43085410991e11c7a1d1412282710056137c3808e3f04e614742db829f0eea38ac708898f006a017c44a808d2b3f04ac8c44271842a084c8f08e3d005a011c0288e111c5a14ac9a887750bfe263c72488950e7e56740f58e3b053a09c2acec2150422024444c812b024238aaacdc1a90451484635284852421515e3b5807d28ad09c61e08270ab33240448e55978f1e1a4aacac247048a0d3aac9d1870096553a0e8c1cb03a200aaac8c3c72ad9563e16d8354ab1b1a64a8551318f321e5c898514185a204148a0558b895a1b340e982389bb31ac435a8dd8ab1312b40e18234ab0f1b340e28236ab0b16ecac1c88912bd560636681c5047145061af849f0f724502abfc4ad039e08d2abec1030b9e08b445b86dcaaf71b740a188a712fd55e639e936109fe55de0778222a22f08b417dc8b70db10bde17d844f05ed3e5e88b8f970a3e4472abac51b0a523e02ab9c6a70ff255c2898d1310ee955c62458856aa231ab4a88554f8d5a553aab4c44906e655a2ab7c185079d559623a835d2ac955b639f8276aad71ab48aa556985060b0a2b3c6790ace180aab3c4b306af207c365886e86a70d5c2338352aa63120ca98556585a20be2ab1c281081d558634d9410aabf0a04aaed33b06a1556e32a8de2aab31b1caabc4b310e155564df8862aaa703a48c355518d424bbaaa7c48b0985553624591870b26134aaa5c10d0f720ccaaa4c0e90439551e4a188bcaa8b) (ReplayFast.packedGroup 6 0xbc002930f011a078c02e805b2b423a2c51c8e4eab9700bc174944528ee231c465805900b623bc44a8365000a0c840f195a11c16393aaced59d011a078c02d95c8ab8f513426f8213042a090c39d91e1005638f401680511c5a571cace83c103c65726ad08e2eab8f223c44a919f131e332c985934d1c92391c3a3874b0f12392c71b87d12489513610982151c7e570c3a4805f23c2513471e55c5827e04e472055c39c6a38fca1ec05f28795706017934d131e22545b4c08d00be3aca59fd1890a723a94237846308d211b41aa95bf16622d2c77e876b236247fc8e4863b081a0a74216831516d20d7459f55bf826604e471555bd80d226eaaddc63b235556e62c68092ab6f392c76f94772862017402c8f411de228e473655afab5e1d943b08ef0ab5f3d043b48eecab5b017c28355a98426083c0288194878f0f1c0cd55a78f124912ad2c73925d9568e38287acab43084c108863d03b1567e38f87211dea0154767547184ce0c5293cc213042a1c4c93c542f8e721514976c58d09f94b5e2cf87aca5ab084c10a92d4a347468c77b51e39dee16a477c51a39df216ac72d519b88c61a14891c84110ad3cfe46280889da33b4412a4f1790820f32001c0031d4923c609e856d1681000e0018eba8783016c0f2808884e302ec09780d48007118c237831b0782000c4788e1904e2012475686850d2201242d282ed1e2d3cd6759851d1d7109c60168e110092011c0228e3d2b4638d479a8e43108238b471a8e3d08c61a14236868f1c920f4431182709e6b1c9448588cb23a224bc4c493951c82154c9978e3f1e1b14749404e678a321de2722c76323c523c67188003078200b4231846f063604e47228e671e1a017c4788f231cca382c190834d1dd21d5c13e95b311a2147c8e88f1504aa015476b4f2380be1c6c292947091e304e4176802d01763c8c4788f1500aa3b5c12a88c7113e0342478c1390a3e23c2791c71b0a4a1d24a174f0d805a3c3409c82ed1e423c8c44788d111da0d941908f3500a639e47058e61261a226477281e503d61d948d88e931e7b0fe47844f358d221a142d28f171e1d3c8e38d869104261a2c342868f042a467c8e8825526ae478478785710a564892786c2ed0d221a1410a82110ec6470c28c85310b4a3c347918129069a3c5c775cf151dd63b8a791c2ed1cbe3c5e2b88d569e1b04e44788f151cff4dfc9874e679c8a04e417680810782118c237831b1cfe15bc79f8f2b00aa417ca2288c711de0d941908e0b02be399a73fc6910d0a168c09c82ed0102118c237831b1cfd3bae02e874b2b653b6628c852d28da3c82768c8cb112a001273fc1631681399e1078b069c8b2104342846310b534f642382c29a5b4894494808c9473085410889d3869a04a2478c571234509c62ff83ad1a79000e237846904e20d5419083c108c60c6c10a8211000623c401689d31472384402480471c7a568c71a872506ca4874535d1d111d928e6176836511da264c8e892f904aa28e402a80491c3528e670f80471da5274e34886851c8e389c17680490b4a3c642b88cef01422d02001c46f08d209c41a8835506420f0401680032b46274c393921d118e23bc1b2846f08d2567c1aa400388de11a4138835106aa0f04231831b0d22084c3428215042247842d2800311e304ac090400380a2085410991e1064200b41088003147229ac69682ed06ca23b44788993112a4be40448e7703c607940f58e911e0e38961fc92969a5b38f428f8d2c94d7085410991e1011a223c448919f11de0d941768e3d1c5a1c946658e492b4221047214a398642391c78c82ed0ae233bc1508f370a56262a001c215042647840018a3914d602444478891233e22744778e251c8e4bb478c4e2580b6017c712836505da38f471f87250ed648948e48f3e94d7016c02f82150426478410881e314d638940ec81d71c8a0fe473c81eb1e11391602d863d1c4b1e1c7178e9105da15c48cd4a6b80b6017c7408f251d3207ac8ce8f0c9473017c28c8d2d14d628e47924d2d8a3228e471f4a6b85da0d94476899325f23c3c51cc76b07a5274e01686910d161a1434795a31c6a3b6c09c89d306ca23b44788993112a4be476980531ce6187c00280890a32017c51c461f842608440f181eb03ca3b4474483f903ad09c6138861f1d3d299e35b911694730f4c9ab49d38e861dac3af8ed51dae017c38d85252849187e30f82711d7e568c12a88c711de286410a82110252394a30fc9d308c611bc18d83c104e23afcad186850d161a443479123005a38d47088727243a230c3e38a390c3e38dc3e4c05d2551187e3c38e350e4e00b490e91d11312230c457823f002a005c231846d14ce390c3af82ab236238ec5358e3d09aa187c43d87c90e2e1cc472483cb0752350230fc74d0e9e392c30f8e3e94d738ec71a823f002a005c231846d00a61ccc71683c90e2e0e9c3e48a6b1a5a21ec3a687b71c9620ac6a14a678e8a1dd428c852b0a4a38f471f8053285a47fc8d38e2d1c5e28ee31283d500b6079496b4a3988c611bc18d8215042256dc67349d393a638c2512c215042239fa4e9c6850d220f0402485a508c611bc18d82711d7e1e1cad182150422274c3938255118e265447792f90f3a3cfc50c8e7f1cbd2866193812f06c9274e024821504223b4c2b88d3119de0c9c050811f1cad)))) (q (q (ReplayFast.packedGroup 6 0x1c4454087c31df94aee1748fe38b56395a540c9d5150202ac52b4d1b8426085428d8abf00924b5401587110f863bf453282e91fc529a696b846308de277c18a8eb7000a3a9400186910d0a4aec8cd8a690b3e29b4290851b1e2929b609e820f14da4efc58880a11a363ab29dfc0a701462c12536c13d04260854536802a94d304f41098215009200ac5348a6d94da3a7c1748a530156273a536ca6d05d23a7a534c46308da146429094eb1dae186430d82e91e7239f41e883ad14d1385e23784691c2d4aee71b8e352576466c72152bb8eae01a410a82110a4251cc4c387c7257609f296bc46308de277c18a80030d221a1426e87010e1e4b5a9a5c2e91da52afe2d58e5e94bf16ac71549df9d6e085410991e10d221a142cf8243000a011c0158a551d4a38c410a82130486011c01591e11d5a04f42b6851b13be2afc0558a5e94ab137c7594a53842608545298a5500554c0618a87ac9e7f3cfca3052778cd62bda90bce3f0b52391a8f6c5a91e3113b649484eca3831fb442b51b58fda1f727dcc08d24824aa2714d40d1da5389e02e93012551388e0ad8b2c800b0014710d19b1d71387e109820f00a20efc10181929c3b1514a184e1b9dda3b942db8e589c2f0d447054e15805e00d471e4e139d5a147c7594e1196a62dbc605c35d16892cfe90b80d493a310ac1e648ed806600bc71a43e5aa3a1efa068c0512b210016001846f0426118c10a800501a20f9431d91e1062a3d0231dc519265e18ec29585252b3918ee710851d1c3d0f9600180d10f12001428c8ea508de084c231846d0d1e085437b84dd0e72478418a83e51c22386c71182e900725114290813d118e388444f876328da4d2c709815f0c7609c44e785650e2e13e43f987dc87cb118c23782150426001437b91e1062a034428c8ea5042214b429295c51c823ee482f8f1f047e0ba4a22946d2696230c465815f1cc618f444a89d1163602ec02c8e95277e2262068c0050426085406883e523c21bde37b852b0a5a3c4a37bce230a4e387a1f2c0d1000a3a9410a821107ca38447138e1b1c460ba4a22813d118e23bc50c83651c260c840b1811e87cb084c10a852b0a5a1494ae28f131c823ee4797905f1e3e13741749445118e232c477889506ca0c947738245285a00ac74a8053078239ea068c0050a323a9400183e50dee14ac29280d11c6a38f471f80330e721634a4884f913a638b430c95bf1c56392402c945f03c60794ae440d18a223afc4e980d11da623b472f40d193a650bc02980d11ce63934476c2e9288a29ac50c40d188de11a44e983550ede083c06882e91cae1c6619391b51815034609c802f0e3222748e894451cae02ec0684719827200bc44788ed078228641b28e4f285a3bf2288c6910d161a1434793570a223c9237bc3e51d4a38447138e1b0a231d1439093b328890f960028519042608548f087191c22389c70f87450a3a38844e98e13042a084c12184df0056014470a80bb23c2387c01d871f09aa4a4428891c5238638a470b86250ed601840b28e1d0ee60f9437b4719842a084c8f085191d4a14ac2928f0f0e32274e2378469042a084409491c107a51c6678c846f041e11a41aa8e5f064e30ea002cea50426085470c871923c247b4017813924ee274c002805f011a22544c78b3eab6f4c2cad4c5b71cbd2cfe75f930b1d59274e93b8e1913a611bc2348215042214e459f91c30ed60d44094815aa58b39a47408e99133a05940f28eed03760f548d84f3d80b2016c8e48e4e800b04e40178215042647841088f251e1e4c2c38f8989131e467c44a84f1000a02342fc81e300ba016cad48ee51d2639e40eb81eb1e7949de4e9871924ee386475291ed258a000aad5c7c713394b1610a821323c2567438f8789027200bc39d8e452b821d0c3a587c31dca0c841a68e61261e223c448919f11de48941b28565258956767228f0ea4ef3864752871923da04e4017805f287d24ce49995aca3db3a9400192772b8d3d0639c95b88e33274c7528e190ede000c7a0802f02721c648f685391a3e46d68da82c68e331d2402f943d011a22544c78775269a1c6438e8ed31dba51362a2858d2863186427c4f419d4a38d439080331e82570c93bc12b231256fa7a0cea51c8a391c59f874502561dd4981959c93a73a9470c80032b8a274ca2695c71c6a1c84019959d112a263c3ba87430e8e56ecadb49d39d4a386493b89d30d221a1410a821324ee47842cf80030e76090c70c8ea52b8a137c0158f410f121eb4170825d2b9a22444778ea5166e0d940af83211c153d067528e192b8a3d0493bcea51c32571493b91ed2b963a7a93bc02f042a08443a4805f28ee417c2d485ab1db6395cad98129069a3b328f6c76f0d221a2c342868f26ae51dca18805d00b2016c7928ee51cc23a4c94f92771dd70fe41664c659e1e50f476949d3805e57143b7869104261a1410a821123c2167c2ac8c651e1e3c4c2d485ab1e32397c4e98eea98cb00bc63295ab1e3d3196107856d18c93d06ae584df0426085412191e1005601447a08f191cee47b40178989131e467c44a80050782078cad095ce9e83137c0178f411312263c8cf88952ba236d400283c103c6568474a4f41a6164d343a187472b763d02ae8c213042a090c8f0802b00a239ec6da8e76ab9f084c10a8e891d2a47846da8e90ab9b) (q (ReplayFast.packedGroup 6 0x1e1291dc89f1121485e46292129c3b1cf470e4f35809e163c92c4f2d88de118c107821501ea03e402683169e17055402180b29db3084c10a824500fa00aa714c72d0082385e91d921c9c170d0c09241af8482228c3e3827d04f6043c37781af0019353e296874b2875346e96a91c299f31b0c1164cf180ee382a676c5231db13216007812898271bdca258f12962344ec25f4aa99df6149477b4a8399ee04346424a6f94ae294a535c07d27e5297e2968721284d247e46f891e94af16b42d58f2494a71a4434586850d1e398c8eb85a91cc10c36109820f06192896422885693b3084458c869108de1a2c23486850d1e0d54596810d1cb6398c8eb8efd0b5201f473048cfa88a29ac1b24569a60626da21cc32525ee4aa2053c76323bd028e1768364814315a4488400580063a94718812f0272394c0358e188007028c00285530006001405183e5014e118c2378439062a097496a825f048649e405087a30e2e137c15c88f1158910e6001800501460f940538ea5042611a410a88cf04861cec023829f057209dc01584df13b210e44788aa906c629ba4ecc4df07ca084c10a8a2511e22762512c46f08d2053c729834f11e23a8c1918d82919f000c00280a307ca3ab4752800501460284718856500763a7c1748af9118e227c13888ce942301043968c1315f1233e7968e528143000c00288cf01460f9405380a10bbd233e1098215119e273e38087030055233e001800501460f94053846f0426118c10a89cf00561c3c46782b92601233e10a8213139e00ac3878003119e1eb2507cedb0b6e395a467ce31042a084c4e7802b09be4b54001800501460f940538ea508de118c23482e1062a0a7c50788cf1e1e28441a88f19144a56a2507c46f08d2283c26f8f2108de11a41a88f37144a16dc73248cf89be11bc2348a5306a2289477e8a830a3a3b947308f25261a233c50c4a53a5aa28462378469141f3cb41a791de939f000c237846304861c4498043e58e7201242a492ec814f029c1078a0e814f118c2378005139e011c18a83e5014e028c7528a111c623ab41749445118e23bc2a98ced1e6a4cbc4e98ebf1432394a508c0471d3d273e10a821314c600aa478cf351d590f9675c80a781460014752800308de11a439785550f0a1d643af8351144a3bf467d40a3800a273c1228213042a0f9405180470056083c50840a3814e390475289cf01460f9494f8e63025e00141228a571e26000c3c486910d0a167c2378463041e1a3c18a8cf914a633bc02293bf19da139c3d68cf10e6e188a1f2c005139e091452b80a70006028c3c486910d0a167c752846f0426118c10a82a9053e0c5467c83e500561c043d643e5a0be3c2c231820f08da011473d83c9074e307a053c6910d0a00144e7824514ae167c752846f0426118c10782151c6204f41f282ad053e0c5452f84df005602840538b1111e2149c5368b0691e33c5476b82e911e1297e52f8f151dae3c842b6803b05d21cb490e851b1827464c9124a5f8d221a2c342868f13be297c6da931312621d2419d944526ad297e7878ed30e9228569da944493bf14842938f0e87cb000c4e780a30eca494c3b287890d1611a41f240a3800a273c1228a571d4a084c10789df01460aa414f8a1514be38d47218e471c7a38ec02087210a4e4c2c4c4919f23a213c412b92130bf20e7c71680450335297e7528005139e091452b89df01460a7c50a8a5f1826346c4ea4c138d223a9400289cf0d0a091452b859f13be028c231846f053e0c5450a8a5f0006353c70b4a5f848a084c10a84df0ed600ac05391c2942b39047898f2f1e56417c57c87450e3e4eca051ceb7000a273c1228213042a028c023802b09be297a051cea5000a273c4ef8a150d221a141228a570b3e000c2378463062a385c90b876b27e60c84609813d1c5223c405191c29c533c547698e2914d65112609ce431c7a149c60952178d221a142cf8d4fa42e47b42b688f10146353c28d85271e4147b68f68f0e9c2f084c10a802b0e021c3c3d64a1585c2285470b8cf8942b011c50a4fe39c860ba476b4e179c2e4cd44ea4c13841e15046094e178a06485c68dc2e90b523b6a67cce4105d2417a536d34b1c7929a63af935293bf00142ab89de94bf3adc75985a91d7d277e4e7875f000a0ab49a98002939f273c70b89cf14be00144ef8eb314ab14dca3649df9d4a001475b89df08c611bc18a8a5f23361a44342859f14aa38c47568eb90a4e29b24eac6910d161a143478e3f05d24d5a4e7ca5f08c611bc4ef83151d6e0014752800308d20d3c4ea8a691dfa4e64538803905d22a04a2288c71196227c49789cf1b6a56d24e7c13d0e72012452b89cf14a602ac27e856504e2398402492d526592a0673283231dd129c676683231cad29a6234846f069e083c50b8eb71d4a275409e846908de0d3c52f80050426085452a8a690055295e109821509ba012401549d588d211bc1a78a5f1d6e00147528e3f1c6e38ac09b832309be084c10a8a6925aa00ac8e18a5701562752534c6910d0a01242cf8a69169a2cb42e280a7169529a605180a119ee171467c4a5f9d6e29a452f846908de29a41a7869125ae118c4ef83151d6e001475286851a362a042cf8abf0ada29c47f182e91a9e028c4784a71a57629c2540c46908de0d3c68d813d0426085402492d50056) (ReplayFast.packedGroup 6 0x3cec446862126690c3675d87890006043c03980750a1625f4507830d1e423ba474b897b266a3cea186c50b021e25f40018057001e001443f88d7112a02340488e15005e00c40f1830d1c5921fe285810f141e3aec3c4800300e601d499a887f1dca3a4c9508f2890ff000c087807300ea015c007800510fd283e0018117000a083c58a497d99da3cac2928f1e90ff3aec2d8802f10fe3f8c7748e9712f63cea43fc525287d16c67218e2f1c6e392c292897a821f142c08785b11e42398477b8e3f1d7616d4987888d0f8e4c34772889111de1cec001800f000a25f443f45b58a5a16d478f487f9c7e398475d8a571e3e39fc2dac5190a5656a478745b19d76043c285800300ae003c002887f0a4a283c2d8802f011a22344488895244223bc4c78a590b6a294c734942f2b6d16d602b80791c9e1d4c73687491d761cec00f87af0f1216d49228e6b27d9296600180791d761cec00780050b5616dc2da8e8d1d3225f63c487650f860c84141827305c20d922dac0571d761cec00e8753247216d413c95af1d763c4c7978f330f1225f49828f308b6b09e4ad7800f003e3aeca178f191e3a1e243df8817248916c63a485251d7608247008e2b1e06223c446919f2442141c2d885b50b563904a178e15283e38f2507c003001e3aec5078e15005e38ac2d5942f1c81283e234846f069e0204001807f0e92149402b80051d761a4434586850d1e0844046888d0f8e48842838625141e396c72c92a924fa475c1ea878903b6296499a8e6c94b3023444687c70eaa07f472e4a0f8a4a1d240018057000a023444692210a0e18943e3846908de0d3c040807f1d7608442db8a0f1e023b843c4927d07aa4cd40ed8f050eaa07f47794a0f9d761a2c234930d1c361e243e2933510dd23b638f922490ff000c02b800f000a3aec77d8e431cca00bc7f1808d111a1f1c43f8e9700f23ba4451c757130921fe7328e43000600142858081033e01fc75d800f1fc616dc79b876500ae007400f8ebb0f1200bc2318685011a22349108753033a3cea087c50b0006015c0028ebb08de11a4108924911da1444046888f111a47449108a6d09ae283c190834f051a01e4141810f1df63b5c7218e651d2e08fca3f82e9017621fc3738c7f0362141a087c4d7000a000c02b88ed011a223445192210e92141c5548e571c6a3a2405d810f036206dc52c800c95530014a1e4a6d9e423bdc4ea890b1da9283e0018a6d01020b1c145800515523c54a1e8a0e9e2b477c75d4aa980060204163828b00f2001402b88ed1d76142c288808d111a488444791d1003a3bec76b8e431cca3a5c57c947f0b6e1d4c78a872b1e6e3cec9c08f388a234924001800f155214442928fe39502148c79545119e4238fc296852b1e3e3c3c7a085109503149428f942f1e2929b6002808102b62cda285c0050006020403e80770a160b1c536815f166d29b6040800300fa142c163846900ee11bc1a78057001e3aec0538e2314da3ba47668ee11c6e2a047714e238a625692536c00300ae29b47808f371db6391c78c8a818a5651da536c8ed2492000c02b80051502235c44a808d1c460cb46738e1f14da14ac7f14e1f9df614ac77a4a818ea24aa413e89d9865a396a285c469000601dc237807d069e01ec02b800501023aec4ec82cb0a16029c70f8a811e023bd47708e5b1df638e429593fa95032a0496b8e691cca39649bb8e5ea5af3c0c44688950f8e263c73e899d280a3cda73ecee91dda4c2c7714e1f8a6256a2540cebb0a3256a470a8e23150214ac7718e911c3e267473b88d7112a0f02540ce231c2a390c74b8ee9150239f2711ce650a56397a285c081000601f44ec82cb08d201dc237834f00f6015c007800502be388c28592d71cca14b473152d78a32020475d92d70a5a1bdc74a8e411dce53ac01780bb0646186c0d78e7b111a0f0296bce431d2e3ba4540802f1cfb02ec0d7888d1c3e0f0473e450b80ee01ec03e80570a16390c74b8e651dd22a04976450b80ae01f403d807725ae0844ac88efd163a2d2c2858b512b5639647278e691c5606a40178e26ab573c0c2d6888d2b563bb296bce631d2a39047738f03005e02ec19192d6ab23007475d87890e76007c3b1871700ee01ec03e80572b2239647278e2b0e9600bc046888d112a1f1c4c792a10eea39b4735c71d0fa239aaac8c07d1e0622343e3930d1d453c0e9878e309c47000c03b807d00f6007475d8ee11cb63bec71c8e8d1df21d2c017852d27fa4c3c780888f111a22543c48763233e1f1c4c78db525423bd4782897d26923c0a4ecc00300ee00140408e231df656d40af959113b156d671c800300ee396c03e8ee100ae3aecada93fb2b223c02adac5190a5656a477a4e23800611a403b846f00fa0d3c00280812b223bf471155a98b1a474aac8c469000601dc237807d069e029c75d552f8ec61f0aa13c04d284d5246094815ca897014c18654318eca477aa15c1f5015d509e39d831304e550362db8f2ea7e7164c92c53bfa312051c0a68002877b1cbc1de43d18ff60f424e7c213042a273a9dac4630d0a1eb439b8856a69716ac73253358ec21f0a980c30b2a5d4bde39f942a8c430c8497b43c78c420f1a456c72b075a22b2964c75d25914bde3e3827ca5db00bc98780bb25af06bc44652bb864607a41ed8899248209ea93cc7350566))) (q (ReplayFast.packedGroup 6 0x3b8a19dc1b309be3b64285810f041e085407d925905c204ac19d890b11962254288c08d00ba3a8a19dd25902563aec10a820f01f60c4c26f8ed91d9e3b3402e874b011a223444a87c7131e26749a7934d0675142e0d984df021e020475d820f042a00b401a80330062144476c813f047e166407d82e106263b343bd898b067716c41908cf0847f3b4c73b873b284e0c4c13b83bf059506ce0878ebb0366142c11f802d006a00cc018833b0b323ab219dc20f042a03ec1898ed31ce61ce430d8500847f3aec1078215109e21fc11f812b01ea4fcc0798a0f05c20c4c498833b20bd08fe43f884f1d76244c02f808d111e467c11f8a0f8aca23b43a9423f80be023444791d1233e3aec065820f042a03ec1708313121608fc82f942f1da5244e75d820f042a3c7c2c993f3029603ec73082e10626016476a808d118a242a43fc84f027e21fc4478b6890ff04fc0658ebb0d22083c34586850d1e08548cf91d110fe3ab490c856501f60b84189890b047e4d5a43fc13f1d761a44107868b0d0a1a3c10a87390b32140407d861905c20c4c48593571dba017c3a4871d28d20232427cebb0f12003c027804b009a244c427856501ca21fc8cf88ed1e1e1d4c769897d827e50f2489c04d0096003c17080e310fe47444858e9e90ff21fc1098211111e24d4046808f0266078c75987490a0e18948c481d91c9a0794727487f842a084402f805d00b23b94730834d023d213e026804b009e032c107821101f204ac427888f011a024402f805d00b6078c7878e791daa3b94749871f07c63894784484f9d7647444278e771da61c8412b87ad075a1cdc78d484fa33e1c7c11f8e791daa0f8c6658f09108a3c9a11fc71f09aa082402f8749011a223444a9221131e141c489884d109e381411f887a8a173aec10782151dee017c2858511011a223c44a919f23a2263c2da862101f6567c94046218aca164c2cc8ef924323bd22dacebb05c20c4c4858ece8a23083c10a85108a17017c75d820f042a04ac285802d006a03d42cc8ef48a1704ac75d820f042a142c07a93f301e615942cc8ef905c20c4c77a92191d9e24c419dc33b1215142e09587491c0e032c104820f009e0134acf8ef51d9e142c07c82e11216230c4659221125e141c912855b0d721724a0f450b809e3bd43a48ebb0b263be430b934c8367043c75d81b30256142c77b8f0100be188401685b48c433c049f991e28b6b1d2470380cb1d760824107804f009a3bd476785a91df2164c07c82e11216230c4659221125e141c2d985af283d142e0958ebb0d221a2c342868f026604fc28585b523ae3cbc9f9800f231116d63a48ebb041e16d43a9925901f200b4027804d05c23b4c39093c68b6b1d2402f80cb0412084401a930b0e3e26244c3919f2442489428385650b6616bc92c941f001e495c701450b9d76083c7928f1f0b264fcc79a80f9005a013478782e11daa4c2c8ea890a8367043c109820f042206cc12286210b6a3c943a2850b26161c7c4c4898f233e2254278808d012217e402b805b03c63a4c0eb83f91e1207ac95c8e788a173aec10982151e1e1374027802b0a16015ca1d45b581963aec104820f042a017c3a4808d111e223444a919f23a248844c7850710fe38344be89131e3216d42cc890b05c203ea489c6b90e921c7c9f68913244925f670686b90e92032c104804f009a3c6476d871f28064fb4489c55b282521fe75d85b70b524c2ca1e887f009e0134632487f8ea6083c10a85b101ea03ec0a587558626417a3a9c5930b323c4a310c2451d76084c1078215005a00d401985b50a1616dc2d8807500561374632831301f6164c2d48f128a171a44107868b0d0a1a3c10a93570a163c3a2dac20f042a3c642858eda8b63083c10a8e5f0a16395a288c02d0a210c360a591888367043c237846906a206cc77b8f010b6e0c3472d4511806a00cc77a8ecf0a17166418980fa861b08448f1814b024906ce0d9810f1d7e017475d820f042a4aa44dd843911ae1c7c1708895011a00b407d85930b3247b478941b3821e3aec10782151dca3bb4a1e8ecd0626013407d85930b523b9a087cebb0006001400780570a16043c03a830d0a2206cc71b8ee51dda00bc2d4808d1dce22544c7942f1cf906ce001810f00ea0c3475d850b0a2216d40398057000a1d2c0d9802f1c7238fc71785b11c8e56f4921871d1c7620ec72441b38e96000c02b800f000a3aec046888d112a1f1c4c7934f03660c948f1942f269a3bd20d9c00300ae1d2c002808d111a1f1c9889221111e11bc234807506a201cc07f800f01023aec10482111e4a3a6470684d70a0e1ae431481b3024a058c2e1942f12263c622dac00300ae001477d8e431dd23cdc0178fb88a23000c00785110b6a3f8c79045b58a4a16d2186c50b0006003c75d830d0c42144454085b51e4118860878ebb0f12000c03980750a16015c00286210ea638fc7728e93005e023444687c7269e4a8419093351e511d4e002800300ae142c087807500e63aec3c4830d0c42003c7188ebb0f1203fc017808d111e223444a87c72442263c3a98e8b269e0c8499a8e9d260a1d5474d88451d1d1d4e3a485070d72135c2e18ebb0f121ebc10487530c5221fc9a7927d064206cc99a8e0f122650bc78e487f9d7650bc9a68ee28c433c847218ee91d2e00bc3ab897b011a) (q (ReplayFast.packedGroup 6 0x1409b92cf01e603d41f18f1305c2159482f871f0675187e26b8ebb0a3a14847898ee71d2a1ce491892cf04824c3430d8e4111a24d8c73d45b59506025c5928b4a8a1701ac8d140ab813a02648cd8ebb08de11a41f286f70b6a000c037806b069e142c0558ea48a1701ac72940ab80de23c475193d30646025c5a54099a33618ec2a68553013a02647908f2b015616ac9df8e64815701ac9a5409d801e010c0014099813202ac04e43e3841e08541f1409d9d76083c10a809d07c70c4c079409d8006001404e409987c6000c0028099013b027459b43e38a323aec237820f0d1611a43478215015603cc07a82e10aca1e8c1f1871900de01ac036861f069e4cd43248fcf0e420cec2858f0e8e33083c10a80f50aca03cc170821325aa1d5401587530e3e0cec4f791890e311d4e4f791890ea51d568c487548677010419d43e39d9e3bd402083e28eab091490d8a6f14a6503478f40ab81560264109821514c62984015469199960eb49e5461f8c3e1a4434586850d1e3cbc79285ab23ad187e237846906a2187a3a9cf13026e397a38cd05f026e395a37bc15527e518ee0878e188c430104396921c8c3f08440928a6f14a616dc78f45b582564fcc00245b18542509a285cabf1e25101e00f924e87c73aec107821501ea03cc2b282e106263b3c396833ba44a464c90e4329847e07ac94e88ca821f466c087430d8e5a0f8a11fc72d27c90826585817515e506ee29d8d3d26a506ce46188af0375043e0408ebb08de083c234810f036614649678e1f1d721494296852b0dee1d4c7878209001e013431d8f1913a60d5438c8e5e8413137c75d820f042a3b649f980fb1dc6052c17083130e96397c76989850066452448541b39d72043c0408ebb041e08540d984df067608240168035006600c476c8753047e03ec285875484130cec0d9810f1d76101c1048329061a082426f85031db2013cace8f128653043c0d9833b080e082426f83291db2013c025804d1dea188409581332312397a194c10f03660cec20382091d76084c10a832923c2142c82f8f2f1df23b9c39085b486533b8c2d8805d1dea397c09983290119142e39c942086533bd477e861e84133aec3a980cb0412083c10a800f00ae01f403b80fb24b21dec189812b1c463b4c0468e091dc60ca472f4407867606cc0878ebb08de083c234821509ca142c203800f00ae01dc1a7877b0b26029c9f980fb02560b84189808d1c523b3c538861e8ef73be43e88ee6880f142c19d81b3021e3aec203830d861a3b9c02e877a861b11bc23480a7061a0d3a3bdc74b0ef51f4673181332b6226723bdcebb08de11a405395b3069d101e285871f09ca0cec0d984df021e0204237846906a2101c7708ef91e0201743bd804d058e14e44e989d919ed1dee75d85930426083c10a93f3005603ec095824305c238a476744078b623bf420380590c3e1d1e099808c8c3f223444a87c7131e4d3c73e44079cb2101c2dac05d137516c604080ff2312101c095814b0e8a3b9c02e8c128a170cec0d984df021e01f476c804b0b6a04ac75281330a164624726450b8e8e04ac26f8ed9009a1dac03e871f0266101c2d887451312263c9a891d1112a187c04791890a151d1e03e8a391c8a3be40998e628b6b043c0d984df1db20134025807d0e3e0cec75d87470b6a39cc73d930b0b263a043c48a391c9a016471482e1276916d60d984df1db2043c025804d0e3e1d1c03e833b01023aec10785b5111e22348cf91d10f8e22bc50784f10ef628e4722905f12160b84a2d477b80fa137c76c804d0e3e187c025808108de083c234877b06aa29ac8d382cd08660fe43e88ef90a722e3a3e8c76b0a1601f49858f2f258a14e431291fe8ef703fc2d845b589be3b64025804d0e3e1d1c3b5807d011a01642858a390b634c2c203450b80b23cf473144078d221a2c342868f23ae0c34797433b8366043c285833b001e013c025804d0b6216d42038a390c421c7c3bc8747801e26244c7919f23a22254278808d0122016c0f1861f2b4239ba30fc7d10c3d18861088ed31cee1c8478c87450eea26244c791d1112a484c04883c11e0e078c7128e90880f003c02785b5009a012c26f8ebb080e3b4c73b8e5f0e420164046888f112a47444c782570eea0eb43a387451e363c743108f18880f003c2da804d0096170c26f80811d76083c20392190aca058407c82e1109e223c44a91d1131e242c985934d1ce61d1c665877a909f023402c8e52880f0844498919f112e26240468091269a016402d81e30e8e393c7368407252d1f460ba82568ef73b6c76f8edd0c431e243e88737248916d6108812b027e04d492b8e5a8b630cec00785b1025604fc09a91ae8b630cec007850b036616c4046809100ba016c0f195a11d1516c6087833b009a012c02780150a1606cc44a898f0b6216d402e8d4e8b6b22544c7888f233e137c75d8ee31cfa39d43c4876319964d3477787470e6e3bc43e887168b633b4c76685118e3e519219dc50b0366137c0878ebb0426085476c833b0aca16642da85110ef60234447888d233e1f1c31092191da63b8c121899d005601dc2d8477b8426085402b805d0056090c7664511821e142c19d85b50366137c76c877b0a2116d675d820f042a04ac09f80f30b6a464c310477b9d7616642b2888f112a467c4c7921928e6) (ReplayFast.packedGroup 6 0x49bc11a40af808602ba96ac46b06294b2e02180b08ed31da403a8294a58b01ac93752bd8d7a128467681b71f9d4aee1dc8470a5731204133818d07914ab61c8882108154a763d78870a52f17dcacb5243a4864a4603681dca4f70b541a7918301fe1ebc93d8cf8a50f01bc929527ba26e54e2935c1cf29d13bce2598ef2a4b3208452b524f81da0c52749c6a71d2549263619208a48b123c20d84be93671b3c25a89b2a4870e4c0b383c8a47f0e4c1e551518d9e03f452b8239227a1ebc404819f01fe454291cc6a924371214a5b5219889e12ea779c7bd0f763bca8ffc821251e215a8fbc79505f147b63ff8263079d478e0818f26a3af247cab251d593b60672130c261079146fe3d2885a863b119c18e51bd8f5e202443951af8d7e53228d1c1fd0471466e74689c4a31313048b4c91922af44e474c514189263a627f1ccf71f9f44dc1154fb999ee523c1154f3d84923bd279dd539237e33e279cc67f29e13cde16c84709e6b120413487ff07953b6e3618eda9e67070499c4f3180d602ca417c0f1105d3cbe2e68de49e5714148544f29aa66088a793d16911793c962e685050b753c8624e822c9ca7040c7294f1f84260e4c8ab4f05823a3c12745c101093a3a2a78ec0ff08b13c6e03c82949e331b3c8a64f1582fa06340154f13804a04824d9c9b300ea4e12787d139240d3c261b08d8e91d71bec4754beb88d611842378ee8973f2fac0db8b9e9e0f11ac23083ca9e0b046c0154f0382f600aa780c23922c607721cac3950fb93bf601881eb22a53bee1e583cd00a209ca77cc2811a513bde5748ae50e2d145e40f85169deb0e4c0154ef38902455c8ba83950e2d3bc6903849d2a4920be3558222905720bc4154eef850604741a94eed86a23b8c1aa4ee9a2ea4e842384cb9820632e2773c493091e32e2772c04d279d3b8e03a92529dc30884261804b24d93b7e09d8fa49dbb0e542384edb820208b276cc1b7044d3b5e4ca88c69dab04947e98c9d820a040c64e4ed396224822768c239227a01cc0914ecfa27612ea1dbc481076e4fc2766c04f0a013aee36784b514ae08e489e881f00e64c8a75bc02103b93a8e35590bd0b26088274ec5e121793a6e2c985e09d33040c360822c9d2f0d8c6b14e9594ae4cd407e48738d9e12d44394e938322088a748c7bd0e2d20ae41587169a7b1a9c69e4e8f8b92542a746c923097d3a2e35e822c9d13124c1164e81890e03c418d4e7f890e03c48b94e7d895a11c273dc8c114a539e602693ba9c4b120c7124e77836e1af41154e758e2e39bc147840a9ce70e4471e438786320c7416a83869cdf206c41287169cdb120c26141b980ca06e2735c499237939a6025947a9ccb00f4a2f4337853a0cda4c6c84b1319398e02e92ba936f1d2c4db45678ce6159a730c6b32af9397e01c8ed09cbb1d249f64e5b8a4e4c4a72cc5270b4d395e02e92429c9f004494349d190022742609c73d182539362538a709c971ac48ad450b8e56142a605c3611815392623f953e9c8f171cac64e438d7e4502720c6bd2b350f0601883c09c7f1224a674e3d8902533271dc03d28c138e601c93549c6f05b49c6484d809e4ab23e7c0632579083642687ce817b083405e48d583ce235267bc6c319ed33b624d8cec941f1214507475580e21d5271ac041280529a61538a689c6301a4a404e2f80f65682716c47f2a6d332e01f8cca9c57121ca494e258d4e530a710c05326f109be157826e9c3f01eca164e1b89be4a424b4c4a7266d2496107896890ff084449247a38e7621fa1ddc3bb0f451c6639e87189c2b137c76c4e0f80aa4ef2706c47f2a89382635695709c0f153c9b84e0580fa47fa701c055247d380625395809a9f0884ac980f69a7b130c11080bf2359346e0c7822293a30e440c889d099ef1284431418b8316201c1e64cf1850249ea676c6bb2955077e36381de98cb11d41b184ba982713e4355957887bf1b0c89c89b904560f7c4314b6990ea1ad436c4b2581ce54c255fc1a7224d2aa68fb822a95071b3c25a8873086e070ca7b845895031af40d4822a94e30dec2674a6f8db229b6459886294b312aca464a578d9e12d44374a538ab61a6c33e4a39838612b42044a0f8ff621524efc47f094e54fa4ecc35106aa02fca5f49d580ea49aa4e9c6ab044126d63d584d2933b1b04437886b091a1ebc8dd822c931720749654459896a4d6a1ebc459091e0f5c25d4985891e0d7416884bb08b60f5e1eb832e922701bc15280b291e3011c158930090ff013418982768b2b16142ca869287db1cdcad343eb87da11441f5484f853208e23e8c6b90bce561431847a382d251623bdc05d269d1d5629e8f0a8ea7467c8e8932a8e33014c9cf46f78a9e144a348c06f055a26d231dc0410e5a13c230fc06d02ce07d40ee45b58f121d8c3df450b875a095a1f1c73928990cee98e827c821f0b8448540ab87b609fa04ec72d00821a42002c63b000a01c42a0809d1a35026605880b3040a0b12002c10f1c3202ac0028eb31d6e16ac9df8e52800b02ac04e8e2101323aec237846308d211b4108806f00d60d3c28580051dca3c7c730930d064604dc46985b511de277c1b28739254648c496782e113aa186c1398277056a0f32002c06b1ca6026471080ab0a1611a4037846f00d60d3c0368057013a3aec10782150422187c54185b5012e))))) (q (q (q (ReplayFast.packedGroup 6 0xdaca8894b91ac60d6c6fb8ae91b521e543ef8bf107c205d46f880cf2a112b9622d941f15ca4fec63d8e090fbe2b94784845aab9f0c3c1c24f099e121254a0f8da91b9211cc1c695a5897650e648d88f527da0ec29fdd4391b512b9622d84b718f604acb0795a52c0a38243f687f72a2210d4784812b15d22b946c793fb0f423bdc737877f0512573c165840f0cd64bea9fdcae51c121fdc245941f2bf2358c9a382d127f637c2b07cf09025610d425b960520f15696a0f95a51b5158362e984e721ed582e0ba915cac130b441af93fa90f30b4423b8878a73711f49cd55fb8f72572222dd5fb08b6376aaddd5bb03f2553ab03c43519e1581671f838488b731ec933845aac07122cafb445b891623eca8c845a85171dfc04d828b0591116e22d8dfeac0322e447a83b088b7507c6d48dc9071a116a671c6d10d25116e425941f1ac6363c64e8da919c211dc1688ce319f2082c22d55ffaa9e564c0cc55fd8cb21792afdcc7b273a376a1f0ce092b76461c1f0954eabf310d43bf828905960b140238276a73b5444704848b041e129c99591872a9e133c21683bb06e20ddc9ce4fe389560a0425086c319e23f8c20555f7894610b426655f5888a13324dac4891369537e3ea8e90a38312248e0548d882e3b3a789c023003a523212fc36b09660b541408a592306208421a95c5081e09240398f1304bd3b9e773941f1b5233846fd8dc91d320e3420b81b729bd097e1b584b305aa0a0452c84352b8a103c22f839900e63a4492b825f062957ce2448470abe305bc34947fd882e1ff2af7c5e11fb157b6011801d023d57ae3d087a7105557a6a2c95e78042006c09155e58abe1a4a931c47b24c5578e20c83e8abc311ec1bb95df89524972aeed1392b394f6e24487ab27b645b2a66c4a12999576e1cc840aabb30dac14084ab24f5460e1b582810956460a8cdc495233517d62fa87dcabaf1c4c014839cabab44e44dc8f3aaba71ebc43047ff8d761ffaae8c7f922d9573e12e80a50599573612182450589572e7848ddaab7b56f46d454b98d4a52e2ae4c55b0b9216fa930c1ad24c1571e1cb840cab8b10d420555c3931656de35495b6ab8317847d5550b88c2542aacfc2c52b3e0b2a662c103198956fe0818e40ab7710d4add8cf0ab7b56946ed55bbaac6117c4129346ab731e54a9d48fb894a23eaadbc7a50fee214a9a3c6a909a6215c3cf87a5268d56d63fc8852a73f12b49cf55b3850245e2ad8c783059556bead78a58a8e73384a398dc8ab5f11ac67855ab872e33c2a1cc4171b910d1e1a39438ab4b10745f855a1885a02e2acfc0472ad9498624d881124c233b2541c82115051da6ac481c30ed228e2acec4a11d31566e1cb8470ab231cd413a558d90424a341a6840a9f7344e44dc8fb908d63ceaac2c73506311ff6ac289668fdf1ff43f78e90ab0b566425d557d891e12fa79dc4a11e7539de24c8e76a78301549e0557991ee22eaab8d41f1b514f6e18d8317009a4f6aaa2c023002a03d2a9fc485078613323f5c12b0fd554de5f892491bfd1fae2f09273211d1f9624295228dd31fac37487e4aa67129472442f588ea0bd2748c7bb1d21549600781949df7121477d885aa903483ca40551d879a01441e5550b86aa0d4403a9256aa0b006400780f684c70f2c13187aca9ef009400b80f2a9e31b0c250822aa9d3121440386a510b50f7e25083de99f3128467c54cfa902011c1e454cd897e44ec92454c980f20d629acc2db01be4d62a61c48f097552fe07b8222a9571cd439883ce9d2f3a5c6ed4cdb835a069c66d54938f5e03fc1a9426d831a09b41e7548f80f20d4a8cdd19b10c9435e123824506a13ef687390d705e23ef2a46c1212b2952061e4940d04e51ffe40888668fe30e443ff87f11ce9073e0e781c9005551ee03c834ea8e7126474c5469809601341e7546186aa0d3c3b29252a8bf003c091545b8d52215a1e1c3c31c1150e60629438a3af475ca1d51d58d5a083ca8891d50f1203f2a26c6a909a61e7c8ea4f1d833e3c722f9c5f30d250986241818d04c150ee23a84c0a85b22ec44081eea8431f7c0b9915c9f731b0c250913913723ee2a0fd38518f53b560958ed4a82712bca8e540d87921cfc1e65405914e0512a01c4ad08154fee24f81050f721afc2e4855b11d149ae256926a9cfb0e4473e53f388b63b6a9f8c1ef27db05ccaa742cf879611c412582cf05e9116e45f845a9df70f2c39d8efaa2871afc8a153e589ce180433c8572a7a70b14166806f23614e769ce8470a79709e420553bf80e6075a9dec2d105e54eee366823ca76b15ac71a53a185921e0c6f2539f8d9a074c11e529d893a44e4471822d06661abc94e47698ed21032671c49d093e338a9c6c19f03dd4e163fd8e08a70338fc84453798d9e276a9b8c5c926e10f0e1e1954ea6ef179485e4aa98bce1af45545371820a050a9b1c2d506d60c5a4a5c6bf12954d6e3569187061e216a9abc06b00de0d3a9aac5e120fd4d3e0e39504a3ab295c07e86cf0ec247529a5c5012886013c18a42678902099c92753398e121c3c3df532b894e1332402c481100a1e9c42a4fe39012067c7f153238d12037406453138be220643f883949f9f12843618fcf2a713e4628e8f90a4f7128493d530b847201cc89e530589020634076821aa5db26e4676506ba0d63f4c1969084a5af) (q (ReplayFast.packedGroup 6 0x2cbc5b551938e6613fa88bd13b287533d634c869718d529be35a8a6e827b04f467a4f3d89063cf41e683cb04863c521c9c243222d0396072802a83030e4c0c04b51969239dc5a846158c2a52ba781c04b1e05445e12282c2a1e71ce427c4ecd8e723b327a1c133025e3d0a77acef521e63eac0968f6aa1e704c409a8f42a1b701c402380b29fdf22dc1154ef59fb23e7409d8f4685f71adc17d822a97ff033c5ff4edf8d621b62055c065015504f609e8fab02723daa09ec13d027e3d0a67ad07f1dbe3d8a63fc7070bed2d061b18c7e965f2d341ae8b4096572cac5974ceb8906083c8ba8ef508e1339e193832320e52cbe67a8b2f19d52cae6738b2a93a703a44e94b1b9fde322c1b08b1a9fdf0d741b18b1c9fd71adc2498fe78db622dc1164fcd817e010c07b4fc7962208b279dc49d14cd3cbe3a888b0965f0d7c5974f138d0205c2596c6b70926445a595cb2b1659339e1b1836119cd3c26358862e9d6f006475b4b2b86ba2caa773c9b922720b541b784ab1e753b563538e2a9d2f006c007819a99b712d4a264cc58d4a56d2538c4a908f629c265cc2111fca08f264ece092a0e54425cfc7370f5907de0fb939a87cf24041f34add8fbe215a550c1b71f991f660e3828d081d101e8b48c64815b02b4694425f8e5e1cdc42440ada83e02b42038cdb2b9612cc63d820f1d2e121c16a8471071657e4670825f06b636a43ec886f10da1abc3d78ddb28e64fec23988b9117a040c47a88891e1257246f847d9ab9612cc1078e97090e0b54238812b19c21f6491a810324e5097e203835b2bf231ec056812b095e2a4cae5825f1d2d2a4e23e94fa94ef575ca6f4a49a32608fa194c03506511ff635382208f0757b4ad28716880f2a4c05684b315420d5c63d84070ffa1e0c3f78a49089219acafc812b14ee178c7978cb9198a438c20b95708fdf10d4140933b14b11e0e0568a9309662a84437867f10da31ec20395f902560d3456e8449173e1fbc3c185e31e5e43cc87190db07ba37223f7c449059619ac3f74b9f889212cc436834d1e2656342078399038e54dc0908781004a3a4256eca93015a12cc550886d069a0d5c20395f9149210d4ac6840f072e01cc0ec4ab18e7609da550c0ad1042202454984b306ae31ec20387fd2bf23b9a524d5f914923722549c4072bf23b5253bc12b0bc63cbc7f34a4983b62e7c81547fd88fa577a3f7c09b25ca495c10e44078fde02b425987fd10da0d0c19f8357080e57e46e4959f2bf22924224866b0256178c7978c9c9493076c5cf8fc68ffb507c05687ef09660d5c1b5840719b657e463d812b1012205c40e87fd041e122c3568e090fee45d49a38ee90fb20eec0108013297d1ff65248a7715622a8456e8a93092606dc23b87fc993b3fbc64e8fea9fcb0ff42384c9d87ba3f923f7ccdb02560e14afc87ef18f5047e08f93be8fdf04ac0928c9d24e5101e0568821086a57d4ab1928d18f657e4418928f095e0cfc95695c502da092422f8399080e07e426144078f7a1eec0ec84c3003e003c20381990f021fbc42455f598f6336c09583852bf202b464e928d1c1649ce095912b24e5336e63d80ad08fa12a4afa4b9f99b62e7aafdc841059157e605695c318f547b621f91eca49f097492755c3896a083c245917523a956f607681830435525e25a925906ae0772201d5e70fb10ff6201949685ff123c3fe41f794ae11f499584b50d9e08e41fe930b270e03f4107949708e20d1c17f821b06ae07daaddcfa51ec604b47e9545f8022517aad5c011001e048208fc0210036047a939c5e124e63f62ad2c407004a047aacfc10319c13b9e7738ddaaa831e9c3fb8854aa6f1124165866b014a4beaa26c21122ea5132a8fc79f2b85525e0b687d98fb20e72a1cc6bf020a57ea9d0d4b92bfd16d6aa781790b6a56221f0c6ab03060f829a5c1bf2b5526064c08cec905f121c4174d1b8d4e121c0768d1aa1bb38fc9cd47ff89361ffa76dc49f1db53ee62558fb8a0f355042664de5a92e547c42a4ae58196461a056c0ad1a51116e23f94a485ef11fca5c428588e60ec2056cdff08b60bdc056941f27f502b663d82f715ca116c83c8e090fda1fdc3ef848b2972544425b941f025636a46e48df708e6437474b89b505aa1e849a58df11dee1dfc14293a119c250e422482cb015a37942f2960ca8730e345f8953702ea58029d0c2d50916083c25884710776553a86ed41f1b520e342398e090fbe1254ad250799c121f7c1b58495283e36a46e48d6308e60e34a1c8c649e13121c078882f062a05cc12583ae87c303bc10e42f795ca116c63d82f707c11fae1cb960685ef12dc70487ed0fee12ac107848b22ea54441408435283e2ba4ade95bb05ee1fac3d08ef71cde1dfcab181fb05951fae2558281086a57e4acf8beb25d60d4217bcdf115d21e54255820f091645d4140843506b60dac6b187ad019e1e2416e89ad06b20e5c07f85b519c233e445c88bd11ba229417b81430282092c2e98081274116d6ac98f0487c331ec70487ed0fee2b9424594b92a220a0421a83d508b612dc0958df707c21fac74b89b505aa460c3d08df1269616d477b85e124e643fc3bf90dd21ee01a488284e909ce09fa3f5c43520f10f86a0f8da908e612541ad84bb12362ba4255820f091645d421a941f07c256ec3f543e18956083c24591751c12) (ReplayFast.packedGroup 6 0x5b5654b8b50ada705d434b915ca403480425f537984224de2709ce131c315b3625a8356ad732a5c903560382ea58ca54bc8b70dad29ee903855b021a171c8dd43c3878626d4531939d2c0629ea544d3852da529ee01295112d9a1c3c16f96b90d5e122c1078a4f154a27bc5448a7b04161264080822d11724e1455280290e260e7454b8471071a12a443c884b15e1580eb018a62ada700a417b95fe8787544438787010f5a38fca5d95110e1e1c043d68e3f091600a405c83c327415b1e4e994cb2d8d5ac69c396b101f95b460c986229de30b440868ef0ad9f10647e456cd8e1e1c0448b94cb0f595b2e3d6953a9cf71b0410585e71cf62d42b64c6ab01d2088ab63c7ad2a215b1625a9580aa931aacaa443cd890a0f32b61d08d1eca149484856c18a3e3db2b5fc2812ac65af641e82c8a323138426e87ab01d64642b5dc4b51da15ae610786ad13b55ade2539522ad6b127ca6d56b38baa1b6ab1fc6b52c7d5ac608c87c2a31f0db48c756af949e040454456ad803e005c058949f01695176253945cad570ae43c2525188764942919c4a524655aa622480b0ad4f12e483e56a5a11612e483d56a385d61882b50c4b12b015a7e33f84c2ad3b2ae443a8af0a4570104915569b8b26461a7a3c6b709323d1ab4cc4b122795a5e2d490ccad2b137c26e96952136148484f56958a36149c8554f918a563e42b39d67321795a4e2588238ad2311e4267568f8b8e2b4a4e6c5cf13995a3636389daace73b2437086e313b5568e2ff84f2949314ac38f967287eb00fc3968a4909e50fbe1fa83ee93271becad146f18e3a0bb43b989891326268c3784c1582ea3052b45c12d01115a2602c81350a5a0232b43c05b2d0d4dee3e3922126f64c4270bc05f0066385ab43c03303d2023a496c5ff19960eac49654c1900e5302508c56d14215a1618c8d50acaf1c94b2b56838b563f7a916c1652459592639396489caf1d5c291813f1cad5a06350964a9c2b015470a9456acff1894095937ca6071d2c09f9302a85701b4a15567d80ba0ceab3dc3250ef54fe609c805d27f159e629e815921b5595e01d9656acef1ee4695567587aa189430f56739312261c4c7919f244222543a48035258e599cad692250bce1ae4b27c55b2c9d59c602f803103d6023ab37c5af122159b609586670aca1782a04c051281159ae25c8ddcacd3154c10093a382b202da4d2c55b274526863dc8de6801726844d2887b113e002c06a566780b607a4a1b5665806a4e523cdc9930f35598e38f852b258d4c0e3ba93032c4d10e609c8438a5634ac49265661809a0c24b2fc14924d94c7e98f8384878f01541e3565d805e04ec046565b8e9601744c3898f0f8e488444a927d0a0e06b4a1b56598e964d22b2bc571244959563329428aca71864a1454378a5650dab28d2ab1e19593e8ad869b12b9593631e9484a7bf15049ef51498eae1f3c8a48620ac9711fc42b564985d64872b23c9072619591603183230675590e0378047053e02cab20c6e32845213e1fc884eac7f21d4a814f0d8e3e3c32b1ec78705e21e7219dc74b067558ee24986b7240958e608185cf1fd552de24286a1296d58de254886eac6b1b242538238ac67069c9048419285958c601a872509e148ae396922a84b300f43958258918b2314a00562f8256177ab16c7cf04e2227c469521fa43e0222378c7e70de21e72b15c06b01614c1e01793069dcb0acc772562980660232b13c05d01193b961848ee4a5fb155497e524d8eae49324d3c3ad20211ba64d386e8ac4b52c4a815623835a259ab10c8751b551ff623e87fcac3f587c5b885d116e9587e2eb85d51bbd29b635a8a6ca45748ac279561d80de0a52a92c01b2a495866b0c8d1eac3711e4a6f84ccac332ec40438b36ac2f11fc42a56158d2e1ac4b09d15d2c234c6436b560f834e126417d5261871a4982a60c39108525302b06c4b10d9e4e1c11c81bd1e09541e3fd9506aa3f3314a8f8a56ac0b480436e55f9896621b2afac75d0a1d1e4e3cf879290071e94401885a845f128411755df893e29ba9adc48926b5475624591d49c9f083c72755418912550276cc4991db14d2e219934aa35f11f49954e4d893e46ba4e8c48313a1142e01e850a8beb11ec726439b873617d2a0cc46f000a1e54231831a85c701a4171498591ce26129bec07326f9435e020941893b3435c4ec41af80c206baa84c4772a11535624394d4863f01cc18f53438efe4d0a323c07b0c8d575e24d8d6ea9b71ad4a6d86d8ab9718f4ab755c9892a12442478d74ab770f2c9b083c8ab6b117420655a58cd6196c28a559f8032003c07d558d8d6a1adc3588cdeaae31ad435b8b2896a3124c5404b1d96a22c72790c1011e4155be03d85149f3b006400780f29e8f3fbc36d4f43ab763d0c7a381391f393b362cc8eccaa6f1ad49025507890a216aa58d4b1138529b653686daa9b7536c4b954fb86c20d8c69b54df88ca11741e554bf892a4812a57c021002603daa39c16b03294cee121933aa8d31ab442d544d892a2632928c47924a1507e06284709d27120c74941818bde060273ec2111cf94fee189956ea77f3c54261533b848e0c5a6c2c6990d2e373a641c6990d2e36125a0cc8316822c62956d46924d94a3e3ca8004a4e749cc6118361183949ce1b1835f18652dce34c869716e548d63568ee0965f))) (q (ReplayFast.packedGroup 6 0x43cc00885630c21060602e947929ed0036365881f10d5002e8e985610afe16142c385651c1e0b84a1493c10c32186c00593250302478402b806f00e201ac83790a91f5242b4858900120623f5c1208723006e059405d813101aa226c450800d13321bcc3ce400ba3a615fc0059655072a42a47b490ab0a5a347a1cac017285218648e9855f0ac215fc2c386890d1a4f043a082431c3659341ca81810e2e47842868077046e057477a8af716622c6459a81a920663d6429690348017005ca14861923a6157c2bf85850b0e1a342b285f91c1e0b849e0839f0e82090cb56883d21523ea48568f69216242cc1ca802f02761c8c3e587170e861d643af90af20de1e1c120800b0fcd5ab600b91d30abe4f043a082430eba1c5c989850e9e63053c798532d80e24cb2b4ec0512789515e14d9456a88304fca205679856259e2ab0c7570c2e4e22278d2252ac213c28f2c61b03f247922d1d4eb0b4613eab4dc04909f55a3e019805b011d59be0b381f5008a1d4ab14c04b21ad577620b957ca99b106ca66557b80de0ab49794bcf83ce2f2c5cd81b7179d4976029925c925338e4494965ca9ef0174b1453f38162011411152b782a64ada9e3c8791235385e2918e16a7431c9402082eb278d4e5e6c687b91bf94de64d08d82a67f0aec9d1532b82aa4b2a94ac12f01c9497630d8198a347011403681f50161454e0b5916308ba130a262c5cf098940b620e96d8919f11ac23083c881cb0ba446740db802e036c0724ffd802e038499f4c15a05a3d940f28ffc981b30546065137802e1cecad344ed806a13b4046512380264a52795c5cb1bbd2ba67269137240d28ce21493d6939b0d6c20a8fb889bf139c87a44dd86c650ea014c5cf2409005e5198f2b15d2273400b969d0052553c100848b0d5a448c01481e309be137485390b51ee6431401a871f22a5464608c958890c7254c4a048618d76212c2f386970daa25cc4dc895910c6218431784552cdd41e6aee89729e5719a40144ce79012392a596c97313723932578c2d506de0d52569c473083a12fa552c8272d29293e5969289064e536a503c6cd1481276e363886a8f073dac84781eb20051c4e2d490ba8e1f12bc438412181fe339a00bc70f20f2005c090837b13b62ba452786b70e261e0c57894bb08b6281c5528a9724911e0e00b8a7102411c4e09080170d2a38ac519470f8242005c4ed8ae923225a3a384d1a326551c0636791f882433cac4ed8ae920f21c3c38487010e262b4c09087830bc25abc7ec41218242005a83cc01721ba28ca7f6c9751f131acc36b4f2b936a005a090c36d02413bb63ca8e46865b41d4866832d1fbd339e673906a9c6f039c18a4e13834e3d1a090c01708f652940908709094a0b5447d8eec958b1ad4b594017802e28ca544c37508b5005e38787010d5a5b2c356953b2d36005a2d0c4a11501167e71b847089c341e405c43c388fe4972012c20b109612849f9401f895221b200bc0170cd6167a00bca8909c20f0c00b802501e6007c2cf43c39512245c51940af81fe55ea00fc47f09be007c26e8e09078623ec05788410ab1167e56287090e02167c2d08e13293e1e12709ce131e5516862cf8a8913b62ba4a7b8fed0d5611f48918f2a8b3f2a2400f859f29ee4b949cb459fa93e1c2438087852741138627084dd0b3e4de42d04e1393b6172c5744a898e1e1c043d695111465252e24f87b9020a252a4edc6a113b5298e290852d1f11276eb40884513b6383454480b914c61c3c380837706fa53dc3d649db8dc219a433396ad158a384c4ed569981d6167a544c47d09865a6470696e129165a0442280b9061e0e0c068801f2d022114a8a84a30e1246c4afd820115115b8625295152db72114b4056998e02245ca6b870f0f5a38324aec95d22b5424e25c9092ad1b04649cf56738ab646ea217c42f1109513643a944ca6733b3c5a84ab989362632520c1192d3127be24a836323ad048699c96e10242170caa893388243048499c8ab90d422904231885882434ce40909379139a27ba9bcc70f0e021aa43d64e538922130255cd6e126712906350968c93df2ba436396da82434ce4b7093390e1e1c243e1812106de29044f785db0dc605545628e132d1927be16a84b306de29044f7834f0d8e52cc437816115720fec8479673097241fa520c6c7003e000c35089da93df052c5204121803e00944f786a126f204849bc968d1ca6293a520c1471482199c5624e1389be1374709523386da48caa7bc4e109ba53dcb71c6a90b3d2b4e4f785d515a5132623e84c8adc3273457456afad5e27bab6fc119270d5b665a8913b14e55a5621a9562a7435a5426f84dd213a42a428e90b6939b2734014c02914664e1424593a095c312a472449cd939a19ac32d86d309be5a3c2ee90a92db22b82b6ec499036e2aa2b6dc9db08d2118c437883910ad4476254953c939b2734aa98a329fdb27bc2eb8ac49e57137c26e911c939b27347f68f2b096a1b3c33586d30bc608e40fd96daa23b44747cb851d1f1714947c556db93de2b142e7850522393fb641e8a569e57196c5704a4189be1374854909d0a3e3daa4e6c025003e048433586d30bc6196c26f8ae11fda27347958a409fdb19ac36985e30cd627bc26f81030b9e3fb4b6cc505158926962f389a4a23b137c26e910d1f224472b6bc94312f1) (q (ReplayFast.packedGroup 6 0xbcc6e5887513de1e5424591fb1cfd0bce36796ba8183032c26f8dc9036a36c435b80c11b822d941b081011e4222f445288e502860bcc2ea95771a91370606081b51b62032c0738d492a221e54ab28f0f11b50306356848b1ae6137c6e486b7036a36c4261817320f203045b280e91b7a1a648c488751b9612cc1ab94b91c1237146e087df0b8e584a8c4c0c116ca03a46de84df2de25442060c1b51b62352423a84c309be372424983630182372c43a9188818312cc0608dbd15463ba4974c81d253b1ef4afc40c18256012c107856501ee030423883bb1c1141e66b990791b9612ccb57507989be37248958dbd0d3238ac5b281b51b6221d4b1c49c78962005a45bc69b27c9137e3348bd909be2d943338db7010e06d46d8865d296e3824ac98d952bfe211420e801b01623d9243bc35d2451137e3348bd929ae06d46d8848b230e5444704957313a63b344c98dc11b7a21143fd86550cce36546e28db70a1e107428284de8f6f1a5c322d59d116e13120dac6452df206d4b7b847d0f6e3724351948b098621dc5b28cbb1546040c7f0925700ea57ac035807720ee40f47b990b50352021c9584877836a5bdc65d847d293a52d46e58ae91ae51ede3db85c70b9e36f448b8b648f6f5bdc65d81b508fa1b744b99139240e35cc3db94b516c91edeb7b8cbb240e35cc25281032b3a3904b778dca8c8b343c23e84cd0952372c2528d73017206d41be837716ca390c6a441b5a0f23724a5b8e090d5a11f483c8dc909860eeca459511041e06d42678471060a0dc468741b59c1206d4117c845017106d62528d732a2241e46e4948b1b2a032c3ca835b1c7e352423b82d105f2236c89c88e31ae641e46e48e3f1a920b441ad96f719762a8c3228dcb0d86128425b865510ee37144e387c7253a2d94080822f06660cbc0da87b726214a761be8d0ea0f341e45b2949f1a1d41e68c380cb2a221e5435696f7197641e45ec91551b2a3924a5d84a506b638fc6b98d4905a24a7423b92e8a0f35bdc65d91870196553c0b986b71c121f7ca8887950d5a11f483c8dcb095238b4a6884cf2a7e5c0c20a8d4906b63654a8488b8a0f35bdc65d86b708fa52e46e086970b9e41e436b5703954656fc7908dc51ae61b2caab9701833a21bab7fc975127e461c0658eed9dda5442b79c47d0d46521cb7984c2adef5bdc8d756fda27a4c2c69e56fb8d624d0ab7cc44717b15bde4228e08adeb11f4a5a482d8042006c7994829905a20a43204c65a522004c97d42f385a2127419782e102560c846d88385240e11d413c88b9117a44e446e88a512320bcc0a08c650496020420a82c31a1d5bceb1a95eb12d14a7689c8edb0202372c254929caaef44ac6de506f89161ab40c795769cff370434b84c512fe248c73f912b1a9139fe73f844b0d2e41bc5ec841d270a3652837c4751cfe2a8c35996390b9e32ec902849509220f846e5906f1ae539fe1ad836106c635cc6a487ab1cfd457643a8ad292a745744a98a80ad5b21d4b565319a632181289bc8751b962a8c8ea8cbb2a221e54b5789b5096636f46b99207226e22e2b78c7951b921a6435985c70db625d489bc93f15ca391a18ac2d506292bc616a8af106de0c561a79173226e0c52b77c3571b895bb63639636add71b2443f56e99b9612546e488750d321754b73c7b913195b96365886a802f1b2499b801704712e7e35695111c1251945cf56e1909639eab6cc493285b50b411556cb890a215ab57c489136a36f4aa096af0f42544462b56b38d8e1a84437819d10e15abe551965506ae262c3f68dc510de21b435e86c70f5e3a446e48a7b1ae55ab624a8a6ead1f06a4554495392a622ea188c52912510c0e181831108e124ce019813f0a4624ca4f2c0ad13c92f3e1d38bceacab215c33f868510de45d44c5523d8a9a1ce49a2923d0b29519e38f805d28ce50da696c0350a520174696560d85da0352af5c0bf0096005aad3d13d08ba0882a8fc06b028e4b9257bc70508560e4438386fb15ed537635086c90916130ca439593266e08e405f8016a8cb12248e0954110b21e84320419d8ec221643c4819c83bf20840ef53af8eb24d4a3f9c7f307d94d4601e877526a226240ba93ae8e8f01643a353d983ca5a3a9e0c07723894efe986924111314ed63c487630c814d1e85d8fdf026a3dc29a1c6970db1458e25a9162a63b179c35886309fdf1a7c2ec86e48fc31adc7f786d687df1ca426a862104ae1f8489842938eca0cfc1f78292a4db052c9365275809e3b3428092558e7a216a8f0c78b0186158a89fc5232905005e00b913ea35b005ca8f506f802e583279ec017277d3cce00b8f3c99d7005c6754f03802e3c0a78ac0171e293c1600b95ea839f005c0e74ef3802e3cca774c017268d16d600b85b48fe3005c3f84e91802e3a4273ac0171e0939be00b8ef29c1f005c7744beb802e2faa415c017105534f600b8d3c93b3005c4ec498b802e262a59ac0172b4d0fb600b83ec95ef005c73a496f802e39ba0e8c01703a1226e00b91ac81b3005c06c47e7802e537218fc017063d1c5e00b93428de7005c92a4645802e25ba0cec0170339190600b87168057005c01546118a524ed22c2c74b00ba1c84019858526221844047841927b25192308c72124e916163a585618e424c72286c30f2cbd0e568e191c50e0a1914320859509fa) (ReplayFast.packedGroup 6 0x2a1c0949207021a44e445f8e551fa23f7448c832514c241ac1bc8a7908ea26124fcc7110e161f0c4f5c4b32c2628ba4f2c7110e165ac24c6c493291a39da263c1410e221c0cb63414193d6284c0a08a2f2c26131c4c684b520b126360958a13145e461c4f280cb2c2605044c684b313fa44ac4fc906293fb04ac0a08a2f230e432cb09898d0966573caf689fd1eae3f4a4c6c4c70282284c82c44c7898e439a3e0c417071a0a12263c7c1145e584c2468245098e0d6c1b096af150e44ac25984b113f22b3c5768a4b0d323faca49898c898f28bc24585cf098d4a3e24786b3240945d63fd916ca1cf050455a47c194265bba0a0ca2f2c2612940a08a86898f461c09587110e06432c9c08ea30f59050650989ff145e584cb77812b094a57b4388870b09521f048c380cb0d5a11fc122824314963c8408088bd1fa23f744528325028241ac04084c71c7e215cafd84e0a1975444aa25063956a292c5438361106d41660568a1d943a2ad27abcf5714953ebe24a88752a6d3cce2fb94949443182c2714a13a96e28824ffc2112de127e62ea8ace906f3c840808f26900320fc41c83ce87eb4a3c99d43b1884e52fa1c9c6c90471064e48c9139137229fa079c3b101e611241c989f881e700540118837032603cc1219069211227fc7da4193906e091400a80270486008c0958801032641a483b90892016284c4f9803d05d20bac2fc8fb5219603ec2c985990aca42f4853872d1a5a0fd42798f732132249c16081470f8e43149868fe0900320dc21f8485100127ee8318fa31f5d20de00a801d004620dc21f95cd10823cca41bc837076227e64fe9088906f27e4353883713f53e8e82c8fa305d63e924fdc7110e06122c42d89d30f5927e601395fe906f0ec442295cd106e422484c89f9268227ea54cc6b724112a2e1ae84ba9437084450d4a7f99f2524ca9c4a7d833e18c2532c9b9144f1ad44324a1d90ea2bb250dc4b522e927ce4f99501144d285e248920294171ab410e49fd956a5abc4f549fb93f62a2c54c841d13f927e65438a7906ba2ad21d8d4bd21ce129c52583b121ce12a457643b19416439c2528a1b14ca52ec25184a514fe29f44fc81a7076222e4a7843b18946129453f8419071a11dc47a83b102e6553c50b4a1ba1ce128c50e94bb004e0bdcaff90e7091a284cadc8a1a943b009c17b94bb2bfe2872b7cc7b9021a549a790c6b71e4128d60d3903c94171f7c70490e7094a128c25484a7091a284c51a8a1b1416287450b95b9871a082c4258879117252ec92489f2a1cf091c124847f08e21a14adc8004a1b3149c9f54fc1a1b2439c1748fc0ade3129c23f9174addf1c4438587030e2a3bdaa01c245003a009c12481d928060772b74c2390962048ab6cd0a3213616dc7ea56bb8cce177ab57c36314f14d0612282492681578e5308449072702a41c94f5793d604045434f4b9022578a510c669140619a432e86550cce5abc7a58a210e06005427f8715004e17dc0cc86a12bfe3d5ca80c17514353d5e00e870b0a2a1c440118fff200239c428d90030dc254027a6c6bd03525b62510c0272bfe28827a5c65d0cce009c33495ff144219a4013865d2bfe199c00a801d01625abc38586550a2a1c0c27f819913e6090c50d81751e96400428f8ffe9e973d447a78f4b0a3a3d5442388411e9a0ea47ab56af8cba19a401395ff144d551600a802301e626d4aa24a8d8d36156ca0849ff85d2284a4fdc9fb0832105c4ff49fb93f6106c5464801802a009c124824307960f244008194ac27083c2459174880f124c203514786be451a831d05920c60ba4841505985e20bb482c440988ba1022af1c38d2bc520ae41591f0862b12ac16a8355041e121c238839707320c5406e80ed005555de2e58b70a97f0a048f454b1819e30b2a4ec5cf15fd514e369945317cd4f969f28f5f208607ac7fd53e5a7ca3d4c0f49010a7cb079c0f28f82a3c70d5459a834e81eb006400780f4a3ab209c3f75189894e1b24985963512d2084423f8e0d23421334180859e96232c441155137853e4a1a740c7ab1d0119e62ba86790c0541e63648fee9b8312c499b479385ba1e4a687d605098102be057918693df3a642e791e289bf175c36e42f383520bea0dad4b11c9903062588119046902be0608cbb1b82137c6e481b51b620bcc6b986b313de343c6a48475015e03a4b6f8dbd1b961a642e394be815f06d46d88d0f1a9227bc26f8dc9018232ec6e080cb16ca173c0578dcb1cff1254b02943a815f173c05793869b83137c6e481b51b622a8c43a91d51b95343e4f782f31ae6137c6e480e722562d942f085cf20fe0dac68749ef818232ec1798d730962032c26f8dc9036a36c410789ef16ca0d8c6a4848722560b5489b8dbd0d3213142388975127e391c3ca86ad2a9e0eec42d49ef86b6030465d82f31ae612c426f8dc9036a36c455180e92dbe04645208dbd1b9608d433f86990b8e343ca2687af06aa3bbc2308ffd02ce130a179c1b51b620bcc1b0835d16ca039c6a442f389be37241798dbd0d3206d46d8849113de2d940738d4908ea37046e588750d6a171c9024dc1818232ec26f8dc9270e052c0a485c720fd27be1798dbd018232ec55189ef0d9e12d49c382392bd6553a4f7c4df036a5ba46d842f38642030465d80cb09be37240da8db101d244ac06f8b651a92)))) (q (q (ReplayFast.packedGroup 6 0x29c861875d058214a485d91c927ee40ec7ef80f5026600e47d942c1814e430c0dd90a50e5a00cc02e80092166280c7d980f51fbe4fdc85d813f254234b471490cd0aca15ac17092eb219103d609980f4814f06ec852872d00ba0024859874b0a564e8416089bb21920c8405390cc837700cc02e8009216606ec86187210e96153c954930d219a3f7ca3685190a624c0c85d454f806623443e391d121ae5114b2485191f664b3c86441bb801242cc29a87330eba01740dd8fdf27ee51b485d90cd027e4aa446b8e212b96225480483c1207506ee00490b30a6a1d7401995cb2076398c0d7c847212d03d6191800921661cb407a96490c42432417081af0582430c97581bb219a42ec294924085831d2c29585610ef506ee040800921660d6c12582790eba06ea0d7c5650b2634b485d40f58646017476188c311961f1c44a92a904fa1d1c86687430a3214a485d90e70a1e508cb2085910bb900e6020832315f202ec0d788c28013092c07a80390a3200247b880330a46147c85d90a5282e1ccc95f8fb3201204e44238f7106b609e484b82c303d64bfc71390cc801300e428c80f50eae01a400490a50082146c85d91492526425c16088d106d34744171d40115190b0613e87cf27c20c847ef903b00d64c6c97d40098072146407a875700d20124703873309fe15942fc82e302564a8c95f90d1201200f428588c3118e1f1c44f88ef0f9e4c447ef814700d63ecc17480d5001222b40f180b50582425c20d836885c703d439980390a32012427f85f925f64a4c95192bf2076425c8689009007a05940f388ac807303d41ad824b05c63dc401c90bb0aaa153c85283e5282e432418c8fa31aa1153e07a82e31ee200e485d85552292140c958862885c703d43ab80690066153c85d82e31f66280c09c93f90e4e490419090c9273243322a7c03301ea1d5c03485a9027e4334a7b8759111e22348e887c72c9209f4864832123bd0b8e01980f5282e429439682e3111a230c4938747243a38d47ef82e10aca482a171c75700d21f1c954827d0f9e43341908fdf0f8a052c05f8125274a01cc4c840f580d2430c390854f01ea3dc4019930314060b8c85d40f5a186153c3ab80392176285407a454fa1861d5c1ad824b04f2146429285210a3a3dc485d90a5229203d40248099288a01ac4618fdf0f8e1f3a07ad0c306b6092c13c8fb305c61464292851d1ee242948a480430b1e026407a9505289e1a9c243861b09850b8e7d987210eae01a47608ec50a9e3dc401990d70f8e228c3bd8fdf0642052c05f812300e640ec9bd82e3011d435e39092b48a9f1c849c182538f8e4fa49868fde80731d5c2d58fdf0072430c3908e5d142a261c9f48fb2807316ac7ef806b00723ecc02193e9028e230c49390d7214a153c96793ab21920b04393964905d6425c01e825320120ea49b090d0807316a4866875700d20d6c12580cb14220ba4852854f0072230c3e3827d06424e64b42403980720d6cb2490c9275e0b048b151498eae05540a78fb31fbe0ba401c87cf2c5a45244688565214a4744703890b21854ac6315900916c30274546c84121a118ae3ab80692cde234449a93112cea4932289c51325f618a6859929320761cb413c8ec11d8a425c207897107b623449588b61233e4744314862b0c7638d4b5193e70b922a32950c13f248149867ef80750b524b0c8595241a9ee49043e4520ba4da052cac980f8a3531d1409f852d0b525094859805b235240ea900c5ad1fbd47e6804966f1311478649483291f66475eaf59008a2c7425c84390d5017212e46e6515190360e642065143801e4712873c0c30b0645f2867c48b28d1162e27e84ff0b1615fc3058692a197186c7664ba7875607ac5d3506b8026003c0ee5063808e4fba76bc75924f115be2b7872704aa3b5cb1e505986f2538a816c4ab06de565425582d5069e0a34244902d01b2084cacd502d891212ac16a941915e347ac57847f188561fc2551c35d15452c9659294d49fa31b3c8b14f9188e640b2795c5c71e553d5e23c96b69e7b00fcad14f258e364b62787c5271f213c0602e93069def10649304ec98e8a482a751c04528553956b0994dc905b004c4164beb8aae55ea401c6a9100509661d6825888cf119c5f54c57815e315a71bc58923c12cfe29e9330959f125c8a84a77a6163c02226c05d28f10f5e22683d68493092453b47f189561fc2551c49123ad28d62418f3c85ff11cc17f4a1d8d723c92509c49f2285280e01c947e831711040c549ff8d9620a443749fd88fe12a44f949f98bae347a4f9d70123f10e1e245916d0f5603c44179455070d27ae34b8d230ff2382460c49e589163a8ca884985830e20ba38ac49309b91c46254835687eb480436c42479e1e25ca013c48907ea091c12480272be51c2e25984708e07121c71b4193832629ca263ccf9064e54e21a0c7110e16009c26383410f85131e01190ce87a300e459f921c824304848358fdd064a3f420ebc0652552433495090c0804f11740a095e32972131c0118015004e0924121819520160f444f9401d88fe008c1238249003a3b24238401d8282128c4ff8023003a009c5258aa314c2110c50181d71469008e0a08023156a527c53040238e221c2c38187150046284c77b4023896e28740a089e51496082c122801d004627e49468aa313d6) (q (ReplayFast.packedGroup 6 0x17e481d81e502ca398c1e09097111e0adc45493172b2106e609a908700663f7c3999009037242eca0b85471f6600dc0dd907504a213f48e9800f03ea419a128c1bb20ea505c7d980bb025e151c39985650b1a4324b0688a1119616dc86692ff0542095483341bba82e3ecc2a387570012419cad491d321921594176962c837300ccb41413580663f7c8048251217604d47b886f705dd04d62a5900900663f7c12890bb026a02042d590b3108e4a641de8841212e081c8688a0f174d04d609a803100b20af4153909720ea06ec04481b920764a64177c5ab216509462a58fdf282e211c7d99097006e0d947b881bb05de0acc1539067074e0942177c73305dd0d962a58733057e48c433293a284a341d47ef8059282e3eccb45888f111a47443e3825104ae095417086e7219209f47a0832c85df4bfc96490cd026f16dc85940f58b6e4332034d0b30b5642ea019d00900d201cc035807700ea40ec7b890b320ea07940b280310066419c07a9087001e0accac8839f279e0b8498090c90a964acca1491d31dae43442fc8565219a1c8c0bb92d9132a22aa07ac0570a964acc86881af00620eac72b8423217501a68048ec301ea419ca0a805520ea477485980690a9650a48e9861921a204dc84382ef05720adc7b89097006206ec1d5842321760d9489f44238376505c7d9813901120d9644991b308464352177c0f520ce01542a5942923a618648688137210e3b0ca0a907523ba42cc03493cf05c20bbc86696972176505c7988fb308723dc2177c54b0e664bfa09bc5650bf20acc9808ed7279e564486490cd05c20e7c39187870f3a1ba44cb40f5a01203d483a91ef210e04dc85d941727ee3ecc85981f585d200f43488f710272017c0fa82ab212e06ec79f4137a01203d483a91ef210e00f439981370a961a447b8813f03ea0aac84b81bb074e0bbc30c84f909fe15940278fb305d2094446388cb113e225490f42efa012425c1d38f71049643441e78e6515f6017c1039299216507d63488f710ebe494c420884707aa434484b81bb083d04de8f7812b0b86421c2a586911ee2058c9679407219242cc39382eb1c2d03d6004908701ea42cc29a91b728da4fdc31290cd21761d4409b81491f6615bc86483bd057a425c45881818c7a40ea07ac009210e1ccc76180f521760544a0b85471f660604864825511861f1c71883210bc6048c37080110b1506062a3815123b503d6004908701ea3dc409b852302560524a7b85a91f66223c86691d106864e6412a90c88067002484380f51ee200cc399800f00e640ec2a592bf256613fc80490d10bf207940b288ac826f00248438099218603d47b88137057a425c0c085190a4642cc8db946d257e18f431290cd20123cbc81d41818132430c004908701ea3dc409b82bd212e06ec019805d011e223c44691d10f8e500486881f520124d8429a90b3274a38c405f818083eb02648618009210e04dc15e909701ea3dc4019805d0376023c44991b3111e47441d38e3b04ae0b84373899b06424c7a0ddc1eb257e402209bc0992186152c09b4181864216a47d990cd1cbe4e6486441378132430c004908701ea3dc409b87331d862cc452d813b1f66013c05f859709fe13f401585870bde1a4c8f391b721664e9446192bf0c32402428590d0826f146429190b328da46dc94c92bf108e4334312903b20123cbc84b40f580d6053415f93aa8133002484381371f66013c0a481811ee201ac04c851901660aec95192fb2a3e03d484b409980d600248438149009e1d2c39087751312261c8e887c727d242cc29b80b301620aec84b921327c202620c0c1371f6600248438149017e2134864872101fe3b0476280330a5a26dcb3e8989130e0c848e887c71216095c17782e528ea16a4859807724dd04de07f80091d823b1409b8f7100ba14b409d8a5f030104de004908700d605342a680490012421c05982bb212e4a8c97d92e501eb434481d88d52011026680481f5207500e629b86512781002600490b300723dc407a90a50dee430c09b8fdf14aa433419280990256051c0728fb2813303d485280391ee2002485986f7009214dc038835b049609e404c413780723dc400490b301ea429437b90c3037642ec29b8323261a4a5409b88d31f6623bc967836505d643220ddc0391ee2002485980f5214a1bdc861874b0e4206ecb238fde837700e47b88009216603d485286f7009214dc038835b049609e4798814f2d520b1207ac0391ee203d47ef85132176053c0dd451381ea3f7c01c8f71001242cc28990cd28da14642a18a1121864f247d9451381ea3f7c01c8f71001242cc3a8854f14223ecc0218147274e430c2a185128a9f002485980391ee201c428c85272396430a0ddc0f51fbe010401c8f71001242cc9fb8b3f218606ec48588c30f8e075c160d3df207506ee17082eb05d243247d985931f9903d600490b300723dc4038835b049609e407a8fb3008606ec0958137217614f48e68098837700e47b88041001242cc03881bb2176396497190c2837700e47b880f51f66018c19180ff001242cc038835b04f214f459f932b02aa43341a992a9169623448e896492192164c5a684e7169e19449af40f580c61cb401c8f71001242cc1748af9025e02ec46183d10f8e15b495490bb014f2cfc8664039801242cc01981bb214a) (ReplayFast.packedGroup 6 0x9568ec850a846700cc861873d0c32140427f858f0a6642ec85980992d0506e6804803d0062421c024854d25460aec43e8205264a02d495b8a5d21a23f7c81d80571f66142c05d922c806f002c8338031210e00cc86180371ee2012415d8230806f146401990c304f200c4843805d0a4a14b485990bb006e0044007804f1c8a3ecc0dc88c30f8e09f419093f5065906e6804850b04aa0a5201bc031210e3b0c71190c9006e0b841788fb31362163c0ab86fb289e541481486132846145201bce23219200cc8619009007a09e4761890b1186231c3e3899504fa0c8401b90cd065a3c9415b85650df613f201bc7630f86143c37e86390b15002e01890870066430c8048ec300aa1d041578e7904e63ecc170803703721464a1491d30c2615941188f710a4a42cc005942327823f7cb26812d017640ec1e0923b01a908c628c8205016a4e8c03890bb0a4242ca0ddc07100d106e6018908700aa1d0415782731d8609d41db8e791f664bdc8688033218640240dc8f710a9a347a0dcc71d00ba00dc3bb827f130e263c1ea87c7112a09f4047808d261e0c840f181e502563f7c81d8231023d05de3a5874520ea433403e82a3254904d69bf9670825f0534059d683217500e69539074806302cc3128039216604bc7ef803100d606e4833874100aa00cc86190090a9a4a8c918865121a202d438e8135053e42ec83a85211cba4aac92640b3807242cc01881b920ce01540978fdf0066430c804854d2546434409a90bb0a4202ca09acf31029e0ad414f92fb212e41d446a903a816700cc86180312546434438e803921661d243ba81b920ce1d0401892310bf215340978fdf00d601548048989130e22a409a8275016a02cc992839f03c6051c81d8fb302ca00dc0bb41358f8e00cc86180312546434438e81b920ce15348e985650e8248c42fc803921661d2402a812f1fbe402476182b5053e425c83a83ab0156094c93e903b1f660f540fd86f103b64324119923c8123048c118941e807300c40dc9067025e3f7c8048741265a1dac83a922f0a6e1d0c035805500724f0405a86250c7a0ad481d88b1212d00c60dc9067025e3f7c01990c320123b0c7b88031012206ec85981350a3214b4a1491d32176184c2bf9423278104d683a8f7121860af415b81350ec6433215ecf7120ea017415e90c283773dc4048907500ba00cc8619009006214940dd82bda17604fca1f41bb8066430c80480310372419c15e90c91e4604e40dd42bd80aa50ba14ad0d107c6432209ac74b00ba015419289bb27f21c6c7d990c90b320c4c93640918066430c80480310372419c09a90c9012242cc791813f027242ec0ddd41b1f65024601990c3037643343a2813521921c6c0dc9067025e3f7c804876b052a0adc3ba90bb131e225404841bb826a432401990c30372419c0978fdf20124a7c3b2829d212e07ac15e90b3052a0adc0dd42bd8a4a1d242b49670856f14c41e94135825e3f7c09a90cd03eb0d34a1841358066430c0dc9067026a22544c781f528c642ea0face672b5104d601990c30372419c02a9009026a0246296813f0b520f0404890b3207607ac8ce9096837304bc7ef80332186402401e80090e4241d40dc8f71057a43240fa898923a25114485850b1f660b84868804f0b323b3493687f3217646a486641f59ee2430c15b81f521650ade004907521861dac14a82b70ed60d348ef42bd9ee2002483a90c3007a092c1ad96491196474444a898903ea42cc3b5829527124f643a2903b219a4a7c77592f4852b14641e941f58a4a511a0dcc00920ea430c0dc91d1131207d414a90b283eb01d49e641b9a88a242cb248fb305c243242cc929a825f04bc0dc8f710a6e152403441b9825e14640dc9067001241d401990c3201200f402c81330e8e51dc0fa888f112a3ecc86491d1131e3b3428590d10fe60ade98490cc825f06e4833800920ea402401e812f219259248e889890066430c12882958e421d243b941f58066430c0dc9067201200f4b2488cb112a002483a83c1287a40ec70f90b2825f06e4833800920ea00cc8619009007a07d419390cd0eca0c84390835b0e724b3c7d9812f0176511417483d11196159444a84fd001e012414a91b11ee20b341e083f9207507d60049075252a3ecc0fa8251a54e42ca0fac7490e424b3c86493b32c9106e607f8033218640243a081f5006e00c47d98f71037241d4191930d0f8e261c12890b30b5642ec2a489b083731d0402a8ec3037107d63a080551d8607d47b882b703730a7c0378e1503724f0a15bc1f51ee21d0407f8033218641d4191930d11a21f1c44e898704a242cc2d590bb0a920f948e989b1219215947d9812f01765832128c033218641d43a5874106b63b0c99680710a6e1d8c866835304a20adc3b98ec90e3a43241ca90d0856f425c83a80332186402481d88d525464342128c2b519f507d63a080550066430c8048ec3026601ec0f581e5212e40ec0fa9075261a235c44a96892c4e42ec28c85250b1642cc31c948483eb0fe414e919d00f2494c0dcd0b30eca03d203dc07b0a3206e485985310377510485d41b98266015479185ab219204d6a1790ba80f74efc83a813323a64a9c8598f230b5643242c690ba806740240198fdf026a421c0dc90b30a6a1bdc7b880310266501c83a800920ce01548ee942900f6))) (q (ReplayFast.packedGroup 6 0xc480491ef253e421c8668135217615549a990c90ae24be44cc892f10823cf486841358b5204d207ac06f01ea155478540f580de42ec07a8135a5c642ca07acec327a2419c0189009151a002c852851b013902669b490cc806300c45f58f708063026485d800b214a3b0c04080350a5200c481d805b01ea419ca05969d28aa425c03a90d103d24d1c394808b111e467c912856b0ada43242d88fb281eb00c481d8099217606bc00590a50e5a14a401a9687111e467c8e88611244a4874864856505c24bac86685ad01a3002c85280350e5a48741708529244a159430890c925d649848664031806218943af807901a246ac85940d19d8601e4b4e90670106425c0b3800b214a026485d8529006a0204122805f062247847d993470096023444781f90ea502662a88098815703d47ef409997d63dc401886250ebe002c8528ec326a6381486490b30a3e210486880ab2076034483392792d3a421c03a80991fbd034600590a5006a06bc462968681571d7c42090d117d63dc400590a50062189470290b30a3e4d4c761808300f2425cb4e90670752283c680407b90864342018c84700f63f7c0188beb1ee2425c3af80ab14d63c6c859903b03d2002c852851f1a3a196c5d640ab84a21d7c9a990c90132421c19f80f48133002c852851f006a1d1c44791d12d4616dc833946b219901ee0188beb1ee21d7c00590a51d8601d48f7929f2d3a421c866906700aa42ec9fb93532166432428f805f0e9e5a8c911850680ab4a7c86685a904a100c601880338a7e42ca018cbeb1ee2017c28c800b214a3b0c018807523de4a7cb4e9087219a419c3a7872d0a0e24cc501893521763ecc8cf91d1029658a2018c551016500be15f82b9210e0024833400b8062002c2a68f708017002c01792bf218500be017907500aa42cc03d90bb0132419c01980752d050266017907500aa42cc2d58fdf00ea04ec4be908680f71514018402f80621514018809909ee13d403d888d0f8e1dec190802f0102002c02980ab20ce50241df82af1c06421c8959059261a066c74b93211fbd02ae03d8895131e1d2c01885192711026603d8895131e00c428c800b0e325964868407b80621464040807b20ce53dc2a290bb01324d1a03dc02f00621464005874128120efc15790871e023ecc03d84f50b1e39a485d81e3290501ee005861b288500be01885190016425c0178585210e419c121813500f63ecc1848e0301a2434438e80ab207657ac0bb858f02ae510c71280f882ef3f7c85d85ab0a6642ca09ac74b00621464005888d112a1f1c4c792db269240ec86881670e32034489583c680f7017428c965d02ed00be0188519212e1dbc040800b06b604d47d9802f20ea0b2c3a585851e02419c44a9455037100be01780310a320154859805f28ee419c019807500f23f7c81d81e900f504d60188519001608cc02a813484670d6c3b78081212e41d4165858520ce090ca2a90d10e3a02acb228231a07657ac7ef4135a166425c09a803300f208c209ad0b3026a43341ad80310ede0204166929f1fbe16ac0bbc545217500ce09d908700aa42cc02f8749048a00c428c800b1d861d040bb9097026a43340198fb3005e04e4791808d2192225459a898f2692434438c80d10faa1f4c2ca830310d20d2c3e24033a16600cc118d03b03d21d2401885190016151486590bb219215a489f40338016014c0b3802b0c3607e401994428373263c9a490d082ef0a74a04413b80aa42cc0188177219a0cfc952829b20ce151485d85ab1fbe50f4095813b24de3eca0bbc055216604d601885450e25015629980308067393c90740318016014c30d91f32b6e13fa005c177216604d402a903b0372002c84b8031210e00cc86190090462434477e88d51ee241d40249369122643340ac8712846304d40bb90b30016425c01990c320124a8c30c8f7128521494b38921720cd04d60bb90b30016425c01990c3201214642a681351ee1015602a81b98066430c390871d20ce594c868405582ee42cc00590970066430c80481b920ce484c465889500aa43449518f710a4a59c202ac00b212e00cc86190090372419c90991d1131205dc85980550062421c77e93491ee2148402492fb02b242ea0dcc1772166002c84b8031210e00cc86190091dfa3dc4158932482ef002c84b8031210e00cc86190091d8614cc0bb906728ae50a483a861921a223540d9d64d207505de02a800b212e00cc86190090e424ecc90940558016425c01890870066430c8048ec30e921d2c3a290b320ea433429994571c3e38149b4833f20ce40ec3128f71234e484c02d81e502ca0f540d9400b8062421c01990c3001600de3a481772165002e01890871d86002c83a82a3006e419c02a874104de515c19b8273216601d417e8fdf052603d201bc037108a434201bc031210e002c83a82a30066430c804850b118622bc12a80371ee2012411840378a320a8c29290b3262a4b847028a3b2075002e80482410016419c01b81b91ee201741198011001e013c7d9884521a2142c46188cb0f8e225413e94f7261e0c8409581231fbd08ce120800b20ce00cc861803703723dc402e80311d823b141198fb304aa434439e861909fe14cc2a290b3217616a42d5844d2cb9095601990c30e42095480442338016419c01990c3006e1c84804823321a2) (q (ReplayFast.packedGroup 6 0xcc84b81e7125a2a3203ec0151ee24f8c81d8557006600bc01890752816343484b40558b9e2de2019c033005f00547b88031005e41d2019c519002a3dc40199067008e015485980710eba569405a4055802a3dc40199067008e1cd428c800b214a146c85d92ff1e6202aa019c847212e146400a8f71006241d400590a50496002484380332166146c85d8841274659a486883cf0cca40241d48d028067002c8528041002a3dc4038929925e6210481d900921a2079c0b285ff115900560d7803120ea017400590a5006a3b04762801520ce015401988d111ae467c44a8937011e078c0f581e9201240ec0b39299119a42cc868924d0e521ae491292c70ab61a6c2fd895c80ab0054833800b214a00d401890750a32147c29490b321761d7494c93f724f2015481d4033806241d402e800b214a00d401989271262488444b808f011a078c0f4812b011640ec94c90b3249a18949be4033806642cc03e9299207501f601990b3002a419c018907500ba002c852803507b64f84376827b0ea2489419090cd27324324b2b856b1f6642ec77293f700ab421c7318fde80670054833803120ea017400590a5006a3b0c4b88e3124fa40ec19083d500aa24e444b8033011e023480481e3025601440b388cd21a21ca496385f903320ee41e2807d01170054833803120ea01740408fdf268e020c09985511dae421a03ec0730122047a02ac03120ea49f41ea8e31064225c481d801520ce4934312805521924e64866832d0f921ee40f0908710e60acc69540558d72002c85280351d823b143929631244a179cb274015806241d402e800b214a00d47608ec50e5a01541949009002a223c446919f23a21f1c9108e350c76188412b94010d360b841d083a500fa42ec04593f7216638c493e924d05a20f642f386b90ab625b2045d0d10e620b8400590a51c6a159431d92210f8e00c483a8009210e1cb412084d51d823b147ef808301264324b2b82e50f2e3ecc0ab9505239a42cc3ab8e31249a21ec19585e7122a0832041d075219a0cb49ff407d8016429471a8565006241d4004908700ba00d449486111f66432402592eb0a1a43349fe8fde802b00c483a805d0016429402a83292012105401a80812d0e023c046903b03c604ac0b39299216601f485d934723c20054a0187530c4a24d4926407d801642942a882e300f7232c49788c91c69015601890750016429401a851f21664a6481d884103d20f6c20f90d08063002c8528031055a0a8415382ab1ee2419c8439097006a015428f8529216642ec94c93f720763f7c0f4889906d2223a02ac0552012002c85280310542419c39682ad1ee200d41559097054e421c122807b2166017c5018fb30106223c8cf91d11c6a5924310807d0aca432417090bb25d65a5a041c00b214a00d43a39687046101f600590a500620a84833872d054e421c1568f7100f642cc02f8a031f6600d4b24862121920b842c992eb241602aa03dc00b214a00c41568f71006a0aac84b82a7210e0a84833807b111e22448cf91d111de38d4b2486210aca432417092eb21aa433425c807d0a76458a03ec031054e421c1509067055a3dc485d813501a20c9c1b3407b80aa402400590a500620ab47b880350556425c15390870542419c12287472d0e3f7c81d93f72bd642ec5088fb280ab002c8528031055a3dc401a82ab212e0a9c84382a120ce07ac11f88cb112a22647ef803321664fdc85d81350a520c32019c51f2ce100c63af800b214a00c480480f51ee2020c8338033210e47bc7ef8059108e425c19485190a3e1e148598731295601f486895a5174d00ce041906700aa00cc07a8f7100164294018900902663f7c9fb90b30a3e017c194809d00f6425a041c05501ea3dc47618083210e04e40998fb31fbe013403a93c48107015407a8f7123de3b947ef812d1f650156019813101ea3dc400590a50062402401f875f00aa47bc7ef80590112223c8e88847212e08fc833855124f1015609880f51ee2002c8528031201200fc84380551fbe020c49888971131020e84380330ebe020c864855126a5020e07a8f7100aa3f7c02c81310062402400590a51d861c9442090d11e7a332c73285710a3e419c7d990b3009a01f49e24055806604c407a8f71001642940189009007e1d7c77193f707aa42cc28f805f0116224c8d98131108e425c21090d4806742ec041929f219a01542d48032810742ec07a81351ee2020c00590a50a5204c40b092771661020e01890090016429407a8f71217614a409a8083212e0c348338131007e47bc7728fdf1f66016405d856d0116223c44e80d2826b42ec7b8813f268e47bc843408381ea3dc4041903b00b6002c8528529026200c4804803f0116223c8cf8ccb00f504c607a8f71006240240f581e5212e020c81d40f5801642940189009007e1d7c76193d1250e419c07a8fb3026a3f7c05d813b217615b40988177210e4da4866819b01aa0bc48648a690a8604da0cdc56d0e5a228444f8999125658f471c90c90a3229a20bbcfdf1f6642ec098800b214a15b405d872d05d20f4209dc00b214a15549a990c90ae20bc40bb813b210d05de2aa800b214a4e8c97e84370e62425c86883a70bfe48aa09dc2f1001642942b8803f04e22284465884104b2434209ac0f51f66002c8528ec327a2419c396806f0ebe) (ReplayFast.packedGroup 6 0x17cad6808d0b6616bc2f3813928210196046805b80b606048d54041802a1de4861402d80023dc400590a5006a0054861871f260642ec017802d007f14e4859402d80023dc402e801521861d2c00590a5006a3b04762807d130e263cb2d8a490f8e488444a903b212e4c34ad6808d03fa59fc7ef4001805e01a400090c9005a421c01f90750012419c0238243002a430c3a5800b214a396c0328e591f6642cc7ef8147017e1e8c189807125360fdc2cd8a3480030054861803f20ea1d2c0169087005e002c852871f0eea59144c489871fbe467c03596571f664fa40a380bf216614f485d939500024b4c19d403f805e0054861803f0e92020a01fc03f005e002c852801521861c7c9f58565011642ec2b58e5b21923ecc2a090b30b563f7c9d3929b0626419a01fc02f0016429401d80411f66419c14f9427219200fc2b58068807f002c852801521861c7c01d8fb30082419c14f942721921dd44c4802f0f361e1c2a08553219a42cc85d929f2d0500b600590a5002a430c38f80912192022c85d856b01321dd486c8e5b130e00b401f80411f661f1c804906702a60c2415893b91d460efc81d909725b608049d8907481330054861874b0e8a026483a4091805e01a44789067012243349b49075002a430c3a5800b214a00bc05390d1013a40242a090b30b5618ac7ef814d0686382c3e286cf2419029e3c4800b214a010439b800b214a0054861871f27d6396c2b28fb3061e1eb2048c00b214a23c4833801521861d1404590bb1cb63ecc9d392008117154c01740838a8242ca034c553217500be04180692166022c00590a5005e3dc401a801521861c7c4c4898f233e2254476856501223ecc05390bb272a5a248648fdf28da43343a280ab210e4c0c8d490748157002c852801521861c7c03196610a1a50dc833804b26a24022053c0911f660054861800b214a00bc7b880351312467c4768565014e421c0ab85de814f263c44a89870f8e01a4859800b214a00bc7b88035002a430c3a38fdf28da0f4c866876b2cf641d2048c0152186002c852802f1ee200d44c4919f11da15944c7889500d242cc6da930f21763f7c1e9876b20ea0174b17808c80d3002c852802f1ee200d400a90c300be3c344c4898f233e2254476808d0aca04ac30b80688117425c0178f710016429400a90c30106263c44a966720763b147608a492c9a42ca041c00b214a0054861871f25021ddc8598067802a430c3a5803880c7017402d9075262a40ea01bc015006e430a017c02f20ea01bc03392f32012018c843808321660054861800b214a3c344c4919f1996434442290971a264352033c063210e0054861808321661d2401790750016429414f82a920ce425c0338f0d276e47e2033c29f20ce40ec033801521861d2400590a52742010438f8ec11d8a3c344c48987233e47449108e350c76511431085070aca156c2f38fb305c21ae494d968309e1018e00a90c3005e41d404190b300c6419c152874900de4bcc804808b276e425a045c02f20ea0a9404190b3040a21f49d180b280c7590c02389a900c5020e017803880f70e5caa1406382b202ca017c02f20ce002c8528015218601ec86488f1210e018c2d38fde80c701ec86480152186002c852871f005e419c478908700c642cc03290bb0e96053c2ef85650b263ecc01d93ea80cb0054861874b0016429438f8e5d130e396c1298fb280c700bc833807b219223c4843806300ca3f7a031c00b214a0054861871f1cb2018c85d89bb014d0196017906700f643244789087002a430c00590a50e3e51b486689bb00ca0b0203dc02f20ce011c00a90c30e96002c852871f0eea26244c3919f0f8e595c7d9807b2166020c15882b5210e425c98692db1fbe4b9c81d4083802a430c00590a521b61d540a981472176421c72c8fde80f7002c852801521861d2c38f87751312467cb2b8fb3130e1f1c01790671c624fa41298fdf210e04141588153166100be00a90c3005e262403d402f805e42cc0388009210e002c8528041002a430c761919f23a223b4485856505c201f44c387c7011643244c98515010642ec6da8fb30086054c07b80f90186553c10c9422810709e459f83d31fbe018c041408b802a430c00590a50e3e01048e882571216467c31d88ed0012421c3a58241010213549ca91310ae20fbc85d85e9071e08340ac88a7028a2dc203ec015218601ee0058511214900ce38687ac805f002c8528015218659440049087005e0564097402fa49a189400a90c30012421c00590a5005e0aec84b874b246e00ca034c5df217500ce00a90c324fa4b6c1ea903b006307ec632402f8012421c00590a50082005486180811d823b1401790bb02b22cc4018924d006623447188321070601ec08740338d72010438f919f23a223b431d890b0ab61a6c2f384ef280a19f2018c041126a24e48e888d912164d9c718402f8012421c00590a500820054861956116620534b414015806241d400a8f71005e01f48338009210e022c8048045006607fc4cf8fdf00d24bc49d181ba80d300c483a807d20ce002484380151ee2022c8048045006607fc4cf8fdf0aaa150c0344033806241d484b80151ee2022c8048045006600bc2ab84111a1a40ea045c07d20ce00cc0058b61214901f642380151ee24f8c81d807d2012059400590a5007e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199c1d58ac1077a2b1c1dc86670d46288a1ded4d306590eae2e186a125de2bbc2e186a107720eaa1dbc32d06ce135426d84d726da11f40b993a9076d0ee642586e50d921abc196836709aa136c26b8669071e4db423e817329460ede301894f12b20e54317820b102228f21c7ca0d13ea082c1c743ab865a19542e685c513c62b2c48b8a2a874b19a450043698f5e20241b4439589b6136442586bb12210e3e0d4831286d3136c26b84d90d7216e4ac1862e84ff136c26b827e86cf197456c436589461094a94434d8d360d2e2ba88630c050b0636082c0868b094470e8852868754e42d68cf88683157c032432d865a2ada189c4db09ae0c4a19fd54d2aa10cee2e689ec865b19a41968a30866f1af40db8e7723ea18c2196ca05064e195456f831f14990ca649d83288283121c89480dd098603b40a0427f84fe5142195c4b5132229dc75b917c8653135426b80870a5d0c9e35186c90cba19a48c3954f2b2652dc0cc95111c6e090a192d3dd0c050c7e35e82b123ea2d4218ac4b3027d0c4e13f895b0c610c465288133146d07f623f84a72c6a13340fe865323110c36245813e86071e5486742efa81e15d2172cad903222a52171d4f10456124c55d42c189ae13642dd810313d90af655589d72aa6287a15dc4d52d021f7c1558173295a28c215bc4af027d0ac626d84d7035218c2155c6070ce21822151c4850ff647fa14ec1050206327a14dc6b3123224844a389570b7e19cc36b419389560a041a8819308d610547f14295a27226e4263429387220f32120c2410ce6252a13fc4d909b6243a13ec4ab2abd09ee3cf806484e7422c848851d211909c63508845107e215c22e946e84df01dc8db42598d42216a064c131271e032212bc179026109561b58a5884a71b2407a823884a31634879424b89460dc46789563050211ac40495d306a1091635a86b719b1090e10791530d25090624f85cf2dcd08fe34c8ac48467122c91a42318f2a544210cc4751f5d06ee254847f0d5206ea106c43d05ee065a100c15305b603220ffd4cb2aa6264ca8841e182320d4a0ebcc43171e05d463341d1875a1fa412b41cf853e418a00ec7370f16019200ac01d0029002600e8008837700744f941b9803a27f20d9c01d13fd06be00e95ea833b0074415419b803a4ed20c0c01d105105de00e819c82cb0074a324145803a2e7a0a0c01d138d005e00e8016827f0074b59413b803a0c5209bc01d15ed04d600e96fc82670074b794131803a3ff206dc01d01b504be00e91ac825b007451a4123803a3c0a08fc01d1e29043e00e8f0481eb00740e740f3803a3bca06cc01d1dd1034e00e85b481a300743f840b3803a3a42055c01d1ce9029e00e8d3c813b00744c54099803a25ba048c01d03a1023e00e889a8117007406c4083803a1f9a03ec01d063d019e00e871680cb0074320402b803a00aa031c30304e5016e10d821d08ba010633f8238804f1ee4778402388e63eba00eca61003a008c01380f28073120c4e9401d803a28bc0a08039150e0dcc53040398282584c2458039149612343568ab500460d6c9039139123250ec7158a788073286c258834115da1ee4543403788e62632017c4690d1621c2016c4e30d25005623f8ee880171aa442d4009823a046c01581cf0fd5000600a90c300164294000851d21661464033871f120e0054861800b214a00042958f710a4e42ec28e90b30012419cb3c9087008e2cfc0388519005a18f481d81d720ea1dacb21829f07a644dc53580b5146640b49dc402d802a430c00590a5000214ac7b8851d216614649af4009805a425c00085190016429400a90c30a3a42cc033852b1ee200240fd82012076402490988c30f8e4f8401c4009805a425c00085190016429400a90c30a4e42ec28e90b300ce14ac7b8807126563ecc0049087254e056483a92e52012484c46187c727c206ca004c0152186002c85280010a563dc429390bb0a3a42cc59f90cd0a321c7c004402d802a430c00590a5000214ac7b88527217614748598b3f219a01c428c871f040a4cfc99590871f66526c8338009a7ce002417488c720ea23bc3b58a1907a63f7a000c01521864dfc00a800b000200bc0208559217642947b8803521865a247ef8077005a017483a876b00b500b600a802f0016000402085591ee200b484b90a52186599c81d863d006a42ecb448fdf011e59740f181eb1f66500c8eb402d802a00bc00580010082156485d802d210e42947b88035218600dc03180651312263c8cf889511da59946da808d0aca43247d980ab268d019600a800b005a421c01b90a5269a430a020c00b214a0054861871f008242cc3a4918b00023dc402090b300be002c852803500ca023400a90c3005e59b44764065802a430c02090b30e92002ca2490a4808314e4017403fa95e57fa016c02d20ea00047b8800b214a00d4020898f112a1d1c7ef8075005e005401f90bb0ab204fc3b58064807f00b483a80011ee2002c85280350082263c44a87471fbe01d400a90c31312467c476856523a20914761803f2cae5a8c7d99067017e052c92b804d024612c473a925b01ee0d14243847102da05a4034d69f047100fe86485c3005a41d40008f710016429401a8041131e22543a38fdf002a430c4c4919f11da598c4c39221005e3b0476281f5219a1d1401f869b006a) (q (ReplayFast.packedGroup 6 0x66e1f78007067628c424583f7156e066c17289d30b9e27b2172c875083e17e436e897f12460b9424a915d1409107e43a86dd02e625d44a88ad909aa136c34b86028783014c9b094eb219d066e24a887502e61ad426a84d9083e0f0434c86d512ea24fc0cd43c194020f0436e8ac912fe06444918ad3151d107e43a81730d6a171c1e08ac90b96193455e43f7aa9e28c21f7c2290cb62b7a1eec4a11cc10f0626a84db078106462f586a70c9a201ca7481911d264b3c31143d99d9a433a1b4c6cd28ba129c8c3954f069b06bc11c42f181ae0242160c48f07e9001e518822915de2b7c7049511091652e435680071d9a461a0cdcae50ae9001e3f687370dea135400386ef09ae207c006819b07da444c86f8813144a26bc87a88d907ba4c4215dc4a7234109fe4048a56845328c419d8229058209fc178954f05761ac426a84db02e6061c1f783d915910bc611482c104fe0aec35884d509b2175434c8369230d0aee4ee85c72a9e05cc0c389e115ca0d3213fc2292a1e09fa0e3c1bf038e04c213fc22905820bc48c3954f2b26035c0bc83ef05760fdc52295c307ca0fa40798adb26d62a744258aad102221d413f43f7aa9e461c0b980cb09aa136c26b8603129e25544ac89431e120fdc4b58a4287ef553c0bc91870196564c26a95c307d20fdc408896b15350fde26a896b15a90aeeaa7817902e6564c15d84d509b6135c56b8a470c06570c1f4894f15d62a7c4ac86bb102218ba1f7c2bb07ee2b5c34d8acc85e30b041f783f70d7a0bc4a65820b09aa29d4aa783ab02e63abc19243f78d2e1a6456442f185820bc449e894f07ed0fe62e386d687ef135426d84d9230e553c06581730c062b24118857a85e31af410584db09b224441fb84d509ae3abc75a8e33288614cc75090f305e23af21fbc4d509ae03847578eb50a6613ea1f7c6bd04160aec26a84db09b22b5c566954f07561a6c0b98603129e3abc48842c1aaa60b021b3c22108ba0f9411a95a703820d9c07943e5822a0f921f4d58905620f96088802a87b3180c2e7961087af455c4b943d186c6124c8b4943a879b12c40558234878f0d8c01b42c184520aec16086b11c121f7c3328ad909b6135434b860112a225d44f685cf0dad0c9626a84db09b21a5c19243c18d2e180c4a89226845308a4502431f856212b43538235227a0724344813101920e92158c1152afd09fe35884db09ae3c2413f888708aa5552114ca3104520ac456c81a9149a067c18f845d29710c7e11a848b2a9e029c03b831e877f125456983bd92420ee64ab83b78b9e1b7218fc4d509ae186c84d42e3a736129c23e820f2a224e7486e8301070611c40b480aa84530cec35882b109b6135c318895b045228c41718a4d094e46bc9cd841506b63824a8890dd2a7e553c8c387df0f2a05cc06595731522542453a42e385620cec1718a3086270f5c1f442e385c655cc55642e389ae136c358863112c622d4aa7817303de107417242bd8d4a06e20ddc6cf037508a626b84db0d6218c44b188b51182082c18f822b08ae0c4c34a8699045228a417b8a1e845308a415e8aad1592245c08189e0857b08a415e82f705c50af608182bd26da05cc0f784151c590e9604792dc86cf1a2406442b185760e94516836705610eae24586ad24ea282c02987190a021ce4867436789161ab42fc91871d9a134c93a42b1856218942fc8366872b03d430f43678576135426b909b1ece150433642b185760e9451682b106ce1a6c56682bb2aa60b021b3c5f90c4a0d9c35d884b09aa136c1ca8313129e0eaa1d2c2b1074a17e431283668757079430143a58d2e1aec42585f90c4a1bd426a84db0dde1bac26b83950626253c301860102ea079c0f287e3134626241d583a50a321dc4299854d0a963e4a1d5c2bb0cda1bbc37585190ee2135426b83ab21ea211c88743ab8a8214fc7c643a5857619b21c7c42b05250d9e15d84d509ae3ac41b38eaa8083129c020936c86d3032c2ba893f26510cb643a84be83ef3d5c0fb42b185620cb451843678a6619b219dc2bb15cd0cb657795c314990ac615d84db09b2082c18f86bd03520ac44b18887118208ac22b89650d2e1a6c5168aaf159a245c160c0ad13cd0aee196865505760b045718a2b06235bb4254832885830aec19d832d06ce199c26b84d905822b1c51b83110d46522c9b6847d019605cc1a68ad513a627c40818e6b0fa22a9c0d493a914110d3626a84db09b20d32160c33b05820cb2194c83f2a290b068fe83692dd90aee1d286bb10960aec160832907560894334838e8757199c511832d09b228341d5896920f2257c07f89c911122872194c2c10d3e0aec1d286bb06760cb41b3866709aa136c099936d122e05cc1dc8a3f13960edc30189f7065225521dcc32d05821a7c9b6817305760e941b384d509b6082c1ca894f0c050b0615d82c087570cb426d84d7141a29f4b1a42c1874a0cec19696810fbe38343ca86bb06ce135426d84d709b218044a7895512b20e544a18631041615cc0cf963514850aee1b3869b074a1aec19d832d09ae136415d894f128e16ec07f896914622934568891705810aee1b382bb06590e9632a8ade867728c419696810fbe170c1d586950dca1b241b3869b0cde195433384d526da05cc155894f12b20cec5658a4305620e9219dd55306762b0a1d5c5c30caa) (ReplayFast.packedGroup 6 0x315a30cc4732bb903b606e80ec8bd31a5c2f44617872e57ca309c6991be5184634b86991bd50f5e35b83d70db518265698caa8c0f57f485e45fb883a0fd22f7c0b125f601ac11b41cb8d9a12c489e8239039602aa2f5c6970d32333a2f4c6991bd910ee21d87e50ff6283ca5d830b29bd17262e38b7689a3127408684d08b77127c26842e585ca391a2d7c6b711163c822d4cc770a2716bc33481690b5e1ab48ca91552a761e8ca5d8e3f088e11fc27085130517111caa781790d5a465400a828b0649144e5be85a902d216bc72484a5015a3374a5d835b0d5a465406585130b7516d62388033877651f486786ff006516be107954f02d24e1417b95ff02d61ab4a9d91950b6a52bc2c486930d5e11fca5185a92a9e05cc2d745bb906e36322dac1690d5a4654a9d830f0172111469345b39c6e338a2d8c01b001e0662288c6ad0a2116be66e8bed1b4e58cc6e245138a2637ea2d6d56d0f46433a2d4c16913be05a4171d5930d5a4db417b938505c657fc0b3936a8aa70a0421995da82d305a45be85a91bae154c66e94b7136a369c6b0823d0cd22fb22cbc79f0131154e2d48b7d136a154c63b85a902d244ac72a8597096a4e5c3e28385210916a66eb816916fa31dc6f79573064e54446fa8cdd0f2a1a6c2498e99117224fc5728e8e8b4f05d43e0459b891252e22ccc28d22f1165e2588e548aef550404e456f8d32139c36b96d70aed15a604e95f88aa31a5c34c8de88a8f03e42978fb482d305a46fd40ed81da00aa0b4c5510a8605a463b45438ade375a0b4cb7d0aa237f46eb84950a8e154c6b0943b1242255c11f8def0ad2246489c81690986150a2aac24d049e001a2a3c5690aa205a45be8555070e375c6fe8547030a37bc11f897f124633746eb8da708e6349c25f95d9082e37120c2c6ad030a1fec220950727f6282a2b4cb7d0ad215462a88c768b2b03f452b95b70b191646aa080fd0b1a295a2a8cb7d0b9e1ab45be85510a2316142884551ab8633742a88d8d15ca20da288c4b30916083c9c285111c1254443f687f7132602cc707928d07760e761ce94af141514462458e092b6e03643f685108b0b55040b291c10a2302cc40e95f882d337ec5be85cf16fa05a46eb85110ade154c6b08e7f1bf914466eb8b7d02d2164428886a924362fb46b08cdd047a369a288c5110b0916462888585132212d436792591d6e03f452b95b71da2163640b80b28b0b2df40b480f90a5e144cae0451182d2553c8c395930a22122c5be85532a9a03642e7907f103a4a741c24511a95e122c9c294b9033113d69ac80f4850705d40f742678fae05bc2fb41699bf62df428885511a4e0d6c0b48dd717da31dc6fe84950ade0b545be83870b9e37bc34c823f289a25fc3d7892322ba369c3fd826704b6459c21f882d29be27620b4cc7716fa14442a884b305aa0d6c10783870b9e57cc1418def2b863374aa791872b26124c35b816913b21ebc2a181032ce50a0e5be85110aa212cc16a820f2be6173c1c386ad1a4e0d6c2448bdd2a9e461cac9816901ba2764015817705064d5c00085e1069e41c47b584f500ee021c819897b215115ee21593d68a23144463b45618f4e1e8403245119bf62df42e785610a2115a62b48dd68aeb0e5caff45698ade15a22abc42704b60e442ab8e7c8ae710d43fd8e728adf21d46fe45699b1a09046fe45619c7e31da2abc8cf24d64ae416b817d0055154e2a98d608aab12c416a84870a9a01a41e680ab01e64c8c89e4069837a05e4034455386c6375a2a8cd8d06c2375a2a7c1c315062084b4a454d890e56f229ec36d24a1001e29e8006860f17847e242fd85fa0c1c238452f98da033c61442278626089c40488bd2272276c47289190f5e14ba189c4930836069c11388bd117644e4472890112320c4a29ac5c9020614d22a5cedb117a2224a1c4549892a123c6e34547892a124c66f45439d3233720a0c6a30281001e00386f88a7f001c4c1453d800e220a29dc4930922326a29cc41b1b8914de99981d88a6b3c9c67c4533a89e47cc9684531883a3412297d219066508661b182188a333c7c8ac81dc8a2b465c492925f01be03d41e645138baa37ba288d12b26a909062e782408a1b106c769450b8952548a283c1a70fc114061c8876889ef043450940bf895a094c05f933689eb553c0d7918689e312a48d044ef894a4682268c7b90b8e134226dc4a3152513661ae802689af1ad42e384d58ab6481c08687b92375131e36484a708fe1c248c444c3aa9e05e48c39593079a037c079444d892a11d4726835d225d10e64028e6f084b1d848ef8a0e8847171c210c7b92899107e249835d222e481a203c1251fc10e1e16a838706d63a021fbc69929f90fbe39e84f887c30dd4a5d4399873246d21ecc823103201921e0c99323bd0d363d3885a814b129c366834d28b9026e052934b013600aa11ec41d080d0246366809104790d9e40496368367122c00680d90f1205120c0c18103665b94259952e8677122c1e08c1307b2282a192c0df01de00aa178c131230d08a6aa480e90d560f840bc836680b7016cac3818302f20f920e2c7b92335016e0e295812b0e016c232845d022a130c789813083371b341f2823705e2569a003c22915be0fbc003833b1462066c1b48a4d05ee082c35a884b140a2b649c2832502ea2a52172d6d70da9))) (q (ReplayFast.packedGroup 6 0x16b22a9c4ab0aa5094e256825289d7126c275470b89261c2a2d4c1390b510e6640d83988a1711e4285425585aa09521d8c4ab076104de25581368e9b12d456746f989262c4229fc4352d7d13ae0d68f4a89d31af4b6a4421892212542498ca0876b124424a8b5480c3018432c8f2a850b173c57e422b90ea37ca0f9c5c71ba50186030822b10ea07cc6c881f30f0e20c41ab845d091a52e46418bc909d6327a115cd7d03e701843c3822b10ea10846728bf31be607cc3fc828483e71a6435b84911bf231f43568e092a221f8439486d724361f7c3ca81a512ea25dc4bf8dab11ea24fc4a88881124610742398175116e12ec15583b503e60d747144421884214fc27446cb8d6e5ae229fc35708ba52e441884910c2213ae3f081a718ad13a640f86cb0e422f9a210cba106ae1174a5c85eb06ae1174a5c88311976335c7f688f5180a38249c287df0b4e32aa1ecc41922bd08ae6e983d90456135c6ee422b87b212743c3822b10620d5c22e94b91b0a10842838dac8843207c365872087b31e1c663422b973a2f6c11584d717c108ae3658b9d103e1c82084c74d109624fc105855b02121ec448787cd102a001c4d594e10f3214fa030c4e908420f6427586f900c21a646c34191883a11cc8cd40619792124c35b86db12fe248c5698d6b09261adc36d8973227208ac0d08feb00c225d435681912a0e1e546c8944d0dd6361c3a6884b127e082c2ad810929c21ec45428d89121e1f3400346f9884230ea309c699186913ae2108787193d13a66be842187b21e1c210861315d21a6466944218faa0f643c386f908423392003c4eb09d2001a211c69908450f661ec87e710620d5c22e94b917ce36f46f581a70d2e3d1a1ecc7d70fce124c35b86990db625cc4bf913912460f6455f8ad30fd220c46b3938518610f663f487d70fce124c35b86990db625cc89c822b033e25fc49189470d96207c418800d17821ebc30c855b177e16e490d850307b11fa63f386990df21f5a3f3c78719a61e1c64f87d70f0e1f9c34c86b329fa25fc491879d19251f9e3eb87870d661a6436d897f124612445d08ad306ae11946438cab087e1fec71e47e385ae0b642b147d78f0e1f546bb8c970d6e2f0c34c86db12e644e490488311add1f563c38dd30d661a6436d89732272481c66347d18d321a5c5f247cf88ea49123e4c35d17751f1e43a8c7c8f0f00fc3c3479d89221f1a3c3d6cd0f0e1e746c38c710f7251343278cf48f8f0d74a1d479dad9a1e1c61d8699084631f23cdcc310c3230ba3cbc0cf06be4dc23c3c03f18c11df623a88768ef7486ca57819884871acc3a9888912f21b5201fd18709161ab40cd921b297204e401f418d8906063410d419b8d9a544435691872b2638dc121819a8ef335f41af8d4c8eef171c5b5477598160d8c69a4773823e282a13bc27700a2013450546238086188a3b8c03f230d1dbe29594668e9700143a594188ed72d540868b288ecb126c3b247558f722d22284c5090efa1d523b2c49f16911d5e17b8b728eab208c3b647538d6653123a8c19f0fc11d3e1d489a682770db4919828d02750b2e14782ca8e971e54796472d8e5e5612324c67f255d0f663408648859720cc207407b839a01ea106c75d059504e632c89b502721b4c32d847b0e5a083405c961f0bca499c32783d910822154185961b0e950f6610695410e9e283c3fd87a107b221223a7c659136a04e4369865b0e5a587c2f292670c9e1d2e0cb874a841b196c32c81390e5a499c32789b5087a0834b0f86d30bca1d2e05b96191ea630345d847498206041465047478482362203ac1e91e9101ae03a806b05950b1612e82c48e4b1c9464f47458dfe1c1c3c2474384264632396c1390e5a1d061178e088e5b53e409c47298d6e2a5c790472798ae482466b41d5851a075496f472584823392391c5d51b0d091612286db12e644e47908cd68c0f124c303471f82ea1b5c1d788fd12fd181e1b0871e8273181c09c8b6f136a21d45ba8b810d965b34ab3881f164e2d4c34887218ab604344ce4139936a166c09c46ed8ff6382463041398272318409c8e092a221f7c3ca8d850b9e37546e986b30dae25d449f8951116e17a632c8dcc8273181c43a86ed02721fec142ce0918f904e630388750dda36ac6f98df90bd2173c63e84730d663824a88865b0fbe1e545f9841d02ea1b5c4ba897712fe23d449f888112460a1474781f308a204e425d46ed8da617842e796cd2ace1bb238fcecf1e411bbe37790c48e3b1b4c74e471b9afa3c846634719914a25e426247178206041464b46e78cb21b9a389c6d30bc21a4485e470b892a123c65e47098baa31ba37cc10d1fd51bde1b08e528c0f196430346f58d2e3172378c69718e91bbe28e90b48ddb049433646eb8d6a5892374d4290631181e4da86068dcf1b4cb0f93768d4f1a9c35cc6b90a3a5b0235cd0ab0a563da2353d09b213e14947b345f3842617ca1a6c4890fee0d32303c6d32c3e181a352d6c3009209ca104c20916251a462e38b748cfb0b54385466f8d6e3f9a336c29d1fb1194e3c780c70ac519464c8819f2a2e07ba1efc49512e625fc1ef89230659190624a915c8c773e5c7878f8b221918e624a849f2bad18ae20d841d1b2d18a616a836b0c41188e0228a0a81bb066401580dd141517c62f887dc8c43121c927461f882e) (q (ReplayFast.packedGroup 6 0x290409c86d30bc20da407c84d684c31f7c23b83d883970bac1d7414388320a0a048c109012201840e59593172d024604880610212145c3d7938701fe1acc40283f68123171c13086cb02121a640488143103211d45c08363251e372a0a1c699273e03fc40c8b8106c6033c38c81428123098436586990d6a1b6c4bf8923085a024423a8219065a106c5b24091885a098434c86b50db625fc4918641289a1ebc3658139021201846158c57224a0d6c6798eef1a8210fc3fd8091255a046c3b9470388ea11cc59d42618d961a44084826106d2377408486cb04c21c0c39380cf047e21ee4ba893f1dd91fce0e98aa48e4f0da45b7470386d204e46a642618d9604e436980f904c21c0c06795c08e071b2c09c8c230d9611fc03088fb02723022130c6cb1629024625883552b1e11ac1308090885b562c084424b885a092a365c1090d9a290403045dd92fe123c20d8e8c82bf1b2c3e0410982be04245d0415f90fa04245f9815f0212018443a8bdf08fe0d2647d8bb082bf1adc08486990e4e057c09c87990db625fc491834917c22c0438a8bbc86931adc36d81390bba01820afc10917e604241a4872700c2057c2eec973227233e407f897f124612845dd8bdf287611d41ad83df176247545ec415f82120d244b980610da60b541b78b9701ce1c0c0af86590bb91c9e08487270f320424393871c8be717ccaff472780c212941ba91a5172d0d2635b869928a61b6a0afd1391372575453f834902be19640e7410980c2559c084872711220424030839d88fe23ec643410980c2559c393810902721b4c1ce85d50fe621a4067877b10ef03e4ae0477b89161ab48c395932a9e52e43bd48699aca21d46a647f3873a52242ea86b70d32216c36b439d8e4e04241ce87eb96de1f9643a8b808f9b1fcc43a8b0e873b042409c806108fe23ec2529489160a083ca888e09270a264c3fb87ed1c1e51f41ce477185ee1f943b8472782121a44084871c8aeb0a0416443d5892a13720d2c4ab249504260309567021221a40d288910d6e21ea0d2c10910ee21a44b9913911221adc90480af2a2238243f687f7091652e4356921b041e018425594cb132615d470741098fd606941ea810910ee01842e3897f124625d449f8973227202bc20d957d0e4e11d464947278c9e121c073836f22e61e5435986990e4e1f34a7047f1883602ba381c2d50e050f561ea87ea8ea703fc3a943d5834a25fc491810910ee018441386ad299620c4649847519ca19041968cab082a1fec1c883b11df506960848882822f044c08b802a82131adc1fb81090d6e21dc4b991390fe1042635b83f70212124c030897312fe44e4491912715a6067c41396950af6341a0d0c4ab041e121c16a80e715e1042635b83f710ee532c43488310c4a07cc3278ddd12ea25cc4dc913907aa1adc34c94f119f254e467b81a503422acc6ea81091a9921de434888d10ed2246663887519c92236030956711171f1c630487b8d320fe243bc86900c221ec60286b718c20fdc24986b712e625fc89c8923224e2b4c0cf887710b6209c9eb8415085629cc23a8c1e90f721ec602488390d2331a43dc86900c221ec43ed56700c121ee35b83f70d6e25cc89c920910f6124c11680ff205a315a43dc6b712e644e49048db112e63b9c631487789262b4c62547fd88fa1ff492f813090e31adcb014869a9420182432c6d90d6e216a431d3431b49216e4b991392412315a426c9732272482462c47538f5e1d4a3e6c65909ce3332365c8f909ab250c723406180c21c4426a80611b222f2417b8d890d6a11fc61d8369270a327c6b594a32c0635ca29ac35b0a69135626a86970d32018417b8dea89ab1f3436584d51be51b2e030871109aa01843658c7d06d23392365c5c70d95210e35b8a7a8eef173c39444d589aa1ad40308be708fe528c6de877719a61f9e1b48c6e8eef0bdc6f596031b464e1463744d78fce3eaa26ac6590eee018435a885d0da61f142ee85c70dae25cc89c84d5094e1b3411c90b90c7e217c00044d58b8e1ad426b84d51741135e2e386d30bba0bdc23f86b510ba135c1d594a32172427439384e71341135e26b8c0490671ee485c482988f60deca52477790521ddc03087111be520a63bb8d870d6a018424f87b910ca2704444882b0ce62ba4416945d01fe20a42df482d85ee17aa415c7b92d6920a6795864d0c21207e17b8cf4903304e46b24815a4e2086a409c0cf17e9201e3dc8ce4900b25cc4a387528fe3482405747d78d3208943eb8bc88fd30df4ad046238c4602c23f3d1c716291f562ee90bc84d7022c2b0831b06320b64379826b00c909161228d8a8eef171c3e680610eee1f5423f87e929461a6435a86db12e626e489c87e68fd31a6435986db12e644e43f4477780c21f3423f83690eee04e43f847f3a9622c5a3f8c0f90d321b4c2f08fc50fe21ad436d8b2d18751fc65c080cf1ac91dde25387768fd31fa46c847d58faa25cc3f5c6b307ed1fa69038ce48fcf1f5c9038e4d19c91f5e64f960f1ae51f564dc91391792481c7268ba28f9b1c4403047778eee42f23ccc5d515fd1dde267815128b91dae2e787768e931d243b546eb90ea1baa2abc4870aad0b8e4ef82e2865b125419640638e76018a3bcc7790eeb04ac3ba47538b8e1d4a3c3c5cf2aed1a462e78690878b0f1495d45ad809a) (ReplayFast.packedGroup 6 0x2b4c6a1411f992a1e7465040978d3237f435886d912e644e45a8811f012e2e020bec391084e096c1e494211c79025e04b8c8901ce121c982821b056205f4379411f9bfa1a6435886d912e644e45a8811f03422e0216bc629015609520d0c1a10232339208fcdfd0d321ac436c897f1246532c5ae83b515a5025e0738379084e096c8b388cf05ae047c04b828729e910b60318c7c87630e4425682112be60b5c2408f370e4d018e12284b70d3200fc29c812b0baa05a437588110aae02bc01f8245085a14e42ab8063090612dc09581690d3217543758809043213a41c884230d5a10ac3fd95071df620641d88c8a80c71a642ea84b7025605a43758811015e120c10784b7025605a434c85d509d20e44356842b0ae61feca8392b9111a0f2c25680628aaf091429c803f096e04ac0b486990baa1bac4088809043210b42ab8c2118120ec42118c1c8aaf091425b8539025600fc0b486990baa1bac4088c570f9a10b229cc2450d3214e4b5688110aae10b42bd80af085a09142ab85390af6120c107869916d225fc49196ad101204dc1c886cb0f3a11d419684150d5a225425583b1135a034477d4895993e224e3fd88192a0d1b2e2168391048a155c29c857b0d325ab440484230d5a224c69a457b8d325ab44088c570d322da44bf89232d5a2024615879d18760ec460c45398aae091401f86cb0af6358423a853906591b2e122803f18ee15ec2168245007e0e443658d8d0d325ab440486ad11270ec43fd842b1df51b2e3ce8d608aaf091401f85570d961a64b56881118ad155e2168699007e1b2c09b87cd111a532c2ab8b36911b15cc64347cd8ae63062365cb7d299631da2bdc6991242255c5b4442d848a1a6421685d5047e08644bf89230c823504122842d047e25fc49186410d32175401f84b7025605a437588111b2a08fc4bf89230c821a642ea944d0f5e15ec8c18d068af708fc4bf89230c82108c6b5442d848a00fc216857b16b61a64b5688110d961f3423a8d408f9b1a645b4897f12461254a6d87af2d5a202435a83f5240610541ad8d410f3a341c6ca827d1ad51b2ea658c4a8af7369c216c6b50c820dde490895707ed09161228ddd007e1b2c12281690d3210b43e6848516de08fc4b989b919da1fec1bb90cf0af636c440cce7d08561e348a28f068f9b10b4365824518c2353401f816916de08fc067897512a224fc34c8d9b09163a3c3ca90cf23f61f7cb058dd48de71bcc73e442d807e1b2c122816916de08fc4b989b919da36c4122803f1bb20ddc3e6842d1afa34643f3c629001209521c7d2712b8e06621bbc24518c10c1e3fd838e848b1b2c01f830718fa144c1bb8b81048a129c3b842458d321ac42ea86d712ea254423e938505ee38246d587df1a5623ecb05824486ef31f4a8c83770d321f9a1bbcd2b094e0ddc40c47739c4a3362183c6cb0da60c1c3b985d51d39220e0ba96148ee71a6401f8513026e0b8c5934633902218ca183c6cb0b8e1dcc58a80f90da630ac06783068ee71dcc43ec4a724c63062402c2f71b49097618d831908d60b5c12e80f508191dce34c803f0a8e04dc602454796fa16a42a346cb8d961dcc01f88051bf9206622284c8900b1ac434c85c72dfe1b523f3cdcb2c1e33923b9c6cb007e1ad43b987e7015e375c67688111dee06b44df8d9b110e38948ad8dd48ffb330c7098dae8fcf1dcc365803f0f9a0ac435a842d1afa03040e482f08f9b1a642bd47738d9600fc3b995190d3202bc24d87cd2a3202bc23e86990b8e2ae43d7939706ea29040609535087a078433f906b00f24db43fe92708ee700fca8c8699015e126c3b987cd902229ba3b9c6992c1e337226dc37d09b51c9e21587fb1e6a547404c80f512111b2e3658c7c8e3351ec28c46cb8c4e1b2c63046cda9fe33b2365c6b10d321b644b989b919da315c358842d151230ea313c03f18ed15ee6eb8137198d07360e685b88a1b3374b078dc4850712b489e82350cfe0a0a216c699078b171c0da43af8b8e2044430436999da3934618428385620c7c0e48131229e056c022821c84db564c938954e84573294b058cc0839b189c488413789420bca030c49d05e500fe030803f17cd018601f806104560184ab381cd075e00fc09b82830c9e0da423a826d1be50da609c8d5684db1ad409c861104da480a141c495091e36fa136c3f508361b2a09bc1cd027210b40308137230e52bc32795fe839b0184ab386cd00c210b450383af007e07341418d5908ea09b2141c061007e10b41d786cd039a281c35a836908ea323c32782832686354a1b4c03f085a0ebc0308a070d9a073405794cd19a5073650381cd026e193c6f986b50a2e368c20e861107e909b60e68cd51b7e1adc28641d5883a0da20e6c4950926335209bc8270956083c241842b026e0e44989857b03aa26b403281cd01a25034136802b07960b6c1e246cda99610b2365cb6306c6351228bc47508e634ea26bc4930a1908aeab3822b075d10b601f8c6e875f00fc0848dd286d3106c6c9428392e644e49048dbc821300fc5f3803f0fce0184252803f050604241b88d2085071c4401f8df282131ad4b488cd31b460bdc22d8deb2c0636f201fc03f02121b340308a410d2102465f9887517bd00fe369810901220a0c365813900c21784ab38869007e03e47d580cf0f990a0e03081090d9a)))) (q (q (ReplayFast.packedGroup 6 0x2d4460242a38d3230a435885c707ee13a44b9897f17ea23fc491925914ae3084404841b091e06b48bd924484cb1acc1bb4243884e53ca115c03f00c6007c63b82430d321ac436c897322722d444bf8923180a08ac92c8591073e1e6a121c6990d621b644b9897f12461244569822ba2722d4460284b50506312a104c04d13b105f62488ad2803f007c09585d50e39047e3ef83031c8d018601f85130a8d007e031803f003e018408f817d2b861a6435886d912e625642429259189e06b4a5c8a5719ce31720bed5c318bd047e00f938500c2007c0318699007e375c35886d912e644e45fe8e770546313a030c17d003f018c03095c3003d025e2818630803f1a64031809700c2007c08f86b10db225d44a8848b29723824a8887df0fee1eb43c4822b05e6123441c886c823f00fc04b80611bae007e03186ad2a22592c39b87ad0f1220e400f40a188fa12a410795112a9e461ca508e2d03fe477c182801f08e20fcca954061812e018c34c803f023e2df407c8b0f0d621b644b9897512a2018436782bd032e08245898e851f423a0c2f380a10c0501860318699007e2df4581806109e22c241b88b04823f025c08f824318c1097613280b28487018c01f81f58d9e12d49858991270e084423f87011c5a0d1c2cf411f98c2018c01f811f0d321ac436c8977110225d44a881f505ee090c12e8bfb17f230040d6814284bb1a64358886484870bdc23f94a523fe0dd43ef8c2f2c1630da0fac69900c2301209acc4902ea31ca08fc6b303ea0fdc08f8a891871047e4b99139023d01f64c8938720d601f410d4097812e04d40be80630d3200fc1218b5f2c1e2c8c10884b50d9e26449858eb70a323b42121c063007e090c4c8825d06f2346212ec4b50422097416a81190e31097624089b31a32096c21f825c850712043fd8a0f2a821e84b2a425da4860b0a121c03f03b6090c12e81ad2079097665781a9207905f62858062826b025c0318699007e05f4630848705061ac436c8977110209745af8b59035a583c0a18b2316da12d4367813484bb1a6412e8db12c1e331a141cc6116fa090c12ec0e7090e264476a906b1029090e34c85c70ff905f6a59817c83eb0fdc4b9913918aa4824601417d812e018c01f81f502fa090c34c81f70d621b644b99139163a0184af08b18848712a41bd91a483eb018c04b81f52bc22c120fac03f00c605f40fa85f5180907d634c80610fad05f65388b7c823f481c6014097812e05f408f94cb16dd047e243836d2949025e031803f012e05f40fa8821023e21cc3d780630d3207cc9c380ff0485047e210811e83eb105403184af03ea578459b41f586f6132208fc487082a12bc5be811f1af6039c68b8821048e0de4661899110e609749cc81c9270e07d416283e482fb31844148712812f018c01f809702fa0a0c5b786990d621b644bb8881090e039c32884218d32331c0308d7c850735ec12395c31985091e35b824707ed09160868f3a82fb1b4c41484310bc21a44884411f90522df204bc063007e496434c8097023e20a458180611611047e5fe80611865025e5be882918bd018e1228063012e175436e897f124605f408f82830836315a160c62b04c6112cabe83631a95047e0be8097025610b408f82c10906083c3568d4f034b0b6c0d242c1848a018c160824500c6025c2ea86dd12fe248c0be8283889606861b18d64823f05f4122803f096e025c09581690baa1b744bf89230d3213a42168063023e06840e5c6ad0906224a0d0c1a11ada34dc20e8363089505f61228097007e12dc09581690baa1b744bf89230d3213a4216806302fa072c1418ce50fe2121c16a820f09623b742258d2b06b618a412d91331e3e1e9c05591e28507175436e897f124636ac30c80ae8397175436e897f12461fc40e5417d848a025c01f84b7025605a42ea86dd12e6251c34c84e9085a018c0be82830fce34aa141cc8904aa1d4c8c1417d885a091404b803f096e04ac0b485d50dba25d44a8869909d2018c14183b1090e32240be8772850709140318283058310746d54283848a018c04b85d50dba25fc49181cb88960d846c8412d88422b4a04bc42d00c6091434c803f012e072c1418dfd0d621b644b9897712fe44e44ac888112462d441608451025a2d1c3e78b66825b12c408c8235227a38940cf8eb70cfe04b4736806d00f205cc0f78415083634446e18373263a1414ad88db888a332543e78cbc85831ac436c897f12465724228841b058111466a5879d1ae90b0635886d912ee22041fa84751a9606b49f84283896e1a643158263050605a45b386b105810a0e14182630c561a6422886b107ea1b643858977110203040cf93f088a315246e384bf1232248489c8957157e337c52086af07ed0a0e131862b0d3257246fe86b107e9098e23a84731a85072ea658b80812f10b40318245007e025c0e582830722083c2558483135a1ab421580d12a0e098c77d43b58232290415880c10cfe1a240e480c902590a0e04b86991bfa1ac436c897312fe44e44918b51023e0a0c5a3879d16a90a0e15886ad230e035c09641cb807e0914031842d012e1a646fe86b10db225cc4ba897f227223d449f892316a22e040e58ce502320a0c1b98d2a8397068434c8d371ada11d420e8ad3230e553c2ad85c7089611440658173039615e20d0c4910f3a) (q (ReplayFast.packedGroup 6 0x11c463541b996fa16a409a852f01f23e82087c0610292007c01f810f2b8606e452b880918da07566228c5118b606b430c959912cd043e0308149003e00fc0ed81d109161ab405094b90456043c512904503aa32fc6d68d852c1d08ae6dd8da1083236ec6688da11ba2069c35b84730df10746030803f03b6007c63681c9821e40f20c6c72b03a1043e0d681a91965024e4c882b1270e0724098818d07c9018625f81492b8601849c284be80c3007c669810f0d2e00fc00f8149097e0184049848b23fe1fe46e78f911b3d043e01f801f097e01841158093891637446688da109261adc569892112ae4d0ca5c8de880c312fc0a480a10d22024c41680610dba25cc89c81491502127417b85111905024e0a484bf0142018434886dd12ea2544356964b0fbe122c00f8093194e582ca5c8cce812712fc0a48691007e043c049422b9dbe25cc89c8cd316a2374a0a4c01f1be6007c0a482350456007c01f8def1b7a07c635a849b102207c43388a6e8457007c0a48235097e1ab4245822b095e140c1d888928a07052400f8235097e08ac2578503092a1ad46d1864108e6107449083f512ae184436e80a70d21140e00f8dd289d3029c13680c0895f007c6e984af13a2334c3088136895f007c6698f911b4508d643a8dd2829312bc25384bf2a9e461cac982f721ba4e148d0877124e2052411a44bf803e31ba257c01f007e52246f782f719a636f46f5845189420dda212c9c312ae1a4436a43eb803e334a115c01f007e37ba0f8cced035a18ca09dc2db0055007e01f801f027610940f895c303e200fc00f813b084a1a64115848b1c124e14a5c87df0b8e13a4257422b99ba122ca888e09270a52e439b87ed1b4e37d44388dc5251a1ebc05988431b1907c601f801f0276109422884b501fa295c40486270d6208ac92c92110506283c9758789013a1cec62b841b091e06b463a8c2b22b611d44b18923116a241425d81f107d60d6c0408279058e3062238c1ad22b508ae3588a5710121a6492c8c4b18ae06b4115896688a304ec01f8c770b8e1a642748c04884b21d425b85430f8e1ab42458e09243652e43ef8dab1bf205d42e396148843107423984ba849344ec0cec47509222a2a09dc01f007e04ec0ce82492b86122ca888e090a8652e43ca87df2a9e461c0b980cb08031a646ea83f38bce0fc61f9860485b3164425a80fd14ae2644212933507fa3cda124cc61033b04ec10884a708fe06749cd91af21ba5444704954f230e564c39b965f0f5a08d43c6847107e20eea0cec03f033a04ec0fa81b9039b03f452b87610d9e11fc253821124b20a0c2bb859123be0b6479b96172bd232e20dcc5f503e9067609d819d094e06e463e8b15185630641e183712c1230ea0dcd49f1831067643e813b88a212fc09d8cc708a212fc09d95111c121cdc245820f007e06743d6878d0f12375c0f981a90d6e1a6436b87e112e6216c246849d227247c42388d7d1c8210048b8419d88a212fc09d803f1bae06a42cd9385039a37546cd88711b6104ee25484d529a21dc2087c4d50a261ab40dc86af0dae25cc89c8e4101fe06a425495111c121cdc24587a102761084087819d270a166c93191c108b610c41f69393081e282c891838e8277083c09d867d0afa39bc12444d5895254fc05041cd90424a340e68000897f11446308c05097e171c35b86990dae216c049c47f282647fc946867f0fee024ca9d44bf980a12fc34c85c703521f8424e94b3187512fe53885a8839b1ebc0e6445188a214346ee803f003e14e470487df0d5a1a6426a85d50b9233949b694a102e6364424e8953097d135601f801f0a7238243ef848b2b1a1a6436b897312ea44e44a8938505ee140c34c8a81093a135447d8d252c163422286c03f003e114429c8e090fbe122c35686990a7622442d094b90a1914ee00f803f0a7238243ef848b2b1a1a642a3938505ee14ec425820b0b4222e44a885490bce53bc4874549917624046d284eb2946315a2a3ce090fbe122c216938505ee14ee6558cd72c16253c47f94a309d632ea29cc5430a261466a4f8d268a1b486c45c8dd51b362544b054503995a582c66c44d59b16582c6b644af9956220c66b4451807e563463b8451095e31f225fc2f71bf112be602820b0352168445c88bb110e12bc17b8c60895f2544425869918ea179c725890f1022159c62b817302ea0c1c62544518d32114436b8c63180e11fca51884c88a31a64602842d835212843f044278baa1ca2210c6b10dae1f844b9849d227256fc58e41cd84161ac434c855b0b8e1b5c3f0897308ae251c0e6431f8b8e5ae207ac1ad1022456a053c2b1063e044405383a5011e117c070813101ea53621fcd19922b50fce26a895486ef2044b47426585a223ca115c90312ae0fe2031c8bf13861ffa00fc26500c608acae1803f00c6007c11583770d320fcc76f897312ea44e44a88b510d5a122c9c294b910b238244c987df028a1e249468609091e328cb058cb487ef1ebc13e43f38d320fcc70487ed0fee02cc946850c87e714ec56993851a7e1e746b443778456532c181c6d305e7178434890bc858b05248c342a38ef2384203ec48701ce01f2115c0630456007c34c803f054611d4162925905e61ac436c897f1246491462b42f398aa1acc2ee83f6858b00fc00f869918ee1ac436c89732272) (ReplayFast.packedGroup 6 0x3145ad8b5324b210ac1c884850ff60ec40a487e500160a8c5a2879508ea1e7448f82ce818b155c062887524b236ac16fd239029103162ab806124b203146b5829f848236aa062c6a9095a12dc2158391090a1fec8ba95071cfa0f2c77d83850f4a1e7c18282df018a02648f4829f1e85155e2b48b5b090a1fec2ab87e51c12336c25f45698ace36546b5856910ea3aec6d5456986c2106c225891911c623fc120874d1b55159e3fd921b1c121aa425f4557a4720182262c6970989154e2e78f888a9b07049b5454989264ce21a3c211096a03f452b9387068e26421f4c0a90386081c0bc818307d114ee24e94a6837f06fcae3453988be4dca297c151270d0d1e1a38fe48a030044007949089d70044642416782ce491a1ccc0f529321ffa017c6850d160e6401741718fc61a4a0a2c62d03dd048e0a28c7a822b03cc340867f047208dc232811507ca048c0b84145a996051207ac6bb01e904461c8958903860ac421481110312081c05494ce8813117c20443f98d7613ac40881ad07f1121e24f954a828b05146ed949f1a510b7683292ff20c1095652b80fd102e4cd43329296828b05146f8955318f5078608c8373050209543f781e105ba461217ac79505e90d4625995b704b6036422f82f901661e4c03242f98fda2e9212dc7050f7a15a20a2cc7b1ac611d425b856504b6078c356848b028a3384aa791872b2605cc06582f91b92382490d94b90fbe36a493887c1018208c46c742f9828a33848c395932a9e122c25b856504b6078c0e584ad014e13a40cc81b38e860c14a88414589161ab425b856504b6124c0d98dff028a372492488b91c12486ca5c88f50fbe36a42d38df6828b12dc2b2825b0926122c356820f1ac611d4a888e09193a486ca5c89930fbe36a46fb814502ea1e3417c8d8f095626b41c5848706b63be41a842f9896e159412d8493036637fc6b182f9004d06ce2458565270a52e4a888e091b5237dc4c981b30fbe1a6c0ba89531bf5121e20e916108410e660bb886e84ef122c356951304ed0be61ae8d6282f70ac41c88429095a14040bd828914710a5e3e0823185a20d7447c88df04620be2124c11101520624103421b8492481a073c36f05aa039c592411786e60e62073c4870a9a039c10d854702f2045a10ec1830439096e6ed825b1a510a1e0db8811155109ae24a898084b701ac12d853918f6461caa7956b0b5a14ec12b425b80d614bc42e884b08920a1c6c7825b06f21f143dc90950972421212dcc7b089255ac1358da904b6372420b8ea6850f14e46c7844d1ac509ae8c3954f2ad616b40e3825684b7363c6b18da9052e37220e3c4490152071c14396bd081d05ee21983790912096c1c88e3d07921fd40bd826a8a5f14bc6ed425da126420a089c43710421f6405483730fde0a049a582c30aa609f4089825d005514be2978539a99631ea281c4b30a050b66244821105b114be0358dff0a5e12cc12f853918f514be63d8d631b1e0d7435695c3230e553c8aa852f03fe54447048ce1019605cc6d48dc903661e543ef810d082e37eca8488b91db1151e054837302b514e610786ad2a9e455424581ff1c1205140bc85388a770254ab44539a8b226b20c4c17b031200aa297c1ff2a2214368ef928c8a07161433f955710de1eec2bb4399886656ba12fd41310424a3421b86870cfe1ef43dd839900ca1fdc12f885289b31a043d0856110a215dc3ee44c7820a040c5cc44afad021dec117ce3f045d11c635086e48283050405c41d183be074221cc7c917bd0f0e242813e86fb12ac14084350132576a1b5d1cf1751022e045831880c7018c73b434dab5658aa115c22b0a1d0cae0988220857b258447342978922105c1c693c7033904ce07e8a57042210e2035cbf100d62e5c706813329160c3cb6d80b882831a845124133ad02534c5f98141172e2f245dd81331742009c1ad822e82833834b4087370f5a1e343c4899308fe1a845cb8141291509fe32a84c68283083c25294b5099e1334a828ee1052e0d62035c06b17be05045cb81df17b252dc5e88bbb09160c9ca8883151742264c0d98bc917da0d7401b414197be2fcc0a08b9684ab0dcc52c414190962eec5f383271c1254445d087f70d861eb43c6814109b22f220a0c3271742082cab98be9091652dcaa786552bfe2fb43a185e70956294c05788c11ced037620b8b8a80d701ac5f38bc9172e535c1938aff174203742a58bf281bb0c9c5d094d715fe122435088590f420d345f386c7013a4a0c390406b976209fc16a8489062a1a841b5874b17be2fcc57f884b296e539c3fc8bd110b205943ef8be90f2a1dfc5cb81410c422e8436182bd17b210d411a825500d6037215ec20b17ce1a6c941855b228222e447a893f121e1f042fe94e084ff535c5cb422ba78208aa11ac2d50956185a115c763254e0d4a0eacaf3019e2e1a0e8c0fd2d9a1a8c367832a83931a4436b410f86fa0f0a030c10f270a0744087848500c2052400f81c90d62486ca5c8a570d2a202411541c9803e00fc636407d896a1b3c03e899126164e1c75b906b19d60d1c07e41b9821e142c0a4410f80c2052400f803f021e06e428995c303b607220dcc10f00c2052400f803f03a206e40b4827f03a906e60a481d10d9e007c0878061007e207c15e9637032e20240dc86b104573b7c4b9895918a2))) (q (ReplayFast.packedGroup 6 0x27c06d84bd18be30e463c844d1851036e04f96fb12e625fc4dc892302f61894319836918c61e7461e409f818206f40e096a12322046404f8697022a1acc06d815d0a8e170c32886da8cfb308c7218c328ce7277c6ea45bf8d6626440cf938701fe3c6433985bf13be316a339c991033e4e1c07f86730b7f171c2ad86d512e6251c4ac85bf237a392a339c039096e3094339867d124109ae20b826a8d0306d46b846619372198233ec95709b21b52339c477186a316c628835d082e48a208ac11518f919c62e78b0a897b562c25e4367a2a2558c207840d253e0a3c22f879300ca1fdc8df418586ce392a0bdd58901fe318463e84950cc227044728c3b02f61ee40c244bd98c200e4ae48c7d0cc2271449184bd0c3f05ec61d44bd88e6187c25e46619c9a30ea328c973137231f460b8ced18ad18ce1828c288c4f25cc4dc8ced015d121642492eb10d509160db818681e709141cf85ad01e600e4ab58c04848b091434a921a826704cc6314245873e03cc12281f681e716b433285ad2ad603ca1ebc49305f606dc62b4307864a088a09dc49308ea1adc36c928907ea04ec4e68972827711d435b86d907be315a079c0f3060e324c35b83070b5a309c9a18973137218cc09d8c2d184233b432d8c28860f03cc183857b01e616b409d86330ade563436c8973137233746728ced19750c1e31983d718ea16b409d84750d6e31f43138c5682771104242813b060d0f5e63a86330b5a1a5c6308c7d226a12841eb8b148c6716b436983510cd618ae79587d48c5319146b246178de21b62233c81317fe323a1ebc5cf07ad0c0e0db86f882770e449a7813b03110806039948e834b43fc3169106827708540d240f38606185c520409f818207040de8a410d12464408c84b1013e02a4079820102750ace15982a108cd0c0e91c83028c4f0f7c9a145078dbe1efa24cc4990a0d18860a480908c2f19fc90d46138d322e42304c6610f0d17f6030803f17d917d62b195f08bd31b4c2f187872179177642083ce88cf0d4c1a7875908cd01d60f38074818b03145f0413b82765182142c7990509175e1b782d5090251c22e4c6ff0df620d2263c4c715e916be89c8e7717b116b69c29239097e2e5a2d3c1b717b1167e0db80ae8b23245c28945858d6e481c2e58a96820b127c3dc81048afb17542d745078d2e141a2bdc697180115de2b7938518ed15ce2e585e88adf48e41e044d98b8e31ba264c5cf164d11660db87e0884707dc6b543358bae1b5a141c7fb24360a0c50795410cfe11943d084d9013a21243ac886a83ef07dc61d42df8ba215ba0fbd56b1ad6159c5e4407d8c5a000201cc07d007207dc4ef8d7c83ef00e46b5803903ee48e422c41f78a1600e403e8d7c807301f401c842303ed035e367821101ad07de2648039066a0b7c0fb456997a2007c6d141f783ee155e25f8bd085bf0cd416f89170072312a264c4c9066a00e42538bd1029211fc3548a250999132603e80390847277c6cd43958baa368a19ac03900fa366a198d2710b624b5a16fc07d0072366c1718c4a859f0d7c6a04279a8be58aa12ac395258a4daa049c4a7099100e60498038820b0d7c16886b3020a173c93f88e911ce19cc167413399da36c201cc03900fa04ca110c66b1b9904ce4ef956b18c100e603e81331eae00e20c2d27f185500e65ef814900723182099cf5700fa0b7c7ab8ddd04822dba084c109014b1aac9b680a50441038613c8334818b33b45e9407d80fa03146b540d78d520952062c07d01ae03144c8819f270e03fcb62849101fa295c6d387af0ec2202416c91df1a8233141ae927f030a3692062c07d018a108a06bc0d700fa570c62540d780fa03140a48bd0818b01f40629553189501f607080c506620f0403e80d70c2604cc0498c39186a30c461e86b110ea1b3203ec3c108b201f425f8b8888b305245e443c18cb600fa198c0c501c200e461d42498d6653f46f74133895a0e44ac4842903861da4158824881c30384049c133090a1fec42a80fd19b60f0203ec09300f905ee1ae8c2a81c3031407094cb0f8e03840bd94cb18f905ee070833102f6532c8ba865b0cca0452198d4cb22ea072e0308b9681c3072cab587c72ad6038463e411188ea0d749de40e1890a0444ab58c2b0cb61994248847506ba0b4472687b9137e270462b8c7718ea221c472881101c209aa0e5c4b703960b7e16f80908397072c19883db80c22fca198d55318f9072e3fd833100c200fc5cb81cb219e461c3ca80cb177655945f68c5725da236a198d553089a30aa08acc6f18ae31dc1d78c7481c3392c1ed833081af4554a9880e101ae04521d8d5e708b10af61c282a321110a7e31690b4830f204467694991c95061615e8e4a818b03140c3829f16b6061458a429f830e16a4062829f1ad606148ba83b102661c8c30995c91ae63644408887514d90a7e14f8c4b2b8644ac211cdab0846368a14fc4910b5206148ba83b1026631f4637870918ae21d434c829e830f061c0628b5b2ad62c5214fc81114d9061e06281871ad655ac61d4187818a155c0c388751896570c6d54187896e0a7c0b48d4118961e74aa78921030e255cb7d8da4853f5b3414f455786c212dcab5921b0d5203e41c28c2b18de033c7d24305985a33b461042cf92ae154a062c0c517a21fec7048b96818b12dc1088557095a) (q (ReplayFast.packedGroup 6 0x9ac028802906a21de41a88385024a1c5c7f4426b84d6098c02886651baa1edc6ee426b80520144663426380a2080c5b740518cca014210ec49301e61c0c4b9897f07be248c59e832d098210541ad82951f722ce2028c21d0406034c014826300a209ac1a881250ef20e140818fe884d70ac44b99139228225fc49180f3191a11cc37b851119150146014821d04c609ac15880f305b644e445f8919138601442398d4080a329cc0c9841700a10b6e014821d04c609ac8a082b1898a3242135c263043a00a44b991392282324a0c9c49309820d6c3bc8cf31aca064c6a44263843a080c5a2421d843a09ac1e8826284d70874249820306a20a8ca1d892112ae19ac3c386dc84c719941018b790406087434b8263054604ec5c042638d2e124c23a943b2c7624640888b8084672544118d3ed0c0908a624a83f4843b087401482288447117c11142298cca335a10ec0290406132407980d3164e0d8c3558cab0cb6122c34b84750d6605a436d920512ea25fc22988dd1246112c10e961502e60e9c794421d8fbe0ea417a90ce84331174a854203aaa6034a0f9c4a1093a35fa0e1c6990af9034e0698c60823f00a4649411390120fda069c0d301fe03cc089811f0d6e124c11691391232312c23984c118560d8c58a4113823e1adc06980ff092608b445f89c3227224640798c4b08e61864260861f1832070c0898c568387124c260861f06b6315c63e8193aa721ebc0c940d398c2034c3328b15023e30ac2e7836308ea1bc4b1d41c192e644e40ded2071af9034e33280d2830b105c181418384be32ca088d13913720d0a069c0d318c2047c37884930d6e11cc94482fb07ea067c20b8110823f00a4602411784fa321a088c61f1832045c62b40f78d5220e4adb859710a5034e0798c4a80d303f474a8789198900a63328028808311cc13540298052570c02080d300d21d1c6fc40418052034c01c806900822dec5a78e4d138a248c4de88dd0f72127c4258b43230e032c4ef8b6d0f8a0a8c1c281110efa3bfc1d0887881a7010401480f3013f130c07b4069823e00a4020809f0466561c28995892a9e05cc069806913be173c31c85e70d6a1a5c36a897312ea26e44a88ced144e180c34084e70cd64de208fc0290082027c11995870a26562406980690d6a1a5c212876519da1d5451340d3813e01a402080292d42144c35a869701a61a4431386d4813f00a40348041013e196c289409f8d6a179c04f811f2a9e05cc0798277230e130c01c869713be0a8c1c285cf0daa25d44a886050fbe433c2c9905f0752080c871411f93be2dba04fc4c300721ad434b84b7092a11cc151920280d3047c03480410052027c28982332b0d027e03480410052061435886970072553c8c3823302e6032cac495c9013e060a0c2c0f301ef12c4108954f2b26461c069848b01ee0b6c2da4069808201a40144183968e2d540bd8b6680d301a408fc9df1bb9027e079826329f6480a034c0f304c612dc359869709860a8c50b8d9080b7129c23e80692b260bc41f2854c8083027c339809f0052010402d89df1bad010634b809f0052045435982290082047c4ef8db3078a36b208fc6970d6608a44ef8ddd19da270c4ab81f30da9010604f8029022a026c02089df1add010604f8029013608a408f847d094e01a46c88187033e01049b5818307c9047e6bf83af1aed027e0148115013600e4114805b08e6572404f811f1abe34cc6ad8d531a8e393440885bb071a105c13589bf06460f9a08fc09b030a362204fc02900b6027c6b08697022a026c11481bd04521acc08a81c1013600e4aa7918702e6032c08f41c19a960f146a2411f9aae171c36a897511ea24fc08f87c0837b34dc69883af1a5d027e014809f030a026c02d8d8c813f027c0c2c09b00720454aa7918702e6032c057817b85a20d74239841704621df43e0891b0fbe23748fb90ce813f045404d8229013d045604d914d056212b421b867f07d21da422f83970655027e0578d91075e361a04dca410182046433f8689038206f409880c9043a00aa014cc750cb600a44ef8c6080a303cc6a04029813e12dc0b496fb12fe248c0288029013600e423986190dee4964618409b813e12dc0b496fb12fe248c4ba85e700a21a5c014809b0c3204542a78c20822b186404f84b702d21ac401484dd08aa115c487854f0ab61654628409b813e12dc0b496fb12fe248c028802901e6307c26e848f0a9e30fa028c029096a1b3c04f8b7d2df625cc4ac8051161e08e40cf818480a3027c5be96fb12fe248c04d809f16fa5bec4bf8923005203cc585861904be2c32014cc750052014404f811513be19f463141158d2e2c5c4158b0881372c1c3ce8b088053014408a803908e612dc34b809f0d66026c9398028822b124424a8c3c81372c5c583844d1611014604f96a100a2277c0b440518d2e1acc04f84b10db225fc4918973137205ec0e1805113be2c3c63185cf10c22024b4a8c1080a330ac079809f022a11cc0e186b30db225fc4918051092a5ab419684dd10121054ab18b0480a3562408d81c318364d2c04d8433079a081c028853e822b045460f417b8d2e03cc182817b1c9204ca0bdc1150c322c341ea8c58822b2c2c62686710431027e63a809f2d8a31dc34b809f13225b140de96df01ae16fa06dcced225a186204fcc7513be) (ReplayFast.packedGroup 6 0x383c64e95f9251a54acaa7409581ce554cab5809481375444704848b0d5a06d404d96f5041e18943698091043e1fb40ff954f003a05e412441b5aaa6052204dd6f501365b7c0bdd5530c4104be0bd80c1007230ec35880210376318420e847309220fd409786f083671eac9ea417b818200e40bd8c7d18c23bdca448c5682f71ac420e847318fa071461d40c18042554c1318b968067554c010c263007e01845f68263018205ec26a81c708fe008435b806100660dd4a52821d0db625cc89c8e77171505ee060802104c601840bd818505ee2fcc5ec824517d1061613185fc82f75224060c06104c62f7c13185ad00c203045e841199cee2f2a060c26300c22f9c131803f00c22fb4010826308e61adc0308185043a1a640108263006611cc24986b700c219bc36d963b01fe25cc4bf835b2272248c8938a73033e10545ec95af176101060868fc68067098c010806117ce091c158402184c60acc010803306ea0aea019c03304c600842d684a703ee4682019c021036a06ca010c26300c22e840e5817b04c616b401f80610232290433f8689004238ac06096df0962083c245954f046609b40198041040105ee0e595c304c6018414281cb052205ea159c0611741072e13181ca852b036c5c541f7858a4dac17b826c836b0dec131803f03ea098c1ba81b4814f098c5d0404186e6029c5e8835b175e2ecc5d58041175106ce27882b282f7098c030828504c616b4aff91872a9e532c0658173036601840bd8295043a1acc0fb82db0daa1e544ba90cf11ea1f7c3e08bd88367122c25681b285b7018435981f705c905ee5e28bdb17aa05ec5db4201811e26b4100917f0f5a47ea159c263036b0acc1ed826300c2071c359821d03690ace13182b180c22f22148c2631daa0a54053803f00c2461caa780cb02e60a445e38bb902f62f5a148c2631daa0a54053806105222fca14ac06117bd0a465e4843900822f62142c5ad00722e6a141c807193d098e01489b504c509ae2e58d8284c719ac369862a84b71ee46be425788820a0a127c7350565093634b8334846b12acaae4233876a13a20fac9df03e9008600c8020821311f4084422d8dfe0df2114c28500d50876a29806a83e7124c0f9420381c6175a0fbc7d100d5071e0c18612814b11f4052402f88c600ba0dcc1e30371064e1098234831b078c2b34187873e07da0a4c1e3029101860f18060803f159400f418383c612fa08fc6970e3d044e2488a4e819315141a2402180420322069c5450b1500f601e818c80a326d4014c05105ee00a46ae80d30d2e00a40288113223a047c3148b44823f00a4069811300a2447423e8447122e54d46ab8d6509a234d2089c0291855034e014811e81430ea41d39614805319ac01485e881130e3462b40298cb600a4028808901a6146402880f3014211fca4f94a3015e06dc69181871a55034ea4f8c868113014423f802903c603cc2238e49293e528ca9a8e2d091a3794ac68ec721323b2c834866b01a602241d383a92016434c74b936125e6210414890a71ee643143b7907681a715ec65586d9074225d443c8c80811331346238c49048a30fa028c05101a6553c8c381732a1e032c0448dd50cd6044c6e6413b9c8e551c29d405180a2374c044c203038e11cc0c1813b09261adc044821d12fe248c30c81930981087634c86db0baa2d120c9c97f124625cc4dc81c708e6060c09d808900a2034c07982a3012a064c10e8b46840702240288d56838f03cc0448d408307196c0c185c701a604ec0c18699230e032c35b887b0db5060e06991872a9e095c079827702761adc04480510a2e34ec6aa81851a8a071c677413b8112047a08bc6b50451044e34c85d109ce044c4ba86d50cee19d41a54113927e254433c40898cb61994089805101a603cc0448117012a461ca8880cb0f2a2a8c6c6411780a2034c0798095022e54443ca918701962a8c6c441178d5a122c42b87df0d32179cb7d823312e90256356848b10ae1fdc3f6820f04be12cc12d8e0f0066553a044c117022601446f784930d6e11d402880d301e60eac13b813b0112144404a84c1123244e40c1822d16e6040464141838d22481204ac363165d022670487df03c604acaa79187214e41a40b98257049e093402b80951ee60224447919f09e648942949614827703cc6d1411780a200a42f5811301a603cc0c18117027632a20c1cca719a2333cb7d897f12461e7430c8183193104ee66886ad0916553c8c3885702e6544406587df0b8e156c3ca85791282251447b88e10f82559465b825f1935045e028802901a6461c06595110f2a1ac42f585c705c9044e089802900a20f44672849509ba24844ab823f19a5044e332811702d200a4ac68475022601445b98203170204ec5bc420396e6080a089c05116e600a40798b29163e125406d8b212406536cb56843706b62c6c0898b40849317dc67141178cca045a09dc84b04162694b7d4117822e034c02880f304ee553c8c38257027615446fe824908ea0f7c05781c71a4d04ee249847504c61a6413592bd015e071c527813b19f509ae1eb81c71a55098e308820384065bec6f5420392fe248c3ce8df30276361a08bc02919ba014401485eb2b1a339436c849508ea25cc4bf89b91246289cb1f8ced0f3a0cb426087af101232ec64f841506b6045a028c20304c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc22281751c121f7c5c08b650942128c4128289027605e41648b7d0cb201b431141058402499c615847f0336080447d803718fa041461d4201806e08741008149136a30aa10fc2f701ce2fa210ec2e108fe00dc00684e1040208740a4421b82ea31d2100c0e7172d07d60068b368393003457f40e7873e0034369847f01ce07243569511230e1e8c4ef8e492976129471f83830cd60a2cb0f85e51dc219b20e4d53301ce0bdc4ef8c750d2e07243848c3b0e5230120e4c9df088e039c23f89b509a656dc3cf81c91876301479088bd11ca30ac012c101093e11dc1af82d1004a0e2c1c68c57065e128c04c93ca839300dc63e40e7806e003417b80d713be55c41cf819b2a7a52eca889593230e129471f87951562032c1c1866b05162dd416f8b7081af00345bc40898d621ad45f74037801a1b4c01b85030a220d4407c86910bc2066c7d58069a38e31ba01bc00d011203f43d78a571012496425a86cf0422039c034839f1d2a035c3c8869103ea1dd401b8c568113039c0348089037b00343698125053a06f44da86912bdd06f614e800d024a0e143ba8fd281cf039c00695c31629039e0068b270d6e00340348b530112481c89c897301ce166c4da86110391039e5a9920722722464248847305462d1425d8ef1082e1ebc9468b6480d302241cf81bd001a073492c95c3096a03f452b86cf04223a54034879101ae039c0fac4892be6100c65c40d781fa3a543c792592d9a12d436786a901ae29da073c0e71865035e07e8e950f1e295c40e91df00d25b3436782110d52035c42991650761073638d913912e63184ab98dd50d2e154a0dec089001a2dba044c089001a0734044871103e902260448711001a0804289911d037a1b4c10d81db18ae14444da829d024a1a442f08aa10375022610d8201001a14443568711223a076c289847d037a315c5128125053a02245d081ad2d9d02260db8fc91ca210645e480891775086ea8c82019c5a111460c41f3801a072a044cf2111721274105808910f1072e23f94c70706111471641bd837a0034288819a837b00345a98b27093a1c445be819b223a2bfc54088b912a20bdc7048b790fbe5b4a0cdc00d162905ee2ea8cd281cf1dac37a86b30dae25e44528c230f2e316a01bc2ff1e3a105c14d8036812b11cc20e860680b7033c4f7403788e6530a006c00d293e00da01fc87118ad00de006803700b600fc48b8c1880b7196c01bc05b001a00dc0738bed012a0522073c00d006e110c693405b801a00dc388805b012b245c63b405b801a1c4401b805b02f637ba02dcae1001b016c0de800d012a15bcb104095812a003444540958d6606f40068095012210740e589b510d221d402d819b09165b2444894b901b205cc2498df9104650b4438819f1b96086c6c896951a5500360de805b2d9a072c00687af2ace554c07341cb8782016a0dec1bd006e15dc6cd41bd837a3182070c8e313721acc23b8ddd1afa212c24f87b905a2219c486880907160e346d8939f03a612b407f80e1082506f60e580950c4226d4434809100b6066c2458e09112252e406c8dd50d2e21c46d881bd1bba12840f9819f108a0b2a0f9c5730fc106f63e281f31bba35f40de87b905a2161408688bd1b9a239407085088397016c41896cd06ae1174a5c8095007e554c5c68bfd189e21c462e40958cb6016e01b805b0aee369a02dc0370a86016c04a8def2aa631da04ac09502f7007c5f6409598ee02543568e092a2238ac6c681ff0fbe14346b081cb1b89016e6eb8037806e080425283752d22016c625805b006e08041ba94bb02f60bdc22d821e840305ec10041839bba37546d884a1050d05ee01b805b02f62e5c1a8818282f700dc02d96df07c23014630835104be124c63784d918ae1a6422c403782f616b402d80371895043e5e88dab100a32ac6ca849f06ed00de01b847f294600dc17b810f02f6016c10fcc7d18ae2e5c1fc8c74821f00dc254810f1c5a00dc23f817b00b62e140c1821d8d5228920bdc0370886016c60c4037806e016c0bd88750b5a30ec63e8c4b172e12442398183083a26d430f84210a92246460288ff24b2295c62b88092c4500de01b820182f621d402d8c7c83ef19ac6f3403782f6016c01b8f19251a1ebc073cc3b180a210c63789b50c3e3bc4615403782f6016c0fb86b118ae30ec60280e718de26d491c861f006e312a0fbc03914ae264416c8809033e315c30f82fe838b117cada417b80b631820bcc40d081e117c14480d882bf3c44177411582ea317204dd35f238a01de03b815a80b7026c48b84d50292016ca4f8bb080b7544470487370136245ca6587ad0e1a1ab49b6919509aa083c31286d32a1e016c0bc85f70b65026e08a809b02f504ee34b89528137554cab9809b022a16b4a6581ff02750456a65809b2aa6543cab581ff02763824a8887ed003a553c0bc91870c4a17dc173817301961e543ef86d30da200e408a81c510ea372c0af8df2838b10046e9413baa9e05cca88918701961e5470487df2b8614340fb80af040206dc0e28da30276108a100cc9f1926072c65541f79b0a331c6e981f70b3e04ea0afd54f02e6461c065815e83ef0fcc6bc41cb88e6461caa780cb02e60a5a0e2c7c12af239da0ddc3eb1741039e34c831e8137026caa995111c121cdc24584b3041e4e1497485030fda) (q (ReplayFast.packedGroup 6 0x946cd40d9813a003401c82630b5a32ac00682630b5a043c04e842301b2107c6a040d9801a03644da802081b3009401fc00d057a26d401f409d813a0034082835100c1027608280d9004a043c20e800d00c226d4adb90990c3e42242258381055e24748348881023a1fe4a5c8cc521a6117c22e879f075a0be41ab809d00ca31dc000886d0ec6051485a411d83c60e7c00681970436402a08cc3510041043e01280d918c104160068263172e036601980d881fb1a5c00696fb0bce4c62073c64f02d1036601f8025001a144406c403f8da600fa070c00d225600a206cc9b50579033e0b5819881672bfc1b18bba813f172c63b864d18d1022600693431ba900ce006803280d30034373402f801a00a45c64025805e00941ba84f0805f003404f802f0a220092017cb97004a0034a598028804b0034017802504c613542d68c4a804b0034012808903710096369802f0072009401fc00d05e500be254802f08fe0e7c01f800d00d2027e0dc86a92c9621147164089936a072a034c00d0da60224012809f223a1a44034409f811200940068ae117222e0c5c481c315e50226006826309aa2e5a034c5e1024a131c7f8405b801a31bc58a8c3b0386301201fca571c5a13c44c89387068e0ff441d95f30602585a012c00d136a00a40124037801a00da012c00d004900de48b8020804b131c203400d804a00fc044805b004a0034ae1938519550036012800d2472283c90d87fb0b5a19fc12b8441090a205c01b803901fa4e1c059811d02361cec0c48800806f016c602400d80b6009400686d3006e32ac01c83510a06173c034405b807e009402d8089811258849c2888a8113009401f86ed1b35016e02d85cf013d016e00686d30112027c02d85ad270a095c034c0f900d2570202dc09f044a00fc012800d00b6312c28881bc80b700fc012809f0112089400681cd1b32140c2888d39019e016a04fc037270a066a044d239044a00fc1a88037037a073202dc00d0da60b8443b403f807e016c91c80891eae06ea044c03f0876016c04f89df007e48e49c28467001a03e40bd86d30cd617947d5405b807e48e404f85ad01b214f421e808908f21294265835b270a31f46158c6f0942016a06cc03f013e0094211921b0d2a48e49c2842718dd027e006803f01234e1458a40898a1600fe044800d01220b8c01f4091804a32aa044c025001a1adc01b8089136a16a40488149013e0e5406c86970e521b5c2118973094a0db489c953d08b6046206cc025103e1ca4a598422813f00944024091811226d401284a9012254f42b44091806e009404485cf0a06108c4da881f0e51022601f809f0122022401b8025001a20146d5856917a200542e780d789421a5c24c842d0fc202bc289819f08620b2a04fc09101120094006851106a2155a048c089094a54f401f4089804a108c01f808903e600dc790913912e61adc1128025001a201412694891b3a043c32c8512811300fc13b8037004a108c167800d297619ac1c191870516032cb0f8836807f00946254037804a00345ad4025804a00dc006808910d204e42a186b1136a166c01f861101ae179c04888751be6175436b888b12ea38244a887df046102460128037001a022443481390a86166c06b85e7136a18446e9888b1c1254443ef87952a9e461c0b980cb07e1022601b8025013e024423b803f0112122c70494b90fbe035c34b817501b20d8c070897f0aa5038620e892311fa543421040d98112122ca5c80d70d2e00fc2a9809f01ce022401b8025091652e406b80d9007e3824082809102ea1a5c3ef847712e625d447a89510c0a19ec07087f307b236c2082c7df004a00dc04885430b9e220a06cc037004a188424580d9297202441cf889110e209b46d8843505122094207409f806e0094082889105c21b4c1cf800d007e222ca88809f070a0a8c8c38e9b0b9e41fa082c6b705c200941cf803f0112122c704951104ee52e439b879501ae039c0bc8875020a374c06782df0441041601b8025297200343cf80d9020a060c09d4179806e00940738089091652e406b95110f2a00fc35b800d1bba05e46f980cf05be07da0bcd5111c121cdc1cf82e104ee122c3cf80d9020a02bc1e3813b8cb605a2082c77f08920a2404c840f03f60b22073c037004a34ac43a8d1881af009401b8dd510ea37e2044c037004a222a01fc025006e00343f54025806e00340828025007e05244da82e3192600fc17b8025006e05244da8d5d10e252246a4403f804a04140738037001a072410f8bbb0d2e04e44da90dd17da022411481bb04022f2436b888512e610c42d74025820a38243ef82f708fe00dc006817905c604ec47d9489004a11dc62b8cd719ca327c1c68419092e1a5c0ba884b04c900960bc9489007e11fc09d88fb088a0414a88803702f205243cf80d71c121cdc17b8df9004a362209dc00d020a0b8c643803702f2052400a80d705c2041470487df05ee00346918d2b13d605d443884a1015e04ec218845b0a260e0c32c82cb13f21d420bcc0d7020a11fc073821f02f24e7447d8bc903ea080634b800d04521ca40dd41f581ae039c23f817911f62f24082939d088a54447048737006e1e7c5f98ba1004b3b6ca8d802482f3039c5d840d7873e0414170827703ea039c0e4800d006e04149ce8b2705ee035c4388149002a) (ReplayFast.packedGroup 6 0x6340f1800d011204249b689250a2606649388ef726d61d0c19c94a5015d02260448007073a01a2044c089007e00341ee40898112027e17b8068811301a401b82e300d200dc04f8787011201a423e8037000e029447d8b32814b01a401b803f003e00940a4800701ae005204fc069004a007c0a4803f006e022404f86590b21027e00681370d2e2de2044c069006e2c9a034c069014a0224095803f003e003432780df0a2502260528069025603842d48513003e027c01f8d4d08ee1ad40448977110225e42e78007096200345598db11baa126c20c838d02861a5ca6d8a6f023e067c0d581a30f6a1ec440693bb0aaa03fc2ae82d3019a02f2070c0a5007e007c00680df9dee02ba052c0690256029408c80df0149002625586ab05020024ae280ef031e088a06fc01f004a0524003848b20de200c05991fb0f3e02640048d1881b3289420740b38916009400f81490c4a083c36991872a9e47ec2c486d10c1d0296034812b003e00940a48007014a02cc28980c5a73e074c25586ab0916209c512836681670294034801f000e00fc0128149001a173c6ea886110123464ac98008814b01a4012801f0292078c0958007095600fc355818d0916564caa795ff04da0e5c0528513104e28941c740a5800e581c663800d13d604da04fc01f198e36c44388dd480d300cc5b7403f81b2173c012801f029200344f24039804a06d2011c47d0a29007e003801f0256008c04f8095014a125402085ad001a02cc01c949d007d00e6a1d80390981008e00f812b00d2144c0528095008216b400682290046031434c8bcd01b62f52062c495001a29b44088bd88047010400f812b0452025405285ad018a02cc5e880df004503160628041000e064c16b8bb081bf1a645f340c58082007c0958229012a029424a85ad000e003406280b317a211cc68740c5a30e12ac0c980ed2bfe0a343fc935b24f62e82004c435001213d4ab140a58082122c003834917bd0276012800d018a02745ed409f81e20e1c3d5918e813b22cc11f403f801a581200fc033003d00e62398bb4803f010457f4007813e044c05280070072007c04e8641007e00343308918803f00fc00f8025187900fe01280a50292554c01f40a58082007c5e4409f803e30ea04ecd7d003f003404e8241003d015e00683b6803f027400f8057014a04140068e4d1386255c04f86dc814b027435a800d1c9a270c4ab861680af2c5400fc007023a00943e280e103c6007c0a4809d093e00e41cf800d0d56029448b847d26da465408787b9124a497c06f85f9144e0c9412a89c300ae3dbc92e895721461b742e584ec823b038404e80070072003408e8e4d138a248c3208c60820b0414003411d804a03840a4955301c2027424f8007007200343dc8a27138a248c3208b6e8233193c28940e180822e5c04e800d04820382084ce010211044e01b82e3000d038600680c101c200943e2809d0da61784348883281c3038457f410b8c9e00946fe409d813a0bdc085812b000e00e404a809d073e078c012814901e6043e25386ab08fa465c9b68925066102760858095000e00e4006809d077a05f207ec17501f9042e01280d918f90416006812e81b3009404a81492aa60362053c0251bf101060068262800f01040538bf7008200940538ca10d6a003400382631732108c01b8c9708e610748cd80250505029e05380411809029e00682630b5a010465580a7020a1ad4020800d000e042c01b8cc682171ee40c840a78082003405341058082016e0128ce48083016c0208c3a80b7001c02081050216016c21186b7001a009401b810f0226193408c812d1242255c006826b0db9046601b8d7c822700dc211800d004a35ec239841d272e466a087c423001a3e446be405b80b61a5c6c4405b987612846c486b7006e108c006934300b60702085c041001a098c5e44105820a01060068ae90081041e0128daa80830104079c02518f901060068ae90081016e239805a8083001c01b800d04c616b40128041013b00946ee4041812a36ac006849d0d6e11cc20e8040812b0034131802517e5016e00685fa800f009400680070e4a2c9c003c05b030e15dc00385ad001a070c790913912e65bec26f809d257a025400680f3090236f4a608dea813b16b40128df90cc6379a003c05b000e003404ad17501e5001e0068577004a2e0495e8b65072216b421489e9030e1274079848116ea1a640c58b792df6179c4ba95df2d6a299c17d89511016203c3d9810b020e06c400386010c061f7c0b9829280b7003402d809d012a044c08785a9005234d45e48119084608f408e4119812a003404e81130f6e3622087c1191b12108c0068c3b021e2f247c8811d85ee35f208cc00d0f6d044e0828095813a0034120809d00b600946d587770d2e31f46fc810f17e6025417b8ddc813b02745a9410f801a2614014409d801a2ba406c405b80b602740828d87001a1a643224105804a364204ec0691e4244e44b9800d038601846f78be72df619946f5405b96a601a45be800d093a02740828b6f0eae043c95e8b65094654f402d410f804a003417d81b729122d9a082cb75001a1a6406c8b5b08e6044a06cc02517010276006806115fd0096012800d01e6095c2d6402581b2003408c80d906a2009404e800d1b462d6c34c8c4b2b8658e46554025813a))) (q (ReplayFast.packedGroup 6 0x2d6c1b0810100420c4c227880906661ebc4ed408f800e19546d44089800e19a46d4407ba02a407c28e901a80d30dcc3f7405780ae016a030c6a102c9016e259946e80af1634aac405586b63f0417582ed1f6d014639a96aa80831a8c736403f800e19a40914039800e31ea01bc69f2d3100ce2c7944e805f001c6b14029800e36a2012c0070cd22dfa011c00716fd00861b084911d9e3a2a00fc0071b1d00363348009800e2dfc0568007800e01042d64007800e00246254007806e0084012800d003e0024003802918ae07c40118a071809008e0048c768043003400f80210d52001c01184a508fe0dd451284ca8047009401b802f001a002401c86dd004619040198918807325cc4bf913912462a643208c4e806700340884029801a0302012c03305ee007c0038009004a00a4b468c768053007c019802f006e002401184730c82107448c8c050ff226e4b1f88090bda001c00680210d6a466c3d78793092a3f1c37c80ff033e45e414795b700c9009600f80070012009401481e1183100a6014800d005e00247c88c608067001c00f8a8900120034131803700461bc402d402f801a098c02840298012301200fc01f05ee00dc00f80290cca00cc62b80e7001a3bdc004800d1716036c01740338b5200ccae88009001a018414a809c806700240128af32ba20522014c01f05ee00dc0148033007200fa028c009172d00fe004800d0046125402b897f1246190426e8b86807300a401b801f2ba200240068061038e016c5c6403380122c52014c665003f002400680370052010400f847300660cb449083b9162900ce20e80dc803f002437880090082065c01c803f18ea11fc00f80370d6a003436c897511ea002401480330b521aa4003817511f6215c6078261181100fe0068009007d00e60048007171a11fc47d8b84806700cc00680db18ad00ce35a86a900120094006803912e625d44dc803312a204cc6768b8b08fe314c34b8054807300240068616805300dc00f803908e60144004800d0052016c34b8b15077e2e4a02dc49508e61ad40048007001a5ab408b94db2406202420a841d170a1ebc1ad827c80a30024378800705aa125435a800d29b6480c3d7835b23064f6a01cc0090072065ca44805080ab2b74b054051801200345c6803f822a402a01cc033003d00de00480f280670034028401f801233d4006801f0d6a1b644b9897f1372248c0198473092a5ab408b94db101210543d7800d006e33b462b800d092a11cc260835b00c2001c13e8bb1046a0a3c255800d005206fc24482d50e9647ac2b0831b04120c5a019c033006f00340c24033801233d4006801f0d6a1b644b989b900c233b40198c4f171611fc00384a5001a00a41b684ce806700240068061000e008c23f80330452116c218836d06e2379407c8b9103aa3eec7e180a1172500ce0068007085e00a2011c00918c1007e00680610129002600f803900b6046400f803f0066063400681f11b2a00dc02a8023007e125402d80690066007c0c680250292001c006848b1006173c36e897f23f6248c3cf84dd01320024674403780aa008c01f849500b601a4019801f031a00342d481f11b2a346c0038025003e0524417817f015600dc04782d50962003414685cf06b21b743d78a6512e5008e0348033003e063401185130212366a011c05b007e024c0348033003e06340128149000e00340f880890046173c36e8977110233f41b8807a812701a4019801f031a00940a48007001a2d6408480230a2607c45ab405b807e1ad40498495001a015402d897f1246137400f8033031a350425b801f004a05241c380068127007c0c6803300d2001c08386b5004a052435581e3001a016c4b989b9011211f4084936d124a144c93881f11b2a092c6834089803e06340198d9a80d301a4059811880d300fc02a800d003e1ad40c680331b4a4d0c00f818d006625cc89c959d1955016e019801f031a003443140558066007c0c68b5a8067009400f81492aa600ca01bc11b26b100ce006803700aa007c320892112ae1b74304803280ab00dc00f841d006600940a4800d2ba2024c36e897f1246112c0d08b80806700cc006801f00b61ad401b86411242255c9a180550db9016e04f801f006e01a402d8007027211cc0128149001a03140499605001a4914044409f806e11cc00f841d004a003428986b1014e1a5c0ba934301fa0fd44bb897f0fbe2204491848f03de067c69584b7004a007c0a48007070e433c044879f0f4a0264b4a4089831a009400682c116cd01a60068037003e11cc35b84d7015e009400f814900d203a40068037083a11cc539891913721adc04f95031012466c3d784930112001c7e380ff26b21be40cf8599074901a60068037003e10742398a73123226e435b809f2a0620248cd87af0112124c7e380ff0df2067c26b8f91096e00940a480070b52144c62b9359044a56cc2cc8069071208641d2409f8112003400f80371f22042a049c0250b9e2e02044c01f006e1074044800d08e629cc49089571232044436e4089801a007c35b8037083a11cc539892112ae4d0c053407b88fa1aac9b68093124a497c0b98415271a0f3201bc09f006d01a64dc91390d5633e4a78953919ee03fc0cf87af10124d642cc808f00f60c1a01bc06908fa00dc00384a5007e009400f81490d56) (q (ReplayFast.packedGroup 6 0x2f8c6f18d9d199a1974055410f8caa002206bc669001103060608c69015a197424a8e09064e1f7c66680d71bc21a6c0ba89532ab502ae0558de081e32c2c8e38c448033143c38387050031029607880a5202a14b480b40a58a5614a480f4019a38a006400d8f3280eb305403a80a480f7043c03d40d98a720362087c10f203a146c80b410f8a42149c809409383be36dc66680930045042e32b800881e744440044073932201cc9c340eb855a0d4a06ac2730d4a452a004c0070011032681881e5200102ee32e84fa811b076c0eb8cb11fe50226350800680ab01547de40658be20e6c0ec405f822a310202ec4f921e6495202cd0f721fe147c7c1403fa02a079c82440378f4a09ea01ac00706de0de401a8037006a1ebc4ed881d00c100deb3b8cfa806b00d401b85c32aa100de01a86c701920de41b780371d5a428c84e88eb02b2176c97f8d1f0d4e4b0431a86e32b2e060201bc0352aa201742ec85db006a14bc1b788eb22ee05641bc92ff025600fca6b80eb02ae054401b805906f2347a02cc52b0d72386496087632c821e3c0324037a5fe3db47d68fdb006e017c35c4037a5fe3db402c82e1006e15c485f830b1c520b7202fd2c1265e5934325952501e9017601a86c706de04ac85c815902ae05442ec85db0a5e3dbc7d88fdd00ba14ac860883d10d5017602c82e1006e15c4863830b00b900de6c0810d199100d606480350d1200dc020805f06de1f1404490b90ad615b4863830f1f6102263708034806f176401b405f86de1f1406490a2807719549af403586de1f14064837905c204ac8518ebf011200ec85c815902a2176c7b78fdd2c9a0164857851f006a41cca9083ff080a0bf402e403b9d7e0de41b782e1025600ec7b78529006a41cc535952107fe101485782fd00be01767149064806b00d4170805d011a38a44479065233e0c241858fb12cae431a01dc12b02a6053401d408981920dbc3e290a301d60b8481b8089212a11c4079815126c9022609581e91ede05640a9814d217200ee7d88fdd007615b405d80d5113e24ac6da90c1275a0222079c36f0f8a40dc06490a301d6535c01f847102b2176c7b7884701e64304295865d0caa065c2158cb0820f15049af40e984b63772064c6670cba032402484fb254645b2064c0c9020e0dbc32e80e909f6513c28040c98bb21b8c32e80c8820f41e432e81070213199c27c41078df60182082c61b02cd03ae01f806b0bb206cc01f80eb20f201aa075c36f007e041403585d901d6197433392310a0213fa082c03f00d6176401f806b0f524f5439e916c8203117418e40fda2461042073c0e70c763c3c53140f99c5e027207ad03503ca4012079d03703ca401a078cf4f1ea6149c7aa40ef875a00a2076c73d04b103a62ec80eb20f2057427580c481cf18ec07385290a363e4a073cf8d0a46443a070c3e526c9037e08691bb0a7503762378170801753ac27d914b0015036e341936e818b1a7c7f78f390d1253b2047c6551bad00e601c865518ed010606b8dd301ba37cc047847901b637bc0208cd3087a528c2668dbd094a5be46c3408f98de035c6e9847f011e00a406e8df3018a01aca8c8655297236f46f783f91bd5010606b8dd3011e1b24238804103fa177a06ec08f01ae534c6e940d781b637bc63780c500d6023c06b8cd3296e55cc01480ab1bd5036e32a808e81af0c9c04740c58cd2023a048c50f0ece1d8c4ed4025843600a2011c023004a2c9c1938b14804b02440128afe8123024406d80d716de10740628f4d16f9035e0628b7d01220bdc06b40db82e6553c58a40d78046534c5c0847f16f20fe4a518b64819b1a84b654091812200a2062c65500450306334806a817b26449c384b522221b2410886a1027e554494285d914ae3a54329863f0f12565c7e88cc52a5902be87986e88083129c4b486c923420544238402f8d9211c2010cd61005e19a432e8bbb1aba02bc6498c2b005e02f40b981750082008205ecc2b017a35340178f4d083a52dc01040bd805e11f418894a31aca11446a440b3a0f20742057c02f064e30aa056d4b7005102ae20e81751e99007e1b8801f06e202ac8fe968108fe3644afb8d730caa36344088839000102ae1b880ab29a63642055c37110ba1f12053d02520ae079c88540a5982a3d640f58ff2814346e4283409f835206b465d409d9ce238640f28e868133117c96a40978a1e381410640898b5642ba014c029011232ac1938c4a812b0dec23d8140800f001c091406b800e01aa047c0071be102266258021800e36a432a8007004236ac250808917a236a43518da703522a0445d8887011e122ca888e0929723694b4780f51012217c6ca87ed091609b481b83ed01b1023e0108dab257a365404795191b35023e00380211b5602245e884a1150222fc4e18cf7101206a47e787af257a365489c89191176221c0478b5b0d8636a438a8d411a0e166c0308da505121dfc2f380970ed9023e0038da9011e366c1d986a3004236acb7a86e51ad61b1408687b91b4e549c68384db1b29023e0108dab109602245e8808f1b4e122caa994b91b4639ec6d24021800e02246d486a30d8e54440108da7230e55cc71b85f28127106c0d3849306c204041134021800e36a41888d9b01122f4424582b71b2a106c18a8d6b09262a0445e913911ca24640ce8d4129ae) (ReplayFast.packedGroup 6 0x18940a98157035600d41ad8193022e15220abc0b3036618940a9c1ab03c655ccaa991871c12553c0ff83ab02ae054c2d891ab1082024a0d9c01d180906c6097904c835701a400441a3874621e20d0c1a1024604dc7c741a19f2a04fc88a41519ee6429c09790b480d319a400f401d80d2002401a819d02a24d9411d810f003906760178008833736c40748dd51bae0e646ee41999ede42bc09c812f2182428c32e9192803b1b2410886a12972216442b89930fda00748b2419388ea30aa0c8c45d23d1063e85390bd024642d20c6d44f2d36058a06ac0d5031a427c09190aa831b04ec099909a831704bc7c34189a11a422c096909082bb441487b812d21fd04f690a8848820702dc09e40f7a1da43c40978f7c81ab42a484e812d216d02467cd812f2241007e004801f064e2e5a034d0790011007e08780090cce0024a54803710ba2fb40688ba10d82007c5ef85e7066e2f6406a806901fe3a2445d88870c5e18c4404819f216a217c5d890af2d2a1f12034cba11fae02440868bc900d62ec407b806881ab52143b38e05081e10d45d8401f803e0022048c103174100de5f9803700120244087805b1012077c32e8bd917422fb4b6e8be881231b1c0358fef021e03540ef80910b4e2e82048c6670122131c092810f01aa077c0ed815c806f00dc5f94021821e008201bc4b5001251bc40e881700d620e401b9390804f0344318401f80d626d45d8827f29a649941ad801f17e62eec0138ba0830f0e9c810418581ae01aa0c1c07b1ed506064238f6482ff024c32e84fe82f30374685841919fd030e061817882f705ec7b38f6d025a3da204cc043008e02620becf590c5a3da20bdc17b213e04bc855417b8272018c84d41798b06158a0bac64b001105ce2ed800882e3003c27f4167a6be4f040b04165a12a3dbc0f49036829b03f420640b580125a043ef94890caa02cc13f94d30cba059401a835b004200a4334883905a2053405a8df519ae37e440884f6829b37145ec8dcb197606a40a640b588ee059c67280b517e5059e0b3802719b9059e408800082cb00241ba86550cd21974a6980b3291236345e48d891b2200a41fc8d7282bb03447e541598cba199ca75414d8a76546c2434149a2463e7429b414580f63d62081c1030045018e29580628287174c03141418b8a018a09fc52900c504ee29380628273149403141378a46018a099c52100c504be28f8062825b147403141238a36018a08fc52d00c503061c880c081bf1b0406f40afa89e02ba048c10f012104160fc8104823b1c34116411b8c86099a066c0cd001104661e1800881db107420d8cfc81bb0dac5d540d5a9a605a2063c5c10cee16f205ac38d0832069c0ba96010a75029e0908d90812b54ec0b440898cce0022043c65d0dc61b84a1a4083adee1954a8c81da80f7021c031405d8b9a018a022c69f001100ee003805d0bb6037401d80070cd21224044805d000e215c37080dd02aa176c2ec94d7006a01ec30e9525008901ee24494b9000e52dc2448089000e01742ec80dd10ae2104035807b0bb603b40a7809500c6535c01a80c7010640b40534083818e001c02e85d900d601ec044848910ae176c06e80ed012a018ca6b803501aa020c053c65503b6029c05a81191ffe1474800411980be079c81584b92079029e05380b52102401425c805e81ab1f1405a80d501d2045e20e802881ab009480340b581aa018a03dc0890912017400388590f421b842ec80dd006a0554a0c814f266e08dc25681fb0caa042475b85f4808b011403d80b481db0124076410980da4a4499e81d881bb0374063800700ba1764044803509121b8442c88570f2a1e8400280a50d26185490a84e30bee05ac103807500d5037632a8006818f02242448a24814b38dc2b180c702b5025604a8006812f004c00d80b480f7065ca3980dd22cd016602c806280c30a0c0d4939680bb12240448a25000e52dc2cd94d70cd226d403584890caa539caa08061006a017442094d70212078c0cb807b0cce018c9af8c0d014901ee0f1819700f6199c031405d800e02243bf8655296e19a4333806b032e018c02e807b26be025a03dc02500f5045666381a91bad03b69a280ed09f9044e350800881cf018c37790a681a31414031405980b255d47bf852321e9030621595ba815b10ac06883ce812715640738062811b139c031c093001209fc00480d700c602cc056847f05ee065ca518655011902cea5b8008815b035c5f140abaa9a11c2031c00901260c44a8c80ab0caa5bdc6f38db70b222044000806326f21294194406380c63332049c0931b9902ae0498dcd01565bdc004847d0d4633345b880ad01660b84770914709de360a059cd51016652cc6c140b3801202ac5b896f7199a377c188854b1bcd02b60558b712dee33346ef80090622379ca4580cb0a6902ae004866917c65bdc188865508fa52d4a8c87c526f2076c6589036812731a40568d830156002419f80ab001219a405981d1012601aa059c0092ab60304055800903be36dc63494d70cd202cc6a88be3199a11d420d8548818302b46c1835d1aa20024a6b8c68815b02ac2598009061a31a2055cde7001203040898c69015600248958b711aa233340068be3047a02b2089c009064e31a2088c65d001102ae00480ab0bb2030400440ab8012035c32a94b7005e)))) (q (q (ReplayFast.packedGroup 6 0x3462001c1f103c20044007856300061a4a02ac6fb022213e2026c04d107a0882026c17300aa0132010c9fb0041015602a81f9038e010400e8065029e02a4156801f1082043c088809d014304846be8d91193e3634b708d88813b07840a781f510ad019602a81c7030a07e40e380410b8601940178cc701d235f42ad80df00f3043c08a4065800a00740ad93f7038e05cc042405582e6071c00e80a100ca015403c80858222211c09380f703164234b52812f030101e600e814f01d50156032801d02e6028400287850e661cd43968055003a0d4c0b9883d000a03cc0ad928709560d542358847021e035c0a6405582e6071c07f8005003a053c423802101ee0152032c1f901963182026c1c701fe1e14025c731043900160f881e102e6001406187050096043c287404b800a071c00e8155014a07bc0b9817b1082214a002c10f048a00140f78155029605cc00e95f5009602740a88111108e20f427180010dfe1c1c38687db01f61e143df804d00f201fc06b806480ff0a640fd404d85860d4c02680a710be0662025c0d702e6055412295f5000a1a3c0a5801f0222211c420807501c6012c0b58195019e085c3ed81310796021403f4245800a1a3c0f7815502e605eca118244813b1a3c04e42458a1e4714383801b022217da07dc22100b645da071c111021e1a3c04384e300e902763069164800b007434980050f2a00743498005013a038c0268ea51d3e0bac010409d8222091400e869308c611bc10a820f038e03ec18b82130056055406b801f032a02741238079049209d4234846d0422043c41e95c503b50926423846308da3c5a122c01d0d26118c2378215041e071c07d8317042607bc39a82690e7e091417380d7048f05cc34981ef02aa071c07c817a848b057cb6841ef838e05cc00e89b1289e474c02792cf0dfa07bc06181f10c161a4c107846308de273c18b959e847b40cc11e9030848306b40d38c02847f0234659423d824640ba11dd017023e3d3a07cc0f900d508c6118901e846b411c099904a84673d7c7ad813b1ec108c680d812d202908be00e935d04de05820c3c74f030d08b602e80228457011410a916e8117007404541c39baa02340204009838600220ccc1990011054e0a9800882b30564004408381060022084c1090011021e0438008845316740044227a9ca002205dc0bb001103860708008818b031400440db81b6002202bc0570011016e02d8008844b0c4400440bf817e0022111d2ef001108864ed8008843f094c004421da722002210dd46f00110866b768008802f005c004420dadd60022104cdc10011081ea568008840358d400441ffad0200220fed487001107ee99b800883f30ecc00441f7a6ca00220fac23b001107ce8fe800883e31b8400441ef8d3a00220f6c6c90011078e372800883c31b8c004419f8d4600220cdc141008103fe05e9352818f04b4b5240bd8076264a052c78b014902863ae92a707a60d4a047c0092aa201a6004869f0eb20282017c0bd022200240348009011e00246ee86bf01e603a46ea86250bce066c2568393266e067c07f808901a218c44af8889005e170c063415f8cbe002205ec0bd0011032e065814b230d032e0658155230d032e00485d90bb6032c32e85328197002400e815b019603cc66386c10416176402085db0b8600242ad86550cba08ac6eb8dd501a2179c34d808d02bd077e85f8fad0ae2427a006c00d0045033e349860f019d075eb5d800881db4124826812d20a1037607680dc80ef1d8c038d1c3003a01c403b41a180da056a0bfc81b2bb5058e00e804902c502ae0918f5c801b02cc095874103420024006918703ae54442c9948903be12941c1954f0d5a11f442b83bb0c3a02ac36286870f3e564c39b85b10cce019c8e292e502fd077e356847d10ae2114a8a41d78256002400684ae83431ab423e822f10ad050e0a18022812306840484163809e058a0ead52525c9074e2db90a3025a43020e8d031206a04b4817418ba206062c87e41cd803a02e20bcd2cb27e503de07b84b902a103de07b81792d4a04bc7b14179a1c25a9c87840ed81da05e20e5d0e11eea04e487241c38d3e4c9a003c1c31082001a0a9c7590f0a253441e81528393077c00441c78bb200220e1cb3f02e6070685090bf025a42b20dfc01d02c5050e0a18040837b3d140978fbe80bf017c7cc41b5836a43aa048c091223506ee89192fa80bf017c88c41b990be1d220dbd391000e178a0dacf7b025e43ba003d391000d054e4ed805b11d500e67b3813721350076059801d021e054a00ec01d007106ce7b3813b1ed9068e7aa81331ea1055e8019005023e3d2208bc157022e04fc09d8f8482af43dc7c180632209045e7bf811f21f102d6828813f2095017e097813f223d0076059801c806b002401a86fb0cce450c27f40358cce143a013c8470bb90076088801d022e18940a980090356055c05a803500be199c01383730366179c250884b03521af410585a1285a22e445d89511102221c0f68631025e0aac6158c41034630ca013c0b51a2a179c0d581a90d7a168445d8887004d06ce05a8dd4803b045c3128153001206ac0ab81a903c6007405a81b3036a077c08881db032e017c1388ff4836b045c05a8ddc836718940a98117036602d46ee81ab083202d400481df189d06ce05a8c40822f) (q (ReplayFast.packedGroup 6 0x44400a80b9000612941b89515099a02dc23c8006802b005441c81fe80c3081c23e85b102f10056100800301ae043c00f8089043200543e2816500c20514011401584321f1400180890bbe02e406b810f016e0afc15281070eda0052050c10f022248c495186ff0df623ac42481f3106901ee20495f6807f013401f81e70469012e068807b1ed100be025802e813b452c424408d8142023487f811f2201023609c81372209012e02593e503ca07ac09b9040809700bc05093e503ce3d840998f5c8087043c025402f808600bc80e8137203d012e06b8111014e023405a9429009602ac1f7914b008a0272057c06b02861e0a025c0bb0222029cb26808d016a012c99280af003d02ee088833b014d02d6a14810523ca120c06040af981a586402140ab88560f3a054c69322ca046c424402f808600bc08f901a811b043c05480db011902a60538111008a13ec06b906a811b0234053811101ae41ac2d1408d814e0444027944f09fe1bfc271810f01524b340f6808c81530844046c0d703b5012e0539325022206fc02784ff011a4b3c025408d8c7a55bc37d808c814f593406a404d809a08c2052c233016a018c08f9048814702ac7ad40a19f063e040998f84813b448c04dc1ed03c5022e045815c812f000c00e807180e206d201cc039024604fc7b4408b8116048c09d9100811f422c091908c811b000c0b184fe811743e409990f4810b192403bc04503c501c60388123027e3de2038cf77026e43a202dc1e103e25074029861b0b1e15fc06986930dfe016c0b5810b0bed01be42081b680cb07840f884fb09f2004437f86fd1442525202dc05302d6453ca394055a38a143c37d817080a34714287801b18fd013602681330276404a026d01d0246405a021c1a31ea500ee0218003003a043c0b38111031e0354423803b0336000c00e909d20fe423c25c81c28077000c00e810f02ce010c06a883d0002211c0c780452aa6023c111803b217241fc847885f2cd5010e001802182220074010818c80831d6439791df00ae46e201dcc610006007408781670282010401d8021031e035442396a48043000c0228223003a043c0b3811102c6056427f8021018900ee001801d09ca048c0c780d52d4e211c84640218006036c010803b04510086001804b0086051c0108111289e0352010c0030222036c8bf801d0e661e0442382290822035c08780b900d601040fb802106a60282025c04b0006024c01dc73d043900be09c81331ea500a65ca824118a900860379374800f065c03a4005810a4012001c1c702e6000c0148e1d036d000e014802f0006071c020800502e6007402a803b000e1d6402883190041001e0018029003a05cc00281c7008200bc02a803b000e013403281df018e0272026c003003a05cc00281c7008200bc01480550076001c0a7812b040a077c04e812d20f63e9c7ea804d20da18dc0e78321252a416a026d30d0646234c47780a2807700ec423817a807703dc0c5825d2d4a15c40de40298006071c05e91b923be12cc01d8119005205cc02d811302ee11847a092eb005e007470d80d7003e10740bd8189029e0fec1a7402f838e01040fc855b005e331c360820b00061ebc0b985c3009a01540878dd701a216e44a48111008237540e1869b0bce3c444874055800a05cc03b404d80aa071c0b991d303f2001400e8175015e09440264055838e05cc8e981f902e6375c0688005003a026c7d4907d20ba0ba401d8d4c809b27ec6a64003821e05cc02681c7000a00740888002809b00740b9804d00aa01c40bd814f011a001404580c30195022e00e8173009a022c02a8071012e05ec0a7808d064207c4090806f2c3a46c4154870f2d4a0294053880703a642ba053c173009a0154038801d0116025c0bd814f011a0484190961d05525a9408680a59fae04b47ed4097811a0154038804d03f205cc0178cc7021a05ec0a78fd7012e3f6a046c05500e201340b9817b03f2071c0b9808d014a04440e140a5829e015403896d8811b053c02a80712db202340a78173025a01340e98fda811b023400e814f06a601bc02a807101160134002817302565a9c846820529363ea483e90ab01ca4172046c05500e201340e3804102e605ec0a796d9011a04446c4408b809a029405480a7003e071c0b991d3000a007405d80110092014c0ad8a0b019e04a404580df005203844fd83e3019903860fc801d1a9a33cc6498193058e0a0436084d71a91037e0028a0b038e05cc8e9801d01be27ec61540df838e05cc8e980de8117001400e804902b60044054812900a6004c0e3817323a6080c045802901bf0f8c94540cf800a029405d8053141600740b9804d00aa071c8e98049015203cc60c81ed058e0b3442791b0819701fc09040bb838e05cc05d80a48187003c00d801d01c20f940d040a982e6071c00780ba814f00140e38173003a057c085800389f213ec37f86fd002617dc00140a580aa01340b980e700e300140b9807080ab05cc0e38055017a013402080a5000a05cc00e810f0135029600281df02e605ec0e0814f012e02767d485712135025e09681d31fa90216800812d1ffd01960ef90b5025a429a026c04d0eb608843af801d00ca053c1a981f9038e01040b9877f0222043c06b801f012e04240fb80a080cb01343ae81f9038e05cc00e877f010a) (ReplayFast.packedGroup 6 0x2c01e840b08be516a01ec0271082002c22e945a8073009c00580090112043c06b806d25f600c405b92cb224612b415687810efe5b8c0bf83408053043c04480272bea20f40048007005a05a401c8029011e069201cc009004e00e404480d7005a02dc41e8111016600ec15c8007021e05a4afa8841009200f40f3822d203618b48114049809e009a01dc5b125c900e60878089004e57d4004803900b201840f481e727ca3d440918f4e8073009c4208010804f0224004802701ae029c00f80530149009e0048089021e041c06a400b8012022408780d700d6002c01d80270092078401c810700a7045c0f481b31ed501260058089021e1d9c01d80270112043c0058e0501ae01ac0888049042207b400c4049881e00fe04f8dc5034e337201dc0892c9a002a01cc089021e002c8db935d01ae04440cf81e12a4a08bc0574027821e009c04495f50015009e00580090112043c0888027014a07c40f08e87003100be043816b2a5a04f2013c00b021e041a005c0890156002c00480270479007600e82bf016d00a68219041024640fa013c039107a02ac00580d700d6043c01f8053007601940248027081e00a2013c0890012001c087816900aa035c08881cf055a2fac01381350a6200ba02ac059012212e404b4049907a21040048011009100ee0038089021e015401d816880ab035c0358089022206a40d6805500ca08fc66b40658156067202ac039107a210400581c5044d014e01c804f90823822024c0490c5a43d40f39012809343ec0f39018807f02ac0ce80d700d6001c03c40398156002404480d4806b079c0e8400b8156002a006c1e103e2043c08880a88017035c03580090112043c006806d005a4bec05b803123464b2c0239123095a282c01a80d5108220f415f800b055a050c205905f007202640c380f11f3d00e606b806b0222009201ac08901ae02dc0048111011600bc0058024805f40448068123201d00b600380890075003606b806b00120224006801d037e05840d780390f05004606b8111016638240cb400d81ae01ac04481430306008a005c83d1082009c12182a1032100260058089021e035c088800904a2016c0068011005e01bc0164033853e40f2017c06b2d3601d2016c00903c207c4005810f022215fc349802d002617dca9687d3109100b6004800b03e207842bf86930222035c0878089001a004402d800309fe1bfc2fb8021803602c400bc075003d00460f081f1224613fc27d86ff0afe00b2006c00903c207c40058089021e044400684ad047207ec00880650afe02a2008c1e103e2000c04481112326049c399857f28be1a4c2718707023a1e12006c00903e2000c044810f01ae044400680352325003606b80890012000c0f880210016016c0888033141609440069429000e043c00b802f007e0044007906b2dd100fe00481e10112043c06b811109fe452c27d88490afe17247e8899100e6525a017d13d03ee07d41048465020241aca408b2b06fe03740e54021809217ba00bc00901120444a14810f01ae0b241668017004207dc835926901390086001808902222754424945f2295005e19e82088013035c087802f001207b40108017006b41ac11b82390962517a00bc11101ae043c044800b005e005c00481ed006a00840069429000e13fc8a594eb09f61bec1e7803f009e4c2c43f8101070a008c9e98102809f02c404680dd05920b348d8833d00fd00fe02286ff03da161c9668a7709c617dc25895e7046d005e0f6942900a64d848f984ff29d61bfc00b94332599005e0229327002e1174a6f81fd032d002601781ed006a00840448111001100d6044811100ee049a004c009009207b4256823903f650a4021857528bd0026a7584fb043e02fc004402f804200bc02780492b563bd4011402f81120444017402181120082017d4eb22960872005c00b01ae512c04481112852043c10881db08c611b41e48e871ce23a7c5e78ea8802b000c0b48e8700fa3aca005c46304220224088810f01ae0054891800a802b118c234846d081a20e4113400d821e044401a40078112043c088802f00aa024c0e6800d002a001c044803f0149024e017810f011257d201fc02f039a003400a800701ae043c00f8089022207fc0598841022e079c0f4803f27ca01ee7a7813b1ea900fe2d891c4805f07340068007005e00fc049406180c241240d88f5e80c3028c09b813f208d00be017803f908207fa017c089022250a40e6800d002a001c06b810f003e00bc029936109fe212401f9519044a172201fc197248e11e491f403d807e01848298ffb2092417c82a87cb0bfe00f2030c02502463fda01fc0251ff1003605c807b0112035c05b8007021e007c0888371057e003401f80a1020e02d201fc19f00c10036006810f0112035c05b82bf022207540838015000e035c00f8089022247b4918804d0116079c01f80ed0276048c827407b81ae0054044807b016d02d60cb8083804a013203dc0b9054a01ea00ac00701ae043c0448111002a020c0f684a70172078c266801d008a117c05b80312d36191c15f80d48107448c0ed80fd0fd24bea00ac0d70106001c044810f022202e400a801d032e02bc02281e303da52240ed400788fe001c08780d7099a528c25381da8157000c0eb4015821e035c7ab836503b5001e06b801f0112))) (q (ReplayFast.packedGroup 5 0x608880d7021e02240f881e1000200140838003238a003c28786fb09fe01444238581002a1a4a001d1c5001e006410a820f042603e4a92802a8003000c00288470112035c000800702f6512c02d4007800a022406b8111016e10fc01d4001800a20fc0008003108a022408780d7000e002405b843f088a0ad40b4800b0c5a400485880ef20b9002e7f9903901de409a004c007000a20fc00081e10006211c044810f01ae04440bd8251012a05f400f80c9027203d2003c003022202240028847000e05ec42282510439001e0028089021e035c05b843500610016044810f01ae0444004800b004e000c003801b002a00342af801702f60754002801d00624bec0098047021209e40568025003d007608880d70112006c0138003000e002400b817b03aa007200bc10f0112006c06b8111020e59348e29525002d005675c8ead025a018c75981071c310036003800b004e07c40228089021e0444349800d002a014400ec0070012022406b8189000a00d400f401b801655340134015804e07c400580450d26001c0878111005d001e0138015021e0224afa8007000605a406b8023003d005600d8015004e000c04480d704f207dc00d80150016009c0018089021e035c05b82790072042200dc83d021e022401395f5000e000c0b4800901ae000400d8151037600ca00dc0d7003e009c41e80d7000e006c11080150002043c04495f5000605a40148021003a008a014c0070016009c00a8003136a0a8a010c1251fa606e4842401581ae02240138003003600543a281f1021e210441e839b023a0084b4980290022005a014c01d055a0d341a9402183b608340ee4015907a006c08780890016009cafa8841000e035c01080150b020872011c04b004500860878089004e000c06b81110d1a1a3c27185f7010e004c010401583e2000c022869304560844234821308de00548b594c903b1006e08780890016009cafa883d03e2000c0228009000e035c3ac8153008200a43e291810f7e157c2d2801b0d2608ac1088469041e118c00a916b049e4d8c0a4401b801601140048089004e01043ac80290f7e157c2d29181021e000c06b81110d1e138c2fb808700364b2c00b40298112002c013804102a61e043ac883d03e20114004810f01ae044442e8057043603ec01b87c308d2157cacb85a501c617dc00d932a804f035c00f802d00160114087802901ae009c04d81da807307b4108804502de05b4af28066804f0224004810f004e57d40148039012201640058007039200f40248281054e01a403884b901d2008c02e805e8093009c01e875f011200240059353010900f6013883d1082) (q (ReplayFast.packedGroup 2 0x48c40ab4003800a21147048011016606ac00088470112043c0888003000e041c0414007800e009403d4007810204fc012823a800706ac000819d000600144228e09002202cc0898001107e211c044810f022200940268ffb1c0a036401f4003800200144238089021e035c9c580428003001400088450439) (ReplayFast.packedGroup 0 0x1000a21144238089022206ac059821d0022382400180250e72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41259 : (runProg 6 (evenMask 217) (s41259,get4 s41259 0) p41259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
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
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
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
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h56 h80 h103 h108 h120 h124 h126 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s41259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z2988 124),(R (R Z7193 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u108 Z606 108),Z4087,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1401,(R Z5066 u14 14),Z1401,Z1401⟩,⟨(R Z2157 u44 44),Z5879,(R Z2157 u44 44),(R Z2157 u44 44)⟩⟩,⟨⟨Z141,Z3324,(R (R Z7428 u16 16) u80 80),Z141⟩,⟨Z967,Z4382,Z967,Z967⟩,⟨(R u93 Z1531 93),(R Z5194 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2314 109),Z6218,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z308,Z3575,Z7699,Z308⟩,⟨Z1125,Z4750,Z1125,Z1125⟩,⟨Z1763,(R Z5342 u20 20),Z1763,Z1763⟩,⟨(R u113 Z2509 113),Z6478,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z495,Z3765,Z495,Z495⟩,⟨(R Z1249 u120 120),(R (R Z4900 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1953,Z5542,Z1953,Z1953⟩,⟨(R u124 Z2669 124),Z6830,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3032 124),Z7269,(R u65 Z28 65)⟩,⟨(R Z721 u80 80),(R Z4150 u14 14),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5090 u14 14),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2182,Z5994,Z2182,Z2182⟩⟩,⟨⟨Z179,Z3378,(R (R Z7448 u16 16) u80 80),Z179⟩,⟨Z1019,Z4496,Z1019,Z1019⟩,⟨(R u29 Z1569 29),Z5234,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6295 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z348 u103 103),Z3618,(R Z7775 u128 128),(R Z348 u103 103)⟩,⟨Z1148,Z4772,Z1148,Z1148⟩,⟨Z1824,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1824,Z1824⟩,⟨(R u49 Z2526 49),Z6578,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z513,Z3842,Z513,Z513⟩,⟨Z1309,(R (R Z4933 u56 56) u120 120),Z1309,Z1309⟩,⟨Z1973,Z5619,Z1973,Z1973⟩,⟨(R u126 Z2769 126),(R Z6916 u128 128),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 (R u108 Z3092 108) 124),Z7344,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4216,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 Z1455 124),(R Z5116 u14 14),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2230,Z6070,Z2230,Z2230⟩⟩,⟨⟨(R u65 Z226 65),Z3467,(R (R Z7475 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1035,Z4567,Z1035,Z1035⟩,⟨(R Z1630 u16 16),Z5261,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6341 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3674,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1183,Z4804,Z1183,Z1183⟩,⟨(R u108 Z1853 108),(R (R Z5439 u56 56) u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2558 113),Z6694,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z543,Z3884,Z543,Z543⟩,⟨Z1348,Z4967,Z1348,Z1348⟩,⟨(R u39 Z2002 39),(R (R Z5689 u56 56) u120 120),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2835 u120 120),Z6987,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3232,(R (R Z7405 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z923,(R (R (R Z4298 u20 20) u56 56) u120 120),Z923,Z923⟩,⟨(R u93 Z1486 93),(R (R (R Z5144 u14 14) u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6134,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨Z284,Z3534,Z7634,Z284⟩,⟨Z1095,(R (R Z4680 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5303 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u108 Z2466 108),Z6402,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z404 u80 80),Z3722,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1209,Z4839,Z1209,Z1209⟩,⟨(R u109 Z1906 109),(R (R Z5495 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6773,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z564,Z4023,Z564,Z564⟩,⟨Z1374,Z5011,Z1374,Z1374⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5770 u56 56) u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2956,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2956,Z2956⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2999,(R (R Z7200 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z618,Z4119,Z618,Z618⟩,⟨Z1407,(R (R Z5073 u14 14) u20 20),Z1407,Z1407⟩,⟨(R Z2162 u44 44),Z5915,(R Z2162 u44 44),(R Z2162 u44 44)⟩⟩,⟨⟨(R Z162 u20 20),Z3335,(R (R (R Z7433 u16 16) u80 80) u128 128),(R Z162 u20 20)⟩,⟨Z971,(R (R Z4408 u56 56) u120 120),Z971,Z971⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5207 u20 20),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2319 109),Z6238,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u39 Z315 39),Z3582,(R Z7711 u128 128),(R u39 Z315 39)⟩,⟨Z1133,(R Z4754 u14 14),Z1133,Z1133⟩,⟨Z1799,(R Z5351 u20 20),Z1799,Z1799⟩,⟨(R u113 Z2513 113),Z6498,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z499,Z3794,Z499,Z499⟩,⟨(R Z1253 u120 120),(R Z4907 u14 14),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1960,(R (R Z5568 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z6839,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3037,(R (R Z7294 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z746 u16 16),(R Z4163 u14 14),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1442,(R Z5096 u14 14),Z1442,Z1442⟩,⟨Z2204,Z6022,Z2204,Z2204⟩⟩,⟨⟨Z184,Z3413,(R (R Z7453 u16 16) u80 80),Z184⟩,⟨Z1023,Z4516,Z1023,Z1023⟩,⟨(R u93 Z1583 93),Z5241,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6306 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z352 u103 103),Z3633,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1160,Z4783,Z1160,Z1160⟩,⟨Z1831,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1831,Z1831⟩,⟨(R u49 Z2530 49),Z6594,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z519,Z3850,Z519,Z519⟩,⟨Z1322,(R Z4940 u20 20),Z1322,Z1322⟩,⟨(R u39 Z1983 39),(R (R Z5643 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2779,(R (R Z6937 u16 16) u80 80),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u124 Z3100 124) u128 128),Z7354,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4236,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u124 Z1459 124),(R Z5121 u14 14),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2241,Z6090,Z2241,Z2241⟩⟩,⟨⟨Z244,Z3493,(R (R Z7481 u16 16) u80 80),Z244⟩,⟨Z1039,Z4595,Z1039,Z1039⟩,⟨(R Z1653 u80 80),Z5268,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2412 109),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z382,Z3682,Z382,Z382⟩,⟨Z1191,Z4814,Z1191,Z1191⟩,⟨Z1857,(R (R Z5450 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u49 Z2578 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z550,(R Z3979 u14 14),Z550,Z550⟩,⟨Z1354,(R (R Z4975 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u39 Z2034 39),(R (R Z5698 u56 56) u120 120),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2893,Z7057,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3257,(R (R (R Z7410 u16 16) u80 80) u128 128),(R u1 Z104 1)⟩,⟨Z927,Z4318,Z927,Z927⟩,⟨(R u93 Z1491 93),(R (R (R Z5153 u14 14) u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6154,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z288,Z3543,Z7643,Z288⟩,⟨Z1107,(R (R Z4696 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1729,(R Z5314 u20 20),Z1729,Z1729⟩,⟨(R u49 Z2492 49),Z6426,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3737,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1227 u20 20) u56 56),Z4849,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1931,Z5515,Z1931,Z1931⟩,⟨(R u113 Z2616 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z573,(R (R Z4033 u56 56) u120 120),Z573,Z573⟩,⟨Z1383,(R (R Z5038 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u45 Z2089 45),Z5796,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2971 u62 62),(R Z7117 u128 128),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3018,Z7240,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4128 u14 14) u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1411,(R (R Z5077 u14 14) u20 20),Z1411,Z1411⟩,⟨Z2170,Z5954,Z2170,Z2170⟩⟩,⟨⟨(R Z166 u20 20),Z3353,(R (R Z7438 u16 16) u80 80),(R Z166 u20 20)⟩,⟨Z983,Z4443,Z983,Z983⟩,⟨(R u29 Z1555 29),Z5215,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2326 109),Z6254,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z328,Z3594,Z7737,Z328⟩,⟨Z1139,(R Z4758 u14 14),Z1139,Z1139⟩,⟨(R Z1813 u103 103),(R Z5362 u20 20),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),Z6535,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z504,Z3800,Z504,Z504⟩,⟨(R u93 Z1281 93),(R Z4912 u14 14),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1965,(R (R Z5583 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u113 Z2720 113),Z6848,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3044,(R (R Z7298 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z767,(R (R (R Z4175 u14 14) u56 56) u120 120),Z767,Z767⟩,⟨(R u124 Z1446 124),(R Z5103 u14 14),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2211 u44 44),(R (R Z6042 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨Z189,Z3427,(R (R Z7458 u16 16) u80 80),Z189⟩,⟨Z1027,Z4536,Z1027,Z1027⟩,⟨(R u93 Z1593 93),Z5248,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z357,Z3641,Z357,Z357⟩,⟨Z1170,(R Z4789 u20 20),Z1170,Z1170⟩,⟨Z1845,Z5422,Z1845,Z1845⟩,⟨(R u113 Z2550 113),Z6618,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z525,Z3861,Z525,Z525⟩,⟨Z1330,(R (R (R Z4948 u20 20) u56 56) u120 120),Z1330,Z1330⟩,⟨(R u39 Z1990 39),(R (R Z5659 u56 56) u120 120),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u39 Z2801 39),(R (R Z6942 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z3201 126),Z7371,(R u65 Z69 65)⟩,⟨(R Z904 u20 20),Z4251,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1473 29),(R Z5129 u14 14),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2272 108),Z6107,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R Z268 u14 14),Z3500,(R (R Z7486 u16 16) u80 80),(R Z268 u14 14)⟩,⟨(R u29 Z1044 29),(R (R Z4607 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5279,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2433 u103 103),Z6358,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z389,Z3708,Z389,Z389⟩,⟨Z1196,Z4820,Z1196,Z1196⟩,⟨(R u108 Z1861 108),(R (R Z5469 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2588 49),Z6755,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z556,Z3991,Z556,Z556⟩,⟨Z1358,(R (R Z4987 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2041,Z5719,Z2041,Z2041⟩,⟨(R u113 Z2921 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3261 u125 125) u128 128),(R (R Z7415 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z931,Z4334,Z931,Z931⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5164 u14 14),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2298 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z293,Z3550,(R Z7659 u128 128),Z293⟩,⟨Z1114,(R (R Z4720 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1736,(R Z5320 u20 20),Z1736,Z1736⟩,⟨(R u49 Z2499 49),Z6442,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z455,Z3756,Z455,Z455⟩,⟨Z1232,(R (R Z4864 u56 56) u120 120),Z1232,Z1232⟩,⟨Z1943,Z5523,Z1943,Z1943⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6791 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4047,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1389,(R (R Z5047 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u109 Z2121 109),(R (R Z5807 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2976 124),(R Z7151 u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3028 124),Z7255,(R u65 Z24 65)⟩,⟨Z715,(R Z4136 u14 14),Z715,Z715⟩,⟨Z1416,(R (R (R (R Z5084 u14 14) u20 20) u56 56) u120 120),Z1416,Z1416⟩,⟨(R u108 Z2176 108),(R (R Z5970 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩⟩,⟨⟨Z174,Z3366,(R (R (R Z7443 u16 16) u80 80) u128 128),Z174⟩,⟨Z988,Z4470,Z988,Z988⟩,⟨(R u29 Z1565 29),Z5226,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2331 45),Z6278,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z334,Z3614,Z7744,Z334⟩,⟨Z1144,(R Z4768 u20 20),Z1144,Z1144⟩,⟨Z1818,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1818,Z1818⟩,⟨Z2522,Z6554,Z2522,Z2522⟩⟩,⟨⟨Z509,Z3816,Z509,Z509⟩,⟨(R u93 Z1293 93),Z4923,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,Z5599,Z1969,Z1969⟩,⟨Z2753,Z6859,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 (R u108 Z3081 108) 124),(R (R Z7304 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z773 u80 80),Z4194,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1450,(R Z5109 u14 14),Z1450,Z1450⟩,⟨(R u108 Z2220 108),Z6054,(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨Z193,Z3462,(R (R Z7464 u16 16) u80 80),Z193⟩,⟨Z1031,(R (R Z4540 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1624,Z5253,Z1624,Z1624⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6326 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z365,Z3651,Z365,Z365⟩,⟨Z1177,Z4799,Z1177,Z1177⟩,⟨(R u108 Z1849 108),Z5432,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2554 113),Z6662,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z533,Z3880,Z533,Z533⟩,⟨Z1341,Z4960,Z1341,Z1341⟩,⟨(R u39 Z1998 39),Z5671,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u39 Z2807 39),Z6951,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7399 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z908,(R Z4265 u20 20),Z908,Z908⟩,⟨(R u29 Z1477 29),(R Z5137 u14 14),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6118,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩⟩,⟨⟨Z276,Z3506,Z7517,Z276⟩,⟨(R u93 Z1077 93),(R (R Z4659 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5297,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6382,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨Z398,Z3716,Z398,Z398⟩,⟨Z1200,Z4827,Z1200,Z1200⟩,⟨Z1867,Z5480,Z1867,Z1867⟩,⟨(R u113 Z2602 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z560,Z4010,Z560,Z560⟩,⟨Z1365,(R (R Z4998 u56 56) u120 120),Z1365,Z1365⟩,⟨Z2071,Z5742,Z2071,Z2071⟩,⟨(R u113 Z2934 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3317,(R (R Z7423 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z936,(R (R Z4354 u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1527 93),(R Z5182 u14 14),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2306 45),Z6198,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z297,Z3568,Z7691,Z297⟩,⟨Z1119,Z4737,Z1119,Z1119⟩,⟨Z1759,(R Z5331 u20 20),Z1759,Z1759⟩,⟨(R u49 Z2505 49),Z6462,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z486,Z3761,Z486,Z486⟩,⟨Z1239,(R (R Z4885 u56 56) u120 120),Z1239,Z1239⟩,⟨Z1948,Z5535,Z1948,Z1948⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6820,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u108 Z595 108),Z4066,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1394,(R Z5060 u14 14),Z1394,Z1394⟩,⟨Z2136,(R (R Z5849 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7179,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 Z2989 126),(R (R Z7194 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u108 Z607 108),(R (R Z4106 u56 56) u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1402,(R Z5067 u14 14),Z1402,Z1402⟩,⟨(R Z2158 u44 44),Z5883,(R Z2158 u44 44),(R Z2158 u44 44)⟩⟩,⟨⟨Z146,Z3325,(R (R Z7429 u16 16) u80 80),Z146⟩,⟨Z968,Z4384,Z968,Z968⟩,⟨(R u93 Z1532 93),(R Z5197 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2315 109),(R Z6229 u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u39 Z309 39),Z3578,(R Z7704 u128 128),(R u39 Z309 39)⟩,⟨Z1128,(R Z4751 u14 14),Z1128,Z1128⟩,⟨Z1765,(R Z5345 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z6482,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z496,Z3767,Z496,Z496⟩,⟨(R Z1250 u120 120),(R Z4904 u14 14),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1954,(R (R Z5547 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u124 Z2674 124),Z6831,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3033 124),Z7270,(R u65 Z29 65)⟩,⟨Z722,(R Z4151 u14 14),Z722,Z722⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5091 u14 14),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2187,Z5998,Z2187,Z2187⟩⟩,⟨⟨Z180,Z3382,(R (R Z7449 u16 16) u80 80),Z180⟩,⟨Z1020,(R (R Z4498 u56 56) u120 120),Z1020,Z1020⟩,⟨(R u93 Z1580 93),Z5235,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2359 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z349 u103 103),Z3619,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1154,Z4773,Z1154,Z1154⟩,⟨Z1825,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1825,Z1825⟩,⟨(R u49 Z2527 49),Z6582,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z515,Z3843,Z515,Z515⟩,⟨Z1311,Z4936,Z1311,Z1311⟩,⟨Z1974,(R (R Z5621 u56 56) u120 120),Z1974,Z1974⟩,⟨Z2770,(R (R Z6932 u16 16) u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3093 124),Z7345,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4219,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1456,(R Z5117 u14 14),Z1456,Z1456⟩,⟨Z2231,Z6078,Z2231,Z2231⟩⟩,⟨⟨(R u65 Z227 65),Z3488,(R (R Z7477 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1036,(R (R Z4575 u56 56) u120 120),Z1036,Z1036⟩,⟨(R Z1631 u16 16),Z5262,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u45 Z2398 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3675,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1184,Z4806,Z1184,Z1184⟩,⟨Z1854,Z5442,Z1854,Z1854⟩,⟨Z2575,(R (R Z6716 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z544,Z3885,Z544,Z544⟩,⟨Z1349,Z4968,Z1349,Z1349⟩,⟨Z2030,Z5692,Z2030,Z2030⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6991 u128 128),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3234,(R (R Z7406 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z924,(R (R (R Z4300 u20 20) u56 56) u120 120),Z924,Z924⟩,⟨(R u93 Z1487 93),(R Z5147 u14 14),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2283 108),Z6138,(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨Z285,Z3536,Z7635,Z285⟩,⟨Z1096,Z4691,Z1096,Z1096⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5306,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 Z2472 108),Z6410,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z405 u80 80),Z3724,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1215,Z4840,Z1215,Z1215⟩,⟨(R Z1920 u103 103),(R (R Z5499 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z565,Z4027,Z565,Z565⟩,⟨Z1377,(R (R Z5017 u56 56) u120 120),Z1377,Z1377⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5775 u56 56) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7091,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3011,(R (R (R Z7201 u16 16) u80 80) u128 128),(R u1 Z14 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4122 u14 14),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1408,(R (R Z5074 u14 14) u20 20),Z1408,Z1408⟩,⟨(R u108 Z2164 108),Z5935,(R u108 Z2164 108),(R u108 Z2164 108)⟩⟩,⟨⟨Z163,Z3339,(R (R Z7434 u16 16) u80 80),Z163⟩,⟨Z972,Z4422,Z972,Z972⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5208,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2321 109),Z6242,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z317,Z3585,(R Z7722 u128 128),Z317⟩,⟨Z1134,(R Z4755 u14 14),Z1134,Z1134⟩,⟨Z1800,(R Z5352 u20 20),Z1800,Z1800⟩,⟨(R u113 Z2514 113),Z6502,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z501,Z3795,Z501,Z501⟩,⟨Z1254,(R Z4909 u14 14),Z1254,Z1254⟩,⟨Z1961,Z5571,Z1961,Z1961⟩,⟨(R u113 Z2713 113),Z6840,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3038,(R (R Z7295 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z747 u16 16),(R Z4167 u14 14),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u124 Z1443 124),(R (R (R Z5098 u14 14) u56 56) u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2207,Z6030,Z2207,Z2207⟩⟩,⟨⟨Z186,Z3415,(R (R Z7455 u16 16) u80 80),Z186⟩,⟨Z1024,Z4519,Z1024,Z1024⟩,⟨(R u93 Z1590 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z353,Z3635,Z353,Z353⟩,⟨Z1165,(R Z4784 u20 20),Z1165,Z1165⟩,⟨Z1834,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1834,Z1834⟩,⟨(R u49 Z2531 49),Z6606,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z520,Z3852,Z520,Z520⟩,⟨Z1323,(R Z4941 u20 20),Z1323,Z1323⟩,⟨(R u39 Z1984 39),(R (R Z5649 u56 56) u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u126 Z2780 126),(R (R Z6938 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 (R u29 Z3121 29) 45),Z7356,(R u65 Z66 65)⟩,⟨Z883,(R (R Z4238 u56 56) u120 120),Z883,Z883⟩,⟨(R u29 Z1468 29),(R (R (R Z5123 u14 14) u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2269 108),Z6094,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨Z247,Z3495,(R (R (R Z7482 u16 16) u80 80) u128 128),Z247⟩,⟨Z1040,Z4599,Z1040,Z1040⟩,⟨(R Z1654 u128 128),Z5271,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2420 109),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z383,Z3684,Z383,Z383⟩,⟨Z1192,Z4816,Z1192,Z1192⟩,⟨(R u108 Z1858 108),Z5453,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2579 49),Z6750,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z551,Z3983,Z551,Z551⟩,⟨Z1355,Z4979,Z1355,Z1355⟩,⟨(R u39 Z2035 39),(R (R Z5704 u56 56) u120 120),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2895 49),Z7059,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3258 u125 125) u128 128),(R (R Z7411 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z928,Z4319,Z928,Z928⟩,⟨(R u93 Z1493 93),(R Z5158 u14 14),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6158,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z289,Z3545,Z7644,Z289⟩,⟨Z1108,Z4707,Z1108,Z1108⟩,⟨Z1730,(R Z5316 u20 20),Z1730,Z1730⟩,⟨(R u49 Z2493 49),Z6430,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3738,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1228,Z4850,Z1228,Z1228⟩,⟨Z1936,(R (R Z5517 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u113 Z2617 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z579,(R (R Z4034 u56 56) u120 120),Z579,Z579⟩,⟨Z1384,Z5042,Z1384,Z1384⟩,⟨(R u109 Z2110 109),(R (R Z5798 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7120,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3020 u60 60),Z7248,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4130 u14 14),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1412,(R (R Z5078 u14 14) u20 20),Z1412,Z1412⟩,⟨(R u108 Z2173 108),Z5958,(R u108 Z2173 108),(R u108 Z2173 108)⟩⟩,⟨⟨(R Z167 u20 20),Z3355,(R (R Z7439 u16 16) u80 80),(R Z167 u20 20)⟩,⟨Z984,Z4452,Z984,Z984⟩,⟨(R u29 Z1556 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6258,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z329,Z3595,Z7739,Z329⟩,⟨Z1140,(R Z4761 u14 14),Z1140,Z1140⟩,⟨(R Z1814 u103 103),(R Z5363 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),Z6538,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z506,Z3811,Z506,Z506⟩,⟨(R u93 Z1286 93),(R Z4914 u14 14),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,Z5589,Z1966,Z1966⟩,⟨(R Z2731 u125 125),Z6850,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3045,(R (R Z7299 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z768,(R (R (R Z4176 u14 14) u56 56) u120 120),Z768,Z768⟩,⟨Z1447,(R Z5104 u14 14),Z1447,Z1447⟩,⟨(R Z2212 u44 44),(R (R Z6043 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z190,Z3434,(R (R Z7459 u16 16) u80 80),Z190⟩,⟨Z1028,(R (R Z4537 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u93 Z1594 93),Z5249,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6314 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z359,Z3642,Z359,Z359⟩,⟨Z1172,(R Z4792 u20 20),Z1172,Z1172⟩,⟨(R u108 Z1846 108),Z5424,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2551 113),Z6622,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z528,Z3866,Z528,Z528⟩,⟨Z1331,(R Z4951 u20 20),Z1331,Z1331⟩,⟨(R u39 Z1994 39),Z5662,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2802,(R (R Z6944 u16 16) u80 80),Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7374,(R u65 Z70 65)⟩,⟨(R Z905 u20 20),(R Z4254 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1474 29),(R Z5131 u14 14),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2273 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨(R Z269 u14 14),Z3501,(R (R (R Z7487 u16 16) u80 80) u128 128),(R Z269 u14 14)⟩,⟨(R u29 Z1050 29),(R (R Z4608 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5281 u56 56) u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2435,Z6362,Z2435,Z2435⟩⟩,⟨⟨Z391,Z3710,Z391,Z391⟩,⟨Z1197,(R (R Z4822 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u108 Z1862 108),Z5474,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2589 49),Z6756,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z557,Z3992,Z557,Z557⟩,⟨Z1359,Z4991,Z1359,Z1359⟩,⟨Z2043,(R (R Z5721 u56 56) u120 120),Z2043,Z2043⟩,⟨(R u113 Z2927 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3263 u125 125),(R (R Z7419 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z932,Z4336,Z932,Z932⟩,⟨(R u29 Z1501 29),(R Z5172 u14 14),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),Z6178,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z294,Z3563,Z7665,Z294⟩,⟨Z1116,(R Z4733 u14 14),Z1116,Z1116⟩,⟨Z1737,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2500 49),Z6450,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z459,Z3758,Z459,Z459⟩,⟨Z1233,Z4869,Z1233,Z1233⟩,⟨Z1945,(R (R Z5528 u56 56) u120 120),Z1945,Z1945⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z6792 u16 16) u80 80) u128 128),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4050 u14 14),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1390,(R (R Z5053 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u109 Z2122 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z2978 126),(R (R Z7173 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3029 124),Z7257,(R u65 Z25 65)⟩,⟨(R Z718 u80 80),(R Z4138 u14 14),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1419,(R (R Z5087 u14 14) u20 20),Z1419,Z1419⟩,⟨(R u108 Z2177 108),Z5974,(R u108 Z2177 108),(R u108 Z2177 108)⟩⟩,⟨⟨Z175,Z3372,(R (R Z7444 u16 16) u80 80),Z175⟩,⟨Z1016,Z4479,Z1016,Z1016⟩,⟨(R u29 Z1566 29),Z5229,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),Z6282,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z340,Z3615,(R Z7747 u128 128),Z340⟩,⟨Z1145,Z4769,Z1145,Z1145⟩,⟨Z1819,(R Z5373 u20 20),Z1819,Z1819⟩,⟨(R u49 Z2523 49),Z6558,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z510,Z3823,Z510,Z510⟩,⟨(R u93 Z1299 93),Z4924,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1970,(R (R Z5604 u56 56) u120 120),Z1970,Z1970⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6862 u128 128),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3082 124),(R (R Z7305 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z774 u80 80),Z4196,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1451,(R (R (R Z5111 u14 14) u56 56) u120 120),Z1451,Z1451⟩,⟨(R u108 Z2223 108),Z6058,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3463,(R (R Z7466 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1032,Z4551,Z1032,Z1032⟩,⟨(R Z1627 u16 16),(R (R Z5254 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2394 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z366,Z3656,Z366,Z366⟩,⟨Z1179,Z4800,Z1179,Z1179⟩,⟨Z1850,Z5434,Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z6666,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z536,Z3881,Z536,Z536⟩,⟨Z1343,(R (R Z4962 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u39 Z1999 39),Z5674,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2828,(R Z6958 u128 128),Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 (R Z3209 u125 125) 126),(R (R Z7401 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z920,(R Z4274 u20 20),Z920,Z920⟩,⟨(R u29 Z1483 29),(R Z5139 u14 14),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6122,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨Z277,Z3527,Z7570,Z277⟩,⟨(R u93 Z1082 93),Z4671,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5298,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2459 u16 16),Z6386,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R Z400 u80 80),Z3718,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1201,(R (R Z4834 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5488,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2603 113),Z6769,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z561,Z4012,Z561,Z561⟩,⟨Z1368,Z5003,Z1368,Z1368⟩,⟨Z2074,(R (R Z5743 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u113 Z2939 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3318,(R (R Z7424 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z957 u20 20),(R (R Z4356 u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1528 93),(R (R (R Z5183 u14 14) u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2308 45),Z6202,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z298,Z3569,Z7695,Z298⟩,⟨Z1121,Z4738,Z1121,Z1121⟩,⟨Z1760,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2506 113),Z6470,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z488,Z3762,Z488,Z488⟩,⟨Z1241,Z4888,Z1241,Z1241⟩,⟨Z1949,Z5536,Z1949,Z1949⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6821,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u108 Z600 108),Z4070,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1395,(R Z5061 u14 14),Z1395,Z1395⟩,⟨Z2144,(R (R Z5853 u56 56) u120 120),Z2144,Z2144⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7180,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u126 Z2990 126),(R (R Z7196 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R u108 Z611 108),(R (R Z4107 u56 56) u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1403,(R (R (R Z5069 u14 14) u56 56) u120 120),Z1403,Z1403⟩,⟨(R Z2159 u44 44),Z5899,(R Z2159 u44 44),(R Z2159 u44 44)⟩⟩,⟨⟨Z148,Z3328,(R (R Z7430 u16 16) u80 80),Z148⟩,⟨Z969,(R (R Z4405 u56 56) u120 120),Z969,Z969⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5198 u20 20),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2317 109),(R Z6231 u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u39 Z310 39),Z3579,Z7706,(R u39 Z310 39)⟩,⟨Z1131,(R (R Z4752 u14 14) u20 20),Z1131,Z1131⟩,⟨(R u39 Z1770 39),(R Z5346 u20 20),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2511 113),Z6486,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z497,Z3773,Z497,Z497⟩,⟨(R Z1251 u120 120),(R (R Z4905 u14 14) u20 20),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1956,Z5552,Z1956,Z1956⟩,⟨(R Z2677 u120 120),Z6833,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3034 124),(R Z7282 u128 128),(R u65 Z30 65)⟩,⟨Z724,(R Z4156 u14 14),Z724,Z724⟩,⟨Z1440,(R Z5093 u14 14),Z1440,Z1440⟩,⟨Z2189,Z6010,Z2189,Z2189⟩⟩,⟨⟨Z181,Z3395,(R (R Z7451 u16 16) u80 80),Z181⟩,⟨Z1021,(R (R Z4500 u56 56) u120 120),Z1021,Z1021⟩,⟨(R u93 Z1581 93),Z5236,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6302 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z350 u103 103),Z3620,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1155,Z4774,Z1155,Z1155⟩,⟨Z1828,(R Z5402 u20 20),Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z6586,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z517,Z3845,Z517,Z517⟩,⟨Z1318,(R Z4938 u20 20),Z1318,Z1318⟩,⟨Z1975,(R (R Z5634 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u126 Z2777 126),(R (R Z6934 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 (R u108 Z3094 108) 124),(R Z7352 u128 128),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4227,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1457 124),(R Z5118 u14 14),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2233,Z6082,Z2233,Z2233⟩⟩,⟨⟨(R u65 Z232 65),Z3489,(R (R (R Z7478 u16 16) u80 80) u128 128),(R u65 Z232 65)⟩,⟨Z1037,(R (R Z4576 u56 56) u120 120),Z1037,Z1037⟩,⟨(R Z1632 u16 16),Z5263,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u109 Z2409 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3679,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1186,(R (R Z4809 u56 56) u120 120),Z1186,Z1186⟩,⟨(R u108 Z1855 108),Z5445,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2576 49),Z6720,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z545,Z3886,Z545,Z545⟩,⟨Z1350,Z4970,Z1350,Z1350⟩,⟨(R u39 Z2031 39),(R (R Z5694 u56 56) u120 120),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7015 u128 128),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3235,(R (R Z7407 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z925,Z4314,Z925,Z925⟩,⟨(R u93 Z1489 93),(R Z5148 u14 14),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6146,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z286,Z3540,Z7637,Z286⟩,⟨Z1102,(R (R Z4694 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1712,(R (R Z5309 u56 56) u120 120),Z1712,Z1712⟩,⟨(R (R Z2485 u80 80) u128 128),Z6414,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z3733,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z4845 u56 56) u120 120),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1924,(R (R Z5505 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u113 Z2614 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z567,Z4030,Z567,Z567⟩,⟨Z1380,Z5022,Z1380,Z1380⟩,⟨(R Z2082 u120 120),(R (R Z5779 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7099,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3012,Z7238,(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z638 29) 45),(R Z4123 u14 14),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1409,(R (R Z5075 u14 14) u20 20),Z1409,Z1409⟩,⟨(R u108 Z2165 108),Z5939,(R u108 Z2165 108),(R u108 Z2165 108)⟩⟩,⟨⟨(R Z164 u20 20),Z3351,(R (R Z7435 u16 16) u80 80),(R Z164 u20 20)⟩,⟨Z979,Z4426,Z979,Z979⟩,⟨Z1553,Z5209,Z1553,Z1553⟩,⟨(R u109 Z2322 109),Z6246,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u39 Z320 39),Z3589,Z7733,(R u39 Z320 39)⟩,⟨Z1135,(R Z4756 u14 14),Z1135,Z1135⟩,⟨Z1811,(R Z5353 u20 20),Z1811,Z1811⟩,⟨(R u113 Z2515 113),Z6518,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z502,Z3797,Z502,Z502⟩,⟨(R u29 Z1255 29),(R Z4910 u14 14),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,(R (R Z5573 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u113 Z2714 113),Z6842,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨Z35,Z3042,(R (R Z7296 u16 16) u80 80),Z35⟩,⟨(R Z748 u16 16),(R Z4171 u14 14),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1444,(R Z5101 u14 14),Z1444,Z1444⟩,⟨Z2209,Z6034,Z2209,Z2209⟩⟩,⟨⟨Z187,Z3417,(R (R Z7456 u16 16) u80 80),Z187⟩,⟨Z1025,Z4527,Z1025,Z1025⟩,⟨(R u93 Z1591 93),Z5246,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6310 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z354,Z3637,Z354,Z354⟩,⟨Z1167,(R Z4785 u20 20),Z1167,Z1167⟩,⟨Z1837,Z5418,Z1837,Z1837⟩,⟨(R u49 Z2532 49),Z6610,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z522,Z3854,Z522,Z522⟩,⟨Z1327,(R Z4942 u20 20),Z1327,Z1327⟩,⟨(R u39 Z1987 39),Z5654,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2783 u120 120),(R (R Z6940 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 (R u29 Z3124 29) 45),Z7362,(R u65 Z67 65)⟩,⟨Z900,(R (R Z4239 u56 56) u120 120),Z900,Z900⟩,⟨(R u29 Z1469 29),(R Z5126 u14 14),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2270 108),Z6102,(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨Z250,Z3496,(R (R Z7484 u16 16) u80 80),Z250⟩,⟨Z1041,Z4603,Z1041,Z1041⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5273 u56 56) u120 120),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2421 109),Z6350,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z385,Z3688,Z385,Z385⟩,⟨Z1193,Z4817,Z1193,Z1193⟩,⟨(R u108 Z1859 108),(R (R Z5460 u56 56) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2586 49),Z6753,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z554,Z3984,Z554,Z554⟩,⟨Z1356,Z4982,Z1356,Z1356⟩,⟨(R u39 Z2037 39),(R (R Z5713 u56 56) u120 120),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u49 Z2907 49),Z7060,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3259 u125 125) u128 128),(R (R Z7413 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z929,Z4330,Z929,Z929⟩,⟨(R u93 Z1494 93),(R Z5159 u14 14),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 Z2290 108),Z6162,(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z290,Z3546,(R Z7651 u128 128),Z290⟩,⟨Z1111,(R (R Z4718 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1734,(R Z5317 u20 20),Z1734,Z1734⟩,⟨(R u49 Z2494 49),Z6434,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3739,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1229,Z4852,Z1229,Z1229⟩,⟨Z1937,Z5520,Z1937,Z1937⟩,⟨Z2626,(R (R Z6787 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4035 u56 56) u120 120),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1385,(R (R Z5043 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u109 Z2115 109),Z5801,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7137,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3023 u60 60),Z7249,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4132 u14 14),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1413,(R (R Z5081 u14 14) u20 20),Z1413,Z1413⟩,⟨(R u108 Z2174 108),Z5962,(R u108 Z2174 108),(R u108 Z2174 108)⟩⟩,⟨⟨Z172,Z3357,(R (R Z7440 u16 16) u80 80),Z172⟩,⟨Z985,(R (R Z4455 u56 56) u120 120),Z985,Z985⟩,⟨(R u29 Z1557 29),Z5221,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2329,Z6262,Z2329,Z2329⟩⟩,⟨⟨Z331,Z3596,(R Z7740 u128 128),Z331⟩,⟨Z1142,(R (R (R Z4764 u14 14) u56 56) u120 120),Z1142,Z1142⟩,⟨Z1815,(R Z5366 u20 20),Z1815,Z1815⟩,⟨(R u113 Z2519 113),Z6546,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z507,Z3813,Z507,Z507⟩,⟨(R u93 Z1287 93),(R Z4915 u14 14),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,(R (R Z5594 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2734,(R Z6855 u128 128),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3051,(R (R Z7301 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),(R Z4186 u14 14),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u124 Z1448 124),(R Z5106 u14 14),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u108 Z2217 108),Z6046,(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨Z191,Z3439,(R (R (R Z7460 u16 16) u80 80) u128 128),Z191⟩,⟨Z1029,(R (R Z4538 u56 56) u120 120),Z1029,Z1029⟩,⟨(R u93 Z1595 93),Z5251,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2385 45),(R (R Z6315 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z360,Z3644,Z360,Z360⟩,⟨Z1174,(R Z4793 u20 20),Z1174,Z1174⟩,⟨Z1847,(R (R Z5427 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2552 113),Z6654,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z530,Z3868,Z530,Z530⟩,⟨Z1333,Z4953,Z1333,Z1333⟩,⟨(R u39 Z1995 39),Z5666,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u39 Z2804 39),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7375,(R u65 Z71 65)⟩,⟨(R Z906 u20 20),(R Z4256 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1475 29),(R Z5132 u14 14),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z6111 u16 16) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩⟩,⟨⟨Z270,Z3503,(R (R (R Z7488 u16 16) u80 80) u128 128),Z270⟩,⟨(R u93 Z1070 93),Z4619,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5284,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2456 u44 44),Z6366,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z392,Z3712,Z392,Z392⟩,⟨Z1198,Z4825,Z1198,Z1198⟩,⟨Z1863,Z5475,Z1863,Z1863⟩,⟨(R u49 Z2590 49),Z6758,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z558,Z3994,Z558,Z558⟩,⟨Z1360,Z4993,Z1360,Z1360⟩,⟨Z2045,(R (R Z5734 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u113 Z2928 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3274,(R (R Z7421 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z933,Z4343,Z933,Z933⟩,⟨(R u29 Z1502 29),(R (R (R Z5174 u14 14) u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),Z6182,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z295,Z3564,Z7688,Z295⟩,⟨Z1117,Z4734,Z1117,Z1117⟩,⟨Z1749,(R Z5329 u20 20),Z1749,Z1749⟩,⟨(R u49 Z2502 49),Z6454,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z475,Z3759,Z475,Z475⟩,⟨Z1235,(R (R Z4872 u56 56) u120 120),Z1235,Z1235⟩,⟨Z1946,Z5531,Z1946,Z1946⟩,⟨(R (R Z2651 u20 20) u56 56),Z6818,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z593,(R Z4051 u14 14),Z593,Z593⟩,⟨Z1391,(R Z5058 u14 14),Z1391,Z1391⟩,⟨(R u109 Z2128 109),(R (R Z5839 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u126 Z2979 126),Z7177,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3030 124),Z7259,(R u65 Z26 65)⟩,⟨(R Z719 u80 80),(R Z4142 u14 14),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1425,(R Z5088 u14 14),Z1425,Z1425⟩,⟨(R u108 Z2178 108),Z5978,(R u108 Z2178 108),(R u108 Z2178 108)⟩⟩,⟨⟨Z177,Z3373,(R (R Z7445 u16 16) u80 80),Z177⟩,⟨Z1017,Z4487,Z1017,Z1017⟩,⟨(R u29 Z1567 29),Z5230,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),Z6286,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z343,Z3616,Z7770,Z343⟩,⟨Z1146,Z4770,Z1146,Z1146⟩,⟨Z1821,(R Z5376 u20 20),Z1821,Z1821⟩,⟨(R u49 Z2524 49),Z6562,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z511,Z3830,Z511,Z511⟩,⟨Z1304,Z4926,Z1304,Z1304⟩,⟨Z1971,(R (R Z5613 u56 56) u120 120),Z1971,Z1971⟩,⟨(R Z2757 u56 56),(R (R Z6886 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 (R u108 Z3086 108) 124),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u1 Z43 1)⟩,⟨Z776,Z4207,Z776,Z776⟩,⟨(R u124 Z1452 124),(R Z5114 u14 14),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2224 108),Z6062,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z218,Z3464,(R (R (R Z7467 u16 16) u80 80) u128 128),Z218⟩,⟨Z1033,Z4555,Z1033,Z1033⟩,⟨Z1628,Z5257,Z1628,Z1628⟩,⟨(R u45 Z2395 45),(R (R Z6331 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z369,Z3671,Z369,Z369⟩,⟨Z1180,Z4801,Z1180,Z1180⟩,⟨Z1851,Z5436,Z1851,Z1851⟩,⟨(R u113 Z2556 113),Z6674,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z539,Z3882,Z539,Z539⟩,⟨Z1344,Z4965,Z1344,Z1344⟩,⟨(R u39 Z2000 39),(R (R Z5676 u56 56) u120 120),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2831,Z6971,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3211,(R (R Z7402 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z921,(R Z4275 u20 20),Z921,Z921⟩,⟨(R u93 Z1484 93),(R Z5141 u14 14),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6126,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z281,Z3528,Z7580,Z281⟩,⟨(R u93 Z1083 93),Z4676,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5299 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6390,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨(R Z401 u80 80),Z3719,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1203,Z4837,Z1203,Z1203⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5490 u56 56) u120 120),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2604 113),Z6770,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z562,Z4015,Z562,Z562⟩,⟨Z1369,Z5006,Z1369,Z1369⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5749 u56 56) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2942 u125 125),(R (R Z7078 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3319,(R (R Z7425 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z959 u20 20),Z4370,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1529 93),(R (R (R Z5189 u14 14) u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2312 45),Z6210,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z299,Z3570,(R Z7696 u128 128),Z299⟩,⟨Z1122,Z4742,Z1122,Z1122⟩,⟨Z1761,(R Z5340 u20 20),Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z6474,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z491,Z3763,Z491,Z491⟩,⟨Z1244,(R (R Z4890 u56 56) u120 120),Z1244,Z1244⟩,⟨Z1950,(R (R Z5538 u56 56) u120 120),Z1950,Z1950⟩,⟨(R u124 Z2662 124),(R Z6828 u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u108 Z601 108),Z4074,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1396,(R Z5062 u14 14),Z1396,Z1396⟩,⟨Z2145,(R (R Z5859 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u124 Z2986 124),(R (R Z7191 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u126 Z2991 126),(R (R Z7198 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z612 u80 80),(R (R Z4108 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1406,(R Z5072 u14 14),Z1406,Z1406⟩,⟨(R Z2160 u44 44),Z5907,(R Z2160 u44 44),(R Z2160 u44 44)⟩⟩,⟨⟨Z159,Z3333,(R (R Z7432 u16 16) u80 80),Z159⟩,⟨Z970,(R (R Z4406 u56 56) u120 120),Z970,Z970⟩,⟨(R u93 Z1534 93),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2318 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z314,Z3581,Z7710,Z314⟩,⟨Z1132,(R Z4753 u14 14),Z1132,Z1132⟩,⟨Z1789,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6494,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z498,Z3793,Z498,Z498⟩,⟨(R Z1252 u120 120),(R Z4906 u14 14),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1957,(R (R Z5555 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u49 Z2682 49),(R Z6838 u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3035 124),(R (R Z7293 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z745 u16 16),(R Z4162 u14 14),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1441,(R Z5095 u14 14),Z1441,Z1441⟩,⟨Z2203,Z6014,Z2203,Z2203⟩⟩,⟨⟨Z183,Z3399,(R (R (R Z7452 u16 16) u80 80) u128 128),Z183⟩,⟨Z1022,Z4511,Z1022,Z1022⟩,⟨(R u93 Z1582 93),Z5238,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2362 109),(R (R Z6305 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z351 u103 103),Z3632,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1158,(R (R Z4780 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1830,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1830,Z1830⟩,⟨(R u49 Z2529 49),Z6590,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z518,Z3847,Z518,Z518⟩,⟨Z1321,(R Z4939 u20 20),Z1321,Z1321⟩,⟨Z1976,(R (R Z5639 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u126 Z2778 126),(R (R Z6936 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 (R u108 Z3098 108) 124),Z7353,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4235,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u124 Z1458 124),(R Z5120 u14 14),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2235,Z6086,Z2235,Z2235⟩⟩,⟨⟨(R u65 Z233 65),Z3491,(R (R Z7479 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1038,Z4587,Z1038,Z1038⟩,⟨Z1637,(R (R Z5264 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u109 Z2411 109),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z380,Z3680,Z380,Z380⟩,⟨Z1190,Z4812,Z1190,Z1190⟩,⟨Z1856,Z5447,Z1856,Z1856⟩,⟨(R u49 Z2577 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z546,Z3887,Z546,Z546⟩,⟨Z1353,Z4973,Z1353,Z1353⟩,⟨(R u39 Z2032 39),Z5697,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7053 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3237,(R (R Z7409 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z926,Z4316,Z926,Z926⟩,⟨(R u93 Z1490 93),(R Z5150 u14 14),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6150,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨Z287,Z3542,Z7638,Z287⟩,⟨Z1106,(R (R Z4695 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1723,(R Z5313 u20 20),Z1723,Z1723⟩,⟨(R u49 Z2490 49),Z6418,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3735,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1226 u20 20) u56 56),Z4848,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1925,Z5509,Z1925,Z1925⟩,⟨(R u113 Z2615 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z568,Z4031,Z568,Z568⟩,⟨Z1382,(R (R Z5025 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u45 Z2084 45),(R (R Z5785 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),Z7110,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3016,Z7239,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4126 u14 14) u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1410,(R (R Z5076 u14 14) u20 20),Z1410,Z1410⟩,⟨(R u108 Z2166 108),Z5947,(R u108 Z2166 108),(R u108 Z2166 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3352,(R (R Z7436 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z980,Z4435,Z980,Z980⟩,⟨(R u29 Z1554 29),Z5213,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2324 109),Z6250,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z321,Z3591,Z7735,Z321⟩,⟨Z1137,(R Z4757 u14 14),Z1137,Z1137⟩,⟨(R Z1812 u103 103),(R (R (R Z5359 u20 20) u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),Z6534,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z503,Z3799,Z503,Z503⟩,⟨(R u29 Z1261 29),(R Z4911 u14 14),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1963,(R (R Z5577 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u113 Z2719 113),(R Z6847 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3043,(R (R Z7297 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z750,(R (R (R Z4174 u14 14) u56 56) u120 120),Z750,Z750⟩,⟨Z1445,(R Z5102 u14 14),Z1445,Z1445⟩,⟨(R Z2210 u44 44),Z6038,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨Z188,Z3422,(R (R Z7457 u16 16) u80 80),Z188⟩,⟨Z1026,Z4535,Z1026,Z1026⟩,⟨(R u93 Z1592 93),Z5247,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2382,(R (R Z6311 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z356,Z3639,Z356,Z356⟩,⟨Z1169,(R Z4788 u20 20),Z1169,Z1169⟩,⟨(R Z1840 u44 44),Z5419,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2549 113),Z6614,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z524,Z3857,Z524,Z524⟩,⟨Z1328,(R Z4946 u20 20),Z1328,Z1328⟩,⟨(R u39 Z1989 39),Z5657,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2787,(R (R Z6941 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u45 (R u29 Z3125 29) 45),Z7364,(R u65 Z68 65)⟩,⟨Z901,(R (R Z4240 u56 56) u120 120),Z901,Z901⟩,⟨(R u29 Z1470 29),(R Z5127 u14 14),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6106,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩⟩,⟨⟨Z263,Z3498,(R (R (R Z7485 u16 16) u80 80) u128 128),Z263⟩,⟨Z1042,(R (R Z4606 u56 56) u120 120),Z1042,Z1042⟩,⟨(R (R Z1656 u80 80) u128 128),Z5278,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u109 Z2424 109),Z6354,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z386,Z3707,Z386,Z386⟩,⟨Z1195,Z4819,Z1195,Z1195⟩,⟨Z1860,Z5464,Z1860,Z1860⟩,⟨(R u49 Z2587 49),Z6754,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z555,Z3990,Z555,Z555⟩,⟨Z1357,Z4985,Z1357,Z1357⟩,⟨(R u39 Z2039 39),Z5718,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2916,(R (R Z7068 u16 16) u80 80),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3260 u125 125) u128 128),(R (R Z7414 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z930,Z4332,Z930,Z930⟩,⟨(R u93 Z1496 93),(R (R (R Z5161 u14 14) u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),Z6170,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z291,Z3547,Z7652,Z291⟩,⟨Z1113,(R (R Z4719 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1735,(R Z5318 u20 20),Z1735,Z1735⟩,⟨(R u49 Z2497 49),Z6438,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3741,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1230,(R (R Z4855 u56 56) u120 120),Z1230,Z1230⟩,⟨Z1940,Z5521,Z1940,Z1940⟩,⟨Z2628,(R (R Z6789 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4036 u56 56) u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1388,Z5046,Z1388,Z1388⟩,⟨(R u109 Z2116 109),(R (R Z5803 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2975 124),Z7150,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3026 124),Z7251,(R u65 Z23 65)⟩,⟨Z714,(R Z4134 u14 14),Z714,Z714⟩,⟨Z1414,(R (R Z5082 u14 14) u20 20),Z1414,Z1414⟩,⟨(R u108 Z2175 108),Z5966,(R u108 Z2175 108),(R u108 Z2175 108)⟩⟩,⟨⟨Z173,Z3359,(R (R Z7442 u16 16) u80 80),Z173⟩,⟨Z986,(R (R Z4456 u56 56) u120 120),Z986,Z986⟩,⟨(R u29 Z1564 29),Z5224,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),Z6270,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z332,Z3613,Z7742,Z332⟩,⟨Z1143,(R Z4767 u14 14),Z1143,Z1143⟩,⟨(R Z1817 u103 103),(R Z5367 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),Z6550,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z508,Z3814,Z508,Z508⟩,⟨(R u93 Z1292 93),(R (R (R Z4917 u14 14) u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1968,Z5597,Z1968,Z1968⟩,⟨Z2744,Z6857,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3080 124),(R (R Z7303 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z772 u80 80),(R Z4187 u14 14),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u124 Z1449 124),(R Z5108 u14 14),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2219 108),Z6050,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨Z192,Z3460,(R (R Z7462 u16 16) u80 80),Z192⟩,⟨Z1030,(R (R Z4539 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1606,Z5252,Z1606,Z1606⟩,⟨(R u45 Z2386 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z363,Z3649,Z363,Z363⟩,⟨Z1175,(R (R (R Z4795 u20 20) u56 56) u120 120),Z1175,Z1175⟩,⟨Z1848,Z5430,Z1848,Z1848⟩,⟨(R u113 Z2553 113),Z6658,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z531,Z3875,Z531,Z531⟩,⟨Z1335,Z4957,Z1335,Z1335⟩,⟨(R u39 Z1996 39),(R (R Z5668 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2805,Z6948,Z2805,Z2805⟩⟩⟩,⟨⟨⟨Z88,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z7387 u128 128),Z88⟩,⟨(R Z907 u20 20),(R Z4258 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1476 29),(R (R (R Z5134 u14 14) u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 Z2275 108),Z6114,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨Z275,Z3505,Z7501,Z275⟩,⟨(R u93 Z1076 93),Z4655,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5294 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6378,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z395,Z3713,Z395,Z395⟩,⟨Z1199,Z4826,Z1199,Z1199⟩,⟨(R u108 Z1864 108),(R (R Z5477 u56 56) u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2591 49),Z6761,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z559,Z4007,Z559,Z559⟩,⟨Z1362,Z4996,Z1362,Z1362⟩,⟨Z2048,(R (R Z5739 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u113 Z2933 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u65 Z127 65)⟩,⟨Z934,Z4352,Z934,Z934⟩,⟨(R u29 Z1505 29),(R (R (R Z5179 u14 14) u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),Z6194,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z296,Z3566,Z7689,Z296⟩,⟨Z1118,(R Z4735 u20 20),Z1118,Z1118⟩,⟨Z1750,(R Z5330 u20 20),Z1750,Z1750⟩,⟨(R u49 Z2503 49),Z6458,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z483,Z3760,Z483,Z483⟩,⟨Z1238,Z4875,Z1238,Z1238⟩,⟨Z1947,Z5533,Z1947,Z1947⟩,⟨(R (R Z2652 u20 20) u60 60),Z6819,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z594,Z4055,Z594,Z594⟩,⟨Z1393,(R Z5059 u14 14),Z1393,Z1393⟩,⟨Z2133,(R (R Z5843 u56 56) u120 120),Z2133,Z2133⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7178,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3031 124),Z7266,(R u65 Z27 65)⟩,⟨(R Z720 u80 80),(R Z4147 u14 14),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5089 u14 14),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2179,Z5990,Z2179,Z2179⟩⟩,⟨⟨Z178,Z3375,(R (R Z7447 u16 16) u80 80),Z178⟩,⟨Z1018,Z4495,Z1018,Z1018⟩,⟨(R u29 Z1568 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z347,Z3617,Z7772,Z347⟩,⟨Z1147,Z4771,Z1147,Z1147⟩,⟨Z1822,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2525 49),Z6570,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z512,Z3841,Z512,Z512⟩,⟨Z1307,Z4932,Z1307,Z1307⟩,⟨Z1972,Z5618,Z1972,Z1972⟩,⟨(R u126 Z2768 126),Z6909,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 (R u108 Z3088 108) 124),Z7343,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4215,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1454 124),(R Z5115 u14 14),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u108 Z2225 108),Z6066,(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3465,(R (R Z7474 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1034,Z4556,Z1034,Z1034⟩,⟨(R Z1629 u16 16),Z5259,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6334 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z372,Z3672,Z372,Z372⟩,⟨Z1181,Z4803,Z1181,Z1181⟩,⟨(R u108 Z1852 108),Z5437,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2557 113),Z6678,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z541,Z3883,Z541,Z541⟩,⟨Z1347,Z4966,Z1347,Z1347⟩,⟨(R u39 Z2001 39),Z5679,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6983,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3216,(R (R Z7403 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z922,(R Z4280 u20 20),Z922,Z922⟩,⟨(R u93 Z1485 93),(R Z5142 u14 14),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2281 108),Z6130,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z282,Z3531,Z7588,Z282⟩,⟨Z1091,(R (R Z4679 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5302,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6394,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨Z402,Z3721,Z402,Z402⟩,⟨Z1204,Z4838,Z1204,Z1204⟩,⟨(R u109 Z1905 109),Z5493,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z6771,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z563,Z4016,Z563,Z563⟩,⟨Z1370,(R (R Z5008 u56 56) u120 120),Z1370,Z1370⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5757 u56 56) u120 120),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2946,(R (R Z7080 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z139,Z3320,(R (R Z7426 u16 16) u80 80),Z139⟩,⟨(R Z960 u20 20),Z4374,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5193 u20 20),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2313 109),Z6214,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z300,Z3572,Z7697,Z300⟩,⟨Z1124,(R (R Z4747 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1762,(R Z5341 u20 20),Z1762,Z1762⟩,⟨(R u113 Z2508 113),Z6477,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z492,Z3764,Z492,Z492⟩,⟨Z1248,(R (R Z4894 u56 56) u120 120),Z1248,Z1248⟩,⟨Z1951,Z5541,Z1951,Z1951⟩,⟨(R u124 Z2663 124),Z6829,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z605,Z4078,Z605,Z605⟩,⟨Z1400,(R Z5064 u14 14),Z1400,Z1400⟩,⟨Z2156,(R (R Z5865 u56 56) u120 120),Z2156,Z2156⟩,⟨(R u124 Z2987 124),(R (R Z7192 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41259 ok41259)
